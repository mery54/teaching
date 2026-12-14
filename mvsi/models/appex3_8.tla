-------------------------------- MODULE appex3_8 --------------------------------
EXTENDS Naturals, Integers, TLC
CONSTANTS x0, intmin, intmax
ASSUME x0 \in Nat
typeInt(u) == u \in Int  (* u is an integer *)
D(X) == intmin \leq X /\ X \leq intmax

---------------------------------------------------------------------

(* --algorithm appex3_8 {
  variables x = x0;
{
l0: assert x=x0 /\ x0 \in Nat;
lw: while (0 < x) {
    l1: assert  0 < x /\ x \leq x0 /\ x0 \in Nat;
        x := x-1;
    l2: assert 0 \leq x  /\  x  < x0 /\ x0 \in Nat;
    };
    l3: assert x=0;
}
}

*)
\* BEGIN TRANSLATION (chksum(pcal) = "e4ab713a" /\ chksum(tla) = "8070bf76")
VARIABLES x, pc

vars == << x, pc >>

Init == (* Global variables *)
        /\ x = x0
        /\ pc = "l0"

l0 == /\ pc = "l0"
      /\ Assert(x=x0 /\ x0 \in Nat, 
                "Failure of assertion at line 13, column 5.")
      /\ pc' = "lw"
      /\ x' = x

lw == /\ pc = "lw"
      /\ IF 0 < x
            THEN /\ pc' = "l1"
            ELSE /\ pc' = "l3"
      /\ x' = x

l1 == /\ pc = "l1"
      /\ Assert(0 < x /\ x \leq x0 /\ x0 \in Nat, 
                "Failure of assertion at line 15, column 9.")
      /\ x' = x-1
      /\ pc' = "l2"

l2 == /\ pc = "l2"
      /\ Assert(0 \leq x  /\  x  < x0 /\ x0 \in Nat, 
                "Failure of assertion at line 17, column 9.")
      /\ pc' = "lw"
      /\ x' = x

l3 == /\ pc = "l3"
      /\ Assert(x=0, "Failure of assertion at line 19, column 9.")
      /\ pc' = "Done"
      /\ x' = x

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == l0 \/ lw \/ l1 \/ l2 \/ l3
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION

----------------------
inv ==
    /\ typeInt(x)
    /\ pc \in {"l0","lw","l1","l2","l3","Done"}
    /\ pc="l0" =>  x=x0 /\ x0 \in Nat
    /\ pc="lw" => 0 \leq x /\ x \leq x0 /\ x0 \in Nat
    /\ pc="l1" => 0 < x /\ x \leq x0 /\ x0 \in Nat
    /\ pc="l2" => 0 \leq x  /\  x  < x0 /\ x0 \in Nat
    /\ pc="l3" => x = 0
saferte ==   D(x)

safepc ==  pc="Done" => x=0

safe == safepc /\ saferte /\ inv

=============================================================================
\* Modification History
\* Last modified Fri Dec 11 11:38:42 CET 2026 by mery
\* Created Wed Sep 09 18:19:08 CEST 2015 by mery
