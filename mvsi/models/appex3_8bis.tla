-------------------------------- MODULE appex3_8bis --------------------------------
EXTENDS Naturals, Integers, TLC
CONSTANTS x0, intmin, intmax
ASSUME x0 \in Nat
typeInt(u) == u \in Int  (* u is an integer *)
D(X) == intmin \leq X /\ X \leq intmax

---------------------------------------------------------------------

(* --algorithm appex3_8 {
  variables x = x0;
{

w: while (0 < x) {
    

        x := x-1;
    
    };
    
}
}

*)
\* BEGIN TRANSLATION (chksum(pcal) = "4ca88cb2" /\ chksum(tla) = "b7650fe4")
VARIABLES x, pc

vars == << x, pc >>

Init == (* Global variables *)
        /\ x = x0
        /\ pc = "w"

w == /\ pc = "w"
     /\ IF 0 < x
           THEN /\ x' = x-1
                /\ pc' = "w"
           ELSE /\ pc' = "Done"
                /\ x' = x

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == w
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION

----------------------
inv ==
    /\ typeInt(x)
    /\ pc \in {"w","Done"}
    /\ pc="w" => 0 \leq x /\ x \leq x0 /\ x0 \in Nat
    /\ pc="Done" => x = 0
saferte ==   D(x)

safepc ==  pc="Done" => x=0

safe == safepc /\ saferte /\ inv

=============================================================================
\* Modification History
\* Last modified Fri Dec 11 11:46:40 CET 2026 by mery
\* Created Wed Sep 09 18:19:08 CEST 2015 by mery
