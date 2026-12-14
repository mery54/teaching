-------------------------------- MODULE appex3_77 --------------------------------
EXTENDS Naturals, Integers,TLC
CONSTANTS x0,y0,z0
ASSUME x0 \in Nat /\ y0 \in Nat
typeInt(u) == u \in Int
maxi(a, b) == IF a >= b THEN a ELSE b
pre == x0 \in Int /\ y0 \in Int /\ z0 \in Int


---------------------------------------------------------------------
(* --algorithm appex3_77 {
  variables x = x0, y = y0, z = z0;
{
l0: assert x = x0 /\ y = y0 /\ z = z0 /\ pre;
    if (x < y) {
    l1: assert x < y /\ x = x0 /\ y = y0 /\ z = z0 /\ pre;
        z := y;
    l2: assert x < y /\ x = x0 /\ y = y0 /\ z = y0 /\ pre;
    }
    else {
    l3: assert x >= y /\ x = x0 /\ y = y0 /\ z = z0 /\ pre;
        z := x;
    l4: assert x >= y /\ x = x0 /\ y = y0 /\ z = x0 /\ pre;
    };
l5: assert z = maxi(x0, y0) /\ x = x0 /\ y = y0 /\ pre;
}
}

*)
\* BEGIN TRANSLATION (chksum(pcal) = "8b7b093f" /\ chksum(tla) = "8439f3f2")
VARIABLES x, y, z, pc

vars == << x, y, z, pc >>

Init == (* Global variables *)
        /\ x = x0
        /\ y = y0
        /\ z = z0
        /\ pc = "l0"

l0 == /\ pc = "l0"
      /\ Assert(x = x0 /\ y = y0 /\ z = z0 /\ pre, 
                "Failure of assertion at line 14, column 5.")
      /\ IF x < y
            THEN /\ pc' = "l1"
            ELSE /\ pc' = "l3"
      /\ UNCHANGED << x, y, z >>

l1 == /\ pc = "l1"
      /\ Assert(x < y /\ x = x0 /\ y = y0 /\ z = z0 /\ pre, 
                "Failure of assertion at line 16, column 9.")
      /\ z' = y
      /\ pc' = "l2"
      /\ UNCHANGED << x, y >>

l2 == /\ pc = "l2"
      /\ Assert(x < y /\ x = x0 /\ y = y0 /\ z = y0 /\ pre, 
                "Failure of assertion at line 18, column 9.")
      /\ pc' = "l5"
      /\ UNCHANGED << x, y, z >>

l3 == /\ pc = "l3"
      /\ Assert(x >= y /\ x = x0 /\ y = y0 /\ z = z0 /\ pre, 
                "Failure of assertion at line 21, column 9.")
      /\ z' = x
      /\ pc' = "l4"
      /\ UNCHANGED << x, y >>

l4 == /\ pc = "l4"
      /\ Assert(x >= y /\ x = x0 /\ y = y0 /\ z = x0 /\ pre, 
                "Failure of assertion at line 23, column 9.")
      /\ pc' = "l5"
      /\ UNCHANGED << x, y, z >>

l5 == /\ pc = "l5"
      /\ Assert(z = maxi(x0, y0) /\ x = x0 /\ y = y0 /\ pre, 
                "Failure of assertion at line 25, column 5.")
      /\ pc' = "Done"
      /\ UNCHANGED << x, y, z >>

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == l0 \/ l1 \/ l2 \/ l3 \/ l4 \/ l5
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION 




----------------------
i ==
    /\ typeInt(x) /\ typeInt(y) /\ typeInt(z)
    /\ pc="l0" =>  x=x0 /\ y=y0 /\ z=z0 /\ pre
    /\ pc="l1" => x<y /\ x=x0 /\ y=y0 /\ z=z0 /\ pre
    /\ pc="l2" => x<y /\ x=x0 /\ y=y0 /\ z=y0 /\ pre
    /\ pc="l3" => x \geq y /\ x=x0 /\ y=y0 /\ z=z0 /\ pre
    /\ pc="l4" => x \geq y /\ x=x0 /\ y=y0 /\ z=x0  /\ pre
    /\ pc="l5" => z = maxi(x0,y0) /\ x=x0 /\ y=y0  /\ pre
safepc ==  pc="Done" =>  z = maxi(x0,y0)
safeab == x=x0 /\ y=y0
=============================================================================
