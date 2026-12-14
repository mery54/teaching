--------- MODULE appex3_12 --------
EXTENDS Integers,TLC
CONSTANTS x0,z0,y10,y20,y30  (* x0 is the input *)
--------------------------------------------------------------
(* The algorithm squareroot (algo:squarerootsol) in PlusCal.
   The labels l0..l5 are those of the annotated algorithm; l1 labels the
   while loop, so its annotation is checked by Inv (pc = "l1") and not by
   an assert.  The variables are declared by the translation.             *)

(* --algorithm appex3_12 {
  variables x = x0, y1 = y10, y2 = y20, y3 = y30, z = z0;
{
l0: assert x \in Nat /\ z \in Int /\ y1 \in Int /\ y2 \in Int /\ y3 \in Int;
    y1 := 0 || y2 := 1 || y3 := 1;
l1: while (y2 <= x) {
    l2: assert y2 = (y1+1)*(y1+1) /\ y3 = 2*y1+1 /\ y2 <= x;
        y1 := y1+1 || y2 := y2+y3+2 || y3 := y3+2;
    l3: assert y2 = (y1+1)*(y1+1) /\ y3 = 2*y1+1 /\ y1*y1 <= x;
    };
l4: assert y2 = (y1+1)*(y1+1) /\ y3 = 2*y1+1 /\ y1*y1 <= x /\ x < y2;
    z := y1;
l5: assert y2 = (y1+1)*(y1+1) /\ y3 = 2*y1+1 /\ x < y2 /\ z = y1
           /\ z*z <= x /\ x < (z+1)*(z+1);
}
}
*)
\* BEGIN TRANSLATION (chksum(pcal) = "6fc6dd0e" /\ chksum(tla) = "3bd7bfb")
VARIABLES x, y1, y2, y3, z, pc

vars == << x, y1, y2, y3, z, pc >>

Init == (* Global variables *)
        /\ x = x0
        /\ y1 = y10
        /\ y2 = y20
        /\ y3 = y30
        /\ z = z0
        /\ pc = "l0"

l0 == /\ pc = "l0"
      /\ Assert(x \in Nat /\ z \in Int /\ y1 \in Int /\ y2 \in Int /\ y3 \in Int, 
                "Failure of assertion at line 13, column 5.")
      /\ /\ y1' = 0
         /\ y2' = 1
         /\ y3' = 1
      /\ pc' = "l1"
      /\ UNCHANGED << x, z >>

l1 == /\ pc = "l1"
      /\ IF y2 <= x
            THEN /\ pc' = "l2"
            ELSE /\ pc' = "l4"
      /\ UNCHANGED << x, y1, y2, y3, z >>

l2 == /\ pc = "l2"
      /\ Assert(y2 = (y1+1)*(y1+1) /\ y3 = 2*y1+1 /\ y2 <= x, 
                "Failure of assertion at line 16, column 9.")
      /\ /\ y1' = y1+1
         /\ y2' = y2+y3+2
         /\ y3' = y3+2
      /\ pc' = "l3"
      /\ UNCHANGED << x, z >>

l3 == /\ pc = "l3"
      /\ Assert(y2 = (y1+1)*(y1+1) /\ y3 = 2*y1+1 /\ y1*y1 <= x, 
                "Failure of assertion at line 18, column 9.")
      /\ pc' = "l1"
      /\ UNCHANGED << x, y1, y2, y3, z >>

l4 == /\ pc = "l4"
      /\ Assert(y2 = (y1+1)*(y1+1) /\ y3 = 2*y1+1 /\ y1*y1 <= x /\ x < y2, 
                "Failure of assertion at line 20, column 5.")
      /\ z' = y1
      /\ pc' = "l5"
      /\ UNCHANGED << x, y1, y2, y3 >>

l5 == /\ pc = "l5"
      /\ Assert(y2 = (y1+1)*(y1+1) /\ y3 = 2*y1+1 /\ x < y2 /\ z = y1
                /\ z*z <= x /\ x < (z+1)*(z+1), 
                "Failure of assertion at line 22, column 5.")
      /\ pc' = "Done"
      /\ UNCHANGED << x, y1, y2, y3, z >>

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == pc = "Done" /\ UNCHANGED vars

Next == l0 \/ l1 \/ l2 \/ l3 \/ l4 \/ l5
           \/ Terminating

Spec == Init /\ [][Next]_vars

Termination == <>(pc = "Done")

\* END TRANSLATION

--------------------------------------------------------------
(* The same algorithm written by hand as actions (first version);
   InitM and NextM are its initial condition and next-state relation. *)
al0l1 == pc="l0" /\ y1'=0 /\y2'=1 /\ y3'=1 /\ pc'="l1" /\ z'=z /\ x'=x
al1l2 == pc="l1" /\ y2 \leq x /\pc'="l2" /\  UNCHANGED <<y1,y2,y3,z,x>>
al1l4 == pc="l1" /\ y2 >  x /\ pc'="l4" /\ UNCHANGED <<y1,y2,y3,z,x>>
al2l3 == pc="l2" /\ y1'=y1+1 /\y2'=y2+y3+2 /\ y3'=y3+2 /\ pc'="l3" /\ z'=z /\ x'=x
al3l2 == pc="l3" /\ y2 \leq x /\pc'="l2" /\  UNCHANGED <<y1,y2,y3,z,x>>
al3l4 == pc="l3" /\ y2 >  x /\ pc'="l4" /\ UNCHANGED <<y1,y2,y3,z,x>>
al4l5 == pc="l4" /\ z'=y1 /\pc'="l5" /\  UNCHANGED <<y1,y2,y3,x>>
--------------------------------------------------------------
InitM == x=x0 /\ y1=y10 /\ y2 = y20 /\ y3 = y30/\ z=z0 /\ pc="l0"
NextM == al0l1 \/ al1l2 \/ al1l4\/ al2l3 \/ al3l2 \/ al3l4 \/ al4l5   \/ UNCHANGED vars
SpecM == InitM /\ [][NextM]_vars
-----------
MAX == 32768  (* 16 bits *)
D == 0..MAX
(*  x \leq 32768 *)
DD(X) ==  X \in D


Safety_absence ==  DD(x) /\ DD(y1)  /\ DD(y2) /\ DD(y3) /\ DD(z)

Safety_partialcorrectness == pc="l5" =>  z*z\leq x /\ x < (z+1)*(z+1)

TYPE0 == x0 \in Nat  /\ y10 \in D /\  y20 \in D /\ y30 \in D /\  z0 \in D
Inv ==
  	/\ pc="l0" => x=x0 /\ y1=y10 /\ y2 = y20 /\ y3 = y30 /\ z = z0  /\ TYPE0
	/\ pc="l1" => x=x0 /\ y2 = (y1+1)*(y1+1) /\ y3=2*y1+1  /\  y1*y1\leq x /\ TYPE0
	/\ pc="l2" => x=x0 /\ y2 = (y1+1)*(y1+1) /\ y3=2*y1+1  /\  y1*y1\leq x /\ y2 \leq x   /\ TYPE0
	/\ pc="l3" => x=x0 /\ y2 = (y1+1)*(y1+1) /\ y3=2*y1+1  /\  y1*y1\leq x /\ TYPE0
	/\ pc="l4" => x=x0 /\ y2 = (y1+1)*(y1+1) /\ y3=2*y1+1  /\  y1*y1\leq x /\ x < y2 /\ TYPE0
	/\ pc="l5" => x=x0 /\ y2 = (y1+1)*(y1+1) /\ y3=2*y1+1  /\  z*z\leq x /\ x < (z+1)*(z+1) /\ TYPE0


check ==
  /\ Inv
  /\ Safety_partialcorrectness
  /\ Safety_absence

=========
