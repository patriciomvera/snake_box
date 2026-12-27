import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s22185 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1134999474738790416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 107761266884616) (lf 15772016811) (lf 15772016811)) (lf 12544308436063486509076) (lf 3522847)) (node (node (lf 13490069641) (lf 9297933719155262193694) (lf 13490069641) (lf 13490069641)) (node (lf 1098981675520786580) (lf 129754720993336) (lf 1098981675520786580) (lf 1098981675520786580)) (lf 1728715) (lf 3219847)) (node (node (lf 9731948680) (lf 954873083440300104) (lf 9731948680) (lf 9731948680)) (node (lf 4228309023) (lf 130857453863016) (lf 4228309023) (lf 4228309023)) (lf 9076870068535266164902) (lf 112161460944963)) (node (node (lf 104464276177038) (lf 8265060175009817395246) (lf 104464276177038) (lf 104464276177038)) (lf 110514274869385) (lf 7986667575) (lf 954870336271843392))) (node (node (node (lf 4630585349) (lf 8264925050528321617936) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763674252) (lf 1146892) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 65426781003847) (lf 3391803)) (node (node (lf 5167521805) (lf 7379562407478526738462) (lf 5167521805) (lf 5167521805)) (node (lf 7010591510958326464662) (lf 2015350) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 23623114840) (lf 711647910458277904)) (node (node (lf 14295408773) (lf 7895990184446622285868) (lf 14295408773) (lf 14295408773)) (lf 581699) (lf 1941613) (lf 963864884029186092)) (node (node (lf 11611218085) (lf 8265042165009354391606) (lf 11611218085) (lf 11611218085)) (lf 15772246155) (lf 7852466233) (lf 954873085252239432))) (node (node (node (lf 1543577607) (lf 7822320286348798918672) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260750) (lf 127552879132686) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 8191327264458147414166) (lf 3457359)) (node (node (lf 918828891648401540) (lf 8265096195010743402526) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1581241) (lf 127555697705016) (lf 1581241) (lf 1581241)) (lf 1925283) (lf 963849490866397200)) (node (node (lf 100615985488019) (lf 7822320301741961707564) (lf 100615985488019) (lf 100615985488019)) (lf 117111747289221) (lf 139104127590573) (lf 1008913530592428078)) (node (node (lf 100616656707719) (lf 7822338327135587500096) (lf 100616656707719) (lf 100616656707719)) (lf 1062962225558880396) (lf 16980385985) (lf 963886874261880899))) (node (node (node (lf 13355901063) (lf 819747501761806366) (lf 13355901063) (lf 13355901063)) (node (lf 16443187379) (lf 135249997512726) (lf 16443187379) (lf 16443187379)) (lf 14564384981) (lf 3473761)) (node (node (lf 6420178585566483398790) (lf 963865989043896366) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 532541) (lf 135253084520516) (lf 532541) (lf 532541)) (lf 16443547845) (lf 900827138461597726)) (node (node (lf 14564139145) (lf 7527091332868290822190) (lf 14564139145) (lf 14564139145)) (lf 1035945575395639430) (lf 16577896691) (lf 1008906378532118582)) (node (node (lf 128104447402121) (lf 9298122893429356281928) (lf 128104447402121) (lf 128104447402121)) (lf 16309199059) (lf 3178773) (lf 7084261372214724771856)))) (node (node (node (node (lf 1597573) (lf 7379472327789397770256) (lf 1597573) (lf 1597573)) (node (lf 7315234859) (lf 129751499767816) (lf 7315234859) (lf 7315234859)) (lf 121510330671253) (lf 3309861)) (node (node (lf 1138699) (lf 7527055295275178770462) (lf 1138699) (lf 1138699)) (node (lf 31339772698647) (lf 118760409858116) (lf 31339772698647) (lf 31339772698647)) (lf 16980386013) (lf 3441021)) (node (node (lf 10134659219) (lf 963882481718313036) (lf 10134659219) (lf 10134659219)) (node (lf 516127) (lf 9003056061838852423768) (lf 516127) (lf 516127)) (lf 15638257833) (lf 123158389915744)) (node (node (lf 999903581552427150) (lf 8265105211006091182126) (lf 999903581552427150) (lf 999903581552427150)) (lf 128106595131529) (lf 135805928259798) (lf 963877535526600768))) (node (node (node (lf 4630683653) (lf 7527091316375616405520) (lf 4630683653) (lf 4630683653)) (node (lf 3154436111) (lf 8560117989505461846028) (lf 3154436111) (lf 3154436111)) (lf 12618104419557713788950) (lf 3408193)) (node (node (lf 95117487743115) (lf 8265006123018195828766) (lf 95117487743115) (lf 95117487743115)) (node (lf 9076653869361651826838) (lf 130857722298476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 106994141370981130044981282) (lf 878296495001272336)) (node (node (lf 47832447049751) (lf 7527091331768779194412) (lf 47832447049751) (lf 47832447049751)) (lf 1630403) (lf 15906726093) (lf 1135014320024813612)) (node (node (lf 11611185285) (lf 8265060179407863906358) (lf 11611185285) (lf 11611185285)) (lf 59928551661581) (lf 2072701) (lf 1135017065582231619))) (node (node (node (lf 2617368583) (lf 7822338300747308433424) (lf 2617368583) (lf 2617368583)) (node (lf 3154485265) (lf 107761669537806) (lf 3154485265) (lf 3154485265)) (lf 9076798001593970114710) (lf 3359063)) (node (node (lf 3154255887) (lf 9298167906335885885470) (lf 3154255887) (lf 3154255887)) (node (lf 499763) (lf 9002983986652628320312) (lf 499763) (lf 499763)) (lf 7047258181) (lf 1134996725959720976)) (node (node (lf 118208171532423) (lf 7822338316140471222316) (lf 118208171532423) (lf 118208171532423)) (lf 8412670170696942895236) (lf 909419) (lf 864791188308672547)) (node (node (lf 127005875364007) (lf 7896161332227578953792) (lf 127005875364007) (lf 127005875364007)) (lf 7449698375) (lf 3195139) (lf 1135023662652096579))) (node (node (node (lf 1188959098322862084) (lf 954855490583167006) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16443220153) (lf 1343524) (lf 16443220153) (lf 16443220153)) (lf 123709622493385) (lf 3309923)) (node (node (lf 783713206245908614) (lf 900819992307105846) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1024061) (lf 130855172161606) (lf 1024061) (lf 1024061)) (lf 7047274535) (lf 963857187447791646)) (node (node (lf 972878684649324680) (lf 9297978763947629002798) (lf 972878684649324680) (lf 972878684649324680)) (lf 40136939708425) (lf 2007157) (lf 1135007169977540662)) (node (node (lf 828755251310133384) (lf 9298167937122211463254) (lf 828755251310133384) (lf 828755251310133384)) (lf 16309182611) (lf 3277079) (lf 7895918111459421437968)))) (node (node (node (node (lf 1597575) (lf 8264916043329066860560) (lf 1597575) (lf 1597575)) (node (lf 7315234829) (lf 78074720927756) (lf 7315234829) (lf 7315234829)) (lf 9003002018649834406036) (lf 3326247)) (node (node (lf 13624254603) (lf 9297942726354516951070) (lf 13624254603) (lf 13624254603)) (node (lf 65424633258007) (lf 118760544075846) (lf 65424633258007) (lf 65424633258007)) (lf 1135030266232471756) (lf 3383707)) (node (node (lf 5704425477) (lf 1008923975550238806) (lf 5704425477) (lf 5704425477)) (lf 12819292335) (lf 15638012073) (lf 819749701120606252)) (node (node (lf 417827) (lf 7527136373262611120182) (lf 417827) (lf 417827)) (lf 1044945627757707400) (lf 7986913385) (lf 1008913531800387648))) (node (node (node (lf 11074084997) (lf 9297978747454954586128) (lf 11074084997) (lf 11074084997)) (node (lf 96218744414351) (lf 82472901722126) (lf 96218744414351) (lf 96218744414351)) (lf 122610110881991) (lf 3195205)) (node (node (lf 112709673787525) (lf 7896107270340352737310) (lf 112709673787525) (lf 112709673787525)) (node (lf 171528109367350) (lf 107763280150566) (lf 171528109367350) (lf 171528109367350)) (lf 1876163) (lf 864780748316999696)) (node (node (lf 12282159251) (lf 9297978762848117375020) (lf 12282159251) (lf 12282159251)) (lf 46734412161093) (lf 130307900154029) (lf 878307492130979886)) (node (node (lf 1368103) (lf 8265105215404137693238) (lf 1368103) (lf 1368103)) (lf 130305886871749) (lf 16980549869) (lf 954875284275494988))) (node (node (node (lf 9597689991) (lf 7896161305839299887120) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 129751902421006) (lf 1466419) (lf 1466419)) (lf 6510288983) (lf 3359067)) (node (node (lf 3154370575) (lf 900814494748966956) (lf 3154370575) (lf 3154370575)) (node (lf 1548467) (lf 9076870042139403075640) (lf 1548467) (lf 1548467)) (lf 7315693605) (lf 774708756708950046)) (node (node (lf 12416376981) (lf 7896161321232462676012) (lf 12416376981) (lf 12416376981)) (lf 47833655336967) (lf 16040911023) (lf 900827140072210486)) (node (node (lf 8486285992611741450374) (lf 9298122889031309770816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 183623408467982) (lf 3293443) (lf 1135024764781297750))) (node (node (node (lf 92918464454791) (lf 6420241643651337650206) (lf 92918464454791) (lf 92918464454791)) (node (lf 12684927125) (lf 1359910) (lf 12684927125) (lf 12684927125)) (lf 1008925627905638600) (lf 3178861)) (node (node (lf 1140973581) (lf 1135007172930797622) (lf 1140973581) (lf 1140973581)) (node (lf 2072765) (lf 9002983994349209714758) (lf 2072765) (lf 2072765)) (lf 15638257863) (lf 1134996726899245086)) (node (node (lf 19059408916) (lf 7896071250339426730030) (lf 19059408916) (lf 19059408916)) (lf 57730333745221) (lf 16980549861) (lf 900825483422752832)) (node (node (lf 1044936279962452104) (lf 101164197019656) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 64327403610181) (lf 3473693) (lf 783718703803252752)))) (node (node (node (node (lf 1597587) (lf 7379481334988652527632) (lf 1597587) (lf 1597587)) (node (lf 130304812884109) (lf 91268860657676) (lf 130304812884109) (lf 130304812884109)) (lf 1761367) (lf 3195187)) (node (node (lf 1155085) (lf 7822239229252087496734) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 1900648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1843297) (lf 3506559)) (node (node (lf 14295408787) (lf 7084333445201925619756) (lf 14295408787) (lf 14295408787)) (lf 1441187619047702584) (lf 16040960235) (lf 878307491996762156)) (node (node (lf 1466531) (lf 9298023804341949300790) (lf 1466531) (lf 1466531)) (lf 630859) (lf 7986815033) (lf 1135014321366990912))) (node (node (node (lf 13221601413) (lf 7896071233846752313360) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 101164599672846) (lf 131403384938639) (lf 131403384938639)) (lf 135804653068487) (lf 3375437)) (node (node (lf 918813498284261508) (lf 7896125284738862252062) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 106115288719529) (lf 107764488110136) (lf 106115288719529) (lf 106115288719529)) (lf 1892547) (lf 918823943845543952)) (node (node (lf 14429708439) (lf 7896071249239915102252) (lf 14429708439) (lf 14429708439)) (lf 117111747322053) (lf 16980484301) (lf 954858784151855150)) (node (node (lf 10847144912192639614982) (lf 7822320312737077985344) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 121509793800333) (lf 25636487230) (lf 1135019264605519907))) (node (node (node (lf 10134610055) (lf 9298122862643030704144) (lf 10134610055) (lf 10134610055)) (node (lf 1990835) (lf 134150351650836) (lf 1990835) (lf 1990835)) (lf 5973385289) (lf 3539291)) (node (node (lf 96216999387271) (lf 1135001675372658732) (lf 96216999387271) (lf 96216999387271)) (node (lf 1466539) (lf 127556503011396) (lf 1466539) (lf 1466539)) (lf 15638241445) (lf 864780749256523806)) (node (node (lf 14564139159) (lf 9298122878036193493036) (lf 14564139159) (lf 14564139159)) (lf 1035945575462789314) (lf 1958121) (lf 963870386754863158)) (node (node (lf 92919941079177) (lf 8265060189303468556360) (lf 92919941079177) (lf 92919941079177)) (lf 5839167571) (lf 3514795) (lf 756691608480759824))) (node (node (node (lf 92918464454789) (lf 7527046288075924013086) (lf 92918464454789) (lf 92918464454789)) (node (lf 1098981675520901284) (lf 108863999754296) (lf 1098981675520901284) (lf 1098981675520901284)) (lf 1810643) (lf 3252619)) (node (node (lf 79724123619464) (lf 963875884648546368) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362592303) (lf 129756868477016) (lf 4362592303) (lf 4362592303)) (lf 16040911015) (lf 107213927809068)) (node (node (lf 157232243326990) (lf 7896107279136445759534) (lf 157232243326990) (lf 157232243326990)) (lf 12101532535098123534404) (lf 2023543) (lf 918841539252813888)) (node (node (lf 11745468587) (lf 129751499767816) (lf 11745468587) (lf 11745468587)) (lf 12544308436063486623812) (lf 3408159) (lf 918826692624613392))))) (node (node (node (node (node (lf 1106053) (lf 6420241635954756255760) (lf 1106053) (lf 1106053)) (node (lf 15771984011) (lf 108860778528776) (lf 15771984011) (lf 15771984011)) (lf 117112149942421) (lf 3178789)) (node (node (lf 110512261177481) (lf 6715398556030482104350) (lf 110512261177481) (lf 110512261177481)) (node (lf 1499191) (lf 135252279214136) (lf 1499191) (lf 1499191)) (lf 122060556353738) (lf 3375485)) (node (node (lf 9731932296) (lf 963880282695057480) (lf 9731932296) (lf 9731932296)) (node (lf 516151) (lf 134155988795496) (lf 516151) (lf 516151)) (lf 1908841) (lf 112163273637964)) (node (node (lf 122056462221454) (lf 7896161322331974303790) (lf 122056462221454) (lf 122056462221454)) (lf 119310502125705) (lf 7986667575) (lf 963875879145439267))) (node (node (node (lf 1409392645) (lf 9297942718657935556624) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 118756651761676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 47834326425623) (lf 3522875)) (node (node (lf 3020005381) (lf 7527136360068471586846) (lf 3020005381) (lf 3020005381)) (node (lf 9076653869361651925158) (lf 127557845188696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101321433) (lf 92369916657680)) (node (node (lf 1237015) (lf 8264925065921484406828) (lf 1237015) (lf 1237015)) (lf 614467) (lf 68726792233005) (lf 1008900880973791267)) (node (node (lf 95119098552453) (lf 9298059833138968330294) (lf 95119098552453) (lf 95119098552453)) (lf 1053954476615417994) (lf 7047159865) (lf 963880277192015939))) (node (node (node (lf 2617319431) (lf 7896107262643771342864) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664227982) (lf 129751902421006) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 9076798002144061571222) (lf 3375445)) (node (node (lf 1171471) (lf 9298113863140357341214) (lf 1171471) (lf 1171471)) (node (lf 1515689) (lf 134152767569976) (lf 1515689) (lf 1515689)) (lf 1990851) (lf 1008885487810928656)) (node (node (lf 118208171532435) (lf 7896107278036934131756) (lf 118208171532435) (lf 118208171532435)) (lf 8412670172896167502018) (lf 139104127393965) (lf 1135002774548742190)) (node (node (lf 127005875314855) (lf 7896125303430559924288) (lf 127005875314855) (lf 127005875314855)) (lf 1062970472097464460) (lf 1843393) (lf 963886881576763476))) (node (node (node (lf 13356032135) (lf 864783498035593246) (lf 13356032135) (lf 13356032135)) (node (lf 12013838485) (lf 7305658333195195957270) (lf 12013838485) (lf 12013838485)) (lf 123709622509769) (lf 3490145)) (node (node (lf 711647915559436422) (lf 1008901985317683246) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8389140541) (lf 118760544075846) (lf 8389140541) (lf 8389140541)) (lf 16443547813) (lf 918821190502998046)) (node (node (lf 101165137297544) (lf 7822239238048180518958) (lf 101165137297544) (lf 101165137297544)) (lf 1646665) (lf 16443662547) (lf 1008913531129298998)) (node (node (lf 128105521160357) (lf 9298167929425630068808) (lf 128105521160357) (lf 128105521160357)) (lf 14295916691) (lf 3277077) (lf 7379409277394614468624)))) (node (node (node (node (lf 1138823) (lf 7527046280379342618640) (lf 1138823) (lf 1138823)) (node (lf 59926403964941) (lf 130851011411976) (lf 59926403964941) (lf 59926403964941)) (lf 134704470204565) (lf 3162407)) (node (node (lf 1006739467) (lf 7822203200455068467230) (lf 1006739467) (lf 1006739467)) (node (lf 65424767508519) (lf 127556503011396) (lf 65424767508519) (lf 65424767508519)) (lf 14832804045) (lf 3506557)) (node (node (lf 945853788350218387) (lf 1008918477992099916) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953575607) (lf 9076843038133824847960) (lf 12953575607) (lf 12953575607)) (lf 15638241481) (lf 138549740724348)) (node (node (lf 303139) (lf 9298122879135705120814) (lf 303139) (lf 303139)) (lf 128107668906121) (lf 135805928259766) (lf 1008911876090232867))) (node (node (node (lf 4630814725) (lf 7822239221555506102288) (lf 4630814725) (lf 4630814725)) (node (lf 7449468967) (lf 9076626823570268815372) (lf 7449468967) (lf 7449468967)) (lf 12618104419557713690646) (lf 3506497)) (node (node (lf 112709673787531) (lf 9298023791147809767454) (lf 112709673787531) (lf 112709673787531)) (node (lf 9076653868811560468630) (lf 135255768875116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892581) (lf 783715955024183312)) (node (node (lf 10256632915856606773254) (lf 7822239236948668891180) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1663171) (lf 15906726061) (lf 819750794189783086)) (node (node (lf 15369347237) (lf 9298077847537477845046) (lf 15369347237) (lf 15369347237)) (lf 1495237412451287052) (lf 208915598835820) (lf 1135017070347386952))) (node (node (node (lf 2617434119) (lf 7896125277042280857616) (lf 2617434119) (lf 2617434119)) (node (lf 4362461201) (lf 108861181181966) (lf 4362461201) (lf 4362461201)) (lf 1777753) (lf 3408215)) (node (node (lf 2080497675) (lf 783720904437121068) (lf 2080497675) (lf 2080497675)) (node (lf 516147) (lf 9076770962947600744504) (lf 516147) (lf 516147)) (lf 7047258149) (lf 1134986279256612880)) (node (node (lf 118209782210711) (lf 7896125292435443646508) (lf 118209782210711) (lf 118209782210711)) (lf 8412670172895966150788) (lf 909415) (lf 864791194952532022)) (node (node (lf 127005338427527) (lf 8265096213702441074752) (lf 127005338427527) (lf 127005338427527)) (lf 7449698319) (lf 3219847) (lf 1135023667417153620))) (node (node (node (lf 9740205138888510980100) (lf 963862689837924382) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416491669) (lf 129753378816036) (lf 12416491669) (lf 12416491669)) (lf 15101272277) (lf 3342691)) (node (node (lf 783713206178758790) (lf 918834390816620598) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1581245) (lf 134153707094086) (lf 1581245) (lf 1581245)) (lf 7449927719) (lf 963877533244899358)) (node (node (lf 118759605059720) (lf 7379562416274619760686) (lf 118759605059720) (lf 118759605059720)) (lf 57730333745223) (lf 8389566549) (lf 1135014320695902262)) (node (node (lf 1044936279962468516) (lf 76974940848136) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1744981) (lf 3375389) (lf 8264852992934283558928)))) (node (node (node (node (lf 1204363) (lf 9297933711458680799248) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 81373255860236) (lf 59926403915789) (lf 59926403915789)) (lf 9002984002601856041108) (lf 3244331)) (node (node (lf 11476787339) (lf 7084369466302363254814) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855654) (lf 127556637229126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15101321431) (lf 3408255)) (node (node (lf 1243039678052057092) (lf 1135024765116842070) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 12819292319) (lf 1049465172316979368) (lf 878301994438541356)) (node (node (lf 1351843) (lf 7822284278442500816950) (lf 1351843) (lf 1351843)) (lf 1044953874296258696) (lf 7986913369) (lf 1135012667535654947))) (node (node (node (lf 13221568645) (lf 7379562399781945344016) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971431) (lf 82472901722126) (lf 131403384971431) (lf 131403384971431)) (lf 135804250415303) (lf 3293509)) (node (node (lf 112711552868493) (lf 8265042151815214858270) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953526455) (lf 108862791794726) (lf 12953526455) (lf 12953526455)) (lf 1876131) (lf 864770297789153296)) (node (node (lf 14429642899) (lf 7379562415175108132908) (lf 14429642899) (lf 14429642899)) (lf 55531042086981) (lf 16980484325) (lf 900827139535339566)) (node (node (lf 10846928735012479320070) (lf 9298122883533751631926) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 112713566560397) (lf 1139544861982818492) (lf 963882476215304259))) (node (node (node (lf 10134560903) (lf 8265096187314162008080) (lf 10134560903) (lf 10134560903)) (node (lf 11289920813158002606098) (lf 107762072190996) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 5973401673) (lf 3391835)) (node (node (lf 87420906365067) (lf 918828893258481708) (lf 87420906365067) (lf 87420906365067)) (node (lf 1548459) (lf 9076897063737167347768) (lf 1548459) (lf 1548459)) (lf 6778560549) (lf 878297595452440606)) (node (node (lf 14563860629) (lf 8265096202707324796972) (lf 14563860629) (lf 14563860629)) (lf 127008023060679) (lf 131407344877742) (lf 918834384642531382)) (node (node (lf 8486322021408760414342) (lf 9298167925027583557696) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 183625824419854) (lf 3416479) (lf 1135024762163740739))) (node (node (node (lf 11342520455) (lf 6715389548831227346974) (lf 11342520455) (lf 11342520455)) (node (lf 16443220117) (lf 129753513033766) (lf 16443220117) (lf 16443220117)) (lf 680011) (lf 3244397)) (node (node (lf 1140973577) (lf 900825489865244736) (lf 1140973577) (lf 1140973577)) (node (lf 16980091053) (lf 9076770970644182138950) (lf 16980091053) (lf 16980091053)) (lf 15638257831) (lf 1134993975838007326)) (node (node (lf 19059408908) (lf 8265006131814288850990) (lf 19059408908) (lf 19059408908)) (lf 48933166948361) (lf 16980549845) (lf 900827140743299136)) (node (node (lf 1400875) (lf 1114120) (lf 1400875) (lf 1400875)) (lf 48933972254741) (lf 3490077) (lf 819747500822282256)))) (node (node (node (node (lf 7158066364012550996100) (lf 7527055287578597376016) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846771849111306380) (lf 101164465455116) (lf 846771849111306380) (lf 846771849111306380)) (lf 65426915254343) (lf 3424567)) (node (node (lf 3020005387) (lf 7896026205547059920926) (lf 3020005387) (lf 3020005387)) (node (lf 101717107957927) (lf 1933420) (lf 101717107957927) (lf 101717107957927)) (lf 23623114840) (lf 3539327)) (node (node (lf 1220741) (lf 7379481350381815316524) (lf 1220741) (lf 1220741)) (lf 106115624304824) (lf 15906726091) (lf 900827139401121836)) (node (node (lf 1315075282931302404) (lf 7527172402059630149686) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 876619) (lf 7986683961) (lf 918844280247222339))) (node (node (node (lf 13221666949) (lf 8265006115321614434320) (lf 13221666949) (lf 13221666949)) (node (lf 855780147877691534) (lf 108861181181966) (lf 855780147877691534) (lf 855780147877691534)) (lf 122609976533143) (lf 3391821)) (node (node (lf 7527046280383705464964) (lf 8265060166213724373022) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953526455) (lf 108863999754296) (lf 12953526455) (lf 12953526455)) (lf 1892515) (lf 918841536031588368)) (node (node (lf 12282159239) (lf 8265006130714777223212) (lf 12282159239) (lf 12282159239)) (lf 112713432342661) (lf 16980484269) (lf 963865983540813870)) (node (node (lf 100617059377319) (lf 7896107289032050409536) (lf 100617059377319) (lf 100617059377319)) (lf 130305886822541) (lf 210014640652350) (lf 1135019267223158860))) (node (node (node (lf 11208351879) (lf 9298167898639304491024) (lf 11208351879) (lf 11208351879)) (node (lf 12282388627) (lf 108861718052886) (lf 12282388627) (lf 12282388627)) (lf 6510288969) (lf 3318163)) (node (node (lf 96217938927759) (lf 819750800967778350) (lf 96217938927759) (lf 96217938927759)) (node (lf 104466222563498) (lf 129755526299716) (lf 104466222563498) (lf 104466222563498)) (lf 16443613413) (lf 864777994370547742)) (node (node (lf 12416360585) (lf 9298167914032467279916) (lf 12416360585) (lf 12416360585)) (lf 963880284776317062) (lf 1941737) (lf 963870381587324982)) (node (node (lf 128104447402149) (lf 9298077857433082495048) (lf 128104447402149) (lf 128104447402149)) (lf 7718215763) (lf 3547567) (lf 6346391609265000529936))) (node (node (node (lf 11342520453) (lf 7822194193255813709854) (lf 11342520453) (lf 11342520453)) (node (lf 1098981675520901268) (lf 1507384) (lf 1098981675520901268) (lf 1098981675520901268)) (lf 1810635) (lf 3424633)) (node (node (lf 79724123619464) (lf 1008911880922333248) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362592287) (lf 130856380121176) (lf 4362592287) (lf 4362592287)) (lf 16577781959) (lf 95668787241006)) (node (node (lf 157234323775510) (lf 8265042160611307880494) (lf 157234323775510) (lf 157234323775510)) (lf 12101460469257547055112) (lf 974963) (lf 954868679756480547)) (node (node (lf 11611234443) (lf 7305658325498614562824) (lf 11611234443) (lf 11611234443)) (lf 12544182333624451366932) (lf 3440927) (lf 954855489643642896))))) (node (node (node (node (node (lf 1138821) (lf 6715389541134645952528) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 118756383326216) (lf 1417261) (lf 1417261)) (lf 134704738771141) (lf 3195173)) (node (node (lf 13490266249) (lf 7084333437505344225310) (lf 13490266249) (lf 13490266249)) (node (lf 31339772796951) (lf 108864805060676) (lf 31339772796951) (lf 31339772796951)) (lf 15101305045) (lf 3391869)) (node (node (lf 1543675923) (lf 1008916278968844360) (lf 1543675923) (lf 1543675923)) (node (lf 4228243487) (lf 135255500439656) (lf 4228243487) (lf 4228243487)) (lf 1621353597059760200) (lf 123156577935456)) (node (node (lf 122058542669974) (lf 8265096203806836424750) (lf 122058542669974) (lf 122058542669974)) (lf 128106595147913) (lf 135805995245751) (lf 963875884313002048))) (node (node (node (lf 2483134469) (lf 7084369458605781860368) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763625100) (lf 129751768203276) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 65426780905495) (lf 3350935)) (node (node (lf 5167489029) (lf 7822284265248361283614) (lf 5167489029) (lf 5167489029)) (node (lf 9076653869361651925142) (lf 134154915053656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101305049) (lf 774698303698001936)) (node (node (lf 30238650327059) (lf 7084369473998944649260) (lf 30238650327059) (lf 30238650327059)) (lf 680003) (lf 13429720636300764741676) (lf 1008900885470511148)) (node (node (lf 11342749829) (lf 7822338321638029361206) (lf 11342749829) (lf 11342749829)) (lf 1679437) (lf 1693418338862825560) (lf 963880284506996808))) (node (node (node (lf 4764803079) (lf 8265042144118633463824) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 130851414065166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 9076770979996205891734) (lf 3391829)) (node (node (lf 25840603766799) (lf 8265105202209998159902) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953526441) (lf 135252279214136) (lf 12953526441) (lf 12953526441)) (lf 1990819) (lf 1008885487811190800)) (node (node (lf 118209782145171) (lf 8265042159511796252716) (lf 118209782145171) (lf 118209782145171)) (lf 7822338331541218279556) (lf 9298226494919463764140) (lf 1135002771931029550)) (node (node (lf 127004935774343) (lf 8265060184905422045248) (lf 127004935774343) (lf 127004935774343)) (lf 8707854107422429315212) (lf 16913268928) (lf 1008922877850550356))) (node (node (node (lf 7305658333200028598407) (lf 900812295054622750) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443138213) (lf 118757322850326) (lf 16443138213) (lf 16443138213)) (lf 15101272279) (lf 3514795)) (node (node (lf 783705509597364358) (lf 1135002774884286510) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 499757) (lf 127556637229126) (lf 499757) (lf 499757)) (lf 15369543845) (lf 954849988058832926)) (node (node (lf 118757323341960) (lf 7896026214343152943150) (lf 118757323341960) (lf 118757323341960)) (lf 48933166964805) (lf 16577880243) (lf 1135007169977434147)) (node (node (lf 128104447385737) (lf 9298122895628379537484) (lf 128104447385737) (lf 128104447385737)) (lf 16309215443) (lf 3162391) (lf 7526983229984559317008)))) (node (node (node (node (lf 1204359) (lf 7822194185559232315408) (lf 1204359) (lf 1204359)) (node (lf 3020201997) (lf 134149546344456) (lf 3020201997) (lf 3020201997)) (lf 9003002018649834406084) (lf 3211559)) (node (node (lf 9597722763) (lf 7895990176750040891422) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508503) (lf 134153572876356) (lf 65424767508503) (lf 65424767508503)) (lf 16980353237) (lf 3539325)) (node (node (lf 1220629) (lf 1008922876038611028) (lf 1220629) (lf 1220629)) (node (lf 12953575599) (lf 9076897081329353392216) (lf 12953575599) (lf 12953575599)) (lf 15638241449) (lf 138551552704636)) (node (node (lf 319523) (lf 9298167915131978907694) (lf 319523) (lf 319523)) (lf 1044953874296258756) (lf 135805928128694) (lf 1008911880586788928))) (node (node (node (lf 9463472261) (lf 7896026197850478526480) (lf 9463472261) (lf 9463472261)) (node (lf 7449468943) (lf 129751768203276) (lf 7449468943) (lf 7449468943)) (lf 12618104419007622332438) (lf 3522881)) (node (node (lf 112711552835723) (lf 7527172388865490616350) (lf 112711552835723) (lf 112711552835723)) (node (lf 1515577) (lf 135255903092846) (lf 1515577) (lf 1515577)) (lf 1925349) (lf 819734300642795536)) (node (node (lf 10256777044238822162438) (lf 7896026213243641315372) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1728707) (lf 139104127639757) (lf 864786790262095907)) (node (node (lf 125905692565637) (lf 8265096208204882935862) (lf 125905692565637) (lf 125905692565637)) (lf 1495254455082893324) (lf 208915598835772) (lf 954875282128011340))) (node (node (node (lf 4764917767) (lf 8265060158517142978576) (lf 4764917767) (lf 4764917767)) (node (lf 4362444817) (lf 118756785979406) (lf 4362444817) (lf 4362444817)) (lf 48934106603593) (lf 3424599)) (node (node (lf 25840603750407) (lf 819749701456150572) (lf 25840603750407) (lf 25840603750407)) (node (lf 1414164371881738282) (lf 9003056044246666379320) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 7852630117) (lf 1135014318145765392)) (node (node (lf 7896026205551422750854) (lf 8265060173910305767468) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1630279) (lf 909359) (lf 878307492667850806)) (node (node (lf 6715398561535624495238) (lf 9298113881832055013440) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7449665551) (lf 3227907) (lf 1008923970718318659))) (node (node (node (lf 1188989884648439812) (lf 1008898686111711262) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16443187365) (lf 135250937036836) (lf 16443187365) (lf 16443187365)) (lf 14564368585) (lf 3178857)) (node (node (lf 1187857) (lf 963870387090407478) (lf 1187857) (lf 1187857)) (node (lf 12953559213) (lf 135253218738246) (lf 12953559213) (lf 12953559213)) (lf 6912794663) (lf 1008893184392585246)) (node (node (lf 118759605043336) (lf 7527136368864564609070) (lf 118759605043336) (lf 118759605043336)) (lf 48933166964745) (lf 16980549875) (lf 900825483422728227)) (node (node (lf 1044928033423917192) (lf 6124994647185017716744) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 46734814781461) (lf 3391773) (lf 9297870661063897497616)))) (node (node (node (node (lf 1335435) (lf 6715398548333900709904) (lf 1335435) (lf 1335435)) (node (lf 130304812884133) (lf 7231790286609372577804) (lf 130304812884133) (lf 130304812884133)) (lf 9003002017000365523092) (lf 3457327)) (node (node (lf 13624270987) (lf 7379517371482252951582) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 135253218738246) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15101321375) (lf 3441023)) (node (node (lf 1220755) (lf 1135030262674980960) (lf 1220755) (lf 1220755)) (lf 12819226783) (lf 7449976939) (lf 864785690750451747)) (node (node (lf 1368227) (lf 7896071254737473241142) (lf 1368227) (lf 1368227)) (lf 1044953874296242312) (lf 7986913337) (lf 1135012670153392192))) (node (node (node (lf 10000375941) (lf 7527136352371890192400) (lf 10000375941) (lf 10000375941)) (node (lf 105015105872015) (lf 90169483231246) (lf 105015105872015) (lf 105015105872015)) (lf 135804116164807) (lf 3375433)) (node (node (lf 112711552835717) (lf 9298059819944828796958) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416639145) (lf 118758396592166) (lf 12416639145) (lf 12416639145)) (lf 1925351) (lf 878307490117713936)) (node (node (lf 10671546503) (lf 7527136367765052981292) (lf 10671546503) (lf 10671546503)) (lf 46734412128261) (lf 15906676941) (lf 918829992434565166)) (node (node (lf 10847144912193109418018) (lf 9298167919530025418806) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 130305886871693) (lf 25636552814) (lf 1008918477656555596))) (node (node (node (lf 11208302727) (lf 9298113855443775946768) (lf 11208302727) (lf 11208302727)) (node (lf 1499315) (lf 1212436) (lf 1499315) (lf 1499315)) (lf 53332287332425) (lf 3440987)) (node (node (lf 96216999387275) (lf 963864889532268588) (lf 96216999387275) (lf 96216999387275)) (node (lf 1564851) (lf 108864805060676) (lf 1564851) (lf 1564851)) (lf 16443580645) (lf 819744752982736926)) (node (node (lf 12416376969) (lf 9298113870836938735660) (lf 12416376969) (lf 12416376969)) (lf 118210990497927) (lf 16040960233) (lf 918841538581725238)) (node (node (lf 8486322024707295297670) (lf 7822338331533634011208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1504262753647902734) (lf 3449251) (lf 1135024766928781398))) (node (node (node (lf 13490004103) (lf 7084324430306089467934) (lf 13490004103) (lf 13490004103)) (node (lf 16443023509) (lf 130853024677926) (lf 16443023509) (lf 16443023509)) (lf 23220338762) (lf 3285391)) (node (node (lf 1140957193) (lf 918839888374759488) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 9076870049835984470086) (lf 1564735) (lf 1564735)) (lf 16577847527) (lf 1135014319085289502)) (node (node (lf 156134677839884) (lf 9298023799943902789678) (lf 156134677839884) (lf 156134677839884)) (lf 57729259970569) (lf 16443547861) (lf 918839888039215168)) (node (node (lf 3154485291) (lf 118756383326216) (lf 3154485291) (lf 3154485291)) (lf 64327403610133) (lf 3522845) (lf 864783497096069136)))) (node (node (node (node (lf 1089541) (lf 7822203192758487072784) (lf 1089541) (lf 1089541)) (node (lf 1062952877763674276) (lf 107761535320076) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 48934106488855) (lf 3277113)) (node (node (lf 5167489035) (lf 8264961087021922041886) (lf 5167489035) (lf 5167489035)) (node (lf 101717107859607) (lf 1949806) (lf 101717107859607) (lf 101717107859607)) (lf 23623114840) (lf 107214061027363)) (node (node (lf 14295408773) (lf 7527055302971760164908) (lf 14295408773) (lf 14295408773)) (lf 1597507) (lf 16040943819) (lf 918828892922937388)) (node (node (lf 10773348923200854310916) (lf 7822320307239519846454) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 15772262603) (lf 7852597337) (lf 918844288233209928))) (node (node (node (lf 13221798021) (lf 9298023783451228373008) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664260774) (lf 1163278) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 135804116066455) (lf 3457357)) (node (node (lf 918828891648401546) (lf 9298077834343338311710) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416639145) (lf 9076689898154307928120) (lf 12416639145) (lf 12416639145)) (lf 1990891) (lf 954842291477438480)) (node (node (lf 14429642887) (lf 9298023798844391161900) (lf 14429642887) (lf 14429642887)) (lf 117111478853765) (lf 15906480301) (lf 963877534318641198)) (node (node (lf 96218610196615) (lf 8265042170506912530496) (lf 96218610196615) (lf 96218610196615)) (lf 1062970472097464516) (lf 2072801) (lf 1135019264605519939))) (node (node (node (lf 13355835527) (lf 774711505488019486) (lf 13355835527) (lf 13355835527)) (node (lf 16308953267) (lf 1228822) (lf 16308953267) (lf 16308953267)) (lf 123709622509781) (lf 3375457)) (node (node (lf 96217938911371) (lf 864786797241565230) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548349) (lf 130855037943876) (lf 1548349) (lf 1548349)) (lf 15906676933) (lf 878307491057238046)) (node (node (lf 14563844233) (lf 7084369475098456277038) (lf 14563844233) (lf 14563844233)) (lf 1035937878814244998) (lf 15973843176) (lf 963877534855512118)) (node (node (lf 101716168335497) (lf 7896161336625625464904) (lf 101716168335497) (lf 101716168335497)) (lf 5839151123) (lf 3178761) (lf 6420178585559972954128))) (node (node (node (lf 13490004101) (lf 7895981169550786134046) (lf 13490004101) (lf 13490004101)) (node (lf 1098979476094877844) (lf 118759604551736) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 1827027) (lf 3449251)) (node (node (lf 79724123619464) (lf 1135012670488936512) (lf 79724123619464) (lf 79724123619464)) (node (lf 532543) (lf 134154915053656) (lf 532543) (lf 532543)) (lf 16577781927) (lf 100066833752118)) (node (node (lf 157234323775502) (lf 9298059828740921819182) (lf 157234323775502) (lf 157234323775502)) (lf 119310502125765) (lf 974935) (lf 954868685058244672)) (node (node (lf 15772000427) (lf 91268592222216) (lf 15772000427) (lf 15772000427)) (lf 12544308436063486623764) (lf 3473695) (lf 963862688898400272))))) (node (node (node (node (node (lf 1335429) (lf 7084324422609508073488) (lf 1335429) (lf 1335429)) (node (lf 3020251149) (lf 127552476479496) (lf 3020251149) (lf 3020251149)) (lf 134704738771093) (lf 3227941)) (node (node (lf 7379454313395251101828) (lf 7379481342685233922078) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 65424767508531) (lf 1605700) (lf 65424767508531) (lf 65424767508531)) (lf 15101305037) (lf 3416479)) (node (node (lf 3422740499) (lf 1135017068535447624) (lf 3422740499) (lf 3422740499)) (node (lf 516143) (lf 130857722298476) (lf 516143) (lf 516143)) (lf 15638257865) (lf 123156577386563)) (node (node (lf 122058542669966) (lf 9298113871936450363438) (lf 122058542669966) (lf 122058542669966)) (lf 119310502109321) (lf 135805189939383) (lf 963875879145463872))) (node (node (node (lf 2483200005) (lf 7379517363785671557136) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 134149814779916) (lf 1433647) (lf 1433647)) (lf 12618104419557713788998) (lf 3375425)) (node (node (lf 5167751181) (lf 7896071241543333707806) (lf 5167751181) (lf 5167751181)) (node (lf 9076626847213796245654) (lf 134155988795496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123709958095064) (lf 774708755769425936)) (node (node (lf 30238650327047) (lf 7379517379178834346028) (lf 30238650327047) (lf 30238650327047)) (lf 1614019) (lf 16980484331) (lf 1008913530458210348)) (node (node (lf 15369314469) (lf 7896125297933001785398) (lf 15369314469) (lf 15369314469)) (lf 59928551710733) (lf 1693418338862694456) (lf 1008916280780783688))) (node (node (node (lf 1543626759) (lf 9298059812248247402512) (lf 1543626759) (lf 1543626759)) (node (lf 4362461229) (lf 135249460641806) (lf 4362461229) (lf 4362461229)) (lf 9076798002144061472918) (lf 3424597)) (node (node (lf 2080514063) (lf 9298122870339612098590) (lf 2080514063) (lf 2080514063)) (node (lf 516157) (lf 8560262128882793775160) (lf 516157) (lf 516157)) (lf 8929278100447367282850) (lf 1008913528579162128)) (node (node (lf 100615985488007) (lf 9298059827641410191404) (lf 100615985488007) (lf 100615985488007)) (lf 8412634141899923931268) (lf 1957999) (lf 1135014320159031342)) (node (node (lf 100617059360903) (lf 9298077853035035983936) (lf 100617059360903) (lf 100617059360903)) (lf 1062970472097415308) (lf 3162371) (lf 1135023665269669972))) (node (node (node (lf 1122313) (lf 918826693564137502) (lf 1122313) (lf 1122313)) (node (lf 12685090981) (lf 101166076067876) (lf 12685090981) (lf 12685090981)) (lf 14564384969) (lf 3539297)) (node (node (lf 783713206245908618) (lf 864791195288076342) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107757) (lf 129755660517446) (lf 8389107757) (lf 8389107757)) (lf 7047274567) (lf 954870333990141982)) (node (node (lf 118759605059732) (lf 8264961095818015064110) (lf 118759605059732) (lf 118759605059732)) (lf 57729259987013) (lf 1108019665060905138) (lf 1135007172595253302)) (node (node (lf 128105521160329) (lf 9298167931624653324364) (lf 128105521160329) (lf 128105521160329)) (lf 14430134419) (lf 3211543) (lf 7822131135164449013776)))) (node (node (node (node (lf 1335431) (lf 7895981161854204739600) (lf 1335431) (lf 1335431)) (node (lf 7315234853) (lf 135249057988616) (lf 7315234853) (lf 7315234853)) (lf 8117540287063797563540) (lf 3260711)) (node (node (lf 11476770955) (lf 8264925058224903012382) (lf 11476770955) (lf 11476770955)) (node (lf 30239992635415) (lf 1622086) (lf 30239992635415) (lf 30239992635415)) (lf 16980353229) (lf 3359103)) (node (node (lf 5704425491) (lf 1135023665605214292) (lf 5704425491) (lf 5704425491)) (node (lf 12953575583) (lf 9076897090125446414440) (lf 12953575583) (lf 12953575583)) (lf 128108474212521) (lf 783720904101576748)) (node (node (lf 352291) (lf 7379562420672666271798) (lf 352291) (lf 352291)) (lf 972888033719779464) (lf 135805122822326) (lf 1008911876090257472))) (node (node (node (lf 10000343173) (lf 8264961079325340647440) (lf 10000343173) (lf 10000343173)) (node (lf 91277957943849737030778894) (lf 9076842996352382992396) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 119311441748167) (lf 3547567)) (node (node (lf 95117487743109) (lf 7822320294045380313118) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362543159) (lf 135256305746036) (lf 4362543159) (lf 4362543159)) (lf 1990885) (lf 864770297587589136)) (node (node (lf 10671546515) (lf 8264961094718503436332) (lf 10671546515) (lf 10671546515)) (lf 1613893) (lf 139104127639725) (lf 864786796906020910)) (node (node (lf 8412490009117514285188) (lf 9298113876334496874550) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12249124496039062568972) (lf 208915598770236) (lf 954875276826345539))) (node (node (node (lf 4765048839) (lf 9298077826646756917264) (lf 4765048839) (lf 4765048839)) (node (lf 167130062766124) (lf 127552879132686) (lf 167130062766124) (lf 167130062766124)) (lf 5973401685) (lf 3490135)) (node (node (lf 2080497671) (lf 864785697729937452) (lf 2080497671) (lf 2080497671)) (node (lf 1564861) (lf 9076843020541638803512) (lf 1564861) (lf 1564861)) (lf 7315693637) (lf 92369916772382)) (node (node (lf 10134659209) (lf 9298077842039919706156) (lf 10134659209) (lf 10134659209)) (lf 5839069255) (lf 16040943791) (lf 900819985864613942)) (node (node (lf 8486322024707362447522) (lf 8265105220901695832128) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 183625824419910) (lf 3260675) (lf 1008923977362178134))) (node (node (node (lf 9731907719) (lf 1134999475678314526) (lf 9731907719) (lf 9731907719)) (node (lf 16443187349) (lf 101166210285606) (lf 16443187349) (lf 16443187349)) (lf 15101272265) (lf 3211625)) (node (node (lf 9346855575561) (lf 1008906383364194358) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548461) (lf 8560262136579375169606) (lf 1548461) (lf 1548461)) (lf 16577798375) (lf 1008913529518686238)) (node (node (lf 19059081228) (lf 7822284274044454305838) (lf 19059081228) (lf 19059081228)) (lf 57729259986953) (lf 16443662549) (lf 900825489529700416)) (node (node (lf 1044936279962468488) (lf 7305586267904576503816) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 64327135158293) (lf 3440925) (lf 774711504548495376)))) (node (node (node (node (lf 1597579) (lf 7084333429808762830864) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 90169349013516) (lf 130303739076749) (lf 130303739076749)) (lf 9003002018649834291348) (lf 3178801)) (node (node (lf 909820592747806859) (lf 7527091324072197799966) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93696104703966975552176150) (lf 1769560) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14967038111) (lf 3473791)) (node (node (lf 14295408787) (lf 6715398563727063498796) (lf 14295408787) (lf 14295408787)) (lf 1581121) (lf 7449960491) (lf 864785697394393132)) (node (node (lf 1400995) (lf 8265006136212335362102) (lf 1400995) (lf 1400995)) (lf 1663051) (lf 7986815065) (lf 1135012667535679552))) (node (node (node (lf 11074117765) (lf 7822284257551779889168) (lf 11074117765) (lf 11074117765)) (node (lf 131404458746023) (lf 91268994875406) (lf 131404458746023) (lf 131404458746023)) (lf 118211661586583) (lf 3457353)) (node (node (lf 774698310208405636) (lf 7822338308443889827870) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1515703) (lf 129753513033766) (lf 1515703) (lf 1515703)) (lf 1990887) (lf 918813493921341456)) (node (node (lf 12282224791) (lf 7822284272944942678060) (lf 12282224791) (lf 12282224791)) (lf 97926681115941660810297348) (lf 15906676909) (lf 918829986596020270)) (node (node (lf 10847144907794593103878) (lf 7527172407557188288576) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 130306960629957) (lf 25636552766) (lf 1008918479804039244))) (node (node (node (lf 13355786375) (lf 8265105194513416765456) (lf 13355786375) (lf 13355786375)) (node (lf 1466515) (lf 118757188632596) (lf 1466515) (lf 1466515)) (lf 6510288981) (lf 3490139)) (node (node (lf 87420906365063) (lf 1008900885806055468) (lf 87420906365063) (lf 87420906365063)) (node (lf 1564843) (lf 118760409858116) (lf 1564843) (lf 1564843)) (lf 15638241477) (lf 878301993499017246)) (node (node (lf 14563860617) (lf 8265105209906579554348) (lf 14563860617) (lf 14563860617)) (lf 127008023044231) (lf 1958125) (lf 954870335600754742)) (node (node (lf 101716168335525) (lf 7896125307828606435400) (lf 101716168335525) (lf 101716168335525)) (lf 1728595) (lf 3482023) (lf 1135030264486920288))) (node (node (node (lf 9731907717) (lf 7379472335485979164702) (lf 9731907717) (lf 9731907717)) (node (lf 846777896962130068) (lf 107764488110136) (lf 846777896962130068) (lf 846777896962130068)) (lf 1827037) (lf 3482023)) (node (node (lf 79724190736521) (lf 954868685393788992) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362592311) (lf 127557845188696) (lf 4362592311) (lf 4362592311)) (lf 16040911047) (lf 94569275613228)) (node (node (lf 1302559) (lf 7822320302841473335342) (lf 1302559) (lf 1302559)) (lf 57730333745161) (lf 1135041812513980628) (lf 918839882200670272)) (node (node (lf 90068884478223274941366282) (lf 127552476479496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 64327135043605) (lf 3359007) (lf 900812294115098640)))) (node (node (node (node (lf 2483101701) (lf 7895990169053459496976) (lf 2483101701) (lf 2483101701)) (node (lf 1062944631225090188) (lf 108861046964236) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 65426915254295) (lf 3359035)) (node (node (lf 3020038157) (lf 9297978755151535980574) (lf 3020038157) (lf 3020038157)) (node (lf 135801968320663) (lf 1998964) (lf 135801968320663) (lf 135801968320663)) (lf 2883681) (lf 109964249595939)) (node (node (lf 1745045) (lf 7822203208151649861676) (lf 1745045) (lf 1745045)) (lf 565315) (lf 1071986469458493610) (lf 954857689941966892)) (node (node (lf 1315106069256880132) (lf 7896107283534492270646) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 13758980235) (lf 7852597305) (lf 954873077803057219))) (node (node (node (lf 7231862348606289805445) (lf 7527172381168909221904) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1071952929991475342) (lf 118756785979406) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 9076798002144061571270) (lf 3359055)) (node (node (lf 918828891447050372) (lf 7896161313535881281566) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953526441) (lf 118759604551736) (lf 12953526441) (lf 12953526441)) (lf 1925315) (lf 954870333050617872)) (node (node (lf 14429905047) (lf 7527172396562072010796) (lf 14429905047) (lf 14429905047)) (lf 125908377247941) (lf 139104127590605) (lf 1008901980485607470)) (node (node (lf 127005338443943) (lf 9298059838636526469184) (lf 127005338443943) (lf 127005338443943)) (lf 990904631520952460) (lf 2072769) (lf 1135019269370642508))) (node (node (node (lf 11208417415) (lf 783718704742776862) (lf 11208417415) (lf 11208417415)) (node (lf 12416606373) (lf 118757322850326) (lf 12416606373) (lf 12416606373)) (lf 119311441764553) (lf 3408225)) (node (node (lf 96217938911367) (lf 900815594260594734) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362575917) (lf 134153572876356) (lf 4362575917) (lf 4362575917)) (lf 15906676901) (lf 900806791725080606)) (node (node (lf 14564139157) (lf 7379517380278345973806) (lf 14564139157) (lf 14564139157)) (lf 8486466154191170060422) (lf 1990771) (lf 1008906378532012067)) (node (node (lf 128105521160359) (lf 9298113886230101524552) (lf 128105521160359) (lf 128105521160359)) (lf 14430150867) (lf 3211529) (lf 6715326490739862650896))) (node (node (node (lf 11342585993) (lf 8264916051025648255006) (lf 11342585993) (lf 11342585993)) (node (lf 1098981675118133396) (lf 127555697705016) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 1827019) (lf 3187075)) (node (node (lf 9731948684) (lf 918844286421270600) (lf 9731948684) (lf 9731948684)) (node (lf 4228309039) (lf 135254426697816) (lf 4228309039) (lf 4228309039)) (lf 15503777959) (lf 105564391891008)) (node (node (lf 1288063580368977934) (lf 7896125293534955274286) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 128106595147973) (lf 974903) (lf 954868679756505152)) (node (node (lf 11745452171) (lf 101164197019656) (lf 11745452171) (lf 11745452171)) (lf 12544308434414017740820) (lf 3490079) (lf 1008898685172187152))))))
set_option maxRecDepth 524288 in
private def p22185 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x171a254c669095111d632c84748c43195423a46198ca211d2309c65708e9173e3298474859b188416642538c32094a0fbc61303ed00062e780008b9b173400045c78b8e00022e8c5d10001304e27b8358982311745f541b9809e06e2154c32905510a06194828083ab06540ea419d89a2067250ac02714292d8e1868b62974f0c9c5d34bad864e2eb20e8c19503a1073e0ca81ce87470cac1d141af832606ba0e6c19503990d16193834486970c9c1a5435f86520d7a607c2e90b590d1e193834686870c9c1a1429f80be0a7a606c4fb1819077e02f81de971b018c5c64ba3864e2e8a5acc48f16b12ff616c82d705452f3600d84b903a12d062bf87f2844b04bc00d421f843e0b4c112460587022e72219c05706c10e0e27d8b9c846f13dc5ce423387060ca421982a883bb0c445a041d383ba01540ca860509f208cc11b81d285370e7c1e141d383a60a6c16d4b9989ea2fe45b54b8f89ea1622336c18d04562f3214fc195053e2e622f2c5e50cd9191634386448cfb018c5c74337863e0cda335c2f105b5193626d8bfc836f06340db462589fe10e22eec4750c9a19f432a443980ba0d82034c5dd00d110d621c84348c23184425486250cd530361948061087a0d7a605c48b08210d76194805706b9302600980ea8c3f1a4430f82cc980f0bbc13f4c058ac2162a5c2c32909e20e141ae4417832a2e12209c41308f2105a1a4c3270691185e240847f087d182e30b860a9807144c25785888bcb19fc2f24c018a2a14921d9c3b90766120a21ac43509052ffe0ca81d280430c7c010833697fb15842d8857697f717b42fc463184020b6a2efc5df0c6113b62b085888373063427681b883bf13cc0ef4bf9897a154a0dbc22b036d111e25e8576888b111423e84469737018c5cd4bf788c20f7c2214bf58ac213842634bf389c210143424b35864e2cd2154c4fb00ae0d7a153c2a705aa0aa205dc02d01ee02ea5f8c4d50a2519d612c857686b30ca41ac45e98cea17a2140c05d06b909f614082d104f92fbe1848bed8b6e2c8c0bd4beb890a2fa624984a6970b018c5c24be78272125c2214be5890a11a42534b71890e0f1a561c08d016d0756189831503a929f618882a08b3b16745b88b02833b062c0128213033916762ce8a7d15f916762d1859d1585163e04680e08177023405d458d8b1a12dc2c74be3832a13f40ea4be1864e1214243834a8c470b343178622852b0a5434a861b8cfa186a5efc21d044a07ec05c4bdd892a129a5edc08d01712f661f0856697af02340714bd5832e07ec00d4bd3861a0c6a586c00f098d2b2e586859f0b3a2b2a586cad30b462c325e8c25505b52b1e2ca8593158d2f3e0ca84f9098d177607485dc8c0b077427c805503a101ae03586050bbf1a042ef4bcd8a0a06dc074866c8c2f19fc30b468f8d1e1a443214bcb83f208ea5e4c3f90d12191e33e86468d0b0c9c1c380330691174e34285d3178f197c24e467b8d12169c2eac5d50cf52856012802b14292f160c5819c8ac7158c2414bc383f2024c0704bc1944203c451e4bbf87320eaa060c139092e062205ec0bd000a030259bc313166d2ef62458339077d2eee18280d102f92ee617385230b5d2ede33186650c55115622a849a8bf710a45be85fa976b12741fa81708b97004c006849701c5172600085cb0b912ece24f8bb18b722ebe590865c975b135c1a141df832a0a740ef81d284bb097416d4bab89160f0a5d4c25505452b165d48abf1582165c5624ba997522bdc2cd8b049753168c2cc8afe8c3b19d430e4ba789ba0edc1a54ba583f2086a5d1c4e5007a0d1a319c65b0c652e863408604973f13c45ce4b7f812a038a2fbcb7f0bed0d6e194835a973b0ca41ae4b9b86522e6a2edc601093e176c3334b95972a17da598c547048117f611882da87a30f442eb85fc8c832cc43204b9b89fe0d725ccc4fd03a52e5e0ca81d4972b1a4432e411d822e047400d4b9383f209025c8c48b081d0d861948360971f0ca427f8360971b065427f81d48c7f1a4431f45e38cea178a339c6790ce52e2e2b08576971314e429e895a970f121c1df4b8589fe074a324c6910c912e0e2f6865e8baf175c3204b819656197a5bfc6910d05193e332864e96fb17543264b7b8c66196c3044b79827205aa5bbc2fd060e25aa5bac1f904792dce255858a94fb167c53e4b7194fe16845514b6f8bb21a2a5b6c1730b5e02642908b5c96d713d42c54b69861222525b3c5b716cb2c843414b6385da0c6a5b0c2c506352c6e1608b1a848b0aac16c824496bf065c0cc82da96b72d6c18c4b5d83f208825adc5f30b712d6617985430b652d5e2c9859115452d560288087000a038a5a9cb3d06312d4631485ed8d0e17b25a7c1a1169b0bbc10d4b4b85c60b7c4a34b4986560cb42414b4787b210a25a2c0b50352088a5a1c1710b5a04342b484109683095459fc1f905de0b6a59ecb2b0c512cee17782209673047c0b64b37826e061259ac4e106912cce30180e98cfe182a073c0e7001603a2316c5db0c592cc633b86968c2b19dc30a4b2f8212006a596c3df08212cae34386849653189c593c6910bed2c960be8b238d3217fe33285fe96431a443474b1f8132088258ec2bf16370bac18d4b1985de08722f9c68f0d22189a2ecc5d90be52c5e1708170962b0bec0bd4b13810a05b2588c39d0779) (q (ReplayFast.packedGroup 6 0x17b45958171194e303a6bdc2f1023e15cc13d4d79837629f26bbcb27164205ec14685b69aeb35d42638259167d326e12b8c9a9aeb06fc2a88b748bf717ec0bd45e38116008c2f14b6986062da26b9c49d1ae32ebc2db49ef862227ba6b7c39908e935b609b8313054135ae16c82d10342087264dc23d0482023464d4c8785de321c13c4d6985c6320a6b3c53d0441359605089b69ac702840b944218842173a165c1a103e10a661d883b709050a5e14c82cb052d075627f8361092e07540c2421589be08540d7465580b203aa264c4c906e219526b0c53d01712c360088b0c833f134c0cf4d5d806e35726afc13f02cd357626f8217035d03e606180f89ab711bc23283589ab303b40734d5780b603aa6aacbbb16532ca418c45e38bc6044a41fc83f014e20225e7c2c303d101a60218069036d2cce59981b68a3314645e744b5896a15126a9c809014224fa6a8c0830a220e426a7c2fb063130de27f8063186d353605381729a9706ec15e81ee8a6b047c16181688a5314a429a84c69a932d4c2d7451d8a3a120a0a4c197032a08ea0a1c1430292006a6a3c3df08be103a6a2c1ff0481350e193832b0779149e2998527098d35062b68571098d34fe6378baf093934f618984970296061269dc395071e13c41b04d39862604dc0c04d37892e04e40c14d35892e04e40c24d338626051c0c04d318a720f12697cd1f1a5b2e0c24e4d2b9a3e34a65c1849e9a4f031c6914d25890211fc2214d2382fa34865ca849c9a3f0b9404f81729a3b2b64503836915c9346e0dd823e9a3312ac25a85450ab9345e04c80c301fd345628d83a280e301c40804d138cea09da688c07f0205343e0de81e884870af40e081e8847f090c16b823e81f7026407d4d0d8a720ef2685c3d90c3134260dd82a697fb0c440dd8bfd0479341e09e816a9a0b15f46724d038c9634065958c8099ff15f41ec839918ee16da67ec5f30b6d33ee2498cf988ca129a0e7c4fd039d33de1f3810a99eb0c345b04cf3805e021a676c3090b0633b2678c3090b71329e0868ca699df0c3458d4c7b8b4e31ec2db4ced825216ec591817e9663030c5984ceb96ca320a674c45709350eb61cc83ac99cf01fc161816c99cb0f64227842899c7071c53e4ce18a6e14ac2634cdf80ee040a66ec569181d336e2be8cd985fa16da15dc30b0575335e3468c8099ab068412b82768d1f31c432e43fd87b2113c2be83fd0d1e16da669cb2119a30c246594b67861215f45b38c80999f01840b54ccd890e129a663c0af198d332e197840c9993068413b4cc78152006a662c25504f5330e23f83c2998313741a44cbf8af2048c1534cbd98e21a0a65dc481078532e6086812302c932de2708346996b0f8c0854cb38afa16da658c0d102fd32be17485210b5d32b60d08cab0b620872655c1a104f132a61ef8440994f15a413d4ca58afa15fc4cf4ca380de03aa650c6910785327e17485ae993b047c13d4c9b80b6006a64cc07303e131f62bf8c7d18dd325e29e8c9581660882649c495166d31ae18a8c6a99230c2459285b6991f13ec1ac4c8d813214841104c8b8a9a16e2320c5b90c820f4a644c27f190f0b6410e4c858b6e2d946074c838ad616b2640c56b181d31fe5b285ac98fb169c63dc5d50d2931e61ec85bb18ef184c34c4c758c8e0fe2579c45315e531ce2c185b698e32c84637c30318db15fc2db4c6998d20eaa635c0db0cb531a631e85f098cf01fc07c4c658c9e1a62631c4fb06b9298e1d1848293f7048c2bc82a493df06ec11d49ed80c20d6a020c04113de013c02689ec93df01044fd804b13dd01060208043008a298a616c4d9181300c40d74677870a19da597c059165d19ae2bb82550cd501ae62780f500d5141602d8c2c829b0164604814c899713a42658504846f017411b4c61806e06ba218c4e5086130de272803d186d317e0e881dd17fd317602f829d17fd316e01c834498b3139401e834a98af0c2c58d4431807a0d22217c431085e120a33fc03b0cfd30e60ed8c38836f13ac0db4b9f80c22e7a62ac39d0a3d314e12a82a498a30c2c58e4c4f804a08345e2419f8052067a626c25506220a92625c477088531261778b5c988f02cc1e04c45823e2cb2621c1330215310626c81ae987f0c3458e4c3d890a103c61dc47d094d2dee2698bc516f60cda61cc4f309b230de5ff81d103ba06ba61ac2ed063630ce16b8220986313940d74b8580ae2e121e3c2ad02cd0f061e0847b078d30be29e855c985b08e4615c4f9172d30a618982a4984f0fa42b2810a8257041409542bb85760c6a612c49d0b9e197a611c25504ed308627e81d0983f08042634c1d89ee0d8260dc485081d306624383bc823304640854c178066305626b8346980713bc6014bf584b6042a563c40f09020efa348c47f094d1a1e30084748d0312540c1467f88162cd233cc05706b519de02b86568cdb0e7c04b46698bd20002122c3110489199626485048cc713741a3465b892a061a2f1c5e30001196627f835e8caf13c41af465589d219b2329c32717e918be2c88ac68337062c0cd419f8316067a0d9c18d036506d60c681b48c0318bc30045f58c5e17d2309c6650c25194633286628ba3196c2e8463d8cee18f231bc6770c6d173e34385ce859b1a1c166463b8d0e18ea30cc6910c3107de33c81f684a71a0412945c78cfe) (ReplayFast.packedGroup 6 0x359e04c8d66978701445e14a319c22346c6e98a311c1a06ec47d4e0d9c22346c5188dff1c1a265a6e9cd1b1c221e445188dd316e926c62be89b09c1b0ba4181857f1c1a1a4c2db4e2186ce280a6dac3091b6938561748e0c9c230b045b18a309c0b09541504a319a3628c416082c311f5372e1748e109ac3026470a4cad9ac2086a5a3c683164231ca2fbc5f70b552ab62bb8278948f14242634a418b4216b251fce2110da28ee2bf8c909463346c7278a31021207040d082ef04aa09dc68d831b0f22095408a8b469463393c0d0810905de0c6c4b98a3103e213cc5cb805b00be060445480c5147928c608480551b96393c0f08b8d05de0c6c4cb897301da02144de8aad11522f0c0628a3b148e290451c828d06d628c40ab8a3e955b30ac6e5899712e634d44e785830a9a2ab2084c2ef06361e343c88e4f034207ac084899704aa0a8c65584ef0ac2135470284c682130bbc18d89731c9e06840f581e90f2203b403d8073010a26f472888a91786031451b8a3904560a245228a310aaa04246564e519a6a273c33b834f151d393e177831b11f5074627e805b03a1335e17481710bea335a726c11f08c2059a725c6991af939261838cb284c7098c16d4c8d85d23232723c02d04352d1e17782db168e046c5ea4dff9bfe24526dac1f904762dd406185471b6a05f2722c30f0635390e02a8c209c83090411d84f91c7f01545ff4dd38356153c2a88dd29bff346c4e98c571bfe23244da8e3d8afe384e0638c909bff346c4e98dfb861e2c726e5c05517c530ae02a8c2a9b6b2c8c6784d1b862e11320d5c537035532b65ea821c839f073c5c681cd00be1112636c31103f20bbc0d082b5037608745ba855503d5042612b810904ed2e2617185ac8e4f21fc6c589228e0b07e4178853b0b6609b410e444d8b8a37fc382824d1b8e372c16182e105fa1c9c4a68d630bd617b4324862906320abc49782550622369c6bc81bb1af62514091813f0546254c4ab857908991c9e16187250e4e0bc42478b890b6615b42b88d4918da09541888d790376346c09b82a3018621fc64dc579192131b617082fd125e0abc18c86290bda189c5908c6c993315e46be4c6d98da37ea382c5c505e20bf438282ad058636c40fc853b05c2087418c826d0c522d642f68db48e0b171417e80ed0e0a38a46d8890b05c2358c2f681dd0c52384a382c53b04960bc45ac8705034238ec71b821d04ee32b405a80ad032e07f408a87411a82006c2848c988e0b2d642b8856d0a760bc417e8db10e121c140fc8c491a920b8462a821d013200dc64d81731a8217ac2f68b210c5232cc18c89111bd204fc0e48a7c9c7714ec6b54e39823e09f271bc1a1043d38d615b8d5e9c670bf41578e318afe33f667e83189c5f14f410f4cad83f20bc46564bfb97f6358a716c1a504f938ae0dd8d6c9c530bc40d0853b17bf2f7c6b58e27823609da712c2e11ac5388e01c840e9c43238c062886c9c3f05640c24e1d98de24ba70dc4170889386609e83550889326e16a82d9193527ee6be89fb02f5385e0cc8dd49c070bf47014b3199e22cc40be4e158bb22b2a709cde9063138462d78e0f96de2b2a706cb2b0bda2b2c2d78e0b813214846244cc388ee330a704c2d504ed381e29e8bda991b2cac2f682ef194e2b2c2d782d9191938160fe82da9c071a0c3468da39aee368a112c1350449380602880869bff16a42e24b4785de0b6c13b81a917a911362268b469bfb347c4914dfb9a3e24ba6fcc16d02ce014c0434b3f84ae2cfa6efc2e91be605c206fc0df1bbd37de0d4811b04f937d6062830502f937ce5b78c0e9be3358c4d44def83522f6a6f6cca70bf137ae2bb827a9b1314446c44de9855e23ba6d6c48b1b59369e2888da69bcf09f461884129bcb0abc44e4de385b20b4c60f4de185b20b4c13c4ddf81ba006a6eec1a7010a07c26edc1150035376612c85669baf1c9439384c69bab095c00d4dd385de2cfc5af8259098d374624583391b1e10326e6cdcd0bf1373e1738d1f16de16ba6e6c5ed1a3d36a608f8da89b97093446b4dc1847a37041204dc980720e5260fcb5f183e0b6a6e3c24b049a248a6e2c0371881370e01b8ac29b83016c5ff4dbf86960e525e1cbc30b1e2d3a6dec25905b536ee19383290719362e062817c8ce7362c13f46078ce6181a6dcc2db16be07f42634db78192031c4474db59ac6242a6d9c039069536c612588e288670e54219838c9b5f01540e64dad86720ef26d5c1a9043d36a619c846d0825097e12f82da9b4f06ec04281ee9b4b07f462a4da38c5a0c626d0cc0f021a15a42094d9f85f605f26cec5ed1ac5366e063817c9b330c4c16d4d97834235ac13b4d9583fa147a6c9c12902f5364617781a11ad609fa6c7c481077936360ff89ee9b170b641114c2984aa30a26c4c085059506ae17781ab1b0f07e410e4d498a9e1544263406d85c63522021c04300d9075603181d4848701cc121407181b201c2698c48f1a6132ae1778caa804f009c0cd4b7b80562dea129c19104a507de0c781f69a9b0b946a64c73860631ca565c2e902e52b2656585910b32165c5644c31807a30c2616c1e51859305e1c48c168cb3018c32c4d8386122c9c5908d829b0b0c3c69a4d839afa05ec2bc81230885360618c8b511a9935fe3418b27164205f41168cf09afb0c242db4ca785d2))) (q (ReplayFast.packedGroup 6 0x2f622efc7f711be092c47940438bbe010a6dcc2ef1b713bde2b784109bb700d46ed4ef5832a07a2779c5ed1a993bc65718af706de2812644c2ef19113bbe26e83429b6713746d94eed85aa0b3c13f4eeb90c60abc4304eb19d62218a077ca3d144203bc4f94ee980ae00c40434ee7972a05ea772cd2102f5099e0188e0084bf099c12f4ee3924a34bc4124ee182ca09ac0b54ec985de00e401d86729d7f3afc7644edf944203d44f94edd85b20b4c13f4edb9ad60b0c6554ed988a2115c4e44ed784ae04540854ed58272119c220405b80b2016c7024ed3849a2172768c81b048e202a75ac24912e13ab67568eb49bab2d7c6ea82da9d9f015c0804a75845a08a453a4ecd8ca2127a765c4511225210622b845b10813b2643a888504921f8275ac8dd1d6a233a756c8cb1d5912de25b84ab0aed2ab60c9819915593b1e028805b179d3b16285834a9d87115c4614bcf83422f3a760c7d910c6092c42f4aad898a12cc5564b539ad20b8c5a94ebf9d7e21c412587da9d7f091c12687dc9d7b0bec75dc49f172a05f275cc2af10e53ade22d845713713ad612487f49d67115c45b4eb190be091c42e4eaf85f6348a6f5ce471bd53ab675687f09197093412588ca9d5b091c3f74b3196422c9c0fc831116613aae03f81009d530f5c2244e9985d217b45958acb0b5e026474c4e51800a3942753c0050006038a752c2c3034a01ec0f44e9f81923a7a751c1cd1b5e017c0b14e69891a10322c1c1310b0518461888e68831b063430881b49d430b8c2d74e9f8a9a0f4a5fcc4b717f12fb618881bb061235e45f682a29d1b0f7c7464bfb97f6366a0a4c015001e052274ec2f305b53a6e0dd82bd1ad9291e0ab818481c314345234013802a003c070400d802600340724e998a42087a74bcb6d0c513a560dd83111b693a4e0dd831116e92d6e17e8b5a9d2334d42c64e8f964e2c845984e8d88c21042745c1a300f607c2744cb6f1b6d3a1e0c9819503d50f4e1cc83d29d0b00b405c4e83861e2d82740c25b054939fe5908cb29c530c4c7144e7d861239ac0bd80c3024639e673c89ee9cf708f415e8e7985b235e22c1c25b1af10a561818583052a31ca0e8cd39026e07446b64e7784b60b6a734cb27164227ec16c8b309ccf14841e04b91972212045de4e0d85ee0c625b6c2e90bda2cac5b64b3186122cc26c9c3011b251c9e5ed821a8bfb005400380b8889b11fc1df41098e4e39a42df8e0d062209541788109089a0adc49d8d1f0bd627ec4548d390bfa35b271ec997138a31bc6f98d4c9c1b399c3938e3d062a34d422689cf132e16041818e0c936315fc4d84e759be2189a706c109127638342db4a2f858628ba739c241047a016c5eb4e71802e002405b4e27834a389a6bbc3031aee17aa737c30902f539b61788573091a16ca735c30902f939a673385c4878b122c1e28481082931c66388d1e9caf395c01882769ccf0b047334d1b862206ec68d4e678e4e39961758bd29c7b042471e8b1b0e4e04241868e3d889a24ec4cb88a91c7a347a731c4d909aa09f2730cc31078138c617e8e309cbf17cc6374e5d8a8e030c11f445f88be0f7c5c8c3391721396e0cb8195047939666788b2586122c920a4c0e30291395e13b8e47035d387670e823e828f051c0a0801a9c572ffc02f823a945f09547154a298602366a148c3031afa0a440bd45918b2228ac2cf8a2e8b2316542c88a289cab00d401b827c97ff090411d84f917fd394600180e48e4f3944160872698cb15845b98576950715fc54147b798ca109a3dac7b50f6e006a630ce4718c209da4fdc309164e2c844fd4e4784ee138c13d4e4588e60fe26ccc2551b3138b60628c9096a30c246cd47278e4e38b40848b509bfb123c6fe4b5184962d42716c727089a25ca6fec5390b6537c65908d7c8e4f16fc3934dc7823638b2393c7270212371a645c30719151c9e08487271c8d2d46124893a8e4f0bac5a88e45060e0924084872704aa37c25a8c2eb16a204244c68dfd0bd617d4590868d1902261408f827b04aa31bc4b34e538b1e000c5614b5196a2394259ecb3d181d39460848e4f889a391e49d824912e538ee24583bc9c53125c0a5818896a316fc5a844298b020f6422781290851387627e858a96a30bac7228b509c1b347c6f9c5d90d312d461758b51060e383412a82490e4d37b66f98d1e8e4f04244ad8ded0e4d38365a88109060e09246f8c7270bfe1a6470e4b518ad204245a84d8b861e2c6a5a8c98d1be637f20e8c1d1054917361838b271b1507165a88318821338342e680ed058604245ac8e288213173429d8e0d03420bbc7238d871be211343c687911c1a0b0c0d085cd05de38ec71b8277043a02d408a82d703fa2f5408481c51a81391e70680ed058606841778bde9c7b0c046e94e118a0e1572638cc710bd5338e09d8ce284cb0b64132821c9c1b37c422688fa9b6336c447d4dff85de06a47234df18b7e173268dc30904aa0a8c7028bed8af2048c5f64a31814205ba2e6cd1b14621734186831511520c4471e89969ba717ac5938d9a9b6f0ba46b14d678a9a29125e1c57d192128fe17481708b9b17141608a31061e0b5c17780ed0b9a068410e855b03e22f0c6db8a3c8b9b28c4187830b05ea0b5c6ff82ef0b9a259c44e8d8b0bf217b41748acb1ace37c22e6ca31061e28fa0fbc1f70b99) (q (ReplayFast.packedGroup 6 0x103a6b5cd6b19553cfe12a82b304f53cb6637876a8f9701043e5427f84fe057c13c4e91824615e42224d0d86560c9c686473d996616e42a6873c9b773a446dd85110b7a01043864e91955e16f47344dd789120cac1968dd69b7716f46dd8e909dcf322c5b28d689d232abc734c0410f55297e20d8a5e9ccf124c2204e21861e03025e5c30d17951f5e02087d69baf12542414dc9862a34d26d0c77906621e026a8c4b90962144a664c327065a39a24faca8915220da44fa4c0186023b9a5e6c315030d2f16195832d155e128c2528482955f0ca4557841e80830c9c5438041155e2ccc1b38a9896670ca45474aaf86522a3c557836906c612e425885130ab2156c54e89f3153607940f084cf14d229c4015804f16662f12303c20f178a181c6004b6f86ea388254fca0106ca280a3d8c25505de33223a0cb6f1a991b1e15b8f16881b063c0c882cc874f2c846454041874e056402087c5155e16a466b87c50962130c1fb8577153d0ea61f6861880832a3402083a907e30ca41938bcc87530ea400480170d8e02e41d387b10d7e028451043a9898616a41d384b10aee2abc1f8856b15490e9e02083a908d20e9a1d4c159003200440048017081a11dc24587b5155e0ea43498159097e12e425884c318de1d8c64587411aa21a0c3458b370bb21bbc6a68b311bad1036020846d0819354625f84b90962130c5dc81dd1bad1036193832d08192f36040838e82b3127c5e68159064e399a5e6caaf093e197c1d4c5ed16562b2c1d48c9e82b3127c5578041064e197c5e687b108da0562634c0a118d12d2619483271aa12abe1938a86951b12942518b488f870bf418c46c7890e372234fc1090d8d0fd622887c282b317b45958da1147d010654687a700822abc3d0815907ea36ca206c69f08190566020832715123a4432f85ed165605645658c9f09163cb2748ca8d093a1e9a557ca8d0f4e01041938aaf15122f1c5e6c5ed165628fc1fb8c0e955f2a3422b87a6951b01041d387a10ad601041d387a10b5212c42618327181e1a2c2ec8a3f0aee2a3455243a7864e0cb424283a70d3f103c1eec569021a377a1d3c327065a3d8a020cf7700821e8420c85a9097212c426185770b1215ac2be8aae808311ac0204159864e0cb42f68b2b147e303c0868569082901067bb844b1d221e7434f8329063a00640088009002e1e9c24e865f0bda2cac51f8acb1a9a303c64f810d004602641d3809d0e3615a429085cf07b20f7408986731e7e31242f08bcd02c2056402085c69eef112c748879d0f4a11943d3849d0cbe17b45958a3f1596303c64f83a70b9e0fbc23087a09d230c9c6e484870f4e399c24e4dc986560c9c6a183bf0a420fce04c8dca87e30fc41f98dde87eb2cac2f68327181e28fc2b4810d07ea104c3d04a9586da2b52530c02d1b91296e2b98c9c94b3324c748441f9eee2a5a20dc41b14b6107c54a441b883a106c5304a53951a294c1f88a58951b0fd41f98a8c996f103c65b84109ef32e8c0598c309eef2a641b58a8e9eeb12142534f739be6322a7b8c4ef0ab90f261e486189edf031c4304f6d8afe1d427b5c57d12c91d762be875c9ed312ac2c4451589ea154a0c6c22b0a2a06325e2c20f1789076602a803103b2021a7b3c4e116593d7617e8f5c9ecb031c75e4bb58bda2cac3288bb5181d38361578e0c8c1712541878184849f182c1274f3b9e7633627b1c48508193d86240847b08193d7e2498ca8965b121422e8b2c8ce70bbc0d086729ccf197c2f68b2b1596327c04c8e669ebb0b8c24e8d730cbe199c595862d17123d6e2ca8318993b095415b8c9c8cf719ec5c44f5985da0aea7abc57d15fd315627883588a5b14b462a4f5588a212727a9c30902fd10ae2be842a9b4f0af46d34f2f85c23cba2c1c2bd0b05371e1618dc6803f007c534433d867a046400d4f51860625720e2c2e1038935fe17c8d7e97632ec424e4f4f84f219fc13b4f4d85ca05ca7a5c5ed1e413cbe1728f2e9e9331cc4494f478016000c05f4bcd832a2f327a2cd3f12493d0e17082fd038b07140b94c43822a310a7a0c4e106952dbe5b78bb89e7f17b4565809905de088416c8ca6963f329c56582d9163d2f665ec87dc9e7b002c00180b69dcf3b9c24f4db38cbe127a28fc3bb1b650a7e14f843e81e703cc51e42038406147a79dcecd0d3135c66b8849e9e73148c5164f3785aa0b3c13c4f358752288278fc1931e3d37be177821d1bde0882799c46d07253cc617e8bb29e5f0ba449e4f2d87521e721f1cd3f0fbd04661f181188fef09643fb4f2b86ea2b5a6c0c2e51b013ca629d8e6c9e4f176c7354df785de06a46fb826504ed3c9619684c30972162c2244f2381323c8617081729e3f065c10e4ed390c63b4c3ec4f1d88620f0278dc1230889310e1f38c429e33092c48e4f17827e381278ac3e91bd5111e26d84470a893c4e26b83489e23069401d827c9e1f34fc4494f0d86160c345c64ec9807a3b22785c45108ae22fa132c2ef04c93c2637b824d0dfd3c1e1788d410b650ef624783bc9e0b0b846a74ef583263bd201fc1a5007d3c0e78086ab048e1a9a780c24d04961c3a77fc45b13753bf622d89e09df702c400d411984ae0462690c4df1811310e12b8c42896b12ac25a41799a4205e277ccd4d0ff12f6640a8d93103d03ce07989f291e715d413c47f78ade) (ReplayFast.packedGroup 6 0x3b540ac43278c5a074e1708e0c81770c4c09b82b718a501160e980190e12011418981370032011400480bb0972130c2c4832b055a314a022c00905fa02ec02241d388aa01046eb8bc50f5500260e9842107e20024194832d03a60c9c76a878908aa0064225846d0f0215f41e4432780121b740e98421064e19745908d7d07e2119c2be8788864f074c21083270a8b119c1f8432783a6115400487891eaa00620e9c0090ee62abc22583270032119423587890f0215f41ec81d30dba35f434a8b7d1a1a109a0e9c0090ee62abc193801908ca1e242be84b90986162421081d3065231ac3988d0d0a9a2bd2193c0090ee62abc25c832909860c9c23087890b1215f46868aec864f12640048773155e11c42258329064e1c2436e87990612348c5d885fb1b420f3454244bf81b634e2258c25513f511562378dba87930f6424d865d164219242da83c9084d108622a8421003111560048dbb08de2f143b9442180121ad425c84c3079e1b7438487890b120fd62be8aa0879f127c32e8b2716a101ae54e806b151d0efe333862d0cbe17b432e8b2103a62e4c25c84c30b1200242fd87190482336416c875d054a0ab415c438b964e2c8458a8e9119b10cae24e86670c5a0ae617087c283c70c2c0f1427f88ae34fa004c00905da074c25c82bb04fe0c340fc8cf51b8109fe6c580090b7e0bb415d827f0022005c07581d3148a15343a3427f802212e45cb81d314ea1d1a0f1c2b318a506de637875682f32ebc67440bb88ae0fd2027c0e3047d01163ae8d72801312c4194800909860c9c027804501020e3c23685bf169215dc0d782eb0c7e09fa022c5c300320c9c0228e7107821484195804f177a16fc05d85bf00821ca205dc7cb08ae34bc05d406b879a28f2027c06b009e2abc22585c3003201142df81d306520cac19381b71a8638ec2ae84771aa211c403f8d850202030c62b8f25024605e43d341b78a42013c557844b0b8600642df849b0cba197c5908b2b193e0f3a035c04f0b86006402285bf00120cac1938017016e0efc1e084770916148403586cd0d7e327c5c0845480d72abc008801700d62f0407280e3061a291a05dc6a90ba61b32035c55b15a9013e2df8e68808b0e2c25c84b10f7e144c1938421097e2b6c1948ae70f7e0e2c25c84c3008a079c15c8a090b160da47b68aaa808b0c9c21084bf15b6078c534802b09a60ca457387bf0012005c02781e114120da4022806b017e28b2027c421097e0c9c56d81e314d2134c0e98b0706522b9c55b804f0a8a06dc3068ba1189e28b405d83cd14a115160f481e383a6108425f8b0706522b9c1938adb0f7e0e2c0f181db185a0bac55b8a0904560da45e98732897f12fc258879c88431efc1c585c3003212e425885bf0a261c6c557844b0842126c32e8b2118de314438944218b8600642df838b0e362abc22584b10972144c210849b0cba2c846378c510ea910861c585230b7e170c00c871b155e112c24d865d16420f3e6378c570ed50e2e1c587bf0012005c05f8a8d07e10e2e2df8009002e02fc2e1801906c610843df8511071630b453484bf0962151419383cf15f22b6c5168457041a2dea210c4210012005c05f8ede951b0e2c08147bf83a612fc258855d0f3b16fc2a24779860e153406486408e371e7438d85230f55174e17385d30b5d1c0e3818b328e1b031c5e14703947a074c1e68a9c8df32d945dc41d383a6006435dca8d1b750f3e381870d0a461be20e9c5471e62151c77981d3079e1aec3bc8bb3093e0b1c68e46bb9e621ad2210c017001202e436686bb097e12c43548545014e3ce21e7c1d31de616fc2ab8017001202e402087be83a7151c77984211e620f3c25f84b90012005c5d983090f4e154c06d80ff0202074c05f44218a8e16fc79883cf9de6151c5d9849f06120c1c21083cf0dba1cc406d8e289b4336843b9474d88960fc231fc2d51635108617e83030e990f3e2a3865d0cbe2c8431f85b90b6a0bf43bc8789073210841e74ef38bf6151c195832700822ecc24f82c706120c0c32f87a70ed617b40b98099077e11dc59b4e8385da3a0a5e6c0c31cb12f2e06d8bcc8e331c646a687788f7f0c9c5b187be83a70bb40e9415982b21eaa5b1ca871e6a2a6a3aec57f0eb9074e5e581d316c53676172821102e534766ce865e9a1b34343c4474780821d1a686c34f0ee52b56194832715aa34741b38bb786de280256ac329064e2b545b7cb6f15c91f5e5db83188f8b3bcc32f47b5810204023ccc0410f311e9e02086f48f230c4c09b8c528e130ca424b81391a7a3c9234fc1710bda18a43e140198d3e1f5c00c85fb891e343200cc7d700321f14200c11f082900662fd8f7b0f220b840048019002e00443da81710bda18a42f786470bd62c847bb844b0e121e9c198840105fa3d6c66c470996921c227bbcaaf07e21e9a79fc57918a5295e5298a568f9f14ec6c3476385d63cfa377c2f104f51056193832d0ae6123420a45fb8d3e3dec3c88f77089604347be8f7f02c6048c7c087a708ce11b43e787c507b23e0c1578763026e1bbc17d857d0bf53e0e7be8a7a9f033dfc194832706c629dc157876304aa04fc2388d7b0fad3dfe03f87089efb0b0c38449f786d227da53bc9f114ee0da453c4f7b8b7e1f5a7bbcaaf0f4e0fc434f4ed5892e3b527b1c08102d9103e193832d091a)))) (q (q (ReplayFast.packedGroup 6 0x34d41778149032a10541678f1705de119424984bb0966001c2628193002a162c67d8c1108f2121c2bb8443017e09f40a781028cdf027c050871c8cd73a642fc46338dee187617785f28c1f06640c98c068c1b0ad4399414982923c0a2f9c199032609e613c83dd04ed009601284c5097616240ca81990be60ab415182cf082b06640c984148be70bf430685f30fa1183617e82e10326101434f8569021a0adc13e455585fa17ca012c4c50976162417e80250572189c5908554804b0bf40c982af0ece1d642be8cb3004a1a4c38885ed14da08345654609890a11ac5ee4555996631bc3ac44e9890e2f72265c627164e2c841b1441584ee047c556440b8ea22894203c211041e285a202cb3d06310d8e7358e5d19e103e618c81c50c4e026459380f902f90cde17d82f70da90ac60868b2c837306540cb8315037106d61608193036a0b3c0cc827704f212cc26285bf023e15da113c45b1a7d06e606d823a836b0bac5af419d832e066417682da8337150c1798f1e81eb038c07740e985da001c0cb8193002a32b478f40c5882a27d2021c4871941009e03f8ef4804b336474c86928043048c7374013832a06640c980f5002615a401080250542053c13e4025802615a407a81931e6d008606280f51de9004e012802106160c4c18880ed002606540038015016e28640cd8a108043067407a802501da12cc0ca8007032e13140cc8193002a0a0c15182a1016e285c50c866b07d6008420384051426287450a84d3033e180c30480e90c6606e419b8a1f06c63032010c02501da001c00a819d016e065c26284b30506031407a8199032a0a8c150866b143628640c98a1714460084509813f162605b41548a1f037218343078ba10c3a009c12682b080430fac2058a1d029e00ac26989eb06e6010c010419d804a03b40038015016e289a0cdcf0304521cba07ac2bd018b1bdc0cb8199049a1bfc18582eb05b5009604f86f7056a1d5407680f50e1e009418986d10026031451c4025832a1d54537819314ce1bdc0cc828305460a840128603174203a433781b914f230341b18511099629fa012c025033503d60c9875514ce065453786f703320a0c11383111af20a8c07a860d174206742aa8a8081eb06e40da8a7909d203d46068a7f070a27c22aac195032e3a1c2aa823c8eab027c15680ed032a06643aa82a306160c4478187168eab027c15684bb098a16242bc8195033235b4368813f14fa38b4387475184220834535474d859e0a82155c1370b120aaa0d1c07b034607a23a3c57318891cf627884388e6706ec5d447318afe20ba28cc2410a3208ea394c10910891c6e1208e5b01bd1c66005800301711c4e594817a8dbb002c00186dc8e13095415b827a8e0702840e246f5869e2bca375c3150cb514b617086930d3217b42ff817301e239aa100c2010a591b9e18a80db03011b8619883ae8dbb125411280d703051b5e26a8b8a8be732cc2f982b8803307e45c9823b16ba006410d469f85c21a7a369c1230d9b2c9c58a46bf8bda2cac5a146bb85fa35ca35ac07d00ea006a01ac08d006a0022354cc311a420f021e2c27d18620f1234ec05d06b50a16083828504a6179c09645e3947e178c5654669826204ec0ac451b8a3602441d1400980122cba19ec009067919860048db88c930024783463f8012385a31bc0091ba918160048dda828f00240a342258012089206fc00901bd17ee0048c1e8ba700246f145b5801235d228cc0090a3115160048ce08a5300246a441438012050a08ec0090239149e004852689bf002429444c780123502261c009198d12e60048bd488e30024263401b8012006a212c0570c09105654f83731529103e0198344839b308415281cc879b318c22040e180123bd407043bf89e6078471f437989de162218ec2e11a5205ca164c2d905a609da0dbcc491861056600480ab1df5006600484df0a310046164831880131aec00c80110012112c557845702b21e82020c10d162d002620a85790082002435d801902b23abc17e8ee502461274333862d0cc218dc32f85ed0cba2c845d880110afe0c741e38751036e2c5c15c83cb079a166430c83ed06f10c761df804100121aec00c8eaf05fa3b9424e865f0bda011c5d88419063a0b8458b8173020a008c045822d025a1a743344159877e004435d801908c2047c557840f02b1105600482fd0d7635cc00c440199162c8c5dd4041877e004400482fd0d76006402086e1155e11843738ce91ae619742bc8415164204fc64586d3078f0adc62643bf80221aec00c804100120efc370845b1eba2abc37a840108e10efe00486bb00320efc66c86990ca20f1c24e86bb08a200621e3c6bb0032002400882fd0f4a116c6b943bf8afa1aec00c800900221e9422d8f5d0faa1d7417e849d1d5e3b9432e80c302462c8439e8311077d005e15686108023002417e86bb003212e4008874d1ae60f1c75780c30e05004600b80110082109225cc0410022005c2a2842581c61c0a20ac0410afe1b5a1e3c0410afa1baa194c10d078d01162128a9080830114020801908d636ea020c00900820ca424e865d16421054796832b19b21156189813708430ab479f441580120ca4022849d0cbe17b458b810d08290fc624e83c98cba0cb65908cda8653112c557804500821144194857319910ca6194832d0faa) (q (ReplayFast.packedGroup 6 0x2f942a283fb0b861e5a1fdc5450f920bec237831f064a0c841918a91151211d431083810c02191c0bd8cb907f5151626f846f0a8a14a42da82fb05c60c9419184750c0218b42fa817b1b36353c51f81230d7a0ab408685f3810205a22dac4df0a8a11bc192832308ea184c316868b17123a842b485211ba230443d98bb9023e1c8417781d30e121d6a2a2c5450b8630443c345458996170c3bf4529863e0c942b58bc91ad1149e1718b890b2a353a261c32506420c8c2e784c289bf0c94190857d084e2df434a8cd089970c7c19283230ad631d431044c38c96130a11dc23b1d5908f618881bb047a132c16c82ad17d9131e12a86ee898b0c8c19285ce83ef063c10381f6898715f421344bb8916377c607810d0d163584563447180ba195a0a3c495028e061220ac2fd05c63d7418c859b0b4231fc66c4407860e15345d9433d8d261a642f685ff02e6345c73541b383fe025a024c27d185a05b200cc229009206ca003c007003100d600380348557001c36e4225800e1ad2107c0070cd1056600381588013001c004420d800e0cf20dcc0070c9106d60038604828f001c0a3419d800e089206fc00701bd065600385b48327001c2a24149800e14a20a1c00702850476003811c81d3001c2934027800e137a012c007098d006e00384c2802b001c3294013800e11c2007c01b000f06d4003800f0b7a0092007c0e9037203a40c9879505d2003c04c8acb0bea1a346078c830ad21df41618e38801f1e540c982c30be6009c2038dcf0d61001e074800705861e340ca819303d2009c04286b10ede003c22d87951a56128438b8e990cbd001e00380e9032a064c16181eb004e004c3ab86c9082a187416781488027064c007819d0da21a9c20380150ab62892003c01301d21a8c25d84c50556162c55085c5033a001c2bf8710800f00540ce820d000d005600781930132029c3a885391a221ae2003c0070326005436a8a16841b06740038015041a083c3678a250dab02dc01382ad03891b3e2ad81c5055a3a1a351c6a30f1916062c08aa08d471a8c3c28451055634fc3a546a38976131469e87550e9506e60da800f0d620b0c013419988d63dd2009c19900260bf40da86a2802706d400982fd0d620c2418386d903721cba0ccc0e903320bf436783030e960c2418386d91d361cba367c2f505da2d82351c3030e9503a60da80e90dee1a8a074c6ff0d9e065417080e9048e1bec26586fd06221b523abc24d01d11bfe0da86fe8def081407446a38dee1bfc78482470d4606e437d42ab897606542628199062634d4155473596422c9c39a817a8eab162c3a3c57f15410cb66b4832d0d051d0e63f8cd08e6b32fc6be473387be11742214725862a3a7214fc417053d1c7e2318be88e3b06a431f470f820a011c2e3470b80c630e2378c00306b50b7616e8d4e8d5711940ae8c270b11006618881f90476071c17980191cee130a00cc2f3062207e412e80188d1f0b84111454388c21d1a287c50f0a85174e1788a5a8a370b5c2e943b5876a146a298c5311b4916d60d585b48c67046c6fb454385863772259c2c31c4d0b76308862684471f5c24e421985e6150c64a419d85e6088a0cbc0b31c5d03a6347819d05da3c7c29d82ed1e3e14840cb8193043602646e5819703260bb410d809901d208640b7810d09660afc38542198be218f40cb819305da086c05987bb01323c7c29083ac833b1a3c0cb81931632067434782dd04320b3c17a81970326086c04c85210a7618cc37886ab0e851bc612586c90d570b8c2d7868d0c5a0c6415684148c6707146e582ad004e1c2a10cc521032e06640c98e9d0c6608643a18dcb01322d3210cc199032e3a745af86ab0e16086468846338a4206640cb8e9d0a7a18cc12586ab0d9118ce0cc81971d3a18cc39a46ab85f2148403682ad0c3918ce3a186ab0bfb02846e542dd8a421a3c16e80990a76372c3ca42dd8d1e065c0c9821b05de1a3a0cec68f0c660674378819703262c6435881970326148429e877505ba17f410d42dd801e1e5416e8e890b5d06760ce868e8de306e436c86f10f2a06540c98e990d2617e41b146f18326066a319c68f03261c3c0dc819b05fa1bc415680270c661c2a378c2e103260c643148e990e161bc403f80f88e1f065c0c9870f0a7a2c62387c193032e17f45a6468f8d1e1bda265c4cb1a9d1bf60ca8197047a08ec2a38bcc8d1f1a3c16184bb098a009c35380130b162a0c388468f836a1c5c15682af0e22004c01386a68cdf11bc5ee422b94ea08aa111c53b1e3d003e2de81b5001e064c0cd822301da001c00a80b71442004c37e84c18d1e127a111c78d049a1c920cdc2f30f9d003e0768007002a066c0da8223001e0324780872e801f088c076800f002a130433780e51421130611180ed098212ec0078193002a14e40728a43146a284410985531ace1c3a111c19703260bcc29d8222833b0c340ce422b946e08ac52246fd813e1c4236ac2af0df91b460038015033702dc0cd80b88c1f12245ee45f38c3a17cc1758716896706640c982ef04ed0cde72f81d2856315a41584025804a304401286d1056e0cdc156846505c212cc26285770daa1f1c0368319038a148431480990bda05c4086860f0e3e1d0402187ac8dab1b44161870b004a1b4415682b716a60cde17a8d35066d1b460128415059e) (ReplayFast.packedGroup 6 0x20b2300c601101e2164351849e8d4f385432f460190b21d0442584990b8a180432e865f164217b45958c6f147e303c416810d0ad21d8a351c65f0ffa1a860d08e988d13153479845b58c4e197434183190b6a127211ec23d0802207a148c309164e2c84148861e83c70bac12a8ca703c51a1e7048b1a8cd3095415a8bec8c870b8c719423d8cd22164677883905c20bc4321880f0ffa1a1c42585391bfa16f4736856d0ae2215c428814908ae08f469f882c8d0f0c246c08d4d014e18d415685eb0c2220b2334c6690c86203a334ccef10720b84184865b0ffa2c9c5908363037620b47018291193e082430f46438c861ff232dc5eb0d06194e6ce8c9e8c9716343a3464383f23a545a7882d013218d461f88388c6b0c240e28d771e41184e16b89fa83c717e43498d7d1cde15e409181e28c0333a424e88510896116c1f988428be702640e245298cba127a193c3270ccd0fee2338430864b13841a1432388da17ca033c067064a0c8c2e78db2867b14e4736406787f60ab40338529067a1e3a1fdc06707f61c1a19ec33d0c4e0ae21fdc0670c261d84300873f0c6a1b1403f83fb08021bb21fdc0670a521e3c09b83131a6a05ac1fd87cc8c6b019c294824b0f1d180603386130ec218040338d1b097e1bb2309c0670a520cdc3c746018d8a019c08445299636019c1928323061e0c2c37687610afe184c72544e981860f52265c2e102521c4a0c4c3e51bb1050e24b81430311131604081028987175c34b8c8a86f7035c1bd43839a720a5c1bdc0d3001d0c7e18a80df03010a5e06b8d3280cf0e0c14b837b063e019c2e1878686f70c9419184c306f6173c22981230d26182c66886de87070c7c03382970ee21e1c22984c286f70c9419185dd0c950cf6192833c863f119418f433d8646186218fc5c300ce124c2de8797094e019c14b8771090a1dfc22c84ca80cf13a41bd84c505fa0e0c1708067090e0c941918bdd063e1ba42de87d30c320cf431386830a4e16da1e8c48719f10dee2498465199a019e2628067052e0bf41c187b3092611942de87bd0a521ebc1e8837b0dc514a622c8528863f1ba418f86c0898b0a5c033879b098a1a4c3008ccd092a124c36f87a305f632ca300c44b052e119435387a285632cac2f68a3f0562303a2a2c4930e650f4617180670f5e0f4417d838308021ecc39b849307be360c31386211c1a0ab43a98d1b0e010f46033846b0f5d0ca601c8b3485570d641ad84ab00060d1a033c2ab0652019a1c1c4530d110ca6191832509d2184c34c82fd06523044351431f85f60c7a1bdcd3702722fdc1ef8321888213ec14042ab892a019c2748f7480cf019c15586530d7a31ac39c8325064619a2155c5bd00ce13a45ee832100ce1254274829708f214a41c186a705560dec3e943838ca61b2a190c0670642125414b84590b7a1ea459b8d69197a1d3a190c067092a13a414b879f06421af45ee847908a61f04155837b97ce04e41c1844086430a5c3cf83230ef21ce422983151a6a1f02033c06706421b942de86010f910c8614b832108b21b7a190c4e90651019e2a280670dc90c7e06383d080cf0a5c3cf831f064a0c8419186530c32173c35e85eb0c6a17e47908e6b0132030c07e806706f5151629484e90b7a0ca437944e989d215122c0c2830b01183e2c68aa08a8b112c2328545092a2cdc2c68aa10d4e15fc3ad45458d4e1ba2274c3250646186426286270c861a4c6be844b063e0c9427483f90b2a0ae2274c44b08d6119435387c087ff1bc41a2432985c20bec19283230c2618642a2862b0bd6048c6a7832902e10fee22586a6852f16f41fd84e9092a2f2c1ff83210646183c3a28c8b0a9a1a5434b861b0bae0f54061865b0d020c4c09187690afe0abc11482968c1f13a424a8be51796183c69e84c50d26322c637872a8c1f0ffc17e83250646192439d8ee70f810fee2de83fb0de60ffc17e83fb064a0c8c2e786130d261a2c6598d690dd2304437244e98d0e0fec27485bd0de513a6237868707f61a84237860f07fe11bc34386b109d21ef2358ce250bda18a40e98c930ed11a9e17e86888d431a8430786ca8b0316342c04689864a0c8425dc57d0f6e32ca1f9c339097615a46e88f610a420fcc5de468787fe0bf41718325064618642e786270d061a4c18c85ad0b2a3362324c5cf0c9119a663b8c8a87ff170c1ff85bd0f2d0ffe34386b307f61b6c24a8be50efe0c7c192846f010215ac64086890c8e0ffc08683f902ca113c33446878b861a1a351ccb30dd11a1e2de8797063e0c9419186190c721a8c34387768d470fec36d8495090e129c5f2844b09961dfa343c0a1075519a609c87868ca70c7c1918c691c490f46190832307a205f2325c325064215f421643fb8b7a0fea2a2c32506461512324c693196518861718d4e8c3b2c9c2ff86270d32353c302c59b19b1137e3418c8087f70fec26f8325064618642e786830d26164e60785931af9180617183250646186431386831a9e16d62d08b8889bf0fec26f830909261f4c2378cd10d3217fc6cd86cb010216d406181008b6b0c2466886990bfe1a6c316817f024605ac2e182ad05721e5a26fc4df0fa62f9422787c88a8b1a1c0bd44df88de129c23c84870b861ef43cb82fb05c22fec36580811b0617ac313817105720434156816c87f7137c2a287d30926))) (q (q (ReplayFast.packedGroup 6 0x774210c2fd1dd607120a1cf65093e197c2f68b6d0ea1037e62186a6816b016c7b282e105de1744125888b1c1a220c42f8255056a068413b810d0eba2c5a02dc2ef0932127c32f85ed1e42026402d81f9062a36f405a81ab16ba1b2c5d2852b0a3212440d480de80b70b8424f86670c5a092c32f85ed1e420264712865d16420bbc210853d1c6e1d8c5ac8221043e0b5c0fd81a904da38340a180e500b6236a3b1c49f0cce18b4125865f05de0ae4156876688430b843b182b919b20c4c0a584208ecf1bcc47247639c1a25823b0c48f03711d762f6865f19d10ea6050839914620ea45df475b88b612723acc3cf11491bc669e84070de1112659a844909020ef2190c139092e0c845f3475786922c42392c1f90e491d5622d88328ea714342ae47519c4a22f23a7c0330cc51d2e3a58b6f06ce27da3a5ca85176e2a2a371c6e3015a003a3a3c2c31b111d1622b87fa8e7f2ad41448abe8e770e4c1c784d706951ce641288150fbe034475743a3812a0e8a39bc45712dd1cce22b840110391306260872f88ae20aa395c099177d1c8617e865d1b46199a38dc47918951c5e22b88368e231f9c3f08d690fd91c1e22b87e68dc71b8c00746ff8b0e161458646fb84aa161c33046f198de2572376c2fd060e3d42371c4b90cd9037e24b80dd0dc6037a2b3c3e50acd1ba62bc86ba8dc70f9c53146d1827e0f1a367c2c3034201cc68746bd827a1af2365c53b16b9199612d8e9c8bcb179433246c99a7e2662362c45711491af6099800e8d730d541c746a788ce003c1128d0682f305e464546a188ae27322e6c5691bf9150607885bf04910eb66e68b50849309242de80f084931bec12483ad047a0bf42e6824d11aa0b8424f8f310cba199c2a38b210c5a336418c8579055a2ff4377452f88ae2542124c0f10a5e0eb411e8249016a1502124c5390492127c32f85ed1e42026471b464b8a62004a297c3ad047a14bc371831c8bd33d2c32f452f875a03c411e82f30a76127c32f85ed0a5e092c712897e8a8308f424f8f310cba151c5938b2119b22d4438386bc8a5f3c8c5ae43ad847a0eb44e1872b080e127c4b8865d164e2d4405a88a6875b08f4078849f0cba197c2f6863b014228c41d68bbf0732148430c8e6d07da2722000c12d0bd20002293c5410a5e004a078c23d01e2149c35089591a56192a350c0f10a4e0bb415d86d08c97170c4f4452781e208f44e8824d049625644c589130a4e1b446498311037636d446346119cea074a293c0f113d2274411e824b131609344ac85271eca231a293c2e1093e197c2f68d63016a2792078c23d01e2149c2e185cd0c961a8464982bd0c220934334887c8c2324e44538d1f0c2217aa350c58d15421bbc126866b8afe2652325c8d5049a23e22e6c6c50e35149e07885c301e21734325866b05fa07e411e852710d614b42ed8cf118de1a9c2a388ed12120c44243853d1b6a090473981c716fe0f0a293c2fd0d42176c6cd85f9164e2cac31385268d431a8431481d318da226a335c0f10b9a0c5452c8c930c962a8405a82fd047a1a9c374464b8b9a07e432588a70cd617ac3418acb1c16327a335cb211d1e31bc367464b8c9603c22edc52d1af9173611e82490b9a176c125888d0dda39ac0d0866a8d4f389438185f50b2a1a345c445db8dfe25c22e6c0f1192608f42c6864b1542092c375424991f2092c47040f1847a176c0788cef04910ace1f988b084930acc4ab824913110ace37885cd1bf61ae2078c23d0212176c15985db047a1a9c07886c88d4f0bb474182bb0c56183a078cd29159603c4793462b8afe23b22edc23d0c56176c397824d10fa3d944ab45db8c5608f42ed86a702121c443658d2915951c46388886a8d4f273c353849e8bb708f438b89cf12e2176c4534717849626247b2888c8c5708f438b87210e5e09344ab88d5093e199c31681d3145e18aa397c9cf0e5734ac49c47218e42042420ac5d108291c864e7849f0cbe17b46db80b513851c5e36287170e37248412589388e2f1c5c12589890e22238238bc8f9139e1c4624f86a10cbd13862708d128e1f1c645eb47079d2621aa380c33107551bfe20088a68c97324c32589948c5734ac49645d19d9a18aa19dc33b07810ace17682b3093d12a62e884a88dfb127c5ca8a288df7042411e46f788da0fca379c5ed163d1bc669589208ddf15fc49645cd893e34ac32e85cd10f91bb606380c911191bae2bf8f6a8dd315fc4d346e585ce1a8a371c0a1013e252a36fc49517c9180e0d08b1883ef171c301406780ce07da36ec0670e1d178e03385e2831b019c0c6400180ce00022e3c0670b8d12a603384a88ba3019c2e845c980ce172236dc119001d02d618a853d05de07e40d58c491b7a02d40a48b3f0e351b6619783f88dab151c5ad419585de06540d0852b1b0d130e2618e9e857f0afc16546d18c9626ca367c3111329176e2ed8df48d9703c475e46c9880e2232362c24d1d690ace5b6865e83c70acc0f146c18c22197235ec57f11351ae6470824911a91ad612a81d08d672c8464c46b1862a1bac0c2812f01bd115631481d284f30bbc0d0825504f108f622a88570b7a2164358883908aa215c11e87e91926190c41646b188aa170c42b46a3990618065c08ce888ab18042df8839093e0bf4170823d0fd219743338b210c5a31bc66c831908aa) (ReplayFast.packedGroup 6 0x1bc0b544558d6616ca0c8c2e1031e06443af82cd08a9004600882af0da9184e16c8612835b0af417981a104aa32ac13b856d022a06b2254c6e7097e0c5406d812f026a185c00d8c66834706ec2c184a9057a068a367c06f001d068e06c80d50346003a1d0c1f907411afe08a811b001d0e8636783a08c9304540074621814e24ea265c2af0995186e0c781910c3d108e1cc854d0845152e2be8d0319c915262a48102884715f463c43d588460f522a4cf47011a03aa274c39906120eaa198c33108b23914370442b8df232ca1eec34f0a9a10ac213812308e613a434043db87321c02164cb1d05ae180a147c28f1ea50a4e242841083633a5c31041798036087a008c2fb0afe0abc6488cd901861a5434d823f0c3618b40d880110525033617486be814b06845a7817907ba0b2204ec2fd038a029404e82b90d3e189c5938b211c92033200bcd4d0bd60bf400b8d8087570f6432443338a92152c1ed8333075503367378e6b1afa0414066857f000118462bf86108e67006c07e459795422d5c5528597154d0f96220844507ca2dac70e4713818628ea382cad915ee0dcc5034281973a0a04767466583f20c4433246ff872a13c41c745e3820a178a37dc1230a891bce17b868e8de307fc007454383fe150a2c2c1ff0b091b2e16c82d304f51a1e6a688068937126c32e8b210cbe17b46b182c71965185e06d8e2b0dcd18362c683f48523196c1718e030522082464f46018f8a127a0d2c1a503e117a600d84fa8ba3020c08145b396422c9c73783630246386a2c2c31117a1160606a80d9001d159e360849c8a8703fc080802d017d149e69f893089732e6c78d41ad8036149c110821f03fa12e40d680128a6f00946ec453185be0b8c4a744cb8602132a138c5370ea5098e13882628a570bbc66a41478626051a28ac4190b0113ee17986ca89d700642a044a983f227ba24bc3110c1910161708404885f0bec389418d89d6063219ac2f30a7616ca199c335066612a2152c53b04aa180c0d082b505ae07f464382a50b0e00921d0c01b169d080e1d0820280b73cbc0b9401980b633bc02d842f023e13ec00c8d85092d13ee16082ed03421a1a144c289010a14445c68f32851302142888288899315fc40a43f796560fda217c05b05da0aec00c8d8516360bd42178bb11a7e153440a402f806200ba260cac9161100be01782c91bfd125e3f884010fb10d2e019834a87ef32bc379431b892e1112162c50d00250a2616281ee8033016c677801884530724260401980b600646c280e68033006402d8e2105da28f407982bb1b5e29c4114828886170b6408584b88513031c42f424f89de185a116c3e5053106ae2578b7280d708842ae81fd0a2900661fb801900b60bb418d830f01ce021407940198356016c1fb82ed06360c3c073820509920c2c18b8a7b147a297400c8a711e1a30ac035401984520a2412780188357048c02d83f705da0c6c187830b01ce0bd42648157147a2a5c5d9822d08b606aa264c05b07ee0bb418d830f01ce03ca025ca5d14e22a1c54c8a9d152e012c26444c18b0e0a9a24bc3e50b1512360298057195111262c2801280cb0d5403243f7858a016a1d4c0331e81072e52b8aa507ee2a220d5c8871802257a0bcc1a11bc22d3a06fcb8d17c61112060c37706e2280205ac601190102b6174848c80b7126405a805b015a20dc22b80df1a7e077441240ad81be07e424c81ab02f214f4624860301822c6405685c5091e2d64382856d04ea052429880130396141c61741cb98861af400781630396380411f417981be07e402d82ef093217140cd86cb0a76068438c8def03ba2ffc17a8315093e197432f8b270bda18ec3ac8d9b0752228a06fc499016a016c06f881702f220da06fc4990b8a14ec02d8449091e2d642b68571092e037c2338c430ba21bec60284fb09223b541128481015a0f0a224c05b093e197432f85ed0c76101c224449780b63adc06f84a10cba2c8402d86f0891b1a4c5da8698874f12741d3865c889325bc1d4896c86af12342a140df81ce28f406380c9110903061778b4480b7030402d82ef09321714794819b0d9606a404c8357091e02b4382844901be2102224c5e909390d5e17786cb033606840d4853b1e5206ac0fc871917b607745ff82d5092e15e41ab8448892f130435d4449847e30e42ae43578a9e15440a480250acd039623c8d8e81830d5c225805b05de126407285c516b215c4621846701821ccc073849d04aa04fc15b865f0bda3c8458b8099021a058c13b8bf303b206a469882a70dc60e7437f40c188ce2d642b8856d091e3ca429e844b092e34dc09c80c10d7639442bc844881cb0d5c225805b0932171429d80e505de34f469a82d70c0614aa072c73301ca0bbc0d082b517bd1cce69f87388d4f047c22f435786ae1d1c02d80e4885f1ccc3834357893202d402d8841152d039634487f08183119c29e842f0d4e0d5c1cf80e501811bee18986fa8ba304e438d8d250a7a38641e185d10183310c17780c10dc60b5c5a246a78a7a004c5ce80030ead174605680e48a570bf4250865d0cbe17b46b982e106563c8404c822103e6187c14387f28a330bbc6cb449189f613bc1c9414388b6221a02dc05b093202d679485c480b702d402d853d1892026418e405b816a0bbc02d8f650286066c36581a10132)) (q (ReplayFast.packedGroup 6 0x2a82179cb210cb50b2e0d0819685430abc63e41d18626095469c82b7026e074414b84a8852b056419d428f8896083a0c0c0b305de14f40c0420f824a046c107422f9a223982107c125027201dc0b241fd845e083c147831703fa0bf41ab8139103a115c35d868f1a7e15e41568c2910290a3e117820f082a208a137cd9d1d41083e117820f049a0bf46b888cb0af215fc1618791122d097627683f4845f092c0da820f045d094e1e48f54845f0e9c18b845108ae09241ab82471019083e18b801903fb09241f881f5862e114412441f39eaa39fc32e41b5862e06b624c85c4833b0c146584117841e045c0ac413182623a020c1ca0501830304382409d940e3bc41b58a0280d702bc6d5401180220bcc29d809d01662d640cb8c9716ba0b5c0fe8c471e5238dc012826d0862141c617806b0a8e13e427b8ba90302020407e83930186119c477886d19da244209dc2d705b20af4150409d8b7e0044794809d033613ec0ee83a118b2026409d89c51396265c454857f0732060c4e78c430bd2049c4de83db1be218e20c1c3d90bba10a209dc011013a077409d8de909f602647a1412780de119c35c409d802204ec47d8011027614ec179809d024e37a40c18181015202bc070819d024a0cd42c689b119b21a542ea85690b4e112c0d6816b04de05920d6c44b010219e40f94181843e08840d482d703f606740c2818108fa035c35f830a83070044436813b8a76180c03f82c3027635aa093c09d052a18444d4409d802214ec165809d035a242a003c00701b219942f441259a6e310c1bd40e1833a11e423b818503060b5406b837b036a042a04ec09d00230bc40088dfd0ad214e473685bf01c224ec4a982fd024a255c62181f5125e1844093887e83eb038400882f11bfa14e42b48e6d12a616fc49d82fd024a255c15b8d3d027e21fc19984011245064618481f50a9a0344166828f045d038600880e105e2094c1048c43024f34dc1bd80770162040a070c2f1002237f42b685710ad214e473685bf01c222a44e58309024a273c2008973029208042ae876109de13cc368823f0e26265a070c2e50022049c07081911c6622720c8c2b7027e0ccc123888e81c3106400885391cda0c84070861113590386178801105fa14e40c8824705ca37f42b685710c2209744b38319029223bc15682010aba01fc070432180220adc09f833305ca0bc429c8e6d06420cc2199c2f11bfa15b42b88539029208a41008760864304fc15b825518860bf403f84b3064217ac7908171013204341e0827707f605a2190cb270c261cd473581c101860564336800e84bb0b943138629164e17b47358e6f1e4205c402380a301360002093c2fd05e200446fe85690a7239b412e8127136216346be8aab0d2617b46ce425d918204944624127802214e47368127121a091c3348984824f0bf417880111bfa15a429c8247024a26243348910824b113c1ec8cb307561a4c1cb86450db20ef2008c125129a16fc008893a824b16fc09382f1024a38f4129c2551a7204dc14b82b701a61afc2bd4127824a00441238981097e0972092c38304a6265c454857f138a0c043c586211a9a17ac2f885f5164e2c8431e8d9302f639ac2dd89cf024e04941ab89cb0732032c1998d6e84a70e0c45489c505ca0bc42e989cb04a625cc1cc82b7061209541d589cf0da204fc2bc857b1afa043434985ed0641094e2e989cb05ca0bc415b830904aa271412989cf027e15ec0868f73064115ee0b1854380fe395a129ccff1389041e083830919a216dc096857b04a6179a1c1c0111176150c30883828a8700444858669048e260229fc08100ee198a295c69319a114667a380bf023a388a168c0d51a89096e168874c822f096c08b8cb48a1f39d415c4383932e00444d44331848e238a087c159021d0c863108174821f0f041e18341073e003a000c10f00010be629f8760813b14ec04e886d05970adc30181a10a320a9612181fb0d7d0a5600881ad080218444b341ad852a10040d6429585f610041cc83ab1312238c09f82a4835b174c4c2413b859607f42b680e0813b0a5c12a82b706261ad40d681c31ad9005e1908d368023005c04e813b125e0bc415782e1002221fc6e486e7062a036c4ab8123052a09442a182da8277027400b813b05f2379412ecdc9041316344d88aa083e7244437a89048277029c31a80a705e235342f58b271cde39ac02385ef0c8e17c431e8b2105f60b7c6c08d7d196637a414289b10b2a01fc0f9820906ae3a3c4d682d5066212cc28789a0802f027425f801710fe19a446b401785fa36041568311097e005c43682f104aa01fc0dd8583092e352c6bc84b30d8e142409d800f0b1207fc12e409d813a248c1c1896705fa0abc6c0438392460b7c17e82f10ba609544c280a705f2238c03f84b319fe26246218383111e35342f585f10bde2c9c590863d0c8e39bc7358cd9008e0a142ca8209066225ec287c50f0a22119c6df42f985fa360204ec52b048e0bc449782f9055e235c161809d0732153436a8c430d651b56497857f12ae16341d58ad112a6155c736409d8e46027443f46b39a6a34dc16a84b306f5185e08e81648a570be412385d312a6100443f8d3d19fe255a254c0d300fe1afc0b142859642187c6be857b05090e860fc84a8822b0b0c1d081150a5516ce054801b0d7a) (ReplayFast.packedGroup 6 0xc7c01884ed04f914de233807d02d114a6639899086830d0418a8d350a4f1834124451b8d0e20d2250c4a10cbe199c2f6862d0a36347c77c451b919e074c46644fd88ae24da150c2a110823adc1268f3b0afe2332150c4a10cbe17b432e8b210542347c279cc6f0fe50a8646782a111990d0618a8b1a82df21d437288a4824334b40b7409783fe03541cf80ab012d01e6279862a807f05640078341024201e401f41bd882e38fc27e8444834b07bc0de81a503de003c31f8637037e18c428d83e90a6d0be625584ad05f1145e266818c89f313cc2a044f788f232ea0d2c079034913ce20c860c89531bc45ff41a785b2069c28d41b985e214e46fe848f0ae215b40a482010aba14240dc449b85ca05c223bcacb1e9a204a18dc31b088110a617885391bfa15c42b68149040208fc2ae84f30049041e6c98b27020d101e6f983f087f7082c29343f78e8235343ae885484ff215413f8830879314441c943bd820203fc0378158874f116c4a04065880e01921cbcc83116d0c8e03b86ce844f227c11388b4806b00d40b542e78c2226ba166c45708b62752163c84f0d46212215dc019107a1d04403428985d2348c772849d17060fc2128cd231dca127432f85ed05d202d420683f08427201c37288368323322c34986970d3218542ff8190841f047c2308e348417115c4aa41cf88ae20320d4c45b137d050e05984c5032d03a622b887a819b033407488a0824b091c43d40cf8d26322a065c07f024614d2000c2e105f6115c6748eaf04463b9432f80cf01960abc2f6800102e503a622d8bc680cf011c1e2406580ca0b041758067024a03a40a181cf023e082c15d8b1b05aa0bd413b827b060a06a42b48c4308c216cc0b38c35024614842fb817a84170b0408f82eb18ae2c6c18282d508c2150c59c41cf85820bac62b8b1b05aa0ba465386a30d2631bc4b14143824a019c03280e902860cec2754143824a019c03280e905820bac2d48143039e200c174820b08a2116c078891b0d4e24746948d6284170ba4401811f093a197432f8b270bda2cac6538d630b5a095448e8569074e122c74641cf81d2050c16082eb0b521d040e7844b08a2116c07883df0416206c35388188417047c16082eb1bda15a464e8e390826302c272803d18620a241a341cf85ce1274697865f0bda2cac65381730b5e094412a820b102a0c0416641438286247c40184570d460b1c693414385ce1a8c695881c81d30b0417580e910e20aec44183f70d2631ba074c0e905820b9c3518c571116220c182811f1a7e050c2338f6281d30e5c3ee82e70d46222c6978ded0e82116c2b488891b52221a032c067082a049403380e9041e112c228845b0e6e0ef44b5811f18861a9c4b687410a52246459384eb0e8e020403282b7027e0c8a032c95d039e0c040bd817d0246030c0328732841f1cb4092806701d2127432e865f164e17b459582e902e6303c640856912de083c10982ef193a25741808ee507e2348a109cc9f0a42026448c8741042625b41178a68841f083c1778c9d07910fc602385e302e10f262758d9300322f647b2895c81d310544424067824a019c16080e90b7e315c4b4830518de15fc34c8bef0ca2048c6748e4d130d0e9e5ec8d2f1242364c48b40e98b7e2242033c12500ce03a41d38975093e199c79d862d0b363c121d3c3a7077a114422b89830ba618444b243a786ae1cdc22b835708b625dc22583a7010218444b182b7027e05a40868b170d3e0eae2f5859b1be10e9e7b2881c81d322442288457111a0d5c4454067824a019c07483a712ea0eac4c543a787920bec178849d0cbe199c2f6862d07e207cc1d343f185f607cc24e865f0bda3abc17d8ee5008e197449082e10d1e3c841038284879325c419dccd3020f19747aa40e9910a094c4464067824a1064074810712ea0bec170868f093a3abc772865d0cbe011c2f68b171e420414011808b1762019c1424107867612743338d3f0cbe17b432e8b211d5e0bec77280471762041c1708b171e42188c08280230116019a19dc35705e2310c20c872d12de33a41848d3f1a463b9432e865f12ba011c2f6863b056e184c19d83c5123214ec64b8221163225b462c80990036049c1ed896a878b0b947a6809b000305c4011800081d3310c442889105e20d5c44582fd1a7e33a46b98bb11106197c2bc854704aa0adc09f85ed054e2c5c086885f0e12391c25981c1038615b400780e90406004a1dec45112e10eae17d81f2874f238458b81d3058606840868c2312c9019e28b8066872f21c400c8c5706090e0e1e58d0a841f205c68f8918824b049420383831b1607444ae820f12e2114469f420f83a2257463786990ca2083c233875b12d50e0e20381251b16205c1c1896d072e0064124845109350e5e40b8d2b12310e0e6c5838312ea0ba440b8d2b123213ac7aa86a30cbe25bc2f68b2b023e2b2c6078c9f013215a4290867311b90e0e40b833d12de115c6978d3f123225745ac831304aa0adc05d8d6d0ae215b427e86608677205c00c8d2f1231035e03780d702010cd66e18ede834f069c479433388a23bfa198c57d0cd50c86638893686171cfc53241fd965617b41748acb147e16bc04c810d0a420f120cbc0b30a7a3c740cb412583fa1a240e882fd060a04e41078125089601dc08d8163055a1a3a182c58d0dd6))))) (q (q (q (ReplayFast.packedGroup 6 0x127432f85ed1a9a0bf40f988b884170bc415b81350e1215b412a8e47062204fc11485fa83730b9424e865f0bda35347198896816b00c417882f91bfa15b40a48201004a06e412a82b70622072405a41b98b7e0bf434781b91dd5081e2df86c503eb16fc24e865f0bda353445185391e1e0bc412a82b7062204d43848e470ada17ec0a481c91ee20a8a05ac6e90545019e1038067009e082c17281f505e216fc7b2844b05f607cc30e8b151cd6048c061822308520a1c16680b513490a1e17d8d4d07563602111c0410cd20c7a105c61100cd081e033845705f60b9424e8eaf17623b9432e865f0e42011c2f6840d07060f12033c04f00ce16fc1058eb7040e20dc02083211b4e04ba103c5bf04163adc18481f31392310c10386011381082e1848d731dca34fc2bc8123078e264a033c04f08ae019a103c5390852025c06c8295001d019e18485bf093a35cc772865d0af2048c59083c7066210646378066816b020415b813502d1019e24e865f0bda0b946918ee5008e10341e2404f8062013c033887b006202d2033c067009e10541748cef0d4624da088c2fb05d212747578ee50cbe17b4595840d02e205cc1f885ad0b5e044404584cd07de1b742e7867107360e64292416f99de13f2033c04f19de24f417d8f2f04163abc77282230186048c15682af11b239e4498404f809e1054677804f00ce00c40b7404f85ca019c027803119de22ac24e86bb06560bf432e865f0af217b44378f4d092e081c44f82870c3d019e027806705ca0a8624e826f8cbe17b45958d9d0b5d019e0278cef03ea019c4e641f5893a197c2f68f4d05ca197459382fb1d5e1a3c58a8207008e2c84659828480cf33bc24e865f0bda19745908b270f260c2469f8e6f1cd632cc033404f809e00c4761804f0062115c6778415114903765f78c91080e35f2050cd7d1cde0d8c2bc84b8809f013c67786a108ae116c17389df1b4e243a027c2e50e82115c677804f082a270475b8ed90102310c05085f90bfe2cac34c859281431dec7378e6b07e2030c2f580fd164205646378363038e04ba027c0a101ba1874010844b0142210402782c3010a05aa0e7c3f11cdd028607680a104de03b40fa8d2b08a20aec078830d039e0b1a137c0ed0062028469580e8814334bc05041cf83761b1a09bc6bf04ed0286050849d0cbe2cac02086691a7e09bc1fd40b5816a2202050c031093a197c2f68b2b014234bc64088808143347c43d40418082013c17880a1026e0d5c27c4137839e04dc0188041009e0a8438382f101421cbc22b8611106d0a8602785bf026e010402782f101420a8416c84191a7e0c7e412882b0d5a000216cc49d0cba2c9c11e8d930fe50a8609b8041009e0bc4050803107c504de02785bf026e0a84020804f05e2028437e8f65025d0aee7b284fc854304dc01882a0826f04dc0e7c5bf009d04de09b8041009e0bc40508f65039d04de020804f05e202846978031063d028612a82b705b1013e1a0811f014204dc02783a701e233bc3aa82bb08be20d21d3c451026d0d0602780a119de0372027cd2b03ea047c09b80a1009e33bc225845101e238d42a1404f83ea0284018887511020b040278db2858f1bf40fe427f88ae0e9a0fec457125507d61e78137014200c467786c4826f04dc050803103ea09fc677849d0cbe2cac2f683eb107a1abc28d8c0f051215a418081fd056e209213fc7ed0fb61f843a082c10fca2f1c109cb2b19ba07f20fac1370142010406e82eb0582127432f85ed03ea204c24d810d1cae095413f41f58bda11dc04c8b2b05d228fc64f810d0a42084c0fa83f707820b1a0facc81101904de09b80a1006233bc0fa431f9a7e21ca027c5ed16562b2c607804f0ad207f20fac31f03ea34bc24e865f165617b41f58715051236dc6078301126a15a477182b703f90c7e6978874826f028409b81f505820c7a16cc1351cad07d6697893c826f04dc24e865f1656028402081f506820b04175849d0cbe329c16c82830602348c061830d1c810d0618682c1093a197c595865d1a5e12c4137cc81125507d66978c81126d04de0188d2f10b9028618b826f089602840fa8745023e38d409b42df8ad2379a137c0a1093a197c2f68b2b100209bc3f740a19eca0c5c254404f8142027c43c4041809e0b041a084e106ae010416f8717098e013c16082b7068213841ab804105be1bf409742df809e0b0402082b7039f34fc7714041898e0d042708357009e0ab417d84a1089615c40e782df00820c622b8cf65098d150e37e892489e70b842174041885e18a409185ed00820592270c04f058206b2263c04f058212a60188ed28683013c1608031049211441608249056e0ab425484a106823b8a254c2c11da5128617d868e86830c040948ee4825f115c4c9404f809e05b418f82f1026a04ba18fc4991cca1712097c49f0cba2c842798d2b025d0a8622b8868842730c4270827c826f1fcc3fa8643100104d612a8ce30b0a1afa097cc6f1199013e2258e65009e06b4178852708ce11842508dfd0ad20a82027ce650062095467181ad05e2161435f84c71c8e15b40a483110bf6072402740dd842620f2018c03101b703743738135025e12fc06d831500ee01fc25440dd8062036c0804031862a0d0412a813701760adc6718a7d039234d459b8d3908fa037435f81630216) (q (ReplayFast.packedGroup 6 0x84032875b0cbe17b431d80f908b600841d0875b0cba2c845938d3f01f62cc41b1830919a22e6c12886c90eca26cc00082e708c20e2a07dc75b0cba2c8432f802101f6385445540fb99b63cec20a88c70af21b4411340f98a7613ec00380991e4239b475b8d3f13260f6c4c840e9893e3aec32f80c30c761cac07e40cd824e17a2065c46d0c2d02ce29e8143016603045d5818101fe040c1cf8ca2818314f40598c48816b3b8458c40a3856e04d204dc48b021d025e22580c0811712fc0e8403f810211b419c803f071e1cf41ca404f80fe34447558035806a05b2023c0810a921ed2020ccd113a100a6014818b03ee067a011c583004500fe040833908be0e3c1aa811c80630af468440259a7a0922011c097077a03640ac8cdf001d008603280250082008c10781b9056e00fc0238021006221bc3a088670426197c7aa849d0896116c1594023808e008c1708021006238cc027403f808e008c0108031007d011e0188021004600942e98357008e0b8405a84511c66226a023c87d1d7221cc22886f28083022c0da8022807f10544404023804200940188cef10ea0b9401188ab0e82228c01f88a704de3d5201fc48b1156047c23083df08be0332011ccef06ae229c22881f4804303a417d802500420fac1708023008e06e40658021008e06e412a82b719c60c4401285d3007e03a408f809b1bce15d42b7814905a23b2c17d8ee50082048c03b86da8137011c15b844b0acd011e011803f01d20b8417d8021004a0fac04d80a3008e032e32d820b0c3608042258288808f0fac09480470c4e1b4c08c40a3804a0084074803f0046026c17082fb023e15cc736833d01460bec24e868f1dca1aec32f828d0bda3534475409b85c20bec1f581a50136196c30d8b2705122c5422580ca813701fc08f80410896041c0918b150bf22c9c2f6865d1e42353404c809b17223d5477e409b9356132c4f24041893a3abc32f80c30bda03ec7904023807e03a401280210046174c15b81b9040d008e01f80e905c20bec01283eb0136008c1038041055a044478284f30896189c10081be804703a417082fb0042009408f85731cda0cf401180a38896379c20982ad0a7e03e204dc03f01d20b8417d8021004a0fac03f81a501f201040888171148101060968958807f03a41708021004a0fac2308c4306ae083c020803f0446011e17d81290c4e18a459385ed162a05f458b8f211a9a030c02381050132028c04d811301fa178403b806f0b8e003c04b87b88253074c478403f86ae310c23082e105f601fc08380f9024604f458a85f9164e17b432d8f211a9a026407e80d5007e0abc4d54041804a0d5c23080e905c20bec01083eb00822c54091810704fe009407483570c2224c2083c07f0a6903a60128cef01d2083c08381290e8205a424e844b04520cca0b4c0250ba633bc797826e825333bc2e982b70d82069a083c02501d233bc107818e81d333bc012812901d205a40d4874103e608bc083849c845f03a4172826e83e70b9422582a082d333bc19e849f0cba197c59085ed1a9a14a44e14129825205a401241718d061a2c59385d903e505a6230849f08aa1972094c025004233bc161807f0372093c0b481a503521d04094849d0896041e19983f31322041c4e141298e820b9467783eb0cba197c59385ed165605cc0b885ad0b5e0264051809b0ad214840948e39060208bc4c841a993a2041c4cc41a5837201fc16182f11cda35ec2ab855b0a66163416a82d1034905a6012802119de0b0c03f81b9049e047c230835702d2048c0d4830902f62c9c32d41a993320c040bd8ee50bf206a42f6845f1a9a271a127c11f124a03a4230816902463002103c2e105f6047c1f5824f093a112c6f38569050a16b410082070d050a167aa8958849f0b8432e865f164e17b458a824f11b109fe100824f85f606fc2da422987e63d544e1412982fa05ec0238105022617842e3874902521e0a111c20104170bec32d8207837e1b32100c11f0bda17d4314868d1e0a2e2415682de83fb189c31485ed037d07ce0bd81bf964e05f430d83f083730b0c12a81bb0b06338c752800f01aa36320d3cf5513a105be4e88129133103a6492810712710106593862705c216d40e989308043022c0da849f0082022c32e8b27004203c46c9816f01d2114477140e980820b0c012811f01d105be1618e7c804319745938041004a1184161811f0042059a074c30d05d62c845938e8f06c606fc074412d820e24c2074c1a70ade1b2a045c02506ae174c27c4067913e31cc463404f882a227a012c02500ce00c402785bf10ea0bf40748d3f03e621cc105887c80cf0094033808b08a214ba045c02500ce09fc02782f11886022c12a82b719c604d42c2813f0a6e003a045c02500ce07f4308802502de019e012804f00471274333862d0cbe17b432e8b270b7e04b40c782fb05c23abc58a8b171e423c141938047020a008c04581f300cd063e19d8938825b1274333862d0cbe17b432e8b270b7e10641058f4505f60b847578b15162e3c847828327008e0414011808b00cf04b42f385c9031e0a12012c03100ce013c10380b5089600c41038f0b18860bf41268707004a3acc6a68d810bd62c84302402585e214e417c848f1bfa10a42b680d902920564100855d07860094278824e816b00c405a81b90416) (ReplayFast.packedGroup 6 0x58c08681ad000e033a05dc109004b00940f9817f041602ec17d82e1032205fc01281f3041618441148669034506466aa822682ff05fc62b822882ff00940f98283045e01341748253039e31ba012c17f1b16082c17080bb051a15f4012417f9b16082c17080bb0639041e2328164813f07447188206809b042402685c5009a067c100809f038e33bc6c5821303360b940c8409f85da15fc6778b1b1b16084c16b819b0a9a35f464b80d10d2e083c2eb83d2809b16fc0008229041602ec129861103e605fc0e481071b92068c2c682f10586027c5558e6d042207f4515804d0b9a02f204fc0010ab616c429c8ad3017a027c2c8417f8a760004105822904a602ec17b861103e605fc76d81a282ff000479481fd0a7615a41328c7b0e4a1164128874702fd013610582290c2201340f9823d1b92091c113431d8416094c14642ff8afa1bba17cc4af1ed10b9e23784c5010200d4080420989120002053ce0f181d027e04f80a704110b7e102809f107d0b1628482c485b315fc103425184a2068a04ec09d1de20ddc1b68ae4859b11e461d42c79982010a15dcc110e3e0d22159c58d00f22a82152c47b0d210a8e38d8cfa8543121c2268ccc852b1a0c3458b270bb2367c68b8f208257113c1ec84ba809b0bf4659869516fa341422783d90afa109c02685d50d2619141fe8c7b07f21694157812b09ce0d9c2f2428d85fa33f2144c57902210a1e69d82438072040a0b8c3eb08fa10440b88cdc838715ac33d4135826a331201ac0f7006906a60518c2282eb060c0d081750f6202a41218648834f02ec00081a90372069a0d4c0bb097e0c4415681b904aa043c4fd81dd0cb606a205dc28701760abc084822881770a1c08481a3055a02ec0f986690802089a05dc255017634f46b68a2f0386089c12384ed19560722143c1090415073e3498699192217b459585ff1902073a142c4b717e109fe78a8ed680230e24019834880030004008426f80021ca2129c0010e6109460008db0849f00046f4422f80021b0a114c001105d089e00088208447000449142198002223a109c0011319083e00089e68417000441d420980022132103c0011341080600089b483fb000442941fb800223020fbc001116507d6000889c83e700043f541d1800226f20e4c0011021071e000895a837f000443f41b5800225320d6c00111c506a600088d6834f000448a41a58002242a0d1c0010ffd067e000885a833b00044c0419b800223220c7c00113c5062e00089d882ff0004422416f800225ea06ec0011289035618482b10d2617e46be817b0af21bea056c08d01ee3a12020c00113a605bc020846513a1010600089d3008222ac635897502de112c05689bf0afa392434a869716fa175c1ee4041808200044e3816f13a611ac06e4041815a26fc1a7816f089603545be8695008105be0b789d1015a26fc1a784530afa2b8c6478afe82df02b44df816f139a116454b416f80022fac4e9412188c6124c66640ad8002274c090866f0e3e02b445541218002274c2438485138e2734090818f13a1048600089d308c6020408187b5031600d206ec18f13990356000857d13a6109c1ec846b139902b64e8830901ba000405689cd13a6193c040846f1a0a1064091816f056e05aa056c00113a617fc184841908d22f9423f80810afa02b44ba8121138e36b419c855b0dfe10ca056c0810f6a030c06c80d5015a05fa090c3090732153409085ba831f13a4455800113a612540cc89cd19262664635897505fe108a020c00113a6121c67d804083170b0c47e418383420bbc5a782a5184506061678c32827b015c1af410980020422006c175027a07e40fd800d1d8e003a0bac2ef05863a2c31984b30a1209640c941698b1e03ca0a6c0e71781050e0008208827b180c7038b4e825f334c32d41218d261a5c34c85cf0bae17fc090412d80ba3072022c41b008a2a82094c2fb05c20ae40fe842e824f33ac6454121833a153406883d4822715f42874111822213045648acd0b362c3a088c5690c5e2b2458585a1159d025e0c180971e561c12083c1070002393a087c00110d9041e000883b1022091c41040fd9b2a004a07dc96b098626da07cc4950d6103a62b285510b1101960dd8e7a80432d1c2d64019936200060108065000207e400c80e901f20bbc6cc40e980ca33bc07480fb01fa094c28a889281fb00840ee806481f70cec07440f98b1a0fd4074c021000213aa06ec699196503360a687b4800f2cac2f682e9193e05d42908099186900060328cef0932171407c802100ca07e410c80dd0002020427d819b000e026462c831d01d2033476c8d3e819b310c06640e99322264c0978309073203a461283ed024103760328cef004201941d080dd01f622ac17780fd112631bc5b6869281fb0e840d1886281f7008403283a101ba001c79486c51e1d03760d6802100ca0e84000800705fa13ec06e85f281f33ca401040dd8e8e3baa056c123019500060328cef0002019407d80fd00420e8407c81070c2231bc2bf876d137e02b417480dc820f268c20a898e81fb00841d080f90622068c6da81c9038e317a07dc001004201941d084fb000e02645b480fb0afe35c207dc31d131d03e6450841511690006010806503f20e8400082ed1eb216fc186875b0cba197c5b68e8f044d000601080650182))) (q (ReplayFast.packedGroup 6 0x1b40e880a90b7a26fc010848500d6016c04c8acb0bd604cc5ee88a080b7013c036802100b6010c0e8405b80da013c0e885bd137e01ac41985211b9e17f4499853d136d0086036804f03a211ac054400d801a15a4027806d03a202a4242806b106626dc6b28db7073217c42fa84750c7a0f5c6658bbe801b013c036800d013626fa006c0a7009e01b40e880a9001a016c4dd400d80da0ba402781d100421d0c0068c931141029e027806d00d620cc6b280a6815301b402780c103a202a408a88a0818301b402780a9114201ac41981d1192603046e480fa815301b402789b900d620cc04d89bf0ad632046f6868312662c9c5908df518de049c4b5406b81a601ac05440d380d60034027806d03a216f460889bf137232f4640406b809e01b40e8806b1142026c4df80d3137603544dc8cd7021a119471a40d3809e01b40e8806b013626fc45082e906122d9c4dc848508d6047c0b881988137013c03685bd03a101ae027806d03a2125463583131a7a0a5c0c3818516ee16f44dd80d3024605040a3806d009e26fc659854b0d2626e45958c9f0a4201ac04d8933085626da050c30117f5027e00080ba80db01b42e1804d013e0b646c581f7017602a43a08c910316030c62183bc813f001c06e406d8b8601b42df818e80db078c6c581f680b7124c087404f825201b402782fd025e016c40482f30b6d016e0978e13029604bc094813700da2d2c17e809f062e092c2db828d049a1a4c156891b0bda2cac02d8c9f181e234405080990a4215a41e08f1101f1052e036824d10ed04be097814b0af204a409b806d16960bf404f8317049a21dc0638b5117f639642fc893f0a8e17b4595848700b6327c60780990a4215a41e184f71bb21574468839d058904be0a58579025201b402782fd013e0c5c40487e3048e206432d812f05222c9c5908249001a39ac73785b90926030c1e581230a8e091430c8b9b1d51052e0b7804f00da2024123814b103105be036824d0496246c0a5c315013e12540278317030a15fc2be800d02960922094c13700da013c423824d128d01b60368137025205bc45a824b12fa1844093416f826e04a4036824b12fa241c18a8194825304a4321800c82530464036824b03ba237a08cc2b504f101b608c800d055e013c09b884705fa0ae47a1806d0c4e02642908b211892322c40c4119809e04dc4238317056e09e40ee85de819f15f4124404f813e04dc08c8129009e11ac0678eab018639ac64885f90afa2cac4f08d6913b9013e04f8137023204a40b784a701520bf417082b7009e241c067811f02e105be04f80a9090a033c15b804e8253027c2498cfb08ca11e46c181288233027c17e811919f611946088479002e22d44578b5319ae0ab4157810d1abe003208cc119013e0bf40548c93116a22c4432842b057a05d443b4119813e04640b780a9192622d44588865065a3aac68882bd115e11ac01a416f99f6119423c8487002e22b208cc09f0232124c67d8465182211e42438d8313b6137c4ea4119815204644eb89030596008c4a1824712f1046617e8cb30afa1a6464885ff018605ec755812311fe033c08c83bc826f16f404f41298bd6189c09b4115992602a204fc26f022a00341578001062e063c171809e822b000418b818f011607dc17d811502de069c5a98128822b045412380dc822b00040c7817d02de0e840fb82ef03ba045412781b082fb000418b818f05c605f400682af013d05f6000818f056e0bbc0458255194e07dc2fc8bba826f184458b82b9001a04341568d5e82670c245938b211cde16dc66881230af21514124412783ba0032050c0ed1c4a3c840c58099014216f471280ed026618a4316869b13b62cac0938d6913a904ce4ed82fd05c20c6415680a511fd049e4ed818b05fa0c5c1588cb30491033e4838901065a240a050c2df1aa501962188f4e801b01944c7800d019e2252006c065131e02844d1800d040e31ac4af82e301523044093899c801b00344c780658b86081a006c00d0266019444a4133801a0304103410f88ba3332060c49507a202a2006c8271336093449380c1112a23a40068d370151033e10380c11336121c67d80a881830b8417e8bfb104e081c05089a301520a5406a8c81133902862de820680cb10044af8065104e081c06089270b7a268c200895f040e04bc32d899f164e2c8423280a080cb10044af820705fa366c2fc824d124e16f470a89a280bf0b0c0ef80cf02aa040c032813300be040414e850502b2006c62e810f00023462087c493059a0a7a067c065053a04dc032815503be00940878edf019e1af209bc493059a0b0c14f410f804a3b7c5308039012e09ba067c08d019d03461a38f670689033e08080f30049019633e81df02aa0e4c032829d01533294307406583be055404e401986220192003c0bb05da3d641608b1b05aa0bd4067806f009a001c0c080a900361afc621827b003215a46424007819e01bc58d82d505820bb400380a9042e04da003c55b0a422c6c16b80cf05da3d640268cef05ea0b546c582c1043603fc087810d02ba09d4003869301a20a246be410f818609ec2b485ab0d062c9c590817d01a3322c10c40cf819e0afc58d82d705da325c17a8d8b19de06b408781a50a9a03441cc8640819f2c6c7ac804d1b1633bc160855b03020b2408080a90caa) (q (ReplayFast.packedGroup 6 0x34dc16b8ee11ca21c9a0cfc1090b86067c2328b78839316341828aa104960cc20e1c419032906e60cf8108836b04242e18109062a34d40cfcc93032b03b4293409b8b1a026c5504191892612320c2c4ab06b904a604280b2824b000c1a4411382c2055c13f40db8cf21a7408040a781b62524053862902262cac6b4894e814f029c0da82e11c1a24a409488d3192619a443c41138b7a06d206dc137036a11ac08f80a7101606d42988e331252324c71a887901e2034e2968cda814f029c48e80db01a624a206dc1b5055e18442bf887901f218244a78949065a070c147894a81a706d4649840110f1029e06d80a710f2034c49482b705c20b72069c0db0c2221e2053c2af125206e446940a5855a32343494083986230646ae8b8680e321a40fd85c3114a01c444580a5024901c60fd8071014a21ec06988b7090e008c0418cfb113216341ad88bf0afe0abc06c82c31579020e0fd80830a2211bc02d84871a2233ec03880a681a703e410280d2814b07ec2de88c3014a1a346078c9f0ad214840898f43013238dc4344113855a35ac43440a58c5a17d415c8acb055a0264052886881a3044c068883682270094249823d092a1f845b38137008103460128493047a12543f0846b021601046688b6501a1042e2de802481a3009423e8c0f0ad2047c149401598360a4c27a8014816702cc2e18190816706440b0815b030a07240598493199a0342059c185016605540b082b7032902ce0e48033030a042c089819102aa05840ad806f054a0b340d68ed701660564191819f1d6107260c2810b022606440aa816102b630f40e480f903460ab433c81cf050a072c4528555117d07260c2819102aa058415b81c919f606520e4c161056e06140c8815502e206561248679008b163402241858216044c0c8815502c2056c15680810b7a0b3476b8225039206540ff8c1b056e074c2438185039615a4632826104d22a840a382db066202a417a8703080a22f20e9c08103220adc38f8526839305840c8808102aa0e040d881c904910656040811302163b020c2c8a503a62262085c19102aa05840ad82ad092a324c340810b030a16f417a8315032a38043378be508f2149c5f381b118ca072c47b81d5130e190c4b141d585c20c643138b21049631bc41541cb94a6072a0e9c2f705c2074c3148b2b0e221c0c1cb88bc819f033c55041cf839e2a4c551816f1515062e543818b152d07260e4804481a300cc06841cf839e07460bf818b1509073e54881751511044e08981b283930adc2c641b3856e0aca089c113032205540b081a282e311e438d8c631ccd044e0c8816102b602040d9824902e20ab408941718b7a0924386804116ce0ba41848837090a05c45f241c7855a15520d9c19102aa05840d9871f0e3615e470941b382b605840aa8191010206cc24982ad0e3e16f423c871b0af2143c41b80411b06137a0dbc50f0fe906ce2428d470363124c1c082cd088106b601981a7068906a65758adf02de2bf20d3c485196d06960ba8ade8347124c16683cd028d067e2c081b283370b1c150419582b605840aa8191021612540c283151ca21a02085c495030a0b54340807706f60b3408541918582027e04f85c4801b0dcc006418f86ea00320c5c3710019061e229800c83070dbc006418186da00320bfc36b001905f61b4800c82eb0d9c006416f86ca00320a5c3510019051e23282a282570bf40954145856e06a20a0c2c3030504a60948ed0826b0adc09a4041808220f209bc5bd013d004626b801082670ba41f8412f82ae1aaa064c67918aa025a063c431004101160228a5e812b031c064885e80c700342298f568013002409784ff084a018c0808024801300f43858133047200242ae406389ca00f403184ff06c2009e5f082ba801313fc21c800918b20edc0998231046a04bc01e84ff0282009c23e809504ae098c67b4133801231640978c3703ae2e6c5c68137026605141d88625086a30a4004814501ce147c61b85d1173505162728c37173604bc0048c59026e04cc1be84ff08722e3427f814509ee330c1e18443073a11220a2c063011a07540754133890e0ee40994137971a13fc09b8145087104de01e800918b204bc5cd8c3709fe018c007808d026e0a6c21c8141886e10ec14c4137890e04ce2e88024801304bc01e84ff084a04dc0a084030296051c004409580c6003c2c08095004a04cc241414b89fe018c09b814108062e6c0978425041a051e0468095090604cc0818024828330dc0eb84ff084a2e6c1be816c826f2e6c1be8c3703ae13fc212840902d904be27f84251dbe03b401e84ff00c61394097808d001e04dc6e181410766172c1b0414187ce0fa4096864a826f03b45ed413389fe018c2498360825f13fc21280f28253093478c412784560c1208ac41f0019043e04a80fe821b0e3c062c0c5001903ee53b800c81f316f40004097812e0e5400640dd8412122405d40d9869e003204ec09d06b5034e461874110f5030604087b508de131406c80c11a76147c01c8ec50ab903062ac8c1d00b502a62be823c814f19f460e836106b6027411f8507077603dc1ca409d983a38441b0409b8662093417f4027845a009a036c7fb10020cb43fa406b836e087a02dc393013a0032027cf791b8a00861c8874b001b013c03681d10b7a26fc010800d009e) (ReplayFast.packedGroup 6 0x20c3cbe1000105f65c3800082f7124c0004173894600020b8c46b000105a6232800082a71214000414388de000209ac495000104262e18000813f129c000408b894a000202cc4870001013654b8001009a33340408001033202b402aca8f02de2a1a026cb85000233340408199015a0282012cae1141e063c58240078306283a000c001013e0134045800703ea31bc34985ed1596026401281350002001c04581f50afe08642a68054804b022c01281be80ab2a845cc8a9c804b17b45958652800f000404f82eb009a04240128055000e0b0467781431636310c16a8ca70d2617e46788e6b0a8e030c7558101077a36bc0a98a7500b1054e200819c829b052c789408b8116050c6c2809e829700cc121414189ba0d2a099c0171a9a035208cc13f012a119c2de8119054e1574326859c823304fc1538587012a119c08c8553095a2e2c2ce411989260f7c242851d0aa5042e15e80b2817706dc3ec4095812a000605d800118ae171204ac09519f5035606a87e50d6e0464427810b105231bc34986990bda2cac2ff8c81147604cc737410b8216315c41a4119821620d42e080248217009408585bd109d042e06a87e50c2220a43fc866902323b4206ac0d5028220d206ac02505c2324c7198828802f050440382e1002e203401280d50fb61844402810b100616f44098d7f1905042e06a87db0cd21fba06ac025192638cc4024017804a16f4085823d004a0f7c2428465102603543ed866f002d05062e180248217009408585c3100d042e085881302961f6c0a086431009052e66d86990bfe1a4c2f6810b10260cb417e857d0d4a05ec0998c908283324c012413585da07e4732830d04be2e92045c08b017500360068ade81fb03f4505413193fa2ac40be8ab281fb03f456e400d941a003457e40a7814e24d2082c2d3059e39041208b8f026103a6074804081fb05f457440f599ce0b0c66786be81df2bac506817d15bd03a629188ce81cb398c13e84b70a2502e6207811d035900ae26884d315b5007e534801f00562802017c02f13e502d62788280815b316c2078102812b0254232813f056e05c40b540a183162a6204acc5701ba171202cc2130e82088a02ac001004901465608ab902ea2aea025ca8f150e05d454c4031832603f2014c04b01da3b4c17d8ead0052176c2bc852d19661b44124402980aa02e40848029006216342498051009603b407240518b1a014402c805d09220c6a02ac05501da012c04a8ec1193602e202ac031017204242c68121006203cc03a81090b7a03b403e8055015a2ffc17a80990096028405a8420817306540848493017200a407982cd016610fc5c28ac4817302e402580ed00b203965eb80548173042407681c3028e0922035c8f70ad623f202ac04b021202e4076805501ca01ac76980e9075a233a074c24d0c222332035c53d00d62dc2072c04b01da053202ac04b00aa0bf405a833710c102d617080b51c6623aa05ac2e117f50156084804b017216f40504031816a015402580ed006102d602a8ede8143218c47e88e711ea0ba40504055809603b402a870f01da01540258ea70169037e2ad8096816b015402580ed0052037c5eb80e7158607e402c853d0169037e0168e0080ab042405c8029009603b407980b3005a021c02a805700a6037c04a80e501d2061c12440e989260f92072c30b1edd037e526805701be014c0768a33149605bc20e8a490492064400840df949a293c0bf8a4a818f12dc08840b98b860422014c0ed005211bc05d409b8afa1502014c1090b8600a2032cae115da05f450740298052026a017ca99031e2a1a014c10908ca11ac0178029057a01940848029005e142415e80ed08ca012c05c80c70032125c0dd815309da07a4365833513dd031e0768edf1ca603ca05cc0ed179e07740a081c102d1026e0848465032901960f781f10cb2031a017c10908ca0194076810908ca00bc014804b1dbe03cc72a8ac305de065409a80e680cb0adc0ca402f81da02ec0768465049211ac014804b005e3ab40ca8255056e338c03284b717e213b41af8aa101b229e42cc8a9281133a9c077406584aa0adc67180ed05e216140518c6101e900be232846b005216f425b8195056e0bbc12a806517e20d64010402981da05740ab81610052042423584650112026c5f984b717e202e401780871c022f0438c80df090e14f46178b110aa5037e0ee8194817303b4756819509da0f1a04dc0ed04fa1b2c13381d901360b3c177823a813733140ca40898b7a0422018cb55178100a60848157006229745e080ed08ca0924235807b00e605840ae804b06b616f404d840f01720224547814b14aa2a1c082817500522a640f28a6881372f0404d80ed04921b8c06f8e790c19037e29e81c917ea039434284ab095a154c138409b813203b405b808f013627bc75f83091e5e374c0b940ad83fe07e405b40318096055c0b084651ab2065400cc019006203a46bc404b836a0424649819f009611940ab860b0391012e08485c3037204240cf8d3700a206d40768e510346021c24a8ccd015a34d416b82cf1b0a3ab4110855b192604e40a38b990362037c02541a38212067c09c80850345067e0cf81d30586072a0e9c19f0212324c24a81b508ca387c18781c8839704246498495036a03b466685c31d5a07241778d350272)))) (q (q (ReplayFast.packedGroup 6 0x2a1a05ac137021205a41248171096e0972059c3e10ac206e2015c9ff1576060c5604007800e2c1200fca9b14d2007c07e802b0c0d028613d827d05de30b2035c3c100d5027e09e804a813704040108237000a1572048c169016d01d676b832280d305a40b8819506b612ac092404d870e103a003c00715d900d600a8a97009a040c034803513e60604547406982a6016462d404d814202d402a4035813e05ec06d402582d21622002c55b000a013401a817102ae3bbc0108c0d004a1a74080809a800b01340b9808b0ab604dc048807500d2012c01a817102c2057400280b30cb204f40f581a1096902ce0ae816100963ba413e400589b619d4223857705de158c13b81a1000a3452034c04d006a01d42a08091026e156c0848021016601a205bc2c3036502ce32c817102be07bc0368edf014f1c641ad4069806a156c2a08163056e16340344075806a036c0268171006a02442ab81370ab600840b0815d00fe01dc03a827d042a1c2413d858d04b201dc03f806f04fa348410a81931bd61c2428082d50e3a0b44751407582e204dc0b9808b09b615dc03a85628147036c0254091809a05c4777408f96060694575408795da2c140ba8ae080eb0ed40878d1480d315f4012404d809a156c050404d8e9e156c02d8097006e3bba024c67708e2040201bc18b05560322008cf13002200ec0b6401782f6027c0da838d030e06ac21f400182f605a40cf80170002021403d8169068e0d140c28118802f00040b4808500170034050400182f605a402680b3006e002c0348503000233cc0248016800305a4281838d06a605ec04f80dd031602cc0b48ac50b3a10f45c58c0502ce138c139800102d202cc0b381bd0146390a034ca99001b0424006404982ce10f4562400184b60514000400b806e05a4029805700ea025400581ce806f062c024817b02d2013401b80b314f10126008817b02d2013401b8a930b4605ec0b4804d006e0044577819f0752167c57840378066015c1c08086803b02dc05e80910375002e22284ef02f60c6a002c0050016021a00bc1d1038500360b4819101ba05ec006819f002e0e141bf8355188600d4288855900261afc0078e3502ca05b400e8417027210f41568049013200dc04780ed02f2029c4fc8a7300d22aa2053cf4301d1023e07180f3047e2a8411584c88093040c76f8b6301a9004e0b48559001a142c0bd819f002e0e141bf84f1006a02041018013011e02e40b2843d031209b4024408f802e13c4006850b006a05a42ac820300260e14040817b033e0dfc0b6816b087a062413a8049811e01aa006c01709e205a40068513058601245c2801680d7087c053400d802e05a40bd850d001a02cc02b8e63009a33ca006c01709e202540d580df055a05a426a84d7001a143426c8137031600d40a3855902a2322476e8eed1b821bb475681030132071403540df82d201265cf816a802f062c01a816902f606d40c8843f01ba016436b804900223164013814b00723b2476f8016809305ec0b481b5087e037c0d5818b02f605a40da843f0322037436b84ef01fe037c01a858b0aca0124289838f016609f413d82ef181101261618d91009103fe0b4817b023606d4220814f021a009e26b802681bf05a409f81b5038100260f7800903e100d62ad8191031600d407f8169012e056c0a781470c9a05a42ce40358ab600d40b4818b01be049c3268ac4806b037c093816902ce064402c818b0282156c09a838d006a070c2d081a8826b10f40884127832201640c5814102d202cc09481e70141037e0b48191031605940b68139027e0ab406f851f174e052c16182c11dbe045e5a080ba81bf05a406f40ff80762e9a05cc2b702be06d40a8817b08820d5435f826b0236056c0a3819f0356009c04b855b0102023c76f8093843e005e2058016811f02f40478b18810313140468100806b03fc55f4015839600542a3807f0166024c01a804d010201dc03780b9182e3c4c08b83bf047e05ec09340ff957205bc55d405580aa2a5a05cca97009a05ec037808106b6015200ac0150ab22a7200ac06f010201340bd835b01fe01340bd8081002a01dc037835b00960d2417c807f01662cd408840158126013423e808100ee05fc09a854f010201bc026817b06b6155c23f847d017204740dd833f002a1fdc0a4417f809a05ec03f80b317f22e3c5624135815604d2049c081009a01dc04981cb08fa156c6618135823e069a07fcb0115f605fc5744093810201dc0cd80ad00de01340bd835b009604240408077033602b407f8135012601fc2ad8b3b1882029e2058b63014d04d607f806f0102013409a847d00fe02cc03b80eb01f2072c2ad8cc303921afc62480e51cc630220e5c04d00de02040bd835b022902e605c804a839304740d340c78552031c1af40e981d223d20e1cad715c605d457b411983860f7c0a781a68003046400040b981720002083c1070001005600a800083873d7c0004083810600020e0ce670001069e0d38000837f306c00040c181820002090c121000106ee60c800083730a4c000419b833600020dbc2e70001051e0a38000804f009c00041b5859a00020d8c2a5000106b636f80008333066400041a38cde00020cfcccd000106763048000825f04bc0004043808600020cacd5b0001064667d8000831f324c000418b9822) (q (ReplayFast.packedGroup 5 0x156c5d5400d806a05b40198df8800f00140038115002600b40068f13000e0152006c001001a000401a83f50a81004e003805b006a0004062854100723c4c031800d823e02cc1bc40078002001c01a8f3d06b5001e0008007182631546174007806a029a000c17b02d2067c0008095000e062c1a181ab000e00040c58325175a05a42cb400b858607c2003c00102d2002a000c14303160484003800102da05ac009843d001a025c01d8f410221004e02d838f0076009a000c143036a042403e8001069a070409f86bd0026005a003c129000e02e408340078286017c090818b0252003404b8c5903da04840c581290286003404b805b087a001c5308f410b2d001e09481030242062c0a1813f001a025c02d843d02720ab408485971e82022408b4005800a001c09b802e800b001c002801b028605a40b8823305f21a14025817102d20be4342858d031e055c0b081430ab6300c277801901ce0f0403d8073025e1b8c00e400582e201340038143003e08cc02581690b1a05c40268143000a05840848157180607840f2825b0276087405e806a803f001c00dc10902d2033a003c0070042007c0a1813702e202b40b0806f02ba05a401180a304fa028461682570035008e03f814302e205a40114021803e050c002813702e202b4003816100ee01fc0ae81690042008e25b8285013d008613e86cb167606bc62082f901b601440438595011d007e003807f028605c40cb8137003e1aa403b815d02ae05840a1817104fa2cd40be8481073e01d200fc15d028605a406d807700fe01bc0ab816102e203dc05581590c7e3b5c089848107d20b3c0418105039a381413e80e50b1a0ca403c8086800f050c0b480db020600ac058814302e205a4010814d06920be400f8006804301240a1802b0202040c046816901de008400f806509de163460180250506063c01184bd0abe154c6ab855b01fa04c428b8a9a809302d4015c14302d205c4056809b0092013c01580ee809f15a40a18171015a026c0808103011a156c0278dc71db602fa027c14302d2012460180650b2a03ec15b80788057050c0b880ad0136040409b84d502e215dc25e83a3011605cc2b1401f828605a406d8171016a007c0778aeb141a05340c18b02803f05c40a1816901b6040c0cb83a50b2a007c0a680910055007e01080fb0ab2156c161804f003d00be0a18169005e03c406c8a8e805f050c0b4806918aa00ba05ac14302e205a409b84b706b213b405a82c3056e0a1403c8006816b05a40b88137096e13b40a18359074a02d40818329004203ec032828509aa15642ad857701fa007c54d855f03b604c4145818d099e) (ReplayFast.packedGroup 4 0x1a4c34a86990c762cac5be85ff085a3d4c23985ab075e22f2005c0030286005404080f50009001e008800700060424009800b00b2068c00687e1065a1f9a005c0130006001c2888143010a025c62c800a8027004400180070a22050c04280970212054c19c81a301aa004c3f082fd08561d1c3ed401382120044003800d801a0ba400185110286021404b80050002002415680a9051900460038005069a000c2888143010a025c09b810900820bf4659812b0d2621542f683390e8e04ca003c137100200440bb8007021214ac2f681330afa02ec1568c8c802304dc084806d033a1f62006c0d116ce066441b4007800e000c0a1813702120fcc0364007826e2002002c003028602141e44003801a001408480070002000c00880c500b6156c0218edf17460062008c0350492042c0aa80448007000462a86790002001400380970022010c1ad89ed0006059408f8cc0802300dc1ff400d801a005c008800118aa19e40044011800a045400b8013007a0042009c013000a001c2ad8edf003300d404940138026005e000800501920062009c033002100360008005036a04dc0068013002e059c0df8053003219dc0634019800a015200bc03519e6015c02a4013818a025c0b580610cad0036002800d0cfe00ec2ce8011800a06c40038011182a))) (q (q (ReplayFast.packedGroup 3 0x4084824900160aca003c0030286000400381b7001a0adc2c6800f03460044038844f1ead00460008003021203e40db800d056e1ed40618b2519a201c4033832d1e91003e0018143000e00543da800d036a1314040800100b203040088047015e1cec02e800f1dae001c006800300b206dc15b800101820334008c4c50286005404080d7050e0382006c003028606c40da84c5002a02043da8153007e1464006850b0a0e15640188153023e3bda006c1530006050c00a80810f6a00fc26281b5000206b428c8099018603e404b8f33065e0d3433e805d025a032c08e80eb013a048c2088b750a4215a417a857d1966) (ReplayFast.packedGroup 2 0x22942b58ded03ba21d2007c005001a000c084800b001204dc4558cb30dee1a4c68088a48013002c3868006800b04dc001800b0286003c0428511000a025c0e38008801f002c003800d021200a4007886f0afa336c17180a50519003e00580d3000d00360058001031e1832005c0030002042412481b7056e)) (q (ReplayFast.packedGroup 1 0x2a84007800d000604240058007000a002445184c3110a00042c68da710c5003e002800f0612003400181090016001c1838303110a224c09b88ab0dee) (ReplayFast.packedGroup 0 0xb0afa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22185 : (runProg 6 (evenMask 217) (s22185,get4 s22185 0) p22185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h40 h46 h60 h63 h64 h76 h78 h80 h88 h90 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u26 := (R u90 Z1307 90)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u125 := (R (R (R (R Z6320 u16 16) u40 40) u80 80) u104 104)
  have u24 := (R (R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80) u104 104)
  have good : Claims4 f s22185 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4797 u20 20),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),(R (R Z6840 u40 40) u104 104),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z2162 u46 46),Z3467⟩,⟨⟨(R u76 Z185 76),Z5220,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u90 Z1359 90),(R (R Z7439 u16 16) u80 80),(R u90 Z1359 90),(R u90 Z1359 90)⟩,(R u109 Z2322 109),Z3868⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z5375 u20 20),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1565 29),(R (R Z7804 u40 40) u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2626,(R Z4279 u20 20)⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5554,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,Z1848,(R u60 Z3009 60),Z4528⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4821,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1145 u88 88),(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2203,Z3591⟩,⟨⟨(R u14 Z262 14),Z5258,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1407,(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),Z1407,Z1407⟩,(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),Z3983⟩,⟨⟨(R u90 Z505 90),Z5425,(R u90 Z505 90),(R u90 Z505 90)⟩,(R u49 (R u1 Z1675 1) 49),Z2734,Z4347⟩,⟨⟨(R u90 Z920 90),Z5667,(R u90 Z920 90),(R u90 Z920 90)⟩,(R u109 Z1917 109),(R u60 Z3068 60),Z4564⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4861,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1198 u88 88),(R (R Z7076 u16 16) u80 80),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2237,Z3684⟩,⟨⟨(R Z299 u78 78),Z5293,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u90 (R u76 Z1451 76) 90),(R (R Z7706 u40 40) u104 104),(R u90 (R u76 Z1451 76) 90),(R u90 (R u76 Z1451 76) 90)⟩,(R u113 Z2517 113),Z4027⟩,⟨⟨Z550,Z5466,Z550,Z550⟩,Z1756,Z2778,Z4404⟩,⟨⟨Z970,Z5718,Z970,Z970⟩,(R Z1973 u104 104),(R u128 Z3306 128),Z4651⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5196 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1337 90),(R (R Z7305 u16 16) u80 80),(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u76 Z2272 76),Z3761⟩,⟨⟨Z347,(R Z5334 u20 20),Z347,Z347⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z7746 u40 40) u104 104),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2556 113),Z4216⟩,⟨⟨(R u76 Z611 76),Z5523,(R u76 Z611 76),(R u76 Z611 76)⟩,(R Z1817 u103 103),(R u113 Z2921 113),Z4495⟩,⟨⟨Z1025,Z5777,Z1025,Z1025⟩,(R u109 Z2115 109),Z3412,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4803,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1099 24),(R (R Z6858 u40 40) u104 104),(R u24 Z1099 24),(R u24 Z1099 24)⟩,Z2180,Z3495⟩,⟨⟨Z194,Z5226,Z194,Z194⟩,⟨Z1368,(R (R Z7446 u16 16) u80 80),Z1368,Z1368⟩,(R u109 Z2358 109),Z3876⟩,⟨⟨(R u65 Z434 65),(R Z5384 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z7820,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u120 Z2661 120),(R Z4296 u20 20)⟩,⟨⟨(R Z776 u77 77),Z5572,(R Z776 u77 77),(R Z776 u77 77)⟩,Z1860,(R (R Z3046 u124 124) u127 127),Z4532⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4840,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1154 24),Z6986,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R Z2212 u47 47),Z3615⟩,⟨⟨Z276,Z5263,Z276,Z276⟩,⟨Z1411,(R (R Z7479 u16 16) u80 80),Z1411,Z1411⟩,(R u49 Z2505 49),Z3992⟩,⟨⟨Z531,Z5445,Z531,Z531⟩,(R u113 (R u65 Z1701 65) 113),(R u120 Z2763 120),Z4364⟩,⟨⟨(R u90 Z926 90),Z5675,(R u90 Z926 90),(R u90 Z926 90)⟩,Z1943,Z3158,Z4583⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4869,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1204 24),(R (R Z7129 u40 40) u104 104),(R u24 Z1204 24),(R u24 Z1204 24)⟩,Z2241,Z3716⟩,⟨⟨(R u39 Z310 39),Z5305,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1469 29),Z7715,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2525 49),Z4042⟩,⟨⟨Z556,Z5474,Z556,Z556⟩,Z1762,(R u63 (R u39 Z2801 39) 63),Z4469⟩,⟨⟨Z980,Z5732,Z980,Z980⟩,(R u39 Z1989 39),Z3319,Z4667⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5201 u20 20),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u90 Z1346 90),(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),(R u90 Z1346 90),(R u90 Z1346 90)⟩,Z2279,Z3773⟩,⟨⟨(R Z351 u103 103),(R Z5353 u20 20),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z7772 u40 40) u104 104),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u49 Z2579 49),Z4231⟩,⟨⟨(R u76 Z615 76),Z5530,(R u76 Z615 76),(R u76 Z615 76)⟩,Z1822,Z2946,Z4507⟩,⟨⟨(R Z1036 u88 88),Z5855,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u109 Z2128 109),Z3427,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4808,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1111 24),(R (R Z6886 u16 16) u80 80),(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z2185,Z3506⟩,⟨⟨(R u65 Z227 65),Z5233,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1376,(R (R Z7454 u16 16) u80 80),Z1376,Z1376⟩,(R Z2381 u78 78),Z3881⟩,⟨⟨(R u14 Z477 14),(R Z5403 u20 20),(R u14 Z477 14),(R u14 Z477 14)⟩,(R u93 Z1590 93),(R u120 Z2673 120),Z4322⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5654,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z1867 u104 104),(R u60 Z3054 60),Z4536⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4847,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1186,(R (R Z7053 u16 16) u80 80),Z1186,Z1186⟩,Z2220,Z3633⟩,⟨⟨Z286,Z5271,Z286,Z286⟩,⟨(R (R (R Z1434 u12 12) u20 20) u26 26),(R (R Z7589 u40 40) u104 104),(R (R (R Z1434 u12 12) u20 20) u26 26),(R (R (R Z1434 u12 12) u20 20) u26 26)⟩,(R u113 Z2509 113),Z4006⟩,⟨⟨(R u76 Z541 76),Z5452,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1723,Z2770,Z4380⟩,⟨⟨Z936,Z5693,Z936,Z936⟩,Z1956,(R u128 Z3195 128),Z4596⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,(R (R Z7147 u40 40) u104 104),Z1254,Z1254⟩,(R u60 Z2248 60),Z3733⟩,⟨⟨(R u39 Z320 39),(R Z5317 u20 20),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1485 93),Z7728,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2529 49),Z4194⟩,⟨⟨(R u76 Z594 76),Z5488,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1774,(R u120 Z2820 120),Z4476⟩,⟨⟨Z985,Z5741,Z985,Z985⟩,(R (R (R u39 Z1999 39) u40 40) u47 47),Z3325,Z4686⟩⟩,⟨⟨⟨Z173,Z5208,Z173,Z173⟩,⟨(R u90 Z1350 90),(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),(R u90 Z1350 90),(R u90 Z1350 90)⟩,(R Z2289 u124 124),Z3810⟩,⟨⟨(R u24 Z356 24),(R Z5361 u20 20),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 (R u90 Z1533 90) 93),Z7779,(R u93 (R u90 Z1533 90) 93),(R u93 (R u90 Z1533 90) 93)⟩,(R u113 Z2604 113),Z4246⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z5536,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,Z1832,(R u90 Z2990 90),Z4515⟩,⟨⟨(R Z1041 u88 88),(R (R Z6782 u16 16) u80 80),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2150,Z3455,(R Z4785 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4816,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1141,(R (R Z6933 u16 16) u80 80),Z1141,Z1141⟩,Z2189,Z3555⟩,⟨⟨Z247,Z5251,Z247,Z247⟩,⟨Z1385,(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),Z1385,Z1385⟩,Z2435,Z3885⟩,⟨⟨(R u90 Z495 90),Z5420,(R u90 Z495 90),(R u90 Z495 90)⟩,(R (R Z1629 u16 16) u64 64),(R u113 Z2708 113),Z4328⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5661,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u45 (R u39 Z1873 39) 45),(R u60 Z3061 60),Z4548⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4853,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,(R (R Z7071 u16 16) u80 80),Z1193,Z1193⟩,Z2232,Z3671⟩,⟨⟨(R Z295 u78 78),Z5279,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1444,(R (R Z7689 u40 40) u104 104),Z1444,Z1444⟩,(R u113 Z2513 113),Z4014⟩,⟨⟨(R u76 Z545 76),Z5458,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1749,(R u120 Z2774 120),Z4395⟩,⟨⟨(R Z960 u20 20),Z5710,(R Z960 u20 20),(R Z960 u20 20)⟩,Z1968,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z4613⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4892,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R (R Z7199 u16 16) u80 80),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,(R u60 Z2256 60),Z3741⟩,⟨⟨Z332,(R Z5325 u20 20),Z332,Z332⟩,⟨(R u93 Z1493 93),(R (R Z7742 u40 40) u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2552 113),Z4210⟩,⟨⟨(R u76 Z601 76),Z5497,(R u76 Z601 76),(R u76 Z601 76)⟩,(R Z1812 u103 103),(R u128 (R u120 Z2871 120) 128),Z4490⟩,⟨⟨Z1018,Z5756,Z1018,Z1018⟩,(R u45 Z2084 45),Z3337,(R Z4768 u20 20)⟩⟩,⟨⟨⟨Z179,Z5213,Z179,Z179⟩,⟨(R u90 Z1355 90),(R (R Z7435 u16 16) u80 80),(R u90 Z1355 90),(R u90 Z1355 90)⟩,(R u109 Z2314 109),Z3854⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5367 u20 20),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1555 29),(R (R Z7798 u40 40) u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2614 113),(R Z4256 u20 20)⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z5545,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,(R Z1839 u40 40),Z2999,Z4520⟩,⟨⟨(R u93 Z1070 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R Z2157 u46 46),Z3462,(R Z4790 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1088 93),(R (R Z6848 u40 40) u104 104),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z2171,Z3488⟩,⟨⟨Z186,Z5223,Z186,Z186⟩,⟨Z1360,(R (R Z7442 u16 16) u80 80),Z1360,Z1360⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3873⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5376 u20 20),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z7805 u40 40) u104 104),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,Z2628,(R Z4280 u20 20)⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5566,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z1853,(R u63 Z3018 63),Z4529⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4824,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1146,(R (R Z6939 u16 16) u80 80),Z1146,Z1146⟩,Z2204,Z3596⟩,⟨⟨(R u14 Z264 14),Z5259,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1408,(R (R Z7468 u16 16) u80 80),Z1408,Z1408⟩,(R u128 Z2467 128),(R Z3986 u20 20)⟩,⟨⟨Z512,Z5426,Z512,Z512⟩,(R u49 (R u1 Z1678 1) 49),Z2754,Z4349⟩,⟨⟨Z921,Z5670,Z921,Z921⟩,(R Z1920 u103 103),(R u60 Z3072 60),Z4567⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4862,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1199 u88 88),(R (R Z7077 u16 16) u80 80),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2238,Z3707⟩,⟨⟨Z300,Z5296,Z300,Z300⟩,⟨(R u90 (R u76 Z1453 76) 90),(R (R Z7709 u40 40) u104 104),(R u90 (R u76 Z1453 76) 90),(R u90 (R u76 Z1453 76) 90)⟩,(R u113 Z2518 113),Z4029⟩,⟨⟨Z551,Z5467,Z551,Z551⟩,Z1759,Z2780,Z4414⟩,⟨⟨Z971,Z5719,Z971,Z971⟩,(R Z1974 u104 104),(R u128 (R u120 Z3310 120) 128),Z4652⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5197 u20 20),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1341 90),Z7323,(R u90 Z1341 90),(R u90 Z1341 90)⟩,Z2273,Z3762⟩,⟨⟨(R Z348 u103 103),(R Z5335 u20 20),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1504 29),(R (R Z7769 u40 40) u104 104),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2557 113),Z4219⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5525,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,Z1818,(R u113 Z2927 113),Z4496⟩,⟨⟨Z1030,Z5781,Z1030,Z1030⟩,(R u109 Z2116 109),Z3417,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4804,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1105,(R (R Z6859 u40 40) u104 104),Z1105,Z1105⟩,Z2182,Z3498⟩,⟨⟨(R u1 Z195 1),Z5228,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1369,(R (R Z7447 u16 16) u80 80),Z1369,Z1369⟩,(R u109 Z2360 109),Z3878⟩,⟨⟨(R Z455 u77 77),(R Z5385 u20 20),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1580 93),Z7821,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u120 Z2666 120),(R Z4306 u20 20)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5575,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1864,(R (R Z3047 u124 124) u127 127),Z4533⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4842,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1155 24),Z6990,(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R Z2214 u47 47),Z3618⟩,⟨⟨Z277,Z5266,Z277,Z277⟩,⟨Z1412,(R (R Z7481 u16 16) u80 80),Z1412,Z1412⟩,(R u113 Z2506 113),Z3994⟩,⟨⟨(R Z533 u12 12),Z5447,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u113 (R u65 Z1704 65) 113),(R u120 Z2764 120),Z4375⟩,⟨⟨(R u90 Z927 90),Z5678,(R u90 Z927 90),(R u90 Z927 90)⟩,(R (R Z1946 u40 40) u46 46),(R (R (R Z3179 u46 46) u61 61) u64 64),Z4584⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4870,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1209 24),(R (R Z7137 u40 40) u104 104),(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z2242,Z3718⟩,⟨⟨(R u39 Z315 39),(R Z5313 u20 20),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u29 Z1473 29),Z7716,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2526 49),Z4043⟩,⟨⟨Z557,Z5475,Z557,Z557⟩,Z1763,(R u63 (R u39 Z2804 39) 63),Z4470⟩,⟨⟨Z981,Z5733,Z981,Z981⟩,(R u39 Z1993 39),Z3320,Z4668⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5202 u20 20),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u90 Z1347 90),(R (R Z7406 u16 16) u80 80),(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u76 Z2281 76),Z3774⟩,⟨⟨(R Z352 u103 103),(R Z5354 u20 20),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 (R u90 Z1527 90) 93),(R (R Z7773 u40 40) u104 104),(R u93 (R u90 Z1527 90) 93),(R u93 (R u90 Z1527 90) 93)⟩,(R u49 Z2588 49),Z4232⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5532,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,Z1826,(R u60 Z2958 60),Z4508⟩,⟨⟨(R Z1037 u88 88),(R (R Z6716 u16 16) u80 80),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2136,Z3451,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4811,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R (R Z6902 u16 16) u80 80),Z1114,Z1114⟩,Z2186,Z3521⟩,⟨⟨(R u65 Z232 65),Z5247,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1382,(R (R Z7455 u16 16) u80 80),Z1382,Z1382⟩,(R u109 Z2409 109),Z3882⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z5406 u20 20),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,(R u93 Z1591 93),(R Z2678 u124 124),Z4324⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5656,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1869 u104 104),(R u60 Z3055 60),Z4545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4849,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1187,(R (R Z7060 u40 40) u104 104),Z1187,Z1187⟩,Z2223,Z3639⟩,⟨⟨Z289,Z5272,Z289,Z289⟩,⟨(R u90 Z1440 90),(R (R Z7597 u40 40) u104 104),(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u113 Z2510 113),Z4007⟩,⟨⟨(R u76 Z542 76),Z5454,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1729,(R u120 Z2771 120),Z4384⟩,⟨⟨(R Z957 u20 20),Z5696,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1957,(R Z3209 u125 125),Z4599⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4884,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1278 u26 26),(R (R Z7192 u16 16) u80 80),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u60 Z2250 60),Z3735⟩,⟨⟨Z328,(R Z5318 u20 20),Z328,Z328⟩,⟨(R u93 Z1486 93),Z7730,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2532 49),Z4200⟩,⟨⟨(R u76 Z595 76),Z5489,(R u76 Z595 76),(R u76 Z595 76)⟩,Z1799,(R (R Z2839 u103 103) u127 127),Z4479⟩,⟨⟨Z986,Z5745,Z986,Z986⟩,(R (R (R u39 Z2001 39) u40 40) u47 47),Z3331,Z4687⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5210,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u90 Z1352 90),(R (R Z7418 u16 16) u80 80),(R u90 Z1352 90),(R u90 Z1352 90)⟩,(R u45 Z2306 45),Z3813⟩,⟨⟨(R u24 Z359 24),(R Z5363 u20 20),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1535 93),Z7780,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2605 113),Z4247⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z5537,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,Z1833,(R u90 Z2991 90),Z4516⟩,⟨⟨Z1042,(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),Z1042,Z1042⟩,Z2151,Z3456,(R Z4787 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4817,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1142 u88 88),(R (R Z6935 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2197,Z3575⟩,⟨⟨(R u14 Z255 14),Z5252,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1388,(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),Z1388,Z1388⟩,(R (R (R (R Z2456 u40 40) u46 46) u47 47) u64 64),Z3886⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z5421,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,(R (R Z1653 u80 80) u88 88),(R u113 Z2713 113),Z4332⟩,⟨⟨(R (R Z904 u20 20) u26 26),Z5663,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,(R u45 (R u39 Z1885 39) 45),(R u60 Z3062 60),Z4555⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1195 u88 88),(R (R Z7073 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2233,Z3672⟩,⟨⟨Z296,Z5280,Z296,Z296⟩,⟨(R u76 Z1445 76),(R (R Z7697 u40 40) u104 104),(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u113 Z2514 113),Z4016⟩,⟨⟨(R u76 Z546 76),Z5459,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1751,(R u120 Z2775 120),Z4399⟩,⟨⟨Z967,Z5711,Z967,Z967⟩,Z1969,(R u63 (R (R Z3237 u47 47) u61 61) 63),Z4614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4896,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),(R (R Z7298 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u60 Z2259 60),Z3756⟩,⟨⟨Z334,(R Z5328 u20 20),Z334,Z334⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7743 u40 40) u104 104),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2553 113),Z4211⟩,⟨⟨(R u76 Z605 76),Z5501,(R u76 Z605 76),(R u76 Z605 76)⟩,(R Z1813 u103 103),(R u128 (R u120 Z2877 120) 128),Z4491⟩,⟨⟨Z1019,Z5759,Z1019,Z1019⟩,(R u45 Z2089 45),Z3339,Z4769⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5215,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u90 Z1356 90),(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),(R u90 Z1356 90),(R u90 Z1356 90)⟩,(R u109 Z2315 109),Z3860⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z5368 u20 20),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u29 Z1556 29),(R (R Z7799 u40 40) u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2615 113),(R Z4258 u20 20)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5546,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,(R Z1840 u40 40),(R u63 (R u60 Z3000 60) 63),Z4525⟩,⟨⟨(R u93 Z1076 93),Z6809,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z2158 u46 46),Z3463,(R Z4792 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4801,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,(R (R Z6856 u40 40) u104 104),Z1095,Z1095⟩,Z2176,Z3489⟩,⟨⟨(R u76 Z187 76),Z5224,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1363,(R (R Z7444 u16 16) u80 80),Z1363,Z1363⟩,(R u109 Z2356 109),Z3874⟩,⟨⟨(R u1 Z408 1),(R Z5377 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1567 29),(R (R Z7806 u40 40) u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2651 u20 20) u56 56),(R Z4294 u20 20)⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5567,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z1854,Z3041,Z4530⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4838,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1147 u88 88),(R (R Z6941 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z2209,Z3613⟩,⟨⟨(R u14 Z265 14),Z5261,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1409,(R (R Z7471 u16 16) u80 80),Z1409,Z1409⟩,(R u128 Z2473 128),Z3989⟩,⟨⟨Z524,Z5443,Z524,Z524⟩,(R u49 (R u1 Z1679 1) 49),(R Z2757 u56 56),Z4350⟩,⟨⟨(R u90 Z923 90),Z5673,(R u90 Z923 90),(R u90 Z923 90)⟩,Z1924,(R (R u60 Z3073 60) u64 64),Z4568⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4863,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1200,(R (R Z7078 u16 16) u80 80),Z1200,Z1200⟩,Z2239,Z3708⟩,⟨⟨Z308,Z5298,Z308,Z308⟩,⟨(R u76 Z1456 76),(R (R Z7710 u40 40) u104 104),(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R u113 Z2519 113),Z4031⟩,⟨⟨Z554,Z5468,Z554,Z554⟩,Z1760,Z2785,Z4415⟩,⟨⟨Z972,Z5720,Z972,Z972⟩,Z1975,(R u128 (R (R Z3313 u124 124) u127 127) 128),Z4656⟩⟩,⟨⟨⟨Z139,(R Z5198 u20 20),Z139,Z139⟩,⟨(R u90 Z1342 90),(R (R Z7370 u40 40) u104 104),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u76 Z2275 76),Z3763⟩,⟨⟨(R Z349 u103 103),(R Z5338 u20 20),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z7770 u40 40) u104 104),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2558 113),Z4227⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z5526,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,Z1820,(R u113 Z2934 113),Z4505⟩,⟨⟨Z1031,Z5805,Z1031,Z1031⟩,(R u109 Z2121 109),Z3422,Z4775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1107 24),(R (R Z6860 u40 40) u104 104),(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2183,Z3500⟩,⟨⟨(R u65 Z221 65),Z5229,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1370,(R (R Z7450 u16 16) u80 80),Z1370,Z1370⟩,(R u109 Z2361 109),Z3879⟩,⟨⟨Z459,(R Z5398 u20 20),Z459,Z459⟩,⟨(R u93 Z1581 93),Z7830,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u120 Z2667 120),(R Z4308 u20 20)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5579,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1865 u104 104),(R (R Z3048 u124 124) u127 127),Z4534⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4843,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1158 24),(R (R Z7011 u40 40) u104 104),(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R Z2215 u47 47),Z3619⟩,⟨⟨Z283,Z5268,Z283,Z283⟩,⟨Z1413,(R (R Z7484 u16 16) u80 80),Z1413,Z1413⟩,(R u113 Z2507 113),Z4001⟩,⟨⟨(R Z536 u12 12),Z5448,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u113 (R u65 Z1705 65) 113),Z2768,Z4377⟩,⟨⟨Z928,Z5688,Z928,Z928⟩,(R (R Z1948 u40 40) u46 46),(R (R (R Z3181 u46 46) u61 61) u64 64),Z4594⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4871,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1215 24),(R (R Z7145 u40 40) u104 104),(R u24 Z1215 24),(R u24 Z1215 24)⟩,Z2244,Z3719⟩,⟨⟨Z317,(R Z5315 u20 20),Z317,Z317⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7720,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2527 49),Z4044⟩,⟨⟨Z564,Z5476,Z564,Z564⟩,Z1765,(R u63 (R u39 Z2807 39) 63),Z4472⟩,⟨⟨Z983,Z5736,Z983,Z983⟩,(R u39 Z1996 39),Z3321,Z4675⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5203 u20 20),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u90 Z1348 90),(R (R Z7409 u16 16) u80 80),(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u76 Z2283 76),Z3793⟩,⟨⟨Z353,(R Z5357 u20 20),Z353,Z353⟩,⟨(R u93 Z1528 93),(R (R Z7774 u40 40) u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2591 49),Z4235⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5533,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,Z1827,(R u90 Z2979 90),Z4513⟩,⟨⟨(R Z1038 u88 88),Z6766,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2145,Z3452,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4814,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1139,Z6907,Z1139,Z1139⟩,Z2187,Z3540⟩,⟨⟨(R u65 Z233 65),Z5248,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1383,(R (R Z7459 u16 16) u80 80),Z1383,Z1383⟩,(R u109 Z2412 109),Z3883⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z5410 u20 20),(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,(R u93 Z1593 93),(R u49 Z2682 49),Z4325⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5657,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1870 u104 104),(R u60 Z3056 60),Z4546⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4850,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1191,(R (R Z7068 u16 16) u80 80),Z1191,Z1191⟩,Z2229,Z3652⟩,⟨⟨Z292,Z5275,Z292,Z292⟩,⟨(R u90 Z1441 90),(R (R Z7605 u40 40) u104 104),(R u90 Z1441 90),(R u90 Z1441 90)⟩,(R u113 Z2511 113),Z4008⟩,⟨⟨(R u76 Z543 76),Z5455,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1730,(R u120 Z2772 120),Z4386⟩,⟨⟨(R Z958 u20 20),Z5700,(R Z958 u20 20),(R Z958 u20 20)⟩,Z1960,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z4602⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4887,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 (R u90 Z1281 90) 93),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,Z2253,Z3737⟩,⟨⟨Z329,(R Z5321 u20 20),Z329,Z329⟩,⟨(R u93 Z1489 93),(R (R Z7733 u40 40) u104 104),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2550 113),Z4206⟩,⟨⟨(R u76 Z599 76),Z5492,(R u76 Z599 76),(R u76 Z599 76)⟩,Z1800,(R u120 Z2867 120),Z4480⟩,⟨⟨Z988,Z5754,Z988,Z988⟩,(R (R u39 Z2003 39) u47 47),Z3333,Z4688⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5211,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u90 Z1353 90),(R (R Z7419 u16 16) u80 80),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),Z3823⟩,⟨⟨(R u24 Z365 24),(R Z5364 u20 20),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1553,Z7792,Z1553,Z1553⟩,(R u113 Z2612 113),Z4248⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z5540,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,Z1834,(R u90 Z2992 90),Z4518⟩,⟨⟨(R u29 Z1044 29),(R (R Z6786 u16 16) u80 80),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2152,Z3458,(R Z4788 u20 20)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4819,Z35,Z35⟩,⟨(R Z1143 u88 88),(R (R Z6936 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2198,Z3585⟩,⟨⟨(R u14 Z256 14),Z5253,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1394,(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),Z1394,Z1394⟩,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z3918⟩,⟨⟨(R u76 Z500 76),Z5422,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1659,(R u113 Z2719 113),Z4334⟩,⟨⟨(R Z906 u20 20),Z5665,(R Z906 u20 20),(R Z906 u20 20)⟩,(R u109 Z1905 109),(R u60 Z3066 60),Z4556⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4857,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1196 u88 88),(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2235,Z3675⟩,⟨⟨(R Z297 u78 78),Z5283,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u76 Z1447 76),Z7703,(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u113 Z2515 113),Z4023⟩,⟨⟨(R u76 Z547 76),Z5462,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1753,(R u120 Z2776 120),Z4400⟩,⟨⟨Z968,Z5712,Z968,Z968⟩,(R Z1971 u104 104),(R u128 (R u120 Z3304 120) 128),Z4615⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5193 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2269,Z3758⟩,⟨⟨Z340,(R Z5329 u20 20),Z340,Z340⟩,⟨Z1500,(R (R Z7744 u40 40) u104 104),Z1500,Z1500⟩,(R u113 Z2554 113),Z4212⟩,⟨⟨(R u76 Z606 76),Z5521,(R u76 Z606 76),(R u76 Z606 76)⟩,(R Z1814 u103 103),(R u120 (R (R Z2889 u88 88) u104 104) 120),Z4492⟩,⟨⟨Z1023,Z5768,Z1023,Z1023⟩,(R u45 Z2096 45),Z3351,Z4770⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5216,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u90 Z1357 90),(R (R Z7437 u16 16) u80 80),(R u90 Z1357 90),(R u90 Z1357 90)⟩,(R u109 Z2318 109),Z3861⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5371 u20 20),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z7800 u40 40) u104 104),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2616 113),(R Z4266 u20 20)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z5549,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,Z1846,(R u63 (R u60 Z3005 60) 63),Z4526⟩,⟨⟨(R u93 Z1077 93),(R (R Z6810 u40 40) u104 104),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R Z2159 u46 46),Z3464,(R Z4793 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4802,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1098 24),(R (R Z6857 u40 40) u104 104),(R u24 Z1098 24),(R u24 Z1098 24)⟩,Z2178,Z3491⟩,⟨⟨Z190,Z5225,Z190,Z190⟩,⟨Z1364,(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),Z1364,Z1364⟩,(R u109 Z2357 109),Z3875⟩,⟨⟨(R u1 Z420 1),(R Z5380 u20 20),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7808 u40 40) u104 104),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u120 Z2660 120),(R Z4295 u20 20)⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5570,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z1859,Z3045,Z4531⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4839,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,(R (R Z6943 u16 16) u80 80),Z1148,Z1148⟩,(R Z2210 u47 47),Z3614⟩,⟨⟨(R u14 Z267 14),Z5262,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1410,(R (R Z7476 u16 16) u80 80),Z1410,Z1410⟩,(R (R Z2483 u80 80) u104 104),Z3990⟩,⟨⟨Z529,Z5444,Z529,Z529⟩,(R u113 (R u65 Z1695 65) 113),(R u120 Z2762 120),Z4352⟩,⟨⟨(R u90 Z924 90),Z5674,(R u90 Z924 90),(R u90 Z924 90)⟩,Z1934,(R (R u60 Z3075 60) u64 64),Z4572⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4866,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1203 24),(R (R Z7080 u16 16) u80 80),(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2240,Z3710⟩,⟨⟨(R u39 Z309 39),Z5301,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u29 Z1468 29),Z7712,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2521 113),Z4032⟩,⟨⟨Z555,Z5471,Z555,Z555⟩,Z1761,Z2787,Z4416⟩,⟨⟨Z979,Z5723,Z979,Z979⟩,(R Z1976 u104 104),Z3317,Z4666⟩⟩,⟨⟨⟨Z141,(R Z5199 u20 20),Z141,Z141⟩,⟨(R u90 Z1344 90),(R (R Z7400 u16 16) u80 80),(R u90 Z1344 90),(R u90 Z1344 90)⟩,(R u76 Z2277 76),Z3764⟩,⟨⟨(R Z350 u103 103),(R Z5352 u20 20),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1509 29),(R (R Z7771 u40 40) u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2578 49),Z4228⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z5527,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,Z1821,(R Z2942 u125 125),Z4506⟩,⟨⟨Z1035,Z5809,Z1035,Z1035⟩,(R u109 Z2122 109),Z3424,Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4807,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1108 24),(R (R Z6861 u40 40) u104 104),(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2184,Z3503⟩,⟨⟨(R u65 Z226 65),Z5230,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1374,(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),Z1374,Z1374⟩,(R u109 Z2363 109),Z3880⟩,⟨⟨(R u14 Z466 14),(R Z5401 u20 20),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1582 93),Z7840,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2670,Z4314⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5653,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1866 u104 104),(R (R Z3050 u124 124) u127 127),Z4535⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4844,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1174,Z7025,Z1174,Z1174⟩,Z2217,Z3620⟩,⟨⟨Z285,Z5270,Z285,Z285⟩,⟨(R u60 Z1420 60),(R (R Z7486 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2508 113),Z4005⟩,⟨⟨(R u76 Z539 76),Z5449,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1712,Z2769,Z4378⟩,⟨⟨Z932,Z5691,Z932,Z932⟩,(R Z1949 u46 46),(R (R (R Z3182 u46 46) u61 61) u64 64),Z4595⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4874,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R Z7146 u40 40) u104 104),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,(R u60 Z2245 60),Z3722⟩,⟨⟨(R u39 Z318 39),(R Z5316 u20 20),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u93 Z1484 93),Z7721,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2528 49),(R Z4190 u20 20)⟩,⟨⟨(R u76 Z593 76),Z5479,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u39 Z1770 39),(R u120 Z2817 120),Z4475⟩,⟨⟨Z984,Z5738,Z984,Z984⟩,(R (R (R u39 Z1998 39) u40 40) u47 47),Z3323,Z4676⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5206 u20 20),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u90 Z1349 90),(R (R Z7412 u16 16) u80 80),(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u76 Z2286 76),Z3794⟩,⟨⟨Z354,(R Z5358 u20 20),Z354,Z354⟩,⟨(R u93 (R u90 Z1531 90) 93),Z7776,(R u93 (R u90 Z1531 90) 93),(R u93 (R u90 Z1531 90) 93)⟩,(R u113 Z2603 113),Z4236⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z5535,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,Z1828,(R u90 Z2982 90),Z4514⟩,⟨⟨(R Z1040 u88 88),Z6770,(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2146,Z3454,(R Z4784 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4815,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1140,(R (R Z6932 u16 16) u80 80),Z1140,Z1140⟩,Z2188,Z3545⟩,⟨⟨(R Z244 u77 77),Z5249,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1384,(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),Z1384,Z1384⟩,(R u109 Z2421 109),Z3884⟩,⟨⟨(R u76 Z489 76),Z5419,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1606,(R u49 Z2694 49),Z4326⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5658,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1871,(R u60 Z3060 60),Z4547⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4852,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1192,(R (R Z7069 u16 16) u80 80),Z1192,Z1192⟩,Z2230,Z3656⟩,⟨⟨(R Z294 u78 78),Z5278,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u90 (R u76 Z1442 76) 90),(R (R Z7607 u40 40) u104 104),(R u90 (R u76 Z1442 76) 90),(R u90 (R u76 Z1442 76) 90)⟩,(R u113 Z2512 113),Z4013⟩,⟨⟨(R u76 Z544 76),Z5457,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1736,(R u120 Z2773 120),Z4387⟩,⟨⟨(R Z959 u20 20),Z5708,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1967,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z4604⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4889,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R (R Z7195 u16 16) u80 80),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,(R u60 Z2254 60),Z3739⟩,⟨⟨Z331,(R Z5322 u20 20),Z331,Z331⟩,⟨(R u93 Z1490 93),(R (R Z7741 u40 40) u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2551 113),Z4208⟩,⟨⟨(R u76 Z600 76),Z5494,(R u76 Z600 76),(R u76 Z600 76)⟩,Z1811,(R u128 (R u120 Z2868 120) 128),Z4488⟩,⟨⟨Z1017,Z5755,Z1017,Z1017⟩,Z2083,Z3335,Z4704⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5212,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u90 Z1354 90),(R (R Z7434 u16 16) u80 80),(R u90 Z1354 90),(R u90 Z1354 90)⟩,(R u109 Z2313 109),Z3830⟩,⟨⟨Z380,(R Z5366 u20 20),Z380,Z380⟩,⟨(R u29 Z1554 29),(R (R Z7797 u40 40) u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2613 113),(R Z4254 u20 20)⟩,⟨⟨Z724,Z5544,Z724,Z724⟩,Z1838,(R Z2993 u124 124),Z4519⟩,⟨⟨Z1065,(R (R Z6787 u16 16) u80 80),Z1065,Z1065⟩,Z2156,Z3460,(R Z4789 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4820,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1144 u88 88),(R (R Z6937 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2199,Z3589⟩,⟨⟨(R u14 Z261 14),Z5256,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1406,(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),Z1406,Z1406⟩,(R (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) u64 64),Z3934⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z5424,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,(R u49 (R u1 Z1669 1) 49),(R Z2731 u125 125),Z4342⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z5666,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,(R u109 Z1906 109),(R u60 Z3067 60),Z4563⟩⟩,⟨⟨⟨Z87,Z4859,Z87,Z87⟩,⟨(R Z1197 u88 88),(R (R Z7075 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2236,Z3680⟩,⟨⟨(R Z298 u78 78),Z5292,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u90 Z1450 90),(R (R Z7705 u40 40) u104 104),(R u90 Z1450 90),(R u90 Z1450 90)⟩,(R u113 Z2516 113),Z4024⟩,⟨⟨(R u76 Z548 76),Z5464,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1755,Z2777,Z4403⟩,⟨⟨Z969,Z5715,Z969,Z969⟩,(R Z1972 u104 104),(R u128 (R u120 Z3305 120) 128),Z4616⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5194 u20 20),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1335 90),(R (R Z7300 u16 16) u80 80),(R u90 Z1335 90),(R u90 Z1335 90)⟩,Z2270,Z3759⟩,⟨⟨Z343,(R Z5330 u20 20),Z343,Z343⟩,⟨(R u29 Z1502 29),(R (R Z7745 u40 40) u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2555 113),Z4215⟩,⟨⟨(R u76 Z607 76),Z5522,(R u76 Z607 76),(R u76 Z607 76)⟩,Z1815,Z2893,Z4493⟩,⟨⟨Z1024,Z5772,Z1024,Z1024⟩,(R u109 Z2110 109),Z3352,Z4772⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5217,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u90 Z1358 90),(R (R Z7438 u16 16) u80 80),(R u90 Z1358 90),(R u90 Z1358 90)⟩,(R u109 Z2319 109),Z3866⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z5373 u20 20),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1564 29),(R (R Z7801 u40 40) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2617 113),(R Z4270 u20 20)⟩,⟨⟨(R (R Z750 u13 13) u47 47),Z5553,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,Z1847,(R u63 (R u60 Z3006 60) 63),Z4527⟩,⟨⟨(R u93 Z1082 93),(R (R Z6831 u40 40) u104 104),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R Z2161 u46 46),Z3465,(R Z4794 u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22185 ok22185)
