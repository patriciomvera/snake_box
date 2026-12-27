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
private def s38026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 57349) (lf 57349)) (node (lf 10847144907794593103878) (lf 8265006115321614434320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007083520135) (lf 698140415009931276) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927751) (lf 118756383326216) (lf 7449927751) (lf 7449927751))) (node (node (lf 1188989885118226438) (lf 878297595452440606) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 26941189349415) (lf 8265060166213724373022) (lf 26941189349415) (lf 26941189349415)) (node (lf 990904631520952460) (lf 1130533258775068692) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17181819112) (lf 90169483231246) (lf 17181819112) (lf 17181819112))) (node (node (lf 96216999387271) (lf 1008901980485435427) (lf 96216999387271) (lf 96216999387271)) (node (lf 93696104730989123407855654) (lf 7896071249239915102252) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 47834326425623) (lf 1130534359360454692) (lf 47834326425623) (lf 47834326425623)) (node (lf 210014640652350) (lf 118760409858116) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 118209782210711) (lf 1135019267223158860) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592311) (lf 7822320312737077985344) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 1130534361507938372) (lf 14832804045) (lf 14832804045)) (node (lf 3375405) (lf 8560181064089500958776) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 101716168335525) (lf 9298167898639304491024) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166964745) (lf 1062934733606715404) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 8560172030501967134728) (lf 1908841) (lf 1908841))) (node (node (lf 110512261177481) (lf 1134996726899245086) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071952929991475342) (lf 819750800967778350) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 794697) (lf 1130522263792844822) (lf 794697) (lf 794697)) (node (lf 16980549845) (lf 9932505108) (lf 16980549845) (lf 16980549845))) (node (node (lf 3288473615) (lf 1008906378532118582) (lf 3288473615) (lf 3288473615)) (node (lf 1515577) (lf 9298122878036193493036) (lf 1515577) (lf 1515577)) (node (lf 122609976533143) (lf 1130531060959739942) (lf 122609976533143) (lf 122609976533143)) (node (lf 3416479) (lf 134154915053656) (lf 3416479) (lf 3416479))) (node (node (lf 118759605059720) (lf 6346391609265000529936) (lf 118759605059720) (lf 118759605059720)) (node (lf 1581121) (lf 8265060189303468556360) (lf 1581121) (lf 1581121)) (node (lf 140752589668568) (lf 1130537660177088582) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391803) (lf 8781623064364780814404) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 123158389325859) (lf 11074117765) (lf 11074117765)) (node (lf 3154485291) (lf 7822194193255813709854) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125705) (lf 747682759824424974) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 8781713103371979554824) (lf 1941613) (lf 1941613))) (node (node (lf 5167521805) (lf 138551552704636) (lf 5167521805) (lf 5167521805)) (node (lf 12282388627) (lf 1008911880922333248) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 16845930564) (lf 16309215443) (lf 16309215443)) (node (lf 135805122822326) (lf 11006246948) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10109185075051545919507) (lf 954870336271843392) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 516139) (lf 7896107279136445759534) (lf 516139) (lf 516139)) (node (lf 6510288969) (lf 138003205521456) (lf 6510288969) (lf 6510288969)) (node (lf 3178773) (lf 7969885242734605287460) (lf 3178773) (lf 3178773))) (node (node (lf 122606218043535) (lf 954855489643642896) (lf 122606218043535) (lf 122606218043535)) (node (lf 565315) (lf 1130481580922486792) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1130534363923857512) (lf 1925315) (lf 1925315)) (node (lf 3342661) (lf 8707908156658962727000) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 900799095143686160) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416781) (lf 7896026205547059920926) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772246155) (lf 1098963530759962638) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590605) (lf 17181016076) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891648401546) (lf 1008913530458210348) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1098981675520901268) (lf 6715398563727063498796) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 134704738771141) (lf 747687708499165220) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056435) (lf 14496235568) (lf 2056435) (lf 2056435))) (node (node (lf 47832447049751) (lf 954873077803057219) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056347) (lf 9298023804341949300790) (lf 2056347) (lf 2056347)) (node (lf 1810635) (lf 1130533261190987832) (lf 1810635) (lf 1810635)) (node (lf 3490079) (lf 1098986069003108400) (lf 3490079) (lf 3490079))) (node (node (lf 1315106069726666786) (lf 7527055287578597376016) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 117111747322053) (lf 972862740790706184) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 140754334695542) (lf 16443580645) (lf 16443580645)) (lf 3359067)))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 1138821) (lf 1138821)) (node (lf 96218610196615) (lf 7896107262643771342864) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035937878814244998) (lf 1130493675819008012) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 17180983304) (lf 6912794663) (lf 6912794663))) (node (node (lf 110510650499207) (lf 864777994370547742) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026049777679) (lf 9298113863140357341214) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097415308) (lf 1130538756333289492) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16443662547) (lf 107761669537806) (lf 16443662547) (lf 16443662547))) (node (node (lf 6420178585566483398790) (lf 1135002774548742190) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101717107957927) (lf 7822320301741961707564) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419557713690646) (lf 1130538757407031332) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 17249050849) (lf 134153572876356) (lf 17249050849) (lf 17249050849))) (node (node (lf 14563860629) (lf 1008922877850550356) (lf 14563860629) (lf 14563860629)) (node (lf 4228309039) (lf 7822338327135587500096) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 1130538759554515012) (lf 15101321431) (lf 15101321431)) (node (lf 3359023) (lf 9076770962947600744504) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160359) (lf 864783498035593246) (lf 128105521160359) (lf 128105521160359)) (node (lf 4899512329) (lf 1098963530625744908) (lf 4899512329) (lf 4899512329)) (node (lf 15638241481) (lf 1153029265873731592) (lf 15638241481) (lf 15638241481))) (node (node (lf 1006739467) (lf 107213927809068) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622125) (lf 963865989043896366) (lf 35737416622125) (lf 35737416622125)) (node (lf 5167980561) (lf 1130534358420930582) (lf 5167980561) (lf 5167980561)) (node (lf 974963) (lf 134150351650836) (lf 974963) (lf 974963))) (node (node (lf 3288473609) (lf 1135014320695902262) (lf 3288473609) (lf 3288473609)) (node (lf 12416639145) (lf 7822239238048180518958) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571222) (lf 1130534359494672422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3547567) (lf 134155988795496) (lf 3547567) (lf 3547567))) (node (node (lf 1269899) (lf 7379409277394614468624) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 9298122893429356281928) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843843) (lf 140754334302278) (lf 843843) (lf 843843)) (node (lf 3375425) (lf 9076843027138708570180) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 774698303698001936) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 6715398556030482104350) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 1130504671069667342) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484331) (lf 7231790286609372577804) (lf 16980484331) (lf 16980484331))) (node (node (lf 5167751181) (lf 864785697394393132) (lf 5167751181) (lf 5167751181)) (node (lf 12013838485) (lf 963880282695057480) (lf 12013838485) (lf 12013838485)) (node (lf 64327135158293) (lf 16846094424) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986913337) (lf 129753378816036) (lf 7986913337) (lf 7986913337))) (node (node (lf 5704425491) (lf 963877535526600768) (lf 5704425491) (lf 5704425491)) (node (lf 1548459) (lf 9298077843139431333934) (lf 1548459) (lf 1548459)) (node (lf 123709622509769) (lf 138004547862576) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162391) (lf 9076843009546522525732) (lf 3162391) (lf 3162391))) (node (node (lf 999903581552459918) (lf 6420241635954756255760) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1614019) (lf 738675560167014408) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1130538761970434152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391821) (lf 8781713147352444665944) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10134610055) (lf 954842291477438480) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238059478307651596) (lf 7527136360068471586846) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7315497029) (lf 16845537300) (lf 7315497029) (lf 7315497029)) (node (lf 1957999) (lf 891789696731316236) (lf 1957999) (lf 1957999))) (node (node (lf 25840603766799) (lf 864786790262095907) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 7895990184446622285868) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 1130504672546062372) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711436585663037500) (lf 16509747248) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12282159251) (lf 963880284506996808) (lf 12282159251) (lf 12282159251)) (node (lf 532541) (lf 8265042165009354391606) (lf 532541) (lf 532541)) (node (lf 1827019) (lf 1130537659237564472) (lf 1827019) (lf 1827019)) (node (lf 3227941) (lf 1044953867785797680) (lf 3227941) (lf 3227941))) (node (node (lf 95119098552453) (lf 9297942718657935556624) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747289221) (lf 1062934733338279944) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 78074452492296) (lf 15906676933) (lf 15906676933)) (lf 3539291)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 127004935774343) (lf 7896125277042280857616) (lf 127004935774343) (lf 127004935774343)) (node (lf 4899528773) (lf 137998104920076) (lf 4899528773) (lf 4899528773)) (node (lf 15638257831) (lf 8707610875103090622472) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731907717) (lf 918821190502998046) (lf 9731907717) (lf 9731907717)) (node (lf 96218744414351) (lf 783720904437121068) (lf 96218744414351) (lf 96218744414351)) (node (lf 909327) (lf 1130493676490096662) (lf 909327) (lf 909327)) (node (lf 2007157) (lf 129751902421006) (lf 2007157) (lf 2007157))) (node (node (lf 783713206245908614) (lf 864791194952532022) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802102669463) (lf 7822338316140471222316) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881991) (lf 1130504672680280102) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304157438144) (lf 127556637229126) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 12416360585) (lf 1008923970718318659) (lf 12416360585) (lf 12416360585)) (node (lf 516143) (lf 7896161332227578953792) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 1130522267014070342) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 9076897063737167347768) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 128104447385737) (lf 963862689837924382) (lf 128104447385737) (lf 128104447385737)) (node (lf 7047159881) (lf 140747891376140) (lf 7047159881) (lf 7047159881)) (node (lf 1049465172316979368) (lf 1153030365385375752) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476787339) (lf 109964250382408) (lf 11476787339) (lf 11476787339)) (node (lf 1369121227842879504) (lf 918834390816620598) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1728595) (lf 16845668388) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 108861718052886) (lf 7986667575) (lf 7986667575))) (node (node (lf 79724123619464) (lf 900827140743299136) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416639145) (lf 7379562416274619760686) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 1130538757541249062) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 135255768875116) (lf 3227913) (lf 3227913))) (node (node (lf 19059408908) (lf 8264852992934283558928) (lf 19059408908) (lf 19059408908)) (node (lf 141300197744825) (lf 9298167931624653324364) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990885) (lf 1071975468972752984) (lf 1990885) (lf 1990885)) (node (lf 3506497) (lf 9002983994349209714758) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543577607) (lf 819734300642795536) (lf 1543577607) (lf 1543577607)) (node (lf 8633859947400709554314) (lf 7822203200455068467230) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044945627757707400) (lf 972862741193359374) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639725) (lf 9395634188) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552835723) (lf 900827139401121836) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416491669) (lf 963882481718313036) (lf 12416491669) (lf 12416491669)) (node (lf 64327135043605) (lf 16846258284) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852597337) (lf 101166210285606) (lf 7852597337) (lf 7852597337))) (node (node (lf 14295408787) (lf 1135012667535654947) (lf 14295408787) (lf 14295408787)) (node (lf 1564843) (lf 8265105211006091182126) (lf 1564843) (lf 1564843)) (node (lf 15101272277) (lf 138005084799024) (lf 15101272277) (lf 15101272277)) (node (lf 3391773) (lf 8560181054193896308774) (lf 3391773) (lf 3391773))) (node (node (lf 352291) (lf 7527046280379342618640) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 85221278351368) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1099009161364930670) (lf 7047258181) (lf 7047258181)) (node (lf 3162451) (lf 1153056760509939822) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355901063) (lf 1008895936393117712) (lf 13355901063) (lf 13355901063)) (node (lf 130304812884109) (lf 9298023791147809767454) (lf 130304812884109) (lf 130304812884109)) (node (lf 12249124496039062568972) (lf 1130494775867523092) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131407344877742) (lf 9076626823570268815372) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3154239499) (lf 900815593925050414) (lf 3154239499) (lf 3154239499)) (node (lf 34638441930791) (lf 7527091331768779194412) (lf 34638441930791) (lf 34638441930791)) (node (lf 9002984002601856041108) (lf 1130512369127571492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141304224719085) (lf 118759604551736) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429708439) (lf 954875282128011340) (lf 14429708439) (lf 14429708439)) (node (lf 1024061) (lf 8265060179407863906358) (lf 1024061) (lf 1024061)) (node (lf 2056403) (lf 1130512371275055172) (lf 2056403) (lf 2056403)) (node (lf 3162407) (lf 1108004263508508720) (lf 3162407) (lf 3162407))) (node (node (lf 125905424130181) (lf 7822239221555506102288) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412634141899923931268) (lf 1098963530357309448) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 8707502788712033533960) (lf 15369543845) (lf 15369543845)) (lf 3490145)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 8486322024707362447522) (lf 8265096187314162008080) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5973286983) (lf 1130512367516958732) (lf 5973286983) (lf 5973286983)) (node (lf 16577781959) (lf 140746615554056) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490004101) (lf 963857187447791646) (lf 13490004101) (lf 13490004101)) (node (lf 131403384938639) (lf 918828893258481708) (lf 131403384938639) (lf 131403384938639)) (node (lf 1504262753647902734) (lf 882790749182656534) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 139104664576213) (lf 8781388847497343172622) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 26939175854093) (lf 963870386754863158) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651925142) (lf 7896161321232462676012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 1130512369261789222) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227907) (lf 135253218738246) (lf 3227907) (lf 3227907))) (node (node (lf 101165137297544) (lf 1135024766928781398) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953575583) (lf 9298122889031309770816) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942040) (lf 1130533262130511942) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309875) (lf 9076689904751377694788) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 1044928033423917192) (lf 6715389548831227346974) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119310502125765) (lf 10403037198) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040960235) (lf 9002983960264349253640) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140957195) (lf 123156577935456) (lf 1140957195) (lf 1140957195)) (node (lf 11289920813158002606098) (lf 900825489865244736) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102158438002440724053245970) (lf 2056240) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 135805928259798) (lf 7305658333195195957270) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1543675923) (lf 918841539252813888) (lf 1543675923) (lf 1543675923)) (node (lf 12953526441) (lf 8265006131814288850990) (lf 12953526441) (lf 12953526441)) (node (lf 6510288983) (lf 138001863180336) (lf 6510288983) (lf 6510288983)) (node (lf 3244301) (lf 135256305746036) (lf 3244301) (lf 3244301))) (node (node (lf 157234323775510) (lf 819747500822282256) (lf 157234323775510) (lf 157234323775510)) (node (lf 140750441922748) (lf 9298167937122211463254) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990887) (lf 140751985139800) (lf 1990887) (lf 1990887)) (node (lf 3195205) (lf 9076843028238220197958) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617368583) (lf 864780748316999696) (lf 2617368583) (lf 2617368583)) (node (lf 24741897609229) (lf 7084369466302363254814) (lf 24741897609229) (lf 24741897609229)) (node (lf 630859) (lf 1062934733740933134) (lf 630859) (lf 630859)) (node (lf 15906676909) (lf 118756651761676) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835717) (lf 954857684640227372) (lf 112711552835717) (lf 112711552835717)) (node (lf 16443220117) (lf 1135023665605214292) (lf 16443220117) (lf 16443220117)) (node (lf 12544308434414017740820) (lf 16510050422) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1693418338862825560) (lf 17181229094) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1745045) (lf 918844280247222307) (lf 1745045) (lf 1745045)) (node (lf 1466523) (lf 7527136373262611120182) (lf 1466523) (lf 1466523)) (node (lf 680011) (lf 1130511270958104632) (lf 680011) (lf 680011)) (node (lf 3522845) (lf 1044936275599491120) (lf 3522845) (lf 3522845))) (node (node (lf 1400995) (lf 9297933711458680799248) (lf 1400995) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 882790748243132424) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693605) (lf 140753461534830) (lf 7315693605) (lf 7315693605)) (lf 3359063))) (node (node (node (lf 1188959098322862084) (lf 1134986279256612880) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1062952877763674252) (lf 8265042151815214858270) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960629957) (lf 891797948303196180) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248919785) (lf 8707836057283482812428) (lf 17248919785) (lf 17248919785))) (node (node (lf 81604190059559036492267526) (lf 918841538044854318) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 30239992635415) (lf 9297978762848117375020) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587207) (lf 1130531060825522212) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445872513900345000124) (lf 134152767569976) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100615985488019) (lf 1008918473160097827) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548461) (lf 8265105215404137693238) (lf 1548461) (lf 1548461)) (node (lf 9224371956932425629850) (lf 1130531062973005892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3309863) (lf 140753998102576) (lf 3309863) (lf 3309863))) (node (node (lf 8412490009117514285188) (lf 7379562399781945344016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5839069255) (lf 140747891343368) (lf 5839069255) (lf 5839069255)) (node (lf 7986815079) (lf 9127198728) (lf 7986815079) (lf 7986815079)) (lf 3309923))))) (node (node (node (node (node (lf 90119) (lf 3309929) (lf 90119) (lf 90119)) (node (lf 10847144912192639614982) (lf 9298023783451228373008) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023044231) (lf 10403020812) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 127552476479496) (lf 7449927719) (lf 7449927719))) (node (node (lf 1188989885118226436) (lf 819744752982736926) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 26941189316623) (lf 9298077834343338311710) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062962225558880396) (lf 1071941933398343700) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17181802728) (lf 91268994875406) (lf 17181802728) (lf 17181802728))) (node (node (lf 96217938927759) (lf 1008901984982138926) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730989123407855638) (lf 8265006130714777223212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 1098968479434702884) (lf 65426780905495) (lf 65426780905495)) (node (lf 25636552766) (lf 127556503011396) (lf 25636552766) (lf 25636552766))) (node (node (lf 7896026205551422750854) (lf 1135019264605519939) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592303) (lf 7896107289032050409536) (lf 4362592303) (lf 4362592303)) (node (lf 16980353237) (lf 1098986071620747332) (lf 16980353237) (lf 16980353237)) (node (lf 3391789) (lf 9076689898154307928120) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 774711505488019486) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 1130533258238197772) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353597059760200) (lf 8707745983091911983112) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13490266249) (lf 1134993975838007326) (lf 13490266249) (lf 13490266249)) (node (lf 1071961176664260750) (lf 864786797241565230) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 598033) (lf 1044920335768289302) (lf 598033) (lf 598033)) (node (lf 16443547861) (lf 107762072190996) (lf 16443547861) (lf 16443547861))) (node (node (lf 26939175837705) (lf 1008913531129298998) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362543159) (lf 9298167914032467279916) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 1062940781927301158) (lf 135804116066455) (lf 135804116066455)) (node (lf 3449251) (lf 135254426697816) (lf 3449251) (lf 3449251))) (node (node (lf 118759605043336) (lf 6420178585559972954128) (lf 118759605043336) (lf 118759605043336)) (node (lf 35738356228145) (lf 9298077857433082495048) (lf 35738356228145) (lf 35738356228145)) (node (lf 140752589652184) (lf 1107994370387132486) (lf 140752589652184) (lf 140752589652184)) (node (lf 3506491) (lf 9002983993249698086980) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 711647910458277904) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 7895981169550786134046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147913) (lf 1130494775464869902) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 9003074032256896827400) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217707533) (lf 783720904101576748) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308953267) (lf 1135012670488936512) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 13288824902) (lf 14430134419) (lf 14430134419)) (node (lf 1112522164304265398) (lf 101166076067876) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10134659219) (lf 963875879145439267) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371881738282) (lf 8265042160611307880494) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 123709622509781) (lf 127553751547952) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195157) (lf 8707755005684329529380) (lf 3195157) (lf 3195157))) (node (node (lf 855771350710796430) (lf 963862688898400272) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 581699) (lf 1130484879457419272) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 1099005862830047336) (lf 1925283) (lf 1925283)) (node (lf 3162439) (lf 8781695132953935151192) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 918813493921341456) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 8264961087021922041886) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053954476615417994) (lf 1107970730014720014) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590573) (lf 7305649320498383061004) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891447050372) (lf 1135014320024813612) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098979476094877844) (lf 7084333445201925619756) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 119311307415701) (lf 1130494776941264932) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056427) (lf 15570108464) (lf 2056427) (lf 2056427))) (node (node (lf 10256632915856606773254) (lf 954873085252239432) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9224227824150015983770) (lf 7527172402059630149686) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056413) (lf 1071957876786708536) (lf 2056413) (lf 2056413)) (node (lf 3522847) (lf 140750642249776) (lf 3522847) (lf 3522847))) (node (node (lf 10773348923200854310916) (lf 7822203192758487072784) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342661) (lf 1130522262853320712) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 76974940848136) (lf 15638241477) (lf 15638241477)) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 8265042144118633463824) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 747682759690207244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 8707601867903835865096) (lf 16040927463) (lf 16040927463))) (node (node (lf 11342520455) (lf 878307491057238046) (lf 11342520455) (lf 11342520455)) (node (lf 91276186993368266130636814) (lf 8265105202209998159902) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 614471) (lf 140747891441684) (lf 614471) (lf 614471)) (node (lf 16577880275) (lf 108861181181966) (lf 16577880275) (lf 16577880275))) (node (node (lf 711647915559436422) (lf 1135002771931029550) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015777091751) (lf 7896107278036934131756) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419007622332438) (lf 140748495478820) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249050817) (lf 135253084520516) (lf 17249050817) (lf 17249050817))) (node (node (lf 12416376969) (lf 1135023665269669972) (lf 12416376969) (lf 12416376969)) (node (lf 4228309023) (lf 7896125303430559924288) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 140750642962500) (lf 15101321375) (lf 15101321375)) (node (lf 3457327) (lf 9003056044246666379320) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402121) (lf 900812295054622750) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745221) (lf 1130537656284774412) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241449) (lf 7969885227341442498568) (lf 15638241449) (lf 15638241449))) (node (node (lf 9597722763) (lf 95668787241006) (lf 9597722763) (lf 9597722763)) (node (lf 26941189365777) (lf 1008901985317683246) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510190609) (lf 1130537656955863062) (lf 6510190609) (lf 6510190609)) (node (lf 974951) (lf 135249863294996) (lf 974951) (lf 974951))) (node (node (lf 79724190736521) (lf 900825483422728227) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515703) (lf 7896026214343152943150) (lf 1515703) (lf 1515703)) (node (lf 9076770979996205891734) (lf 1098969578946330662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3383707) (lf 135255500439656) (lf 3383707) (lf 3383707))) (node (node (lf 156134677839884) (lf 7526983229984559317008) (lf 156134677839884) (lf 156134677839884)) (node (lf 1441187619047702576) (lf 9298167929425630068808) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 106994141370981130044981282) (lf 1044953871208480856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408193) (lf 8560262136579375169606) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7231862348606289805445) (lf 774708755769425936) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452171) (lf 7084333437505344225310) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 882790748645785614) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726093) (lf 675616913140924428) (lf 15906726093) (lf 15906726093))) (node (node (lf 81000834017446539126980612) (lf 878307491996762156) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16443138213) (lf 1008916278968844360) (lf 16443138213) (lf 16443138213)) (node (lf 64327403610181) (lf 15570526312) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986815065) (lf 135250937036836) (lf 7986815065) (lf 7986815065))) (node (node (lf 5704425477) (lf 1008911880586788928) (lf 5704425477) (lf 5704425477)) (node (lf 1548443) (lf 7896161322331974303790) (lf 1548443) (lf 1548443)) (node (lf 15101272279) (lf 130852286480432) (lf 15101272279) (lf 15101272279)) (node (lf 3211543) (lf 7305739406784581795878) (lf 3211543) (lf 3211543))) (node (node (lf 8191210140077751713934) (lf 6715389541134645952528) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 1130493675550572552) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 140753058881640) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 9076897081329353392216) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208351879) (lf 954870333050617872) (lf 11208351879) (lf 11208351879)) (node (lf 95119232770189) (lf 7822284265248361283614) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167947789) (lf 738675560972320788) (lf 5167947789) (lf 5167947789)) (node (lf 909359) (lf 972854491231944716) (lf 909359) (lf 909359))) (node (node (lf 2080514063) (lf 864786796906020910) (lf 2080514063) (lf 2080514063)) (node (lf 31339772796967) (lf 8264925065921484406828) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 882795697320525860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 208915598835772) (lf 2097200) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 14429642899) (lf 1008916280780783688) (lf 14429642899) (lf 14429642899)) (node (lf 8389140541) (lf 9298059833138968330294) (lf 8389140541) (lf 8389140541)) (node (lf 2056415) (lf 1130538758749208632) (lf 2056415) (lf 2056415)) (node (lf 3260709) (lf 1062968266563715120) (lf 3260709) (lf 3260709))) (node (node (lf 125905692598437) (lf 7084369458605781860368) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840311429) (lf 1130533257969762312) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676901) (lf 6789041405042750504968) (lf 15906676901) (lf 15906676901)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 8265060158517142978576) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 1130504670935449612) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 882780298319101960) (lf 16577847527) (lf 16577847527))) (node (node (lf 92918464454789) (lf 918841536971112478) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384971431) (lf 819749701456150572) (lf 131403384971431) (lf 131403384971431)) (node (lf 5033746447) (lf 85222217875478) (lf 5033746447) (lf 5033746447)) (node (lf 8389566579) (lf 130851414065166) (lf 8389566579) (lf 8389566579))) (node (node (lf 783713206178758790) (lf 900819985864613942) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968320663) (lf 7896125292435443646508) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653084887) (lf 882796796832153638) (lf 135804653084887) (lf 135804653084887)) (node (lf 3162371) (lf 129755660517446) (lf 3162371) (lf 3162371))) (node (node (lf 14563844233) (lf 1008923977362178134) (lf 14563844233) (lf 14563844233)) (node (lf 516127) (lf 8265096213702441074752) (lf 516127) (lf 516127)) (node (lf 23623114840) (lf 1044943975603830854) (lf 23623114840) (lf 23623114840)) (node (lf 3244337) (lf 1153056756886061112) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160329) (lf 1008898686111711262) (lf 128105521160329) (lf 128105521160329)) (node (lf 5973286921) (lf 140754333827084) (lf 5973286921) (lf 5973286921)) (node (lf 7449976939) (lf 8560262102494514708488) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 112161460944963) (lf 13624270987) (lf 13624270987)) (node (lf 11215908654132681342992) (lf 963870387090407478) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839167571) (lf 11141341222) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 118757322850326) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731948684) (lf 918839882200645667) (lf 9731948684) (lf 9731948684)) (node (lf 12953526441) (lf 7527136368864564609070) (lf 12953526441) (lf 12953526441)) (node (lf 48934106603593) (lf 140748629696550) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293449) (lf 17181802604) (lf 3293449) (lf 3293449))) (node (node (lf 156134677839884) (lf 9297870661063897497616) (lf 156134677839884) (lf 156134677839884)) (node (lf 106115624304824) (lf 8265105231896812109908) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876163) (lf 1130534362850115672) (lf 1876163) (lf 1876163)) (node (lf 3522881) (lf 9076770970644182138950) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 819734301515366416) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 7895990176750040891422) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258696) (lf 1130522263255973902) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 130307900154029) (lf 101164465455116) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95117487743109) (lf 918828892922937388) (lf 95117487743109) (lf 95117487743109)) (node (lf 16443187365) (lf 1008918477992099916) (lf 16443187365) (lf 16443187365)) (node (lf 12544308436063486623812) (lf 15973179502) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7852597305) (lf 129753513033766) (lf 7852597305) (lf 7852597305))) (node (node (lf 14295408787) (lf 1135012670153392192) (lf 14295408787) (lf 14295408787)) (node (lf 1564827) (lf 9298122879135705120814) (lf 1564827) (lf 1564827)) (node (lf 14564368585) (lf 135250333057072) (lf 14564368585) (lf 14564368585)) (node (lf 3440925) (lf 9076689888258703278118) (lf 3440925) (lf 3440925))) (node (node (lf 417827) (lf 7822194185559232315408) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 137997836484616) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1130537662861443182) (lf 7047258149) (lf 7047258149)) (lf 3375445))) (node (node (node (lf 13356032135) (lf 1008885487811190800) (lf 13356032135) (lf 13356032135)) (node (lf 846771849111306380) (lf 7527172388865490616350) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871749) (lf 137998641790996) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960233) (lf 1153022669072302092) (lf 16040960233) (lf 16040960233))) (node (node (lf 25840603750407) (lf 900827139535339566) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339772698647) (lf 7822239236948668891180) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 972867689868099620) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224653501) (lf 127555697705016) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12282159239) (lf 954875276826345539) (lf 12282159239) (lf 12282159239)) (node (lf 1581245) (lf 9298077847537477845046) (lf 1581245) (lf 1581245)) (node (lf 1728667) (lf 972885282054144068) (lf 1728667) (lf 1728667)) (node (lf 3211559) (lf 140751984590896) (lf 3211559) (lf 3211559))) (node (node (lf 11611185285) (lf 7896026197850478526480) (lf 11611185285) (lf 11611185285)) (node (lf 8412670170696942895236) (lf 1130537656016338952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 6124994647185017716744) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 9298113855443775946768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028807) (lf 972862741059141644) (lf 7047028807) (lf 7047028807)) (node (lf 16577781927) (lf 1153022668803866632) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261111941) (lf 963877533244899358) (lf 110512261111941) (lf 110512261111941)) (node (lf 131404458745999) (lf 963864889532268588) (lf 131404458745999) (lf 131404458745999)) (node (lf 630857) (lf 1130511268676403222) (lf 630857) (lf 630857)) (node (lf 16980549875) (lf 7231952417295469838350) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140973581) (lf 963870381587324982) (lf 1140973581) (lf 1140973581)) (node (lf 9076626847213796245654) (lf 8265096202707324796972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 972868789379727398) (lf 135804116164807) (lf 135804116164807)) (node (lf 3260675) (lf 17181491270) (lf 3260675) (lf 3260675))) (node (node (lf 118757323341960) (lf 1135030262339436640) (lf 118757323341960) (lf 118757323341960)) (node (lf 12819292335) (lf 9298167925027583557696) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095064) (lf 1071965573368102982) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424567) (lf 1153030369411907652) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468488) (lf 7084324430306089467934) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595147973) (lf 16845488142) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 1153040260990173192) (lf 15906726091) (lf 15906726091))) (node (node (lf 3020005387) (lf 123156577386563) (lf 3020005387) (lf 3020005387)) (node (lf 1499315) (lf 918839888374759488) (lf 1499315) (lf 1499315)) (node (lf 14430150867) (lf 12349300792) (lf 14430150867) (lf 14430150867)) (node (lf 135805928259766) (lf 8560181045397803286550) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 3422724115) (lf 954868679756480547) (lf 3422724115) (lf 3422724115)) (node (lf 516157) (lf 9298023799943902789678) (lf 516157) (lf 516157)) (node (lf 5973401673) (lf 108862053597232) (lf 5973401673) (lf 5973401673)) (node (lf 3162383) (lf 17181884534) (lf 3162383) (lf 3162383))) (node (node (lf 157234323775502) (lf 864783497096069136) (lf 157234323775502) (lf 157234323775502)) (node (lf 140750441922744) (lf 698134917183275016) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892547) (lf 1062977065811017832) (lf 1892547) (lf 1892547)) (node (lf 3227973) (lf 1153049061244076102) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617434119) (lf 864770297789153296) (lf 2617434119) (lf 2617434119)) (node (lf 59926403964941) (lf 7379517371482252951582) (lf 59926403964941) (lf 59926403964941)) (node (lf 876619) (lf 1130533258372415502) (lf 876619) (lf 876619)) (node (lf 16980484301) (lf 129751768203276) (lf 16980484301) (lf 16980484301))) (node (node (lf 774698310208405636) (lf 963864884029186092) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16443023509) (lf 1008923975550238806) (lf 16443023509) (lf 16443023509)) (node (lf 12544308436063486509076) (lf 16846340214) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1693418338862694456) (lf 12348489776) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 14295408773) (lf 918844286085726280) (lf 14295408773) (lf 14295408773)) (node (lf 2056371) (lf 7822284278442500816950) (lf 2056371) (lf 2056371)) (node (lf 23220338762) (lf 1130512370469748792) (lf 23220338762) (lf 23220338762)) (node (lf 3359007) (lf 1107986671322202160) (lf 3359007) (lf 3359007))) (node (node (lf 1466531) (lf 6715398548333900709904) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 1130511267736879112) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 1130538762775740532) (lf 7852564549) (lf 7852564549)) (lf 3408215))) (node (node (node (lf 9740205138888510980100) (lf 1135014318145765392) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709974640019669132) (lf 9298059819944828796958) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 1130512368053829652) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753462198504) (lf 9076770938758344933388) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 87420906365067) (lf 954858784151855150) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424633258023) (lf 7379562415175108132908) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254343) (lf 1062939682415673380) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445872513899808129212) (lf 135252279214136) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118208171532435) (lf 1008918477656555596) (lf 118208171532435) (lf 118208171532435)) (node (lf 2072765) (lf 9298122883533751631926) (lf 2072765) (lf 2072765)) (node (lf 15101305045) (lf 1062957274601717828) (lf 15101305045) (lf 15101305045)) (node (lf 3326247) (lf 7305793459875714990136) (lf 3326247) (lf 3326247))) (node (node (lf 1368103) (lf 7527136352371890192400) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 698136016963354636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 101164197019656) (lf 7047274567) (lf 7047274567)) (lf 3342691))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 7527172381168909221904) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575462789314) (lf 16845471756) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 129751499767816) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731907719) (lf 878301993499017246) (lf 9731907719) (lf 9731907719)) (node (lf 61026184060967) (lf 7896161313535881281566) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097464460) (lf 1130534358286712852) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7986913395) (lf 9529851918) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911371) (lf 1008901980485607470) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104703966975552176150) (lf 9298023798844391161900) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104419557713788998) (lf 1130537657895387172) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 25636487230) (lf 129755526299716) (lf 25636487230) (lf 25636487230))) (node (node (lf 10134659209) (lf 963886874261880899) (lf 10134659209) (lf 10134659209)) (node (lf 4362592287) (lf 8265042170506912530496) (lf 4362592287) (lf 4362592287)) (node (lf 16980353229) (lf 1130537660042870852) (lf 16980353229) (lf 16980353229)) (node (lf 3457325) (lf 8560262128882793775160) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402149) (lf 783718704742776862) (lf 128104447402149) (lf 128104447402149)) (node (lf 5973286981) (lf 1071941932861472780) (lf 5973286981) (lf 5973286981)) (node (lf 15638257865) (lf 9002893888271801679880) (lf 15638257865) (lf 15638257865))) (node (node (lf 7379454313395251101828) (lf 1135014319085289502) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071961176664227982) (lf 900815594260594734) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 794641) (lf 1130531059885998102) (lf 794641) (lf 794641)) (node (lf 1135041812513980628) (lf 108861583835156) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1140957193) (lf 1135007172595253302) (lf 1140957193) (lf 1140957193)) (node (lf 171528109367350) (lf 7084369475098456277038) (lf 171528109367350) (lf 171528109367350)) (node (lf 9076798002144061571270) (lf 1130533259983028262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3482023) (lf 17181638744) (lf 3482023) (lf 3482023))) (node (node (lf 1302683) (lf 6715326490739862650896) (lf 1302683) (lf 1302683)) (node (lf 11806208975238779568176) (lf 7896161336625625464904) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843877) (lf 1130538759688732742) (lf 843877) (lf 843877)) (node (lf 3522875) (lf 1153040265016705092) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 92369916657680) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 8264916051025648255006) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 85221681004558) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429788191944845590572) (lf 78074720927756) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3020005381) (lf 819749701120606252) (lf 3020005381) (lf 3020005381)) (node (lf 12416606373) (lf 918844286421270600) (lf 12416606373) (lf 12416606373)) (node (lf 16309182611) (lf 16845946950) (lf 16309182611) (lf 16309182611)) (node (lf 7986913385) (lf 107763145932836) (lf 7986913385) (lf 7986913385))) (node (node (lf 7748434236364146507923) (lf 963875884313002048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564861) (lf 9298059828740921819182) (lf 1564861) (lf 1564861)) (node (lf 119311441764553) (lf 138004279394352) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277077) (lf 8707836070477622345764) (lf 3277077) (lf 3277077))) (node (node (lf 999886538786652302) (lf 1008898685172187152) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 614467) (lf 1130485978969063432) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1130537662458789992) (lf 1990851) (lf 1990851)) (node (lf 3293511) (lf 9003056061838852423768) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208302727) (lf 918823943845543952) (lf 11208302727) (lf 11208302727)) (node (lf 90671650296583557193433100) (lf 9297978755151535980574) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 1130538755930636302) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 7969732107153134878732) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891648401540) (lf 819750800632234030) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1098981675118133396) (lf 7379481350381815316524) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 134704738771093) (lf 90170355744804) (lf 134704738771093) (lf 134704738771093)) (node (lf 2072701) (lf 15838576688) (lf 2072701) (lf 2072701))) (node (node (lf 10256777044238822162438) (lf 963880282359513160) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548349) (lf 7822320307239519846454) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 1130534360702631992) (lf 1810587) (lf 1810587)) (node (lf 3178789) (lf 972886377069330480) (lf 3178789) (lf 3178789))) (node (node (lf 1315106069256880132) (lf 7895990169053459496976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 117111478853765) (lf 1044920334828765192) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 8707493781512778776584) (lf 15638241445) (lf 15638241445)) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1597573) (lf 1597573)) (node (lf 100616656707719) (lf 9298059812248247402512) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575395639430) (lf 1130494775330652172) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 7305658325498614562824) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004103) (lf 900806791725080606) (lf 13490004103) (lf 13490004103)) (node (lf 91277957943850287122169870) (lf 9298122870339612098590) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 909383) (lf 16845553686) (lf 909383) (lf 909383)) (node (lf 16577880243) (lf 118756785979406) (lf 16577880243) (lf 16577880243))) (node (node (lf 783705509597364358) (lf 1135014320159031342) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 101717107859607) (lf 8265042159511796252716) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 91269867372582) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224555201) (lf 17181474884) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 14563860617) (lf 1135023662652096579) (lf 14563860617) (lf 14563860617)) (node (lf 516151) (lf 8265060184905422045248) (lf 516151) (lf 516151)) (node (lf 14967038111) (lf 140754334285892) (lf 14967038111) (lf 14967038111)) (node (lf 3506479) (lf 9076843020541638803512) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 101716168319113) (lf 918826693564137502) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166948361) (lf 1107970729880502284) (lf 48933166948361) (lf 48933166948361)) (node (lf 128108474212521) (lf 8560181037701221892104) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476770955) (lf 100066833752118) (lf 11476770955) (lf 11476770955)) (node (lf 35737416622097) (lf 864791195288076342) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510157841) (lf 1130538756467507222) (lf 6510157841) (lf 6510157841)) (node (lf 974935) (lf 1153040261795479572) (lf 974935) (lf 974935))) (node (node (lf 79724123619464) (lf 900825489529700416) (lf 79724123619464) (lf 79724123619464)) (node (lf 106115288719529) (lf 8264961095818015064110) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798002144061472918) (lf 1130537658029604902) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178761) (lf 17181769832) (lf 3178761) (lf 3178761))) (node (node (lf 19059081228) (lf 7822131135164449013776) (lf 19059081228) (lf 19059081228)) (node (lf 1441187619047669808) (lf 7896161338824648720460) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892581) (lf 1130531064315183192) (lf 1892581) (lf 1892581)) (node (lf 3440961) (lf 8707836089169320017990) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 878296495001272336) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 7379481342685233922078) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296258756) (lf 891797947900542990) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726061) (lf 90169349013516) (lf 15906726061) (lf 15906726061))) (node (node (lf 95117487743115) (lf 900814488306286627) (lf 95117487743115) (lf 95117487743115)) (node (lf 12685090981) (lf 1135017068535447624) (lf 12685090981) (lf 12685090981)) (node (lf 48933972254741) (lf 16846225512) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986815033) (lf 17181212708) (lf 7986815033) (lf 7986815033))) (node (node (lf 1243039678052057092) (lf 1008911876090257472) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 2056381) (lf 8265096203806836424750) (lf 2056381) (lf 2056381)) (node (lf 14564384969) (lf 138004682096688) (lf 14564384969) (lf 14564384969)) (node (lf 3277079) (lf 7969822193439333613606) (lf 3277079) (lf 3277079))) (node (node (lf 303139) (lf 7084324422609508073488) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 747682759421771784) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1130534364192292972) (lf 7315726437) (lf 7315726437)) (node (lf 3457359) (lf 1153056759033544792) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355835527) (lf 963849490866397200) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884133) (lf 7896071241543333707806) (lf 130304812884133) (lf 130304812884133)) (node (lf 7315496973) (lf 1130493676355878932) (lf 7315496973) (lf 7315496973)) (node (lf 16040943791) (lf 1107962482066325516) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 864786790463569966) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796951) (lf 7084369473998944649260) (lf 31339772796951) (lf 31339772796951)) (node (lf 8117540287063797563540) (lf 1130511269615927332) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 208915598770236) (lf 107764488110136) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 10671546503) (lf 1135017065582231619) (lf 10671546503) (lf 10671546503)) (node (lf 499757) (lf 7822338321638029361206) (lf 499757) (lf 499757)) (node (lf 1826971) (lf 140754334187576) (lf 1826971) (lf 1826971)) (node (lf 3309861) (lf 1071975465952673840) (lf 3309861) (lf 3309861))) (node (node (lf 11342749829) (lf 7379517363785671557136) (lf 11342749829) (lf 11342749829)) (node (lf 8412670172896167502018) (lf 1071941932593037320) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 7305550239107557474312) (lf 16443547845) (lf 16443547845)) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 9298077826646756917264) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 882790748511567884) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 891787497708060680) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499205) (lf 954849988058832926) (lf 110510650499205) (lf 110510650499205)) (node (lf 105015105872015) (lf 864785697729937452) (lf 105015105872015) (lf 105015105872015)) (node (lf 7449698319) (lf 137998776008726) (lf 7449698319) (lf 7449698319)) (node (lf 8389566565) (lf 135249460641806) (lf 8389566565) (lf 8389566565))) (node (node (lf 1187857) (lf 900827140072210486) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 8265060173910305767468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415303) (lf 1130511269750145062) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195139) (lf 130855172161606) (lf 3195139) (lf 3195139))) (node (node (lf 14564139157) (lf 1135024764781297750) (lf 14564139157) (lf 14564139157)) (node (lf 12953575607) (lf 9298113881832055013440) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490649) (lf 1130531063107223622) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309873) (lf 7969885260326791331908) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 828755251310133384) (lf 1134999475678314526) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7047028745) (lf 698140415144149006) (lf 7047028745) (lf 7047028745)) (node (lf 7315742763) (lf 8707836055084459556872) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 112163273637964) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369129474381414416) (lf 1008906383364194358) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5704933395) (lf 16845684774) (lf 5704933395) (lf 5704933395)) (node (lf 135805995245751) (lf 135249997512726) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 9731948680) (lf 918839888039215168) (lf 9731948680) (lf 9731948680)) (node (lf 1581241) (lf 7822284274044454305838) (lf 1581241) (lf 1581241)) (node (lf 5973401685) (lf 138001057775664) (lf 5973401685) (lf 5973401685)) (node (lf 3326217) (lf 135255903092846) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 774711504548495376) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 9298122900026426048596) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876131) (lf 1130537661385048152) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 1153040265150922822) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 878301992559493136) (lf 4764803079) (lf 4764803079)) (node (lf 26941055131661) (lf 8264925058224903012382) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044953874296242312) (lf 1044920335231418382) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16980484325) (lf 107761535320076) (lf 16980484325) (lf 16980484325))) (node (node (lf 112709673787525) (lf 918841537910636588) (lf 112709673787525) (lf 112709673787525)) (node (lf 16443187349) (lf 1135019267558703180) (lf 16443187349) (lf 16443187349)) (node (lf 12544182333624451366932) (lf 16846274670) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7852466233) (lf 130853024677926) (lf 7852466233) (lf 7852466233))) (node (node (lf 1220741) (lf 1135012667535679552) (lf 1220741) (lf 1220741)) (node (lf 2056383) (lf 9298167915131978907694) (lf 2056383) (lf 2056383)) (node (lf 15101272265) (lf 138005219033136) (lf 15101272265) (lf 15101272265)) (node (lf 3473693) (lf 9076770953051996094502) (lf 3473693) (lf 3473693))) (node (node (lf 1351843) (lf 7895981161854204739600) (lf 1351843) (lf 1351843)) (node (lf 55531042086981) (lf 828747552714588168) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 1108016360619688046) (lf 7852630117) (lf 7852630117)) (lf 3391829))) (node (node (node (lf 7305658333200028598407) (lf 1008913528579162128) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062952877763674276) (lf 7822320294045380313118) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 112713566560397) (lf 882790749048438804) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248936173) (lf 7969885229540465754124) (lf 17248936173) (lf 17248936173))) (node (node (lf 2080497671) (lf 918829992434565166) (lf 2080497671) (lf 2080497671)) (node (lf 65424767508519) (lf 7896026213243641315372) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834291348) (lf 1130522264732368932) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445872513900345131228) (lf 129754720993336) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429642887) (lf 954875284275494988) (lf 14429642887) (lf 14429642887)) (node (lf 12953559213) (lf 8265096208204882935862) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 1130522266879852612) (lf 2056395) (lf 2056395)) (node (lf 3227943) (lf 1108013059601662000) (lf 3227943) (lf 3227943))) (node (node (lf 15369347237) (lf 8264961079325340647440) (lf 15369347237) (lf 15369347237)) (node (lf 8412670172895966150788) (lf 1107970729612066824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 7305586267904576503816) (lf 1892455) (lf 1892455)) (lf 3539297)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 8265105194513416765456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4899528713) (lf 1044920335097200652) (lf 4899528713) (lf 4899528713)) (node (lf 15503777959) (lf 7305793433487435923464) (lf 15503777959) (lf 15503777959))) (node (node (lf 11342585993) (lf 1008893184392585246) (lf 11342585993) (lf 11342585993)) (node (lf 855780147877691534) (lf 1008900885806055468) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 794701) (lf 891797948437413910) (lf 794701) (lf 794701)) (node (lf 16443662549) (lf 7305739393590442262542) (lf 16443662549) (lf 16443662549))) (node (node (lf 26939175854089) (lf 963877534855512118) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651826838) (lf 9298113870836938735660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 1130522264866586662) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 127557845188696) (lf 3318163) (lf 3318163))) (node (node (lf 118759605059732) (lf 1135030264486920288) (lf 118759605059732) (lf 118759605059732)) (node (lf 12819292319) (lf 7822338331533634011208) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942040) (lf 1130534361642156102) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277113) (lf 8560262135479863541828) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221568645) (lf 107214061027363) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962452104) (lf 7379472335485979164702) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 110514274869385) (lf 738675560569667598) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 8707908112678497615880) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167489035) (lf 123158389915744) (lf 5167489035) (lf 5167489035)) (node (lf 1466515) (lf 954868685393788992) (lf 1466515) (lf 1466515)) (node (lf 16309199059) (lf 16845832248) (lf 16309199059) (lf 16309199059)) (node (lf 135805928128694) (lf 8560262110191096102934) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 5570207763) (lf 954868685058244672) (lf 5570207763) (lf 5570207763)) (node (lf 499763) (lf 7527172397661583638574) (lf 499763) (lf 499763)) (node (lf 6510288981) (lf 138001997414448) (lf 6510288981) (lf 6510288981)) (node (lf 3490067) (lf 891802890870849572) (lf 3490067) (lf 3490067))) (node (node (lf 1288063580368977934) (lf 900812294115098640) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 140750441906360) (lf 1130480481410842632) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892515) (lf 1130533264412213352) (lf 1892515) (lf 1892515)) (node (lf 3260741) (lf 9076870049835984470086) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764917767) (lf 878307490117713936) (lf 4764917767) (lf 4764917767)) (node (lf 26941055082509) (lf 7527091324072197799966) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 1071941932995690510) (lf 15772262603) (lf 15772262603)) (node (lf 16980484269) (lf 134149814779916) (lf 16980484269) (lf 16980484269))) (node (node (lf 918813498284261508) (lf 1008900880973791267) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 846777896962130068) (lf 1135024765116842070) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 134704470319301) (lf 2097307) (lf 134704470319301) (lf 134704470319301)) (node (lf 1693417238545760312) (lf 13153894448) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1237015) (lf 918844280247222339) (lf 1237015) (lf 1237015)) (node (lf 1400987) (lf 7896071254737473241142) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 1130522266074546232) (lf 1827037) (lf 1827037)) (node (lf 3408159) (lf 140749836845104) (lf 3408159) (lf 3408159))) (node (node (lf 1351717) (lf 7084333429808762830864) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 891797947497889800) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 140753864188020) (lf 7852564517) (lf 7852564517)) (lf 3424599))) (node (node (node (lf 9740205138888510980100) (lf 92369916772382) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062952877763625100) (lf 7822338308443889827870) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 1044920335634071572) (lf 130305886822541) (lf 130305886822541)) (node (lf 15973843176) (lf 9076842996352382992396) (lf 15973843176) (lf 15973843176))) (node (node (lf 96216999387275) (lf 963865983540813870) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424633258007) (lf 7527136367765052981292) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106488855) (lf 1130533259848810532) (lf 48934106488855) (lf 48934106488855)) (node (lf 9335178535360133824700) (lf 17181376568) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118209782145171) (lf 1008918479804039244) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091053) (lf 9298167919530025418806) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 1130533261996294212) (lf 15101305037) (lf 15101305037)) (node (lf 3244331) (lf 7969876246530466807864) (lf 3244331) (lf 3244331))) (node (node (lf 10846928735012479320070) (lf 7822284257551779889168) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023060679) (lf 698139315498287116) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 107761266884616) (lf 7047274535) (lf 7047274535)) (lf 3178857))))) (node (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (node (lf 100617059377319) (lf 7822320286348798918672) (lf 100617059377319) (lf 100617059377319)) (node (lf 963880284776317062) (lf 738675560435449868) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 135249057988616) (lf 7986798631) (lf 7986798631))) (node (node (lf 92918464454791) (lf 864780749256523806) (lf 92918464454791) (lf 92918464454791)) (node (lf 61026184060943) (lf 8265096195010743402526) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854107422429315212) (lf 1130537656821645332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 101164599672846) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938911367) (lf 1008913530592428078) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407757334) (lf 7527172396562072010796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104419557713788950) (lf 1107975678689460260) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 210014640652350) (lf 130855037943876) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12416376981) (lf 963886881576763476) (lf 12416376981) (lf 12416376981)) (node (lf 532543) (lf 9298059838636526469184) (lf 532543) (lf 532543)) (node (lf 1135030266232471756) (lf 1107993270875504708) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3522861) (lf 9002983986652628320312) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 101716168335497) (lf 819747501761806366) (lf 101716168335497) (lf 101716168335497)) (node (lf 7047028805) (lf 1130534357749841932) (lf 7047028805) (lf 7047028805)) (node (lf 15638257833) (lf 9076680864566774104072) (lf 15638257833) (lf 15638257833))) (node (node (lf 1138699) (lf 94569275613228) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 918829992770109486) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510190665) (lf 1130533258909286422) (lf 6510190665) (lf 6510190665)) (node (lf 2023543) (lf 118757188632596) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 1135007169977540662) (lf 3288473613) (lf 3288473613)) (node (lf 12953526455) (lf 7379517380278345973806) (lf 12953526455) (lf 12953526455)) (node (lf 8191327264458147414166) (lf 1071947981182058534) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3514795) (lf 129757942218856) (lf 3514795) (lf 3514795))) (node (node (lf 1269907) (lf 7084261372214724771856) (lf 1269907) (lf 1269907)) (node (lf 11806208975238779568176) (lf 9298113886230101524552) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 827427) (lf 140750777180230) (lf 827427) (lf 827427)) (node (lf 3350935) (lf 8707908145663846449220) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 92368640958480) (lf 13221666949) (lf 13221666949)) (node (lf 11611234443) (lf 9297933719155262193694) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 137998239137806) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429720636300764741676) (lf 81373255860236) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5167489029) (lf 864785690750451747) (lf 5167489029) (lf 5167489029)) (node (lf 16443187379) (lf 954873083440300104) (lf 16443187379) (lf 16443187379)) (node (lf 1744981) (lf 14496784472) (lf 1744981) (lf 1744981)) (node (lf 7986913369) (lf 108862657576996) (lf 7986913369) (lf 7986913369))) (node (node (lf 1220629) (lf 963875879145463872) (lf 1220629) (lf 1220629)) (node (lf 1548467) (lf 8265060175009817395246) (lf 1548467) (lf 1548467)) (node (lf 14564384981) (lf 129752774836272) (lf 14564384981) (lf 14564384981)) (node (lf 3293461) (lf 8781623046772594769956) (lf 3293461) (lf 3293461))) (node (node (lf 999903581552459926) (lf 1134999474738790416) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 680003) (lf 10402988040) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1108013062084804712) (lf 1990819) (lf 1990819)) (node (lf 3342663) (lf 9076843038133824847960) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355786375) (lf 918841536031588368) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238059478307651620) (lf 7379562407478526738462) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551710733) (lf 140747891392526) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298226494919463764140) (lf 747674507178983436) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171471) (lf 819750794189783086) (lf 1171471) (lf 1171471)) (node (lf 1098981675520786580) (lf 7527055302971760164908) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 121510330671253) (lf 137999715532836) (lf 121510330671253) (lf 121510330671253)) (node (lf 208915598835820) (lf 15972810800) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10671546515) (lf 963880277192015939) (lf 10671546515) (lf 10671546515)) (node (lf 4362575917) (lf 7896107283534492270646) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 1098979474550980664) (lf 1827027) (lf 1827027)) (node (lf 3195173) (lf 1062958370958917680) (lf 3195173) (lf 3195173))) (node (node (lf 11611218085) (lf 8264925050528321617936) (lf 11611218085) (lf 11611218085)) (node (lf 125908377247941) (lf 1130531058946473992) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 9076428662987640897544) (lf 16443613413) (lf 16443613413)) (lf 3490139)))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 127005875314855) (lf 7822338300747308433424) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 85221546786828) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 8560036922513145774088) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261111943) (lf 900827138461597726) (lf 110512261111943) (lf 110512261111943)) (node (lf 91277957943849737030778894) (lf 9298167906335885885470) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 581647) (lf 738675561106538518) (lf 581647) (lf 581647)) (node (lf 9224480056519836713138) (lf 127552879132686) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783713206245908618) (lf 864791188308672547) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135802102669479) (lf 9298059827641410191404) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415315) (lf 137999849750566) (lf 135804250415315) (lf 135804250415315)) (node (lf 17248821441) (lf 118760544075846) (lf 17248821441) (lf 17248821441))) (node (node (lf 14564139159) (lf 1135023667417153620) (lf 14564139159) (lf 14564139159)) (node (lf 4228243487) (lf 9298077853035035983936) (lf 4228243487) (lf 4228243487)) (node (lf 123160269340830) (lf 972886381565771846) (lf 123160269340830) (lf 123160269340830)) (node (lf 3178801) (lf 9076870042139403075640) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160357) (lf 954855490583167006) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 1130538755796418572) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638012073) (lf 9076689871766028861448) (lf 15638012073) (lf 15638012073))) (node (node (lf 13624254603) (lf 105564391891008) (lf 13624254603) (lf 13624254603)) (node (lf 35737416605713) (lf 900819992307105846) (lf 35737416605713) (lf 35737416605713)) (node (lf 1513262256455483408) (lf 11007123492) (lf 1513262256455483408) (lf 1513262256455483408)) (node (lf 974903) (lf 10066722838) (lf 974903) (lf 974903))) (node (node (lf 79724123619464) (lf 900825483422752832) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526455) (lf 9297978763947629002798) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 1107976778201088038) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 130857722298476) (lf 3211529) (lf 3211529))) (node (node (lf 19059408916) (lf 7895918111459421437968) (lf 19059408916) (lf 19059408916)) (node (lf 1441187618913452080) (lf 9298122895628379537484) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925349) (lf 1130533263338471512) (lf 1925349) (lf 1925349)) (node (lf 3473729) (lf 8781623065464292442182) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1006706695) (lf 783715955024183312) (lf 1006706695) (lf 1006706695)) (node (lf 15771984011) (lf 7527055295275178770462) (lf 15771984011) (lf 15771984011)) (node (lf 972888033719779464) (lf 1130512367651176462) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104127639757) (lf 91268860657676) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112709673787531) (lf 900814494413422636) (lf 112709673787531) (lf 112709673787531)) (node (lf 16443220153) (lf 954875282463555660) (lf 16443220153) (lf 16443220153)) (node (lf 64327403610133) (lf 15838961772) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986683961) (lf 11140464678) (lf 7986683961) (lf 7986683961))) (node (node (lf 1220755) (lf 1008913531800387648) (lf 1220755) (lf 1220755)) (node (lf 1564851) (lf 9298113871936450363438) (lf 1564851) (lf 1564851)) (node (lf 123709622493385) (lf 134150821412912) (lf 123709622493385) (lf 123709622493385)) (node (lf 3375389) (lf 9076626837863919976486) (lf 3375389) (lf 3375389))) (node (node (lf 319523) (lf 7379472327789397770256) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 1130494775062216712) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1130537662727225452) (lf 7852597349) (lf 7852597349)) (node (lf 3244369) (lf 9076897090125446414440) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208417415) (lf 1008885487810928656) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 8265006123018195828766) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 747682760227078164) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 8560117989505461846028) (lf 16040911023) (lf 16040911023))) (node (node (lf 2080497675) (lf 878307492130979886) (lf 2080497675) (lf 2080497675)) (node (lf 65424767508531) (lf 7379517379178834346028) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002018649834406036) (lf 891802896575283236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711436585663037500) (lf 108863999754296) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12282224791) (lf 1135017070347386952) (lf 12282224791) (lf 12282224791)) (node (lf 8389107757) (lf 7896125297933001785398) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 891820488761327684) (lf 1728715) (lf 1728715)) (node (lf 3326245) (lf 1098997064119550000) (lf 3326245) (lf 3326245))) (node (node (lf 15369314469) (lf 7527091316375616405520) (lf 15369314469) (lf 15369314469)) (node (lf 7822338331541218279556) (lf 1130534357481406472) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 7969633025762309292040) (lf 16443547813) (lf 16443547813)) (lf 3408225)))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 6715398561535624495238) (lf 7896161305839299887120) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 40136939708425) (lf 891797947766325260) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 972852292208689160) (lf 16040911015) (lf 16040911015))) (node (node (lf 11342520453) (lf 954870333990141982) (lf 11342520453) (lf 11342520453)) (node (lf 131404458746023) (lf 900814494748966956) (lf 131404458746023) (lf 131404458746023)) (node (lf 7449665551) (lf 1130504671606538262) (lf 7449665551) (lf 7449665551)) (node (lf 8389566549) (lf 17181032462) (lf 8389566549) (lf 8389566549))) (node (node (lf 9346855575561) (lf 918834384642531382) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 9298077842039919706156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 891803996086911014) (lf 119311441649815) (lf 119311441649815)) (node (lf 3219847) (lf 134153707094086) (lf 3219847) (lf 3219847))) (node (node (lf 14564139145) (lf 1135024762163740739) (lf 14564139145) (lf 14564139145)) (node (lf 12953575599) (lf 8265105220901695832128) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474265) (lf 1062958374113345606) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195187) (lf 9002902928456405270596) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962468516) (lf 6420241643651337650206) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745161) (lf 1130485979371716622) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449960491) (lf 8781623031379431981064) (lf 7449960491) (lf 7449960491))) (node (node (lf 1155085) (lf 116561320149076) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1135007172930797622) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 1269808) (lf 5839151123) (lf 5839151123)) (node (lf 135805189939383) (lf 17181098006) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 9731932296) (lf 918839882200670272) (lf 9731932296) (lf 9731932296)) (node (lf 1515689) (lf 7896071250339426730030) (lf 1515689) (lf 1515689)) (node (lf 53332287348809) (lf 107762541953072) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 17181818990) (lf 3195149) (lf 3195149))) (node (node (lf 1288063580368977934) (lf 783718703803252752) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1153027620231151800) (lf 9298167936022699835476) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 1130538760896692312) (lf 1925351) (lf 1925351)) (node (lf 3178821) (lf 8781695123058330501190) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543626759) (lf 864770297587589136) (lf 1543626759) (lf 1543626759)) (node (lf 59926672416811) (lf 9297942726354516951070) (lf 59926672416811) (lf 59926672416811)) (node (lf 1663051) (lf 1130531059349127182) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 108861046964236) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552868493) (lf 954857689941966892) (lf 112711552868493) (lf 112711552868493)) (node (lf 12684927125) (lf 1008922876038611028) (lf 12684927125) (lf 12684927125)) (node (lf 12544308436063486623764) (lf 16846323828) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7047159865) (lf 135251071254566) (lf 7047159865) (lf 7047159865))) (node (node (lf 14295408773) (lf 1135014321366990912) (lf 14295408773) (lf 14295408773)) (node (lf 1466539) (lf 7379562420672666271798) (lf 1466539) (lf 1466539)) (node (lf 1008925627905638600) (lf 882806692436803640) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3490077) (lf 972878680487821360) (lf 3490077) (lf 3490077))) (node (node (lf 1368227) (lf 8264916043329066860560) (lf 1368227) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 1130504670667014152) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693637) (lf 1130538762373087342) (lf 7315693637) (lf 7315693637)) (lf 3424597))) (node (node (node (lf 1122313) (lf 1134996725959720976) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 7896107270340352737310) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871693) (lf 1130511268542185492) (lf 130305886871693) (lf 130305886871693)) (node (lf 17248936169) (lf 8707754992490189996044) (lf 17248936169) (lf 17248936169))) (node (node (lf 3154370575) (lf 918829986596020270) (lf 3154370575) (lf 3154370575)) (node (lf 65424767508503) (lf 8264961094718503436332) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 1044925283906158628) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345131196) (lf 130854232637496) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14429905047) (lf 963882476215304259) (lf 14429905047) (lf 14429905047)) (node (lf 16980123837) (lf 9298113876334496874550) (lf 16980123837) (lf 16980123837)) (node (lf 1663131) (lf 1044942876092203076) (lf 1663131) (lf 1663131)) (node (lf 3260711) (lf 140753058463792) (lf 3260711) (lf 3260711))) (node (node (lf 125905692565637) (lf 9297978747454954586128) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 1130538755527983112) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 8707538817509052563464) (lf 7449944167) (lf 7449944167)) (lf 3195235)))) (node (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 9298122862643030704144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 1130531059214909452) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 7969876220142187741192) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13490069641) (lf 1008913529518686238) (lf 13490069641) (lf 13490069641)) (node (lf 1071961176664260774) (lf 1135001675372658732) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 630801) (lf 1130512368188047382) (lf 630801) (lf 630801)) (node (lf 16980549861) (lf 1153022669206519822) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140973577) (lf 1008906378532012067) (lf 1140973577) (lf 1140973577)) (node (lf 9076653868811560468630) (lf 8265105209906579554348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068487) (lf 1044926383417786406) (lf 135804653068487) (lf 135804653068487)) (node (lf 3350935) (lf 130856380121176) (lf 3350935) (lf 3350935))) (node (node (lf 972878684649324680) (lf 756691608480759824) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12819226783) (lf 7896125307828606435400) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668572) (lf 1098987171132375110) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359035) (lf 8707836088069808390212) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 109964249595939) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 7527046288075924013086) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 1130493675953225742) (lf 128107668906183) (lf 128107668906183)) (node (lf 9224444023324234301610) (lf 9076842994153359736840) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3020038157) (lf 138549740724348) (lf 3020038157) (lf 3020038157)) (node (lf 1990835) (lf 963875884648546368) (lf 1990835) (lf 1990835)) (node (lf 14295916691) (lf 13154607172) (lf 14295916691) (lf 14295916691)) (node (lf 1112522164304265398) (lf 9076843001849941131286) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3422740499) (lf 954868679756505152) (lf 3422740499) (lf 3422740499)) (node (lf 516147) (lf 7822320302841473335342) (lf 516147) (lf 516147)) (node (lf 5973385289) (lf 118757658394672) (lf 5973385289) (lf 5973385289)) (node (lf 3522835) (lf 972867685371478052) (lf 3522835) (lf 3522835))) (node (node (lf 105014031999119) (lf 918826692624613392) (lf 105014031999119) (lf 105014031999119)) (node (lf 1597507) (lf 698136016694919176) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 1071984265065775208) (lf 1990891) (lf 1990891)) (node (lf 3293509) (lf 1153056757825585222) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 900809545336029200) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416805) (lf 7822239229252087496734) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980235) (lf 1130534357884059662) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 135249326424076) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 1008900885470511148) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1098981675520901284) (lf 1135030262674980960) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 117112149942421) (lf 2097403) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072827) (lf 13288128560) (lf 2072827) (lf 2072827))) (node (node (lf 30238650327059) (lf 918844288233209928) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056363) (lf 8265006136212335362102) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 1130531062167699512) (lf 1810643) (lf 1810643)) (node (lf 3440927) (lf 972885277557686320) (lf 3440927) (lf 3440927))) (node (node (lf 1315075282931302404) (lf 7379481334988652527632) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 97926681115943859833552900) (lf 1130512367248523272) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 140753998405750) (lf 6778560549) (lf 6778560549)) (lf 3490135))) (node (node (node (lf 1188989884648439812) (lf 774708756708950046) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1433647) (lf 7896125284738862252062) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 1130531059751780372) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17181819116) (lf 82472901722126) (lf 17181819116) (lf 17181819116))) (node (node (lf 87420906365063) (lf 963877534318641198) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424633159703) (lf 7822284272944942678060) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 1071946881670430756) (lf 65426915254295) (lf 65426915254295)) (node (lf 25636552814) (lf 108864805060676) (lf 25636552814) (lf 25636552814))) (node (node (lf 100615985488007) (lf 1135019264605519907) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564735) (lf 7527172407557188288576) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 1071964473856475204) (lf 16980386013) (lf 16980386013)) (node (lf 3326251) (lf 7969885253729721565240) (lf 3326251) (lf 3326251))) (node (node (lf 10847144912193109418018) (lf 7896071233846752313360) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 118210990497927) (lf 1130484879725854732) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986864231) (lf 108860778528776) (lf 7986864231) (lf 7986864231)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p38026 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1de28a0c56908fd44fe30986c30b7f16fc338513d850a080289dc5bf0d49430e1e085db09960f72296c3cb087a430a295c52b0ace14b283dc07320f544e62a384bb0a5144de34385ed0b9144d626683dca26717b427090c49ffb0f247fe513185fe446a897c6050a060fea896c803225701fc894c7eb0e650c7630c806708150c6e18d834f0639449e01b812b01bd44962f08630a16707348595123857e1a9288dc1cf2235448628b840aa23f073c100911da1b601fa88dc5fd00b6080a202c3cb0809203e0e7813905e6080c0b287770e9b203c3a642e780da1022171c2e7068e0b8a88cc393222f1c0c7f481b8a22b15ec889c5890b354176039905ca22305c42c68528a21f1454202510d870a4292885c57b0a9e166a884c57f0e12167a883c57d091120a606190a70c8609a4414878590221e123c3c7b50f0d4416120828ca207137c2bc51018156036a10fc39d073e087a87fc39b062920163d3880483c70734016826303c543f6055810881bf02ac06f46c18dbe1c4235ec6bd0b721b0287dc1d721f3186c10f45a3879215ec2be83f48b43168c2ae85a08f4b0d0c3da87a4a1ef0c0c41a879b90361e6a87ac27504fa091c06e50f38d761ae41898526a1e30c4429350ef8b16166a876c0ab01b943ae0d480dca1d312f43474f5b8156042a7abcf571eb5439e0ec8247003d439617a8202a1c70e5c1d94fcb802617227c4cfcb0da61b447c44fcb9f221b5c7e550e18786017c1fd50df85760d8a7c2c6c90d8e3e127a8c1d70c2e1722707cf511c5a017c7074f5180a601547a850dd8406436e7fd872ca183107486050d9844e185c032821a9bcf049c0948de6a1af01f43b3c76721ab207c397479390261e4a869c623040243467fd87fca19720743c750c1a182432c03e50cf80fa43363e190cb903a1cb2417c82f10621f4a864c43508362f7a643c697190d431e26988270faf206c3eb50c58792111c861c03d07e51a2e2e486e10d1615e2860c3c3039e1dc43e182030d620fea411c383074d1c864118721217f1fbc2c94819904e1b6c391c72310310f6e1e083da9c9300b401a8e48a17b20743e150bb8aca15dc24050b9839a078a344c6e10d1142de1e085d1084e0f6a85ac7390ed11a263448578a167174c01881e4a16309140588108a15f049c0908e448df31a8437c40e582e216340e540e181c200240724fff873a3ffa852d0a50b2542b62c083e1090142ae1c780f7037542561c19094a1531ab437f50a786de190c37650a58756428e3f887f30f61071e0d281c68ebf141c82b875e8df7164c26781ae877b161437d43bb877a0d141dd50a1808e0fba84fc0170022163408547178e5e1c5600287170e291036038840c9ee31c147b4cfe70fd910361e585230c3210327adcf691eb21b3c7ba4f579eb63d5c3668f709eb71b5c3658f5aa13b178c1f6509b83ae0c34114821c8e8f174c0f1471d8e3a1d1a84cc68706221afa161c2c306c53d3e2c084849e9b3d343658f4e9eab1b5c3668f54a12f0aec18b509586d60eaa3cec80f0f39424e1e481d50092007a848c43b2109423e2f4847907e9423612282728e87207c3a1508b98be31742bc50898be201241f847bf8fd61efa843c81f0ecd421630790828edf145435f471f8e3e1dba05ac1a901694166059810a8eb741643ad44078796101a841c3cb081141ee1e5907aa10341346225075a0ea1d6a83fc669054541f61488362a0f7187420450798c36087283bc1d7043d41d641887ec82af05440ab801ea0e7091415150718b0213b2837c3cb081941b61e5861d081941ae0eb861d043d1ce64098738a0d30ddc1dc47bd8f7a1d1640787449017204c40550678d0e1a92832c65b0cbe2c8a831c57f06f6418636f86faa0bf207c3dc505d8c3a08723ecc8310fb11f363a887ee8e4b1c943e64783904a1e0a82dcff30fdd416641888208fbf1fcc3ef50578e461f7282ac7bf0fd61db2829c585090d41460b881a0a09f1ee440f87fea09b06940d4810aa0970e1c1c88b30a093091414f50478b5a1aea822d0450da21b4c77850459de61b5478e4ef99df23c8436b8f28a0870ebc415504183621bb405b8641205540fe30986ba8e571cac4178704a07b0e4c52d503b82b60fa427a50398e0640de7f38820a06b0dd41d9503386720eca818c3351fc140be18f8357054d40b60ec81db06c5409e81383a8a057091413c502982ee066a813cfdb0e09409636f837d0cca1bf2811c6c70d8a3c72810c061014a0024085501fa0120ea280ec7ab0ea320943a8501b83ce40661bc8272a02f0dac1b38b0ea02b0f341e78578a02712cc283501181b207cc13d500f835e1bac0a3869109dd403615d900b848a0de41b150099fe61eaa803c0f7135140161bc8278a0070cc40d0500182b2068a7ffc1a502de071a7fec5ed07e53fee40e8770822303a4742410f821e003c08847b390760e9c394c7290f653fe6382828d106e1e2e408878a8f1320c43c44ff78286007a0e4c1a503913fd625d84ee9fe720944114ff183763fbe3d48fed90621d6a7f5c1bb1fd320e43b0c7f30ec13f9e418882e9fcb02dc13c4fe386663f861b983b29fbf0de413a4fdd87563f6e41788310f511d5e1c1836905521c9e1d580bf0f6206c41d7c7270ead0eb61d7833b07593f661b481ae9faf0e140dc4fd58146068a7e9c45d08fd) (ReplayFast.packedGroup 6 0x430290cc39d0631485e262868d028948563ff905f093e42da909c13902c546b602e91aca4230cbc1d9520f8eb206c2906c5930efe1fba905c2bb05b9482630d821aa40f09342e4520589d20fd2901c469216d480626683d8a3ff15fc37a517580b645d28fec7990e9d47ee1cb83b6a3f3185483751f78af613b2868d0d1226947d62be847ea3e718e43f4415382a60512860c02f218147c62ed83dca3df413c1eb51ed8406450c1fd51eb89c60fca8f4c345063d479e01e91e58bc60fc28f1c60d0c6145f6306917ca3c308ac03280a4a3bf18348a851dd85820512763c4d117393b1676384111d89476e27691d98ade12028ebc5690b351f3e3e787baa3ab1d8c2ad51d38b1607128e8c4e91ff9473e0338406a39b019c418515f8c16457a8e5c4a11389472622f80b4a35333bc6788578a3031d34002502f873640ba8bbc46b07b545a6827911ea1a3434488f5137a23e174401987ff20be0f7289ac059235144be2fe8200a23f174431150f38c2a102a869d143229d430623590b6a08b17a41f8503b8e1e0eea7c2c58b03913a66247848d1d313d5630b821a9e9b1d140024ef98c3a102a418c60f0815181e30390c09053186c879482580c2420a40fc053223d20762fe90d290271734311481186de20a23fdcf551e991fe68228ef88fe7013c8d447f180a6452a3f5c05b22ed1fa61e491368fcf017c8b447e5878644ba3f1c05f23011f863628f848e8f07343a346f98dbe1be23e8c581207507860e681e083bf07340ef41e5839a07921ebc3c107ad0f661e083d887bf0f041ef4205839e08120fec1cf03f90fee1e183fa8403073c10041ff839e07fa3dac42b226905063da81408ec71ed43b147598f6a1d623cbc7f30f2d1c6e3f9871a8f4f1fcc3f8473d8f4e1cf239ac7a70e691f163f587c48f9720443e5477f904a1dfa3bec8250ef91f2641287c88f3320c43cc42439026090a3e7c8130f9d1cfe40f873e8e6f207c39b44b9903a12e2389c81d0e2516ae3fd85aa8f471fe42d5455b8fd2156a3d0c7e50ab51e663f0855a8f2f1f9c2ad477f8fc6156a25cc7d109710d0e3d183428efb1e841a142b98f320ae239fc7970571090e3be82428e7b1dfc12141418e7e050238dc73d0281001638d80048e331c6400247138e2600128e3c615080944562a19114a29f017c8a7431d87960c72173c3cb05cd087e0eb821ea1d31b8487441e38bb2078a724c0311c9103960d280e4877b1b7c1de50a18792428281ac3972069423e1e4908ea13b0f2484e4145834e0512347c6e10d1d09460ec82508437075c10d421983ae0862231c3cd08c507e60ea81f8842f075c10b43ef87920fba1fac3c907e918fe371863e8def1b7c37b46f58dbe1bd2205c3cb081507160d281c4839706940e541c3834a070a37ec6df0df947161b886ea87e30f241f843ed87920fb283cc06f20f1465630c9194a13701bc84d506b80e641aa844c3c9211140962c29024a387007c2dd821aa3831abc4dc427d82ce007a13bc277069209f28dfc43d210546f6033906ea37718648415135806644d28b3c6152105436622083cb0a2a0c72806c5e922cd0a4e1cd900c843b089c03281d721b2185c149829704391dee3d3877a8613117c242421d843a0c241b151b98c261ae2869c1cf050a434a8dbd0d10c4541e60eb831320f146d63a487fca21f186488747d5904a1f528adc5ed22b6131c0a651358782174489a51ad878646b2836c07320d9440e273910287bb0f041ee4203839e080a8bac1cf0bfa45d28d9c37b06c5045e08b807ca1f301bc0eb831321f146c62f3915aa35f009403f51ad89fa0fea89ec1cf227946ae83d831a903718748d347dd8ab61f7440d87e4a35317f48a551a780da41ba8d2c5d1234717dc31151a1824601f28cfc61b0d71201639a88050c4546764028734a3371ee403f5199a1b601e228dc51f0a351cce39982b10fd61e528cbc60f081e420a890c071224146561e580710a46102a407c05b101d464e2c084eea323183c204c3cb00ce1022404c81f10111cee40e873aa31f09842eb846f22e146363b882b0a317044c13f82b0a313005c089514d8bc6138c8a6479f90621e7c1a151878c1a18c42d886baa30b0de4172514b839e452a322c6330c89460e268814ca3030bcc8a7517f8d0e1aea82ec3cb0c1e110c20444f583ae4172278c4f10abe13d28b9c05f22e50fce1e483f2a19715bc2b485248ee3432c3b8517d8c6216c435c517b8c2208ac8afc44922bd45e601984cd02720f740b287b70e9320743a451778b4e16948bac2f30405459e1e4804322cd45ce8a391430107073c04151718c66191a8b7c13902c9448630783cb087e44828b6c5bb0b7a007a8b5c27f021945a61e182ff225e453c8a1d1430f89459e23e83f088eb11ec23a85788a37146c2bc516582ee06823fbc81f0fee16aa8b1c1d704394586307843b22bf178c31850e5839e014c041c60721c902060408001010545761e0802907b945361e4914ca2b71a1c37886a4a2b31d443ae50d5849a0d8a3dcd0d50f71430e01490c2a2af073c30382ff040545563079153879610fc20451518d0e1ae28a6c0472299453e0e786090405426e308909aa29b11141f950dd839e0bcc86e8080a2970a0c100514984fe044a8a3c3c30c0a13ec1fd514589ee1af23e1c7c3103a1cb403f51438fd6)) (q (ReplayFast.packedGroup 6 0x1be62c1837b0df14ac630e807325614fde06481b0a7eb081c198823aa7e7056419b819e83e318bc11c81d5003e07c42e446578cde420a325c64b0cae17229f8d01f0dd918f6371863d0af14fbe0ec81d705394fb625d854509d94fae12582a2a7d30f241e6847e8c93195432485c8a7cf1a6c34f85c8a7cb4bbc7b48592a7c70e742c68181038d4f8622a844f0c1e41ba9efc39d02de070a9eec58d02e207129edc58d02e2071a7fcc3910cd63fe29ecc39d02fe070a9ebc65b090d4f569e787cd0b254f4e2b785690a514f460dd9075a0ea164a9e7c36d017e06c29e6c20705414f2e2d685b70cce19f29e4c0b701ce04ca9e3c63b08c54f160438134a787436c10153c1a2460b729dfc09d026d4ef61048234854b0cc4106823485430a941a882a0825f02dc09753bb8cb611fa9dcc4b30f314ede103831aa76b05d40d053b38d5a4df29d8c7db275f3fcc98253ad8d5a12cc22c92fd0e050a36335828ca7573f6c38153a98b124e9e2a5859aa74b060c0d042198c3608629d1c4c302894e861cb9032a73f00e40524df586ee1c346fa539d86ee1c341dc538d87261acc9c6539b80d6085a9ccd1951df20c5a9cbc3930e094e562f581f8a65f051c9975393872e40c29c8c373076d4e3e40c91c4a6031b6c9808702a71b05843838fe9037941fe073907ea71701bc10b53898ec21e329c3c3731be94e1681b9306a5cf15ec97353838e160eea9c0c33507754dfe04e833703454df625985350a0d4dee10990fea6f3196432685c8a6ef024409b53758d2247129b9c6ad26e30e1c3815211872a48429b7c82d26094db60f382bd05b94dae97887ec905f12cc29a86ad09ae20bc38153699fce4d9e1c9933ea0730e4c356903926094d0e1be9342a6cb01c40d053638afa166a9aec0d326b94d867aa831aa6bf079c16e535d819a007a9adc2bb05c14d662b48484a6af17a41f953558d4e057418d5353a5e220829a8d0090dd94d3e2b78484a69b051c0ae819aa697152c2d053438afe4d0a9a4c5ed07e14d1e25f8144a68b084c080829ca6871c2483053418e12168299fc6ad0e054cf607b81bca677209c375533986e21904376533783ce4cd43788274a66b079c16f533386ea4be2998c4bb0a4d4cbe34882e0a65b1ab43578b66a65716242a5859ca65302140895327a3ae1212992c3710dd94c8e0ac82e0a64301ac00f531f811608f2830c65d20c14c7632f931b81ae09e298cc58b1ffd4c5e1c8839314994bae1cf92eaa62b0e4c7f58702a62718642025311816e190413c530f8cd61c12986c2e526170d5c13a53098e0640dc8e253078d2e1baa982c69723894c0e81b86eaa6031c8c41a52ff89661c1c97ec79710714bee3eb84d2a5f30e5c1dc52f78a763eca97ac3f90a114bce3598702a5e33f9c977c38d25db1abc38152e78b124b9a975c1031f094ba619c83baa5cf150c2ce52e5813a04b2971c7df10714b8630c8408a5bf1a9c38152dd82ba1a9c18c4eb9840e0a72706c071080d37d61ca832f076d37ce75c8df500be01746f94df59d72383402d8df49d73014402980551d714b6e02984210c12433603f90cd07f54b662ef9264a5af179496ac03b03f14b4e0bb91cd88864732968c04f023a01e2967d2630ece02027fbc0691fed4b360948080a597182410051b38d4a0aec8d952c9a4ca048c86b52c78156038a962d12901014b0e035921ca31301a48c48182a583009c09190d725514afe0928080a57b17f495dc5d30c45459e0369166a57304dc4df51f189a247c28f6c4f705d247b27aac06b1ea94ade02081f8a52f17c494b52b58bba01e4959c76703c94ac62f8804924654abe10d829322c54ab6037830d22c54aae02183eea3d710e48f552a98ba64992953c5f100920fd2952c39520614a8e3d583a8a54317ec2118027253f174c402529d805201fa94dc5d30bee492493241178046013c08b52998a2e10e477c529780920fca94ac0230bee0494402c80500f91446288850d0af11dae3b581e4a52711941ed5291809248d28e8c04723a14a3e12e82b0a46b089491a52718bc649c289ec60322794a3612e80caa51701cc848528980e24212943c5df07b545de2ef9176a50b117431f528385760c62940c60f05cd1dae3b5814c8e8b1d143bb527f8bc61114318527d8c06014c08f828924f701f493cd0db040149de307843f0c6149d63088630a4e701bc91a527188760fc2937c61d043549b620d8622a4d711ac562526987b6413c311526780c204ac0559220a4cb00b412e90b8a4c700cc0f2526180b60bcc101525f8a2e473a92ec2bb07360c6292dc55d0a5149662d69082a4af0de4815525581ae120a929c1591fe949460b58144a49f08c401d8065246949362f281f8a4970e5c7f15249a10e1ffc31152478c3a46fa922c57b09da490e2b3859aa48300d42ef923b247f1f0438f81e4a47b017c304913ca47713341ee5239885648de2ef90b920aa0f7291ac6110bca48ce8b1821b052607e2918c375076648be1a88278a45b17c40fc522ba10e0792914c06708860292913c06720b91dae3a2876aa44b0c840ce522386420c6c1798ab2a1a300d42e986230ffe417c84383db217211941299126891317f4868448389061584244520180664802910c60900be3fec8b58200a43f197c33e521d8532486e30b90769eab0a647aa5169a2d2) (q (ReplayFast.packedGroup 6 0xf748d284c71bb24ff42fd85fd1b460f2c33a8ddf1a6637726eccdd51bb246c46e8542380aa0fea65dd2bf1861300601487b519764afc5fe818700fe01446004d338bce1a1c8d88dd91a66369e31c8f509b47368c6d391b11b3d508618786baa83f17442e98d3700923392a0ec05500fd45b60d381a922d916de2db8666a4eb178c2229274a8371d9c03c41f183e232daa06c12708d62742a00c9cf01822c1a0f8c1f1199d33ee0288078983702a408c80ca83e30d2c1ae827903e233eca068bc7183600f465f85650aee00f4243826108de308654c8093024e274260dc0210aee15945dd803d007600e42438c151842301ca0d8c1d0c165074a008c1b0896025c8924c1b97fa30542b28573183613b42668b10a83b0d2c1ac82e4a8371d1c3b687bf24055036a068c02a83301540d481a502260a6460586091b75201602a85cd084617ec40254179aee505c689540d88da15dc2b284850246098403b834b06ba09e4a06541780a617f46dd5415881e10d48b38d92a8271db489492bea81b04dc4e852958f7201f28c7c1a9034a45be14c811299f70d741a98cfb054609fc0f8834b04f206a40d2916f281a008494a918f177600f401d8c151842301c2eb82b121724fee8438790a31f098415887911012421c8c781e327f6012401e8bc8a7f72f6401d8ceaa52b15dc2b28c2517da098401e84871afe11bc54c809313a145be1ae835319f60a7c151827f03e2008494a8c2122de176485c87690f260ac41ae835327f60a8a94ac35d06a633ec14f82a303e206a40d29295281b045408552958352069c849827f00424a54a06941304c20ac43ca912900f1504e60a8417282550360d481a72126503403e52958352069c849929501025036397873120be1e4c1588261182a175ca0083daa52b01542079413281a4a546cd5413881e4a5460b540d84c20ac43c88809231e35bc94ac61d05cd45be01085770ada15942b98c21180e048c8b782b10f2a44a495f8079081e0154a064cfba52a33ec657540d85ce46a28b7c5f50c3a18446778cf700aa1734211880499f733ec94a8cd31842078c3b48793281e06a40d28113187133eea0681f1252a334c6108021180e2eec2ec90b90eca3fec67d916f18165046029913ca2df18cc60385d9004242e43b4880b0c8e421c3ff87650e9245bc60e822928020d2c1ac804705b945be2fb8623081e10bc2118437182a305c60d804725323be48358bfd180213dc174805122dd33ee1a5835d04f206a40d28cfb1521503660185650aee07c401e848706960d7413c929519a618cc610940d0bb2078c3b4880b2802191aa07c28702320ac2a06c03d03520694675846f15ce2a641438093021230f2a03c11321154a5694a8cd2a7ff184410d52958aca15dc0d481a72126121c0f8803b06960d7413c81ed27fe098494a846f0cd62b9a94ac26117b2501c689821b0c3a18446b78d7700aa108c2e69294a80f0a145484771850a180c02982b10ee20802a01d19d257d4ffe0d481a5022612445fd53fda33a447a67dc28702262fea610ccfb27fa308267dc25d04c233ea6a3cd47050e0a0c6934d478aee15b42b2857318820a148454bd18352069408941f186960d7413c85770aca07c46a38c0f17a21214672826308da348a5e8cc0f1a8e0d2c1ae82790aee069c2b281a903aa424c5f4801f090e34dc1e5846f0bae00bc69d88d5017e219c9ff895f07b602843e08bd10e6a500a9ffc415082e350c1188bd09b2f344c1418c4a97d3069c0d48d9683e32fa41a5835d04f215dc0d38565035207c412f8261180e0754849801f090e30541e585b3182e07e4a00848f08222fec4af904d2297028431784509b7706a40d28113209a09fc08a927a83e32fa41a5835d04f215dc2b281f1090e50046914d9783f207542d9801e9af70e141d44d23834e06a446988d5003d31660d381a918b2348c00f88d509362342691c8d30936233a62cc1a70352316400f88d51152028424f884c98b3234c69188a683e30d2c1ae827927fe15dc0d3856503520f2400f8c59090a234c45381f11a47028424f884a83e3229c2e185bd0b8e069c0d481f098b306a40d383c9003e16d42bb85651b2d2fa61a5835d04f24ffc2bb81a70aca06a46108be9003e07542da8cfb04ba229c62c8d7b1a46365e24283f09a4730841a5835d04f215dc2b28d23090a234a691c5c30b7a171c0d381a90182212c05081f098b30d2c1ae827903aa33ec610825d0aee15941e8848708d6234a5f4c34b06ba09e49ff8d23184206a40d283c9079635ec6cb802f0c12017c5f48cfb04ba177c85c8c590ec92fa669183cb1b2e017c30483c91af600bc2d981a9034a07e4a038dbb04622fa4091841700fa1cb462ccffb229608048a48c58a80f348c1e58d97079235ec2e894070f7e4302a03c609100649b29ffc577034e15940d481d7003e0f241e585b3090e4ffc6108d7b1b2e00bca038cfb03f2088c1128be91b76048c217940b80aa17eca04c5d11009501e1e48d7b04ba11ac46a540380aa01f29ffc5650aee0f24243940327fd50169248746a80715942bb83c9090e097c46a940188da11a460a53ff8b660f2c1e493ff04c211b446a53ff982a305c60385d703f2088c1128bbb183a00a421780550bf644b431153fd84be301a9fdc11520994fe60d481a501024b4408a810b17f5) (ReplayFast.packedGroup 6 0x89468b805300fa1cbc39687371ff6306c89e8be497c306a40d381d5153222d45f04bed9afe2fb46254bf980aa06a40d390930b4e008c65b8129177e2eec4ac81f100fa123439787310e6e1e4c60d8bf917cb08945f24bf98aee15942408cb7035206944df918b02612fb67aa8d1297cb19cc2bb835d0ada0d4c2b285730352069414f940697b312346bf45a797b21cbc65b825d004607c45df8bbb12b22f945fc848d179a12341e1905f0046069c0d490930ce635fc1ed85a70bb6374416d8bed19052fe682f825d034e06a467790931ade0f041ed85a70bb6367c16d8c7917db02ec5f64be5996e04a45df8bbb12b215dc0d38565035201540298d1719de424c112848125712f669668cb6979b19cc67f49598aee069c2b281a9183a2f946c98023025210741e18055179a2f6412e8cf703aa424c24084511aee25644af80bb003e011463e8bed0e5e01ea5f6d05f0e2a05241ec4bd9983a2f946c98129179a10742bb81a70aca06a45ec8cf703aa424c2408451160e257c5f0c1f3003d2f665e68055083a008c0d481a5091a01f49648dbf0e5e169439b8c1b18aa36ec08982991a3d2f3602a841d0046069c0d481a508d635dc8498cf704ba01f43988793091e462c62a4bbb977e332c8cb90910352069c1e58bbb03ae007c65b81f1210a10fc5e48679186236e4966872f17c2417c6c58d0b08d601149008c8a979307c433c8bf897772ff48cb8bfd03e219cc68d8bcd17762ff465b835d034e0d2c1a981a9053e2fb41428bd9212610ec1398bc904ba2b925eccbbb0aee15942408bd908d62a9c3178b3c9a3732dc0948bfd03e2346c60580531b0635cc64e807d0e5a3fec89e8d878ce630926b9cd831a36302c0298cb70252069c0d490931ae62f54612807d21b644f26c1cd1b181632dc09481a7035210a460a90931ae62f546ab8c249a372ff48cb8d1a9ae72ff46b3c67303e1358e9478cea9aaf014c8cc913c9a3732dc0948bfd03e2355c33980230796069c0d48d6303aa007c0228d1b00a601f4397872d20be3fec89e8d7f190611ac90091551b61346e6b181a9034e0f2c0ea801f008a183c6898c6f08d60204397905f2402454c68d4d638046358c6898ce125b241548bb4d638046014c03e872f0e5a421c7fd913d19fe4b646bf4d57a1222ff61fb8bbf196e0d740d3834b035230745f28d1f0046048c0298d571b7e2ff46bb909304e633dc11c825d136a04c4a0a92c90b4a36ea5fec0530246008c235842900fa1cbc396905f1ff60f6c2d287f104022ff462a4d5780a6048c01181a703520a1489e87750ef21e4c89482b100fa09742148cf7212635da699c29f17a13276011802918292f86397908725b2362a5eed0b501952f560138023180d2efe0f88c9d0c722f542078cb706ba069c1a583590ae606a465d83c90bd2424c1398d3317762f2412e802d2552106c21881270ed22f745f087390c2a459c8798bbf0262145460d884b08ca17241f686670d321a3a699c43517a932765ea81a7035232748498cbb886a109c5ec4c9d97aa32dc0d481a5086a2eec5f68bc904ba4aa409387690f26503c1588bbf04fe04dc0844c999ff61fca616d0cf28452ff613f8bd097e3459c0984bd5996e2f1c0f881a9034a04a45fe802317aa2fc461685fb00aa323c246848f19fe30f46dd811305323382616c6210aee15b42b2857323524b0494d8053009e01446cd8d17189a32747aa921d18530c3411e4bf59ade323c6754bf1804618840d381a9034a424c6148d6f091a123c6bf8c4b22de505a5eacbc703e232dc5ea8bfd034e06a45f88bf519e6424c6b98c29a1821f0439a92be97eb4b0494d8053009e36c468d918f18a12fc60f88cb7178e2ff45fa8caf0c4207c465b8bc717fa30a434081290046069c0d4909317e235fc2fb94030c46173c6c18c2d1932014467d872d1ff644f468981f10352069c8498cbb1b0e1b341698d56997714548d885531df130b60d3835306b206940c785170306355c9cc86cd0aa646c46c34bf1a806469488f85f50bf22fc46ea4c2997ea069c0d48675257e1cbc82f8d0b212643046c54bfd82522ff460385d3004e4acc9fc4bfd99760f2c0d381a903aa17ac849801f182a00840228bfd27f21cbc894905f100647c48d2911f185230942fc85fd0c7230b460586871ea132ee0d381a9182e32ec2fd80552126305401494089977301c60b8c8f80aa4a82600c07d00aa330a5f8c51520dd2f5665b81f1034e06a45ea8bf117762f648498bc925362fb433a8bf897e332dc29881f1034e06a436b86d10d962fc48498c8f180230a46b38d0325824a6c029804f1ba234ac630830f2439323e6168d0725824a6c029804f1baa34bc8c78c62980306a40d39093079230048d88c311a164b0494d80531a6530060d481a7212630046188bf51a15300627481a9034e424c1a5835905ba19d460092cd0bee15dc2b685650ae61cbc89487431006188c2e98c0718d6008c246915b235204e430c8c8f0a464262600cc2519fe2fd6a0992a897e315942b98d571b06362c65d8d8697ab14c40f883d10dae1b443658c010aca15cc5ea8bf117f22fd465dd1b105aa13b2600c1f10dae368c600905f0ffe469436586d107a214c42b285731bb213ac2768cbb05aa358a6ecc1f11bb232ee33a8cba9b4700a436586d10ba21cbc894905f1006)))) (q (q (ReplayFast.packedGroup 6 0x2f9465b81a70352300c04a822b044607c41e58097003d07c60f88d7719ee364c235802f04ba177c85c84110e6741541ed41f18aee15b42b285730cae07c486091690f8217ec38f92a9235107c66b78ceb0bf6026e95485d32491025603c85a703ae2f9404d81f1012a195e20d84271add02560f885a7012a19a403c81d717ca07ec32b8d6f091e2fb232bc1a9034e169c0eb8657003e32dc04a8f551806049c2bb856500f22f94240846b0266219a32bc1f1196e026c2d385770aca01e40eb8be5090202547aa8c03024e0d741a5803b04e6195c86087c10e3e4aa461e848f19dd07c665b809b0b4e15dc2b2807903ae2f9424080950c2e086c601812706ba069c1a581a90796007c01d827303e2195c86087c10e3e4aa46574657807620945fe8a9683e3103c32b409b83e2169c2bb856500f2075c5f28481012a19cc7aa8cb718060d740d3834b035235dc235809b0796007c01d827319ee0974610409b98aa123c6c9409580f2169c0eb8be50e660254111809b180e30746128c150f2b00d42e9842717c1026e65b80790b4e0254111809b0f2a23e45dd47958aee32dc03c85a70aca075c5f284810e6602541a5835d044609cc04d81f117f22fa204dc1d7034e06a41e5861d003e026c841409580f2169c0eb81a70352025401d801f07961e5204accb700f2169c3998bbf0aee15940eb8be5090207c41ae834b04e62fa40108c170c3a49bc13f8c0b024e306ca0680952105306e6bb8ceb1ac64fec9544c0b983a30542138c0a982f15dc2b2848117f32fe45ec846b281a02545838411084e364a5eccbd91add2fa60d381a9003e348c2d985c10cce1a0424e870911c12efe1298bbf00762fa25dfc1d717ca20945df8427183a097467b4bbf83ae2f9441281a703522efc5dd83cb003e0084605825d19ee33fc2fb91689817301c60e8c250bbe2f868d28bcda4561ffa5dfc3f717f223e612e848d19fd20965df8c148e670d741a985a70c2201e4115821b05461ccc3caccc3091a334a399c4431049169e2d388f90b4e1e5403c8733198622a621e91668e6732dc03c88a906960d7413987951ace15dc2b284810e66300c65f8ccb084e2f825ddc5770ada15942b98c1704ba46a22d3c79506960d74454827300f232dc0f88bcd1776351c3398c0b005a097461892a90ed21db439c87bf0b4e43046cb45a7824e17a401e8be51096169c05083f108ca306c626803d22da46fa618cc550506347a605cce1050630f25ddccb7179a0d4c1ae829d0f2a0d2c454827300f22eec2de88c304ba032467788f5237e42ea5ddccb7179a049c1a9835d053a1e5403c81a703521ccc5dd801e97cb069c0d483c9007a007a5e6c35306ba0a743ca8079196e305c6058bfb02420a0c1e581a703522eec8b6801f210622ac050884e977715dc2b2803d09022eec4f089b70936026c4ef4bbb812a024c552849b154d1e565f2895906a60d745f2829d0aee1e541a588a904e601e465b81f10aca2f346188481177611ac63c8c5904ba2c1c04a940c98f331e46914c3186a60d7414e8bcd024e069c0d4803d22da007c2e18c310ce2351a63cc25d18b3123c61e4c31909e23c405088aa979b069c0d48411177600f400f8bcd0ce6351c461825d1d312f963ca834b06ba22a41398079196e07c42bb8565180623e46b38be509022f8420d84111aed2f860938be117fa2814049926b197d281650280c9139d2ff604d8095137e03244da4be1824e069c0d48be1003d2f9609381a7035200f400f8bcd17c32f84657825d0b4e02844254be1919e09746574bcd86960d64207841b08324d5c6d584e109c60b9247cc35d06a634ca3cac34b115232dc0f8856d06a615941e48795182a302c603841100be182401a848d184a19cc33a8c1d223e1ffc3fe905f210e3fec85b874704020aa424e83b90b3e253a3cac8f906960d7445482730aee15941e48481001a01e465b81a9034a042c62c8795177f0974675479588d610443ca48f986ba07c42bb85650792120465b8353053a256447c8d470ce62efc68f8d130bf6106c8b44bbf8c120a0c625841122d2315247cc8f908d62eee2478c4a92b3123c5fd48a98352069c84985770aca12040ea80790076007c3998cb7180606a40d381d50076007c8498cbf024e11ac20888670f2b257c05088b48e670f2c66145a7834e06a445388a9003d01e62d38bfd00f232dc5df8bbb12b207c424d8733179a11ac60b8be517f11cce03c85a717fa126c65b8129177e2eec4ac81f10aee069c2b685650ae606a4849867317f21ccc8d48d9b04ba2f843ca912925991cce2bb856d0aca15cc0d481a500aa12342478cff21160974089807d04fe1cca5fccbf9182d2ff60d381a917aa424c64e407980f2169a5e4c3370469169e65b8bbb177e2f244ac407983e232dc5df8bbb12b215dc0d3856d0aca15cc0d481290b4e10742148c171ade424c8d4825d00f22f843398d9a97c306a40d2940f05624524626407980461e443ca8737000744a4065800300f1169e65b8bbf177625642d38be1182d2fe62468c2497cb123ca0c8bfa97c307c42468d86979b35bc3398bd88b4f169c5e68cb7004604a4040872f210e077a5e6ccb7177e2eec4ac81f10aee15b42b2857317c246a42468bcc97c3169c0118cb7025207c45df8bbb12b215dc0d385650352424c2408bf917c2) (q (ReplayFast.packedGroup 6 0x4a408f8f5b1889045e3f98007022e0454094811f2101045e04080f90fe6010401f80430016256438f912910062fd408b80531915045e89488030e5e417c1e58ccf1a26045c63786390c2a47c488f8d2b0bf2179c69786870b912fd66758ce117b317445e8c5fd0c451fce4ac871f079603e466781a70352346c5e8846508fa2ff45ec8bf500fa1cbc396905f1ff6301c85b8ceb1a2607543f9801f00da2fe25fac1a703520134029801f03aa33825ecc0f912b22f445fe871f0796346c5fa8bd897fb333c0d481150252036c5fe9055180d2fd6667847d08ca1cbc894905f100642dc95e8d1297a31c7c1e58d1b12b203e40d480e321d6094c08a8bd10e8e1db48948bd980fa014c6594bd1a1d6045466781a901c609bc1e58d1b19ca338402985fd00fa1cb48948ffb10061fcc897911f17a1256638f83cb01f201dc66781a9004200a401380251a3625642f4847d201a0fd4071843904de33cc6d58c6a97a32fe413f8bd092b333ac63a8d9f05a208ea38fc0f900ee333c4ac871f17b200840148027004a2fd423e8cbe97eb06a4071826f19d631ac2f4900d07ea138c2294bd997b204a45fa872f18012fd60948ccf0aee15b42b285730352417c8438bf5197e42dc23280e304a609bc3a3940b23512fd60948077199e15dc2b685650ae606a42f4847d201a0fd4071845309c2094c13787472352340c02a85fb0b9e01f48ce926c97b3001c0218041183a2f6423280d517ea417c5fd8d6f19d630860948c8e983b0104003825301a62fd48438747195d2fd65fa872f00fd2fd60d481a500aa014c0278d17189a0a640844bd98082010c070811517b21cbc0404bd997ea421c2e8940b03ca33ba38fcccf035234ec02a85fb0e3e2f6403e872f2252417c843880317fa301c071941f0c45301e232847d216e34da5fecccf04a609bc3a38ce497b306a45ec471f999e06a408a871f004200a406e847d1a6d1c7e08a8ccf03522ff406e80db08ca11f4129826f1a6e42dc67287c10e3e1d1a5fec0431a6e17ec90a911e92b325640948c2097ab06a46b980dc92b303e44ac81d7180e2ff46cd85f717aa469460ad2c510052f5666781a7035235bc1e48043003e2f54026929e97fb333c0d4805500fa1cbc89490871006123460a8c0f1afe2ff423e874704a6038a607c5fb181d30562fd80431afe303e2e8926c980f333c0108029004e2ff42468bd58aee15b42b28573035246a45ea8d6e97fb06a46bf8bd519fd2fe60d48c4b17aa30f25ecc02117b125664ac8c2097b300a40138d3719ca2f5623e8bbf84de038a4accbbf01f2334c0298ccf035244f440e88f90ef21744129912900fa0084071847d17b103e607c8db900f20d741a9806b053e01dc60a40f981f225646dc8c07189925665ea80f900f201342d38bf90846303c4ac802300fa1cb489490bd1006123c5fe804d00de30d43f28c630bf6333c2f580150c723d44630926c981f303c0118958981f01e4211804d0b4e333c2bb856d0aca15cc03e872d1ff6123c6228c41227a422c33a8c6697f717441ed47f18c121fc25fccccf18aa125c6df86751b952f5607c8079009a169c5ea8bfb00fa1cbc8438bf91b2634ec5dd874719dd2fe65fc85a7181e323c62c4c0f80f201dc11c821100de169c0268bd5199e03e45fd807d0e5a42f439790870026350c67b8c1d18aa328c96c92c9092e1f946bb85dd1b7e371c8f98dc297f7107421a8d9297f301dc2d38dbb00f103e62d3807900ee333c039806d01f208e40988bed97f22fb208bcd1f1a4e469468940f980f201cc0368071009a169c607811701f210d462a40f9886a30746518d1f1862008c05480f90e5a33ea08bc06d00e201cc0268117183a328c62a8d1f1862359a08bc07300da343408b8c4118ba2fec0118d56822f045c248872d1932349a686c013199e18e42f580150c2a1724036807100e601346868c41186a2fec2fe802300fa1cb48948ffb100644c43118c6318c3173c3438c609a1b01cc08b872d1ff644d46594117822e300a607c07900da01cc0388013199e34346228d43181e324c2fe8023086a49f408b8d4b0e5e1cb489486390c2a417c7fd8803218244c469b8d530fd2353c6e8c5cf0c4536ee0988bed1b732fe46674db19a76123c6224d9f8082367a6d5c4e90da2340a6d1c1770339367e2f5826f03f1365e8268d8b825601e26c1c1a91b0601e26c3c007006e01e26c1d0eb1ae7197c06d476b8bba1daa096c0e70259359e0118117015203e43964d63845e49da699c35d069606a406e80e1008209d2691c0370149346e0d381a903ae01cc00f4d0b8bbe00d439dd0d7217116a616884ee81f3073c39d8ffb040207f407c85a902be1c4a64ec5550a961012645c4350bfa4a7a63ed16d210531e62478cc2984b04540874bd180da2f42610cc211a951f3e3e783da9843123469d4c1ba156305e7f783a8982b069409b810e98172a9407b8a2a980f12442478d9a8f5f1e143d74bfd8aee15b42b28573211612346264bf98cea33725f6c1a5133e15dc1ae856d06a615942b982a3136e03dc622908b1a8e12340398c4c97d34aa49fd82b097cb46744094be185062a425dfcd17091a349a47cc285231a44f2412cf4d02991cce27e92da8b4f01e465b8c030232048c61c8061178d07c601a85df0e664b6204ac5fb223d01e603c85a703ae) (ReplayFast.packedGroup 6 0xab41578aeaa35301049265199808244028b4c38322d1465e3d58ff318c1463e1b58af716360e0480f8c60a3170e147c3517780d6458a8b7d01d075920461578810a2db0fd422a50afa15e394408d8e84a16342c487e901aa2d30e04596515b824a39428aac2bf06c5454e1e483cb0899452607481ba8d7f16c42d686be9b97372c172512f90161da2895caab215628ca840c3792101443e07680eb14a943ce6268ad2a1bb071c0e480690219435e02183f483c3421c0f050cf855a2aaa861c455237a1132860c065042d42ee1f0847ea16b07cc13b509987c2154c278508b99ba0a4a840c275058b0b141b15069855a425282ac207014608ea061c643018541361249284a07b1ca41d45007a38a051c34884f09f9718bc33e4f89870a06ea7c3c0eb03753da619183a890230dac8538811105a0d0439483aa9e9b0e741b14ef983ce31ac16e4eb9849218fa74cc1610371377e1bc81e718d60b926eec56f08fd37660f7823c9bab092c63c4dcb86ae09ea061c0c304d1371e15d92189b87028c62241f586f207d46dfc24504e936ee336866f0b9136e601892b49b6317f44094dab86d64fc26cdc05300fd365e210941c9b2700d491c4d8f8bf649b26c5c22524e5361e21391688913109c2444d8380a6437210fc073043d35fe2ee81e4854b022c1524d7782024f1267dc02519f535ce2c293d69adf0de499a4d678062077a6a9c02d22ed353e01a92369a9700cc91d44b9878e12e215cc1d305711cfe0e9873e8e7b074439e424383a2090a6a3c36d27ed350e1c692f29a7f0dc40d84d3b806a4a1a69bc05f259534be21690c29a5700cc8f84d27808e47aa68fc0712531346e1e5910e8fcb01743f24d179f121b1436686cb1f0d302e2f68c0a9a270f2c68d4d0d809248b2683c23125ad340e22491e699ff01cc77c4cf387263fb47f38cf299ef0e649ed4cf399ca06e4353815d0a5133be1d4901d27ed33ae410882d1fda3f9c39481bb272e0a1c84a4ce587261c0a670c3710ea23fcc0d7932f2389332e1bd81590d420b82663c20721fd32ee7f68fe703720bdc3814ca39946172437082bf201532ce15e8c669947082c33790488ebf1d7c0dc42fb9fce1c0417d879e99330d1413a4825815200ac4124c93871a40f2645c70b20d1320e2c5870f0b3d31f62c98f690e0531e61cd8eb898eb11642ad4c6f82de0e7418a4c6b86ae0d1c0f3827498cf0a7c15180ab2641318e1bc930b05bd31861b5930698b3197c13c4c5580d643ea628c6650779313606081b0988b079c11e4c3d87020aa412083a506860bac145433f88e611e42bc43078bce369a182c307067e0c1210fc61d20de163410f81c69863014c897426d8bd609b40fc4c0b808e4812603c44923212fd601a85df07b92fb60d381a917e92f1e28a86bc9777001c8414657a36e08022b6c069022503e62e8842b1039021e07c8bc70ada021c0308d8a810f333c04386571776019c5f68d8f091e31425f6cccf010e195c5dd8067199e10642188c4d1b2619cc2488d9a9777103c6c3807922da40348418cbf198e104c66146578ada361c0d381a9010a195c61c8bbb003e0f2c63c4bbb996e30e41a981d727de23c41418cb28caf361c0d381a90142195c00f83cb18c1195e1a981d727de22ac6598c39050632da2b6cccf1b0e360c04680870ada15cc32b80790b4e019c031852717762fb46a18d3b192634fc60384fd14112fb6043865700f2169c1a9806506ba018414e8bed1776019c6188c07011626f2603c41b0862363a5f6c08b136d2eee32b807900ce15b42b9808700c6149c1a9806506ba018414e85a7199e19cc5f68d47177608c44db4bed80ce31125ddc07900ce01841a9806506ba0a742d38d4718b2277c4f283f917752f562ef8bec8caf333c6c38bd4811f177c01a808e810f315404380670882361c63e4089814a065c11b408781f22f1c0438cc3091e365c61c40879b0e301c0448ccf06ba0d2c1a98359034a0194030829d187a302c68b8c4d226a0a0c0908775010e1e4c32b82b10bd244cc862900d04a62eec27181f9045a0b82605c061187202246038c3d06a601941ae8061053a069420d8121010f302c0438c5da00e277a61ec0611b61301e61e8cca97db00d4603408fa47e47c2044c0f9178e318c2078c3d199e111c044803718ba2f546c98d3b1a2e35bc09584891899022666780790b4e0224047806117d93176667803717aa04ac62e4c63999e31540328079006e2f546c58c61998631762478c3898b3169c1ae834b139226dc118827298ab03e45e34c4b806a177c85c4c459a76352c03084971889310632f80dc81f303e461ecccf0cf2337261ac2251b3d307600a8fca980f0f6c82a90b89803045c895876c97f3177c96741178bbe498a07cc077199e03e408b840f201a32ec6654bf583aa010400f4117822e332a4acd05f2526038a3f9c11d00f91c7e029881c822f1c7c07c89590fe6001c021803f0082045c5fa8bf9231e30042e88c15234a33fc9678c82980333ac2e98d7f0bee2ff660a862297f3001c0218bf500822fe46758c4b0ba6013c959807c97f3001c5fa8041007e0f2c03b8ccf17fa42dc232813501c2094c600872f2252421c4018747234a447c63585f923e22fe2600c07d009e30e25fec7c10e6a02025fcccff1a0e340c31c86870bce3d425fac1a5022a))) (q (ReplayFast.packedGroup 6 0x433c45e88b9048a495c6dd8369250a09d405b80410d2a06c49f3874f0ea23f9c3d5933f07522b6c9658177042a43fa374c6e922560cdc19083ad0f561d441b490f2a257486432e86e9204a0b4c19083ad0f561d441b48277016e06c27aed2ed15691ba6374815524320dec36f81150cba3d741228edb04ea495c16d81e7204a4b2c87582929ebb486432e86e9028e0e1c96f92190dd23d7415d865d06f61b7c895940b034a05bc637839d0632075c1b1861b04924abc00a806b27ce072c2ae86fca25748643748f5d05760dec36f8387204a1a6c34f943d06d20eac3d48fed22553d7632e8147070e3d7496fd45b016e0da495c81aa9ebb4b2c0a383ad0f561d447ec46e99eba4b7c90c837b1eba0aec16e81e705c21a7c34d86df287a1ba2a05c387155628cc569836922b24522374c115221e1ba27aed40b048a48641bd838728d2079c17182750de219947ae8369288151a69658edaa81748641bd940b03ce0b74a33c65d18d5502e96583ad0f523f9c1c3940b28cb0eb43d48fe7070e4bb2a31c171033951860ac82e2a8bf02fca2ec7a90f561e7c3a8878327330adc943939904c9516e0f38276a43302e41b4838724322c8ca2cc2af0e4d50961958da2a4331c4405c8cdd06d248645aa9457284a2df2a2bc387064651563579453a7560ea290cc369070e0ab41d587a91fda3f9c8a4933f151e2ee40b887030d4e1abc5be82bb06564862a28c65f04ed513e1d683ab06460d9c57b544d81d206da99bc24506f64cdaa25d2b9189945668ac8c4ca89302fc728544783da0b8aa1ac751286951160518b0ca8871a8484c544186464ae4985543f840e31baa1ec1a502de31bc1ce83630632186c1248c1d043550ee08a82ad219e46dc5aa8379077a50e61bd81e70cba43d687a8c6b286f055416e43a586d20e92a1ac369189a4f3c58a43bd8cb60ef2a19c3691899502e9878b2c8173502c05c54318e223baaa05c32106560cdc1b5838707521ea47f392ef15694b7602184eca37b2aac0748a32a31f0184034819aa027063c0e34f69a5de2bda70dc4f50a5532ce38886828e7b05d41ff852a8d2b0d3c1ab8cb2817302e434a836b070e1cf415d839b1c360eac15791f1040e331c18b8c6f02ba1a9c88b8a449c370e6c3d487ab1fda3f9c3a88e1b27f63a7e67292dd0371386e3d48fe720251cf605c9431237a02e4a1882af15ee0e1c1b58f690d2a02e4a059431055e34fc08c812315ee237c47086e50e220c8c74f918f1c361cf404b8106a8630e1c1b583ab0f561d443d48fe725de2032a17c3f91dbd3da63a887ab1ed146f615791bc8e7b056415e873ca85b0774171542b83b648e205cc0b90d294fde1c393f681730e1c1bc836b01720aeca1581e7040e331c16e8185046950ae1cd82bb048a5064419875d202628cc83fd39720fe06ea809c39b202502e6122837906d602e40f3901b283e09d2a14c3af1a7d02e61c3827f06d602e4a13d2cb07514b7e65c92dea84b337c149541f8c8202dca0ec6ed208634faa0ccff30ea234fc3769417816e190492b53598aba4d62a0ac34f05b94f5e41583af18994c4632f90eca5bf32dc14951699fe61d441bc8ce11a7e1bb41ab93108d2b45a434a91b706d60e1c1d587ab0ea24fe41c391b706d60eac3d48fed22921eac3a893fb236e0dac1c383ab0f523f9c15d839d202705bc96f83188d2b45a415d836b20260e1c05c83ab219e1a546b781470d224f5a809d01322d14bce371824906c5404e1c182ad06f20aec1b59013075506de7f68789036e1e7a8b4d2f322d1504e334867ca2d345a48db836b07561eac3a8880d0dca1c4493b53f7904220b481eccbb207909f60b6827ca32f0dac8cb83aaa5e745a4a0993f68d2b079c1bc869505ba20ac63583af0cbe4bcaa09c36b055a42543d58751250e0ab484a87ab1fe60dac34a940aa81b0184052469586f2079c34a540b8dca1c44a04d2cb1df9501e95c81aea8071eac1d553f7965a0dac19183a901731eac05c93f6a7fb0de41b182dd03e6439a809cce10f5514ce2999012a7f74f3c52253f9a79e2baa406d3cf15ed1cf60b393468dd3043c742469585ba0b8c63586358d22190437440b98f563fcc3a8837904a6471469f8c4d27f21a5405c86350e7a203432353f98f561ea467082b70f3d4fde7f986eca017069c15e900aa7e30dc49ebd32f035d498e2a681a0820f041c93153c583e60554171539983ba0b7299ac0e9071e06ea997d04323894c863c28754a61731345b852f3989a2d1a96cc1f321d943760e480ab21b94b5e670875ca59f1a9417051bda37a0dac57b832307523fbc94c4dc38c5e370a965c32315694ae680e83aaa177160485d52b59fde0eaa82ac62f20a94a861f08482a53f0b8c68684f0a533462c522529389a244da947c383070a2952943c147035d49de1918efca4e702dc69f526f8646298a936c35706920d748f3526b86ae0d2416f5263820a007a924c1ef014608f291fc14f003d48ee15f868ea4730af400f523786f2402c81682bf0b9148b62c083e11bba13aa903d2070eb906de14582f9036d48761b793cf20861bb290ac7ab240f1d449e7425186c609442bc520587c205642a99070a4031a4417251f382b242628f8c2af153945de14f91770545094622e845f04a147ae0218454a3cf40b49038362a37b0e141c08a62a36f) (q (ReplayFast.packedGroup 6 0x3d7408a833703ce0de487a533787163152985c6250cf94bce0948dfaa5e30184032829ca4334bc43a750cf82e64dea165c357059609d27aec25101722b0261cd0cf1581094661c8f5d05020d441d8865d06f2094437b520186f2445e0f993369ebb4e0c1404e8f87260aec18b87d905f71a9c0ae911685033d7417d8281072e0e7c537839b24022d7a62ac74f0e333fb47c3430b86e23132140c2fb1eba1c641408e8f06162d7c56082270e221abc7758e091e76047462a8e969d1f0de417d834f1d1e079c1a882751ade1a447ae871927ae43ea858c66b1d253a3e7ae871915813a3635693149a9f0dc40d742819eba1c646a78ac10e220a026a7cf5d0e320bec6a7839d16be1c449fe4d4f86f23d7417d87191582079c11b835104ea08d459c811514de42c40748e851d060a143398e928e330cd417d83951d1a41ac1cc8351069e0de412981150e32079c6b7827505ba197c2f38c0b077619e411e8065216241dc2dc910f0d4a3a3c7458e811d12131c20d8d4e9d1b0bec1a883790e32079c13a82370cf20eea38cc2fb07320e541bf835121f60de438c8b2d14c645243ae875106e234fc90c930a8e330bec1cc8e8c8487090c38c5219816e3162858c06121610bee61c8f5d24320bec979820715814bce61c8f5d05f643ec9798b5ea4333d7461c82fb2432419453752199eba30e44a7894b05f641240d2921896f31ab45bc52f386e20e34357941910661c0a832c39320c940d61b8941898730cd481a82fa8fb30aec18a42fb9eba30e419a833715810a067ae832916be2ce487d83710712079c1bc8ed91dd64bcc140828505f61d3c41087d8a83b0dc4a0e5429816e50a2377c82d0ddd310662082729dcf3b3c74282891dcd507e1428f348eb71d6c373531f8d4a0b7a979c37106ae31aca0f901aa37b189c2e450eb8daa1baa746d1bd146639fe357931498733d741bc81150766253c4a58b3928be513c0f38e7f057608341078d6f05ba43ac11e85e11d1a29bc85880e91bd230e47428c3b02464bcc1b18e450b9200fc34390e702860c62875cf5d289e0de473f945f041a0ecc59c811504563a3453790b101d23a3c74386cd26293a360f3837905760b747ae83b3129e3a32845c7111e493a360d282bb029e3ffc2b5931e9cff513c0f3945f06f20ecc59c8e7f047a184483b806b00de070c53780e91bd204a47424e7fa8be0194875944f045641ac1bc83b316be2ce408a80a3170a422c53790b101d23a2c74a8e8f1d0e0bdc20f8e7f031a3a32845d08b21d62d7c59c93db172e1acc3358f34a8bf0de41d9944f03ce08d405184a31709513e1bc83b3158151167f38700a883186c035821aa87b183435d536f86e206bc3ac936ea87705642a3819ca86b20e4672542787224cfa164c2c906c5502e0a3819ea7af0dc4320865f0dde4f5c5c6540999c220ca9fec6af16be3bf476c8f3b05e61af40b88eb6a2d30dc48b45337806e09ca98fc37906c64ff40aa90e6a1f743ec56f5065848a0a7482480e70cd241940dd52ed87320eca96fc06524114a66151829d0c2e486e0329162a43307d4336866f243236ea87dcf5d17364a9487d8a8f24022df290cc6e1246d4806357912b81d64c5287dcf5d17360e647f150f3847a08dc875c06521f5422e032921aa0cb3fa49cb4f5d874202e20fac65903e9241e23686ec84330864835821700de14aa470c39b048a0de40f38329040e09d48248673046d1f660d791c5028e48023d6c36907551ba61b586ea8d2b1c4477e45338d82337a289ca4522922baa1d2c24506f6197437e825185a609d205cd21901721a5412882af236e47c419b8369070e0e9458a8c4d0e9e1d443ec87ab07520c8c57b82bb07364154663820719962c340ae8177062e2c6c58f86a70a650e9619b88df11c20dec2c290650dfa1a6c34f8dbb074a0aec1cd8cc7040e4f340b7831701ce2914287c6a726290e961b4838715ee0c8c28783a884a31a54128832106560e1c1d2850f8f561d443d48fe70a1d094634a921904a2144c1b48387075650d43d5451386d20e1c1d587a90f563f9c3a8850f07360aec1c383ab0f561d443d48fe70a26331c103816f062e4fec2bbc6a719c9144e1bd82bb07561eac3a8928705ba0e6c3d48fed0cb6161437e869f0d361b7c0fc8d0d001a01046b9857706c6479c11f821528be31bc94c450fa5da2032128c69506d20e1c1d587ab286a1a541b48387075648641bd85850cb61bf434d86e90f5a0aec2c287ab0ea21ea47f6837b0dbe4a1c9fc82dd22924fec0b78c6f073a083c1118319033e1ae42878513034a09423d6c37b0cb6161437e86a10d220da41c383ab0f5a1c8c3d587510f523f9c7f69287101a4fe46a187572292291458d8b1f06461abc0b886db0a6214fca22819e8dd31a541b492190dd20aec1c383ab0f561d441bd865b0b0a1bf434f928705ba07e4686804109051ba61c3944f0f523f9c7ae4695a4320dec1c386e90d2a0c8419b90cf048a19741b4827507520b4c3d590250ea243ca34ac6e924320dec36f80b9022a1a54628943b2872422ca0446958cba0dec36f8387022a1a54a1c90cf15a6091492b8369189a09d402090eb0ea20a4c3d594268d2b1974156837b204a1a540f3946728b609d416e933701b203440ec8249029e241c9f3801f0c4e4c7a34ad0250d3e1a6c32e837b070e) (ReplayFast.packedGroup 6 0xc5a628c37d18a152de25d94b6a2b345647c353ef8032004c9f754cd8aa63f52a65c37d06c55326103833118dd46f631591bc821300640098108a98f005c008810ca98b190413b54c3a0821eaaa60c20707364192813c387204d3b6e72981271db552fe9ed86bca0ff3fb47f3907ea97b02c413c54bb855a3baaa5cc2ad28970da4a2554b78a8e13baa5ac1e9012e08f2a59d043061552c60ea81d7046d52be01b80dca95b0b0418c54ab873252a61ba83b8a94f196c37a54a59fce4cfaa51c0a3033d52862108609103d527e35680e72629527630785c8a93718bc1f0855308a952661c990fb0372039c0ae9495a92a31e2a4bc29f066252561ab8cc6a9270b0466350f7871a1acc87b8d42a8334f7c0b7941918dd5246109829ca91f0b041b1548d9fda3f9c74f835720fd522e122904110661d7483f5489a06e4cfaa43c64109055216838856f215945261c083a8a0830dc43a88ff3208141fe1c9907e9d330e2c74c507da1da09ca377c3710dde34fa804c01900160372134c56909010846020803f05b902e6134900928fe45241cd82bb06f61b7c10880b906562c0c9e7874f1d3e29bc0d293df20fa31ba9fdc0e11cc14cde5af8b8d25de443c6a35149a7f609a499b839f27b602e45cb8b5f0d620e348a44b798d5e2de2a41c11f1bf1520699087a8a293084458191490e0551fe1cb8c8a84cf0d9c1334e7d866e39f2a3ec2a3053e01ac7ad547b8d7a3e4aa1bc01b001a036a9fcc1ed286d32ee1c68cbb0e9d4cbe1c981b8a3e30dec35085830df943ee1c981baa01347c487d900904224fe2804d00923e21c4477582af24322d7a804d00923e30cd487d44878b02121c2b784f2a1f74cbc15d947b04d243ec108816f198e47c2997d47b01722d7ca3d821101722c0c90cd219279d43ee99790faa8d351a401d82dca7f70cd4a3d532f842251f499b932f27f30ca48f8d1f128614cbea3e933704224cbc9fc8a4514de0abca1853f984d23a3e1cd8e8ea65f51f4134933707360aec10891f1265e291453793fb06de4fe2997d47f1d3e4cbaa3fcb0306d60e141d58e9f0f513a3e1038e8ea8fb4a9499b547b84d2438e1b990e2a66f084499b903104d208441cb933781722c0c5af8a6f266e4f3aa3cc3fd08a551de2f285e105c551d66868482a8ab0e1ca2a54739fb64bba8f8d1f1158151c633480e7054151be2a284bb20e30f84838546d83b2075c14f546ba72e3fae1c98feaa7df042c9f7546985ba4c3c0fc546784160a82a2fc6b30e0d435637190d4a89f12ec2a2858107c213aa0bfc17f02f2007aa1fd16300de0a7273ec2bb287d0bf61c68ce505fa06e2737ce6f1ce21b4c73e4e6f8d921b1473751558dc24552a26c03f00820b8a8b1c2a3053a185c8b1428d800e0432134c28d066a09a2a23c687208e1a92a1cc6af1df54b8e9718504a85b0d9c1d5497b92f625f400f52b7a61e4adc16e4e9f87263fb47f38e9ea61f0b742f782e0a36f15642694f4d85763d323c0d1b7285a2ce2289c0e926290a2e1c98f8684d309a41458513261e0844a16837b0f0240227b4c5851ed150b615682ab16054c3e13480b916713da632d86fc8f030db405f82410f024c3c7b453219fce3392134c51306f60a2c38586f70c8250b4a1c836d017e0aac12093cf264209a2a1cc51306f61c2c1de8211093e2c52a16c51306f61c2c1de849f168d4ff60aa94468e4f028c317823a8a27144c3938211236e0e0c1b4880da6f620343d4472784221c9a9fcc7510f564dee1c383aa8f030db43a7878103564a1c132530f856e0e443cf52ed87224c3a943c147285943e602191008a270a2c108851317362ce4581836f279e02fc15582410eaa1d643c2882d04ca07741718159260a2e4a289c37321f24bb414583910a260aac1209287056e09041b6879f265f1d3c9e75287817e3da61b682df05c20774a2792868a27084428982bb1ed143e61b9828b04222d549fc874f0eb23f9c4169305169a056417082bb25de2cb2804c21101722c0a393caeb06d246dc1c387269ebb40241d54e6da1fa001c880428b85160a323c4d00923890a3610880b916064f3c3a7878916062ce41558241072203b41464e6788d234ea725c58108fd20367f3930e85170dcc976880d265e3d741b982110e160ef41da8395022a03841c8824105560db405f8e531c964f3c3a7878905164dec53182eb0f3d392e1c880e914c64fec357874f0f3e0bac1768e671cda43e47254f5da65e4f3c3a78fed14aa0e4c7ae53898d6212cc29a81610a0d4cbe10883730e162bac522838f076a0e547b4480d86e64bb44065149a79e443e1d788388e2f1c5c03f480d86e61a44a1c8391221e203415d83950a260aac12092d7151e3a3c8a481fb27114b5e99793ce8a27084459192d70a252036a1c869104220e44406910f1ed2517c9fe836f04820aaca26882126e9517e73f8a8ea89f4c841324f698a261d8441c8f68a8731a441089438a8830e6481846ef8eb21bbaa1ccb55265e4fe2a0cd44106314ff699793faa7134e2414553d78ae2158c276480d901a298c3a7839126f73fb48a44f5da21e06ea140d01d075108467ae8281022a0cdc108902528710846140865d04224dea128c6b109661d7a108c2510172252c4a78f5d066e079c140837928ce516c16e827501b2053c1a8824921ce517c10893e6a6f7))))) (q (q (q (ReplayFast.packedGroup 6 0x35f433a8d8cabd71b8c37081d5079217c42e486132bc157a63668d30abc35784af3c6d70d9635aaaf0d5e11aba35ac89995e58d8a35a2af0c6d32bc2578e3668db6abc344cc3668dda981f303c6ad8d9d234a1b4c36b8d711b4244cc6c84c0f891a35943698dd3181e360489986d71b65577e65a8cb9226a30eaaeecd1d1a8244d462947cf8ba2173c6c244af88d2175c3e784aeabb7097c85c55d980b20a0c32b4e6584be3992aebc0650076088c05255d58bda3fd28ecc58123b213ca32bc5fd0cad56d61c395b4aba714f42c955d18cbe19faae7c7ab0f621bee3a88ff30f4e1bec8e2514986464522ae6c58b0732071aae5c0290bae0f723b3c25f0ecd44b601485fb225a447a1acc35906a60c5228fc51f26255726174914eab8f571c7cd84251f69571e20c84111f4957161748ffb229d468601191a0ab87009c03e55c180a601f29c8c3972721438630490e0ab7f109420c8f9aab7b0e1c9d5937aab7715ec27555b98ade158427553318b124cc2691d53b1a4556de3df83de9feb15ec2a18ff49b970de40f38dcaa90f1fbc3a88ff31a7e4c9405b9486ab6b0dac2c98c7d0fde1fd47f987290dd256ce36483a8a6470aec19593229033206437455b186ea4842ad7c3770e160ef2942c60f0809193e3279284ab5b14e42c9557f872606f2284c6ad0a1153861c88c7ca8870564a215055866241526cbc0271b2d524e1b4957ea7fb0e2ca704d7f8662524a61ec33727f90d760188d7e86970d740438641069609e23c6c78d1879319ea368c66a44705749115179878245e2303c05f0c0d56ae1f28153003d56a61c68b24ab270da4ac94ceb870633aa7b8cf710b25562e28b958aaad30f2c0eb95689c3f387c2138e32ab4f0b7cad2d1d105b9568e1b786eaab430db40d8559f8ea255daacec345063155fe1b6957eab37350c52c5599801e001c07151c383ae470aacbd3e515d956561b483872b270a040d85251829e4942ac8c4e31c95563e2f683f4a087410c853558d8ea234fc05b837904f20d5c6704fe599c234fc1ab8fe4aa7b54f44d1558b80e2102aa9dc00f000e036aa41c61d0b91435e23e90d6a0f341e42924de9a90654ec0948de8849f093c31f4def824204a46f75589aa3a0fbaac3c56f0ac213baac2c34f068a0b7aabac1d52ae94b661bc827525b209e2ac1c55308a556061ab82bb22ed55fe1b88b04aafb4f944d2529b886a4a6a0a9c4bf02a543a615f90e8aacb55949f289ec9e9b06947a64cef86da33baabdc65d23e14f161bc81f3278a0b2c16e5579879e17142dd86bb0a5d55de1b481b0aaeb076413a550daa1a28a29bdc36b26f55436a86899eaae717ac3335571a52e120aab7c15d0a5555b63208086a4a3130c928556b855a2b9aab4c61d0c95559e0bb87d8a14342241f690a10bda0b8aab2c4a727ca27baab1c62720ed44ee2f3913b0ccd55862f085e505bd557e0ae8526aabb178c1f9555b83da011c1715559a7ca2962aabcfef285955561c38f5caa3b0124a8e55538a7214f454242cb86f20b2aaa8c8a7055e22baa8dc37b27ce1bf28add51b22b5553e2c2847eaa9b0da46bd54cd866e0564a66554baa962682a99c1d52a65552e6a389aa809707b40255549aa92213c154884aaa930abc15688c2aa8f15045c155458a822ea2aa1c0d5003d054e15e8152aa830cac800553f8bd64b52928c2bd24a116de2d685b6aa7b276c74c89e4aa770484a4155398d460b7a874c69d21d154de4de8aa5055a2ae2a9ac7b91b35539e34e84eea9c7539ca71523f807e48faa99c1d704694c361bc930caa6354ac6d5552f8bd20fb286bc5e921ad54b61a7834505c954ae5148323144d53c6a788a28aa5305540255525aa4a046c08f8de2aa4f019c01d80a4aa4b39140928de8a907520c7425075a0ea06e27f8c3851fe1548e01d940c858b0b34162552195da4f544f5551f83360b440d0551d86f2010c0238dcaa9d753f4a75551b824e04a46f1551986ae0d24172551798d60cdc6b7515ba2b637e2a8ac5390a7a2e42a89c2bd029e0512a88c1710a9a149aa87c06900d61f62a86c2af1445542e4f082a913a154262a089dea9cb0aac59b4aa3a9ca2a8a91cd02d24720d8aa83c06702693b5614382831da953d629c8adc940f14f42a08a06a9d728ec52582ab134d2a8e55194f515295396a7594e48b7316e42d686a4a63f07540ed931eaa0b01840358bc8aa0718a41fa55018a7a2a227aec36b1eba1ba25e4c1e7179153fe4cf8a29055a289298fc5c70b6a4c7a80fcc6106d6407aa7ed4fd146e0ab44d054fd85520abc4d14e6b9cd6098c79f54fb864628e2a7cc383212a50b452354f78a8214f45c054f5855626eaa79c53d14f953c651282a9144553be1c293d0a9db0b8434392cfa61e4b3aa72d4e5136d53ae15782ad152153a61b3836b13b1539e561836f1529539615489b4a9c72af49838ac2a9c305840de501d9a8e4074a1647b3870e1ecc99f54df813a04d2a6ec4b10a5d53161b887511fe634fc37680b7298930060148c008ecf01fc3b390b8851b002414654db8012001c08554d9866e07b404b8234a9af085c860806f033153563578ab4a9a7160c2754f798d7a3de2a49c1692925522e1ba83972915517e1c6945ea91b0e6ca4654d186d61bb2345c6190d15533e19c93828b7f16e42df42fb8736081c1c98cc705f6) (ReplayFast.packedGroup 6 0xb446e98c850b9e00948a2c623233a57028a1c72d217a451487050e58be21b8c36f82d303ce373c615847d0ccd378640783fb0bfa014c10195eb0c26378496690d38bfa1cb489490bd1006438431186b10b9e0b4c6ed4de1abd6184c30a8da50d8a0b4c6d048f38dc60d7c1aa829d18ae19c4247881f8c2a3652407c3fb045e33323e2c2532bd6014c6a286151b82146609488f887f70fec041823a87f7189c0ea85e5293a47b4479880f01061b8c37095eb0b920fec6b88029085234f437085191a32014c6d290e50ef244a4094807c87f70fec01484170f8a207c1ad8355062e18bc3578914903f35546988609103e378414286771bad1f1637085198d7205dc35d440da1a643821fdc6e11a2a18241fd8d890d721aec27b851905d210348a7914328450fee68a860921ca1de43e280550d5a10741fd51eda87a23cc407808303aa2f9c2f286272bd62f6c1e8949d17be2f3c37186e10b9258445fb91ed081a146435c51ed8c12017c37086b923da1aeab08cbcf06aa0d6c35382f5062e58443178914ac2310445ef549d8dc61b841e5949cac1f1b8c2ba83610ad6158c6c48d7107961a2ab06c6d70da636d2b05c023004a2ffab04c5f10dc21b7c65656078da62fcab02c6cd17ed58062708439252d57e636b86bd0a323642afbc6df0d8a57dc6b484e10b7123ce4798d592bd650f43138d5e9adb008c092807c91e7020c11d808317ae57e46ad841703aa17943138d351a221b8c1af86e106aa17246b6829f1aca0a1431788f29adb19dc6b655f98dc61b840ea83cb287a357c2f2949ca87b020c310823a88df11bc1ed529d8d921b3c6e28dad195b13843524ca5885e4a72407c0830476189c4074c978d5a2caa407c1d506b60d5418a8083047617940fe86e30dc257ac2e4823b0ad615c41e5852f06b60d5418a862f101e329464b8bf71b4a105c6c44c97923a0bd417f8c96994b2f3c68c84171a292476356891c901f15ac2b883cb0a5e0d6c1aa8315122a25a43598d6b1a620bcc656440d881a2f8c6c884171ae910362068bdb084235c2206c413085a2f7a0fec6e12879020e111822d0106103c0fe840d194a4b8440755ed8862109c6ba480f901e0d6c1aa83150ad615c429386bcabc7357420f8d5a901f436440791330836578c6ad480fabda0d6c1aa83152bf2105464d8d151ab21b8436f86d30d761af46c285ad09ee1a9440784e518ed57e6af6835b06aa0c5437086df1ab6346464f86bd09ee203c63d86d30d7636842d695f589ca1a92af2d5e51ad61b4c6ed55e58d9a5792af1c6d31b4157262188cc8a4bf362489fc6cd1ab132960fe822d197a1b3466d440d8106103c2068ca52263145c7064cababce303a652c22d0106103c206919503fa303c2068083081e08b48ca95e703f9103604181fd031a10346624ca18836109c6b84c0fabc635723fdc7fb082a107c6ba47fb9b2210ac6b8440d883e33221ebc5ef0d4907f61188ccc810708c41eb8083081a3652041c3d7046257d47fd822d1abe088c6908d4503fa329485e805f1a6e453c870913d04fe0ba404184f7227e3702206c231044608b41eb8d45079657d47fd8d5f1a4207f465286e30aea0d842b5856303aa58046e08603050a07fc20682f50d163722206c5eb0cf907f6371805b24c20bcc89e85f503fa57846e043d7abea42f47fd822d04461b8c1aa835b2b92303c3ff905f081a0c5492f85fd226a44c43fd86e10ad615c464b8c3719420184afc8cad07ae327c293805f0d8644f43098ca887af1b8c2ba83610ad6158c0ea83cb0c321a2caf585eb0bde326c65383d7195557e6650856b0ae21a9c17a91730a5207fc64f828523f232a2898d1350bfa44c464b8c372bf232b417a914f03fe327c142844122ce32a2afcd0d9193e017c69b90e1227a09fc27b913f195144c62fe86e30ff7016c9309131040244f46b28d6b04fe57ba206c223045a303c3ff905f081a17d42fe87fb2bd91036111822d2bea57247fd86e1081a497c10182e9010657e430c85230d8557e685e8ffb227a080c174820104fe1af437184f707f657e2041d5f51ff644f485e822d010635ac6b296011ab6580e35990e0810757d47fd808319b5497e1118cb48ff7088c1e586e30dc20754af585c91a2a17bc6968d2b030a31c2206c7fb081a497aafcd5ef1b39497e11195f88ff7088c11687fb24be57a402f95fd8d9a3692afcccc500be32d292fcd5b00be34423fdc223045a57e492f95fd0ff558061aa822d24be0f2c11886e30dc20d342b5856303aa18542e485eb0d060eccaffc59b0d8157f692f95fd2bee35aaafed25f05ea1b5c6db55f9844657d47fd95f903fe32d2afcc223045a57d4ae486e304fe57e469882851bae57ee30a8670abf308b492f95f78d9a1b2c6ae55c99ff65724687525f8882497aae4cd3522ea32543668d550dae350486c85191a7a572435e55f58462088c11687fd181e3332af9c5ad0d7157be3098670abd71b8c37081d5079217c42e443d78baa132c23483d6abc309fc3384c0f8dc615d41b0856b0ac6075460783cb17b217c434595e097b357ac6888bd91ab157ae1e586e30aea1b841b0856b0ac60754af5868b0b921854af795f18d9a3622af7d1a50d9a375aaf5c5eb0bde57ac2fe86d31a5957ae4098d8d8da6373a607cc0f2bd63634af6c5fb0bfa34626c6c813223e)) (q (ReplayFast.packedGroup 6 0x1724308860d062e1494558869715a20e3441748139892020c5ff88131aea2b3c04186df15aa0b4c643481397fe312424b80830ac615c426384f327ae32244098c7e97ff020c234846b1902367c5ff4c89958a151456891df0d5a3222409c5fb1026361c5ff48138ba2125c0418d9f190211a48f788129aeb35d437086df0d4a0d341ad82e09aeb0d341ad930e993701548d74c598dc2186ca10477b8bde1b8436f82db0ef51fee1428aa48ef74f5c3524497881e125c3bd90890ff6314e20e841117b51fee24b840f0ef6422464d8bdf085235c23bdc77b092e326c041835f069a15ac1aa8c491a1a57ac308860b0ff64c7414f90dd021e331420e848f1781312604185750ac612046cf847e9877107420c8be28ff7020c2ba85630ff6343424047fb86be0d3462c477b999a326c864849799361fec6508d7506aa1dec03080150dc20d3436f835b199a065c0c985e507660b8435285510d8236a424b8c3a8ff7103c1a6835b252e05643fd8c49083235040cb912c98931dec0328083081e17c4af587fb252e0184031919d081e0d541af829d06b630dc20c841b18a633340cb91e30a8e182c18a8c48a33b123c3fdcc9b0ef657ac0308c4f0ff6365430584911b39125e37186e103aa33342f285c90c16125c66a47fb8ef6018c64d8c9f00ca34640308c4f010a020c2b5835506b646746ad81970ff546760e5832105e60c544dc80eb144d44b689982e08ff7326c20785630ae21fecaf192970b530b4c2d44c49a33a310c624912d18c946768ce8d111a6234a428182f7050e2caa8cec4971aca375c896c503244536466ca84111af11dee1a6835b225a1dec6c8512d99363304866c4111989364620780830076029464d835f069a46746bacd75084a10446c84d759ae210646ba4c9b993644b48668c77233e57b40cb90d924bd467e207912d219a020ca93835f069a4676686931d21111dee899877aa25b326c5e184351af21f165e181d50be20f6469080830f8a34326c2c6cd0d8a35641698d84a2370f2c371857506c215ac2b181d51b0217c494b868b09c243966eb86c51ba543360ea8c9b17b617c42b583cb0ac61b8c2ba83610d162fdc5e18be7081e4a5c2188be309c237463628bf29937109c63b476f97de2f3c1af8355053e1dbc5e9477b832616ae0cb82e0840b073c34282ff0b561dec1024c77999a2f0e0ea85e529391dbe1428aa087f71b8430c876e8107020c1fd8221044a07541ec85ef199a335c3698cbc8fcb58346b486d11ab91f1e30d8d5b2bfa3652041c08319891b0e014920287b31b8c37083cb29050c4e6c68d6081bf35646bc86d31b09020e06f808307b22f6c18983fb044a2f9c2fd822117ae1b8436f86c30da62fcc35282db098e44dc5e146c387f6089404180df17ce08845eb85ef2c0d181630b86e3091e19c414c8bc087b30fec112808301be2f9c1108bd72bd6186cb02431387f6089404180df17ce0fdc86440df883a0fec11280df0dc61b8418985f50c0a18046e48dc10d76081c338431387f6089411080df1abe015418985ef0be237146bc86c900521b0a189c3fb044a088406f8d5f00aa0c4c6bc802907b2371436486c39b92321427b90cc87b300a41fd82250dc61b8436f86a503ce131c03f872f20be572c1ec8dbd08ca199a189c3fb044a08846af86e10dbe57ac30d929d1b91037e1fd80df2bd6186c18986d30dae1b346db96091bb50c4e1fd80df2bd6186c11095f71ad5037e21185fb00aa0fec11083131a6a35640f681e7223e00a43ff880320be44a45fd807d08ca0454091811d1826037c62443139ba243946c284230bf60154361831328451b0e3e3873500fe009416d8c76862713dc1fd84230fca326caf886e10c360c4c36147e589ee1b843f2919f1b1143961fd82211ba21b4c6ac4dd1884601548964c858dc2467a407c80f1a3a0b4c6968bc70d8a34c25e3c6e11ba1203e1e586e30aea0d842b5856303aa1b2c698868b0bde203a5e2c56b079207542f885630dc615d41b0868b1a620b4c3628d2c901f1b4469643fb87f632d23e7c2d31a5a173c2118d8f025230521fdcc850ffa3fec04183fb0f9e2f4c40782d317e61b143688bf717c62f1c174831122362f125e3c6e1178e40fc5ef923d17dd321604183fb0f9e203c2fe86e30aea0d842b5856303aa32145ed83c90be20b4c5f985cf0d8a188c5fb868b219137862188be2990b020c3e7880f0bfa32145f986d117c61b843628bf7223e10545ef8dd18c32145435c4c8585a60fea3e7c3fb05a6203c6428ffb0ffa1f3c211919d101e1f3c2118c851ff61ff42fe83fb05a637846e88d509bc3203c642877922523fec3fe87cf0846014c8d08db1101e0fec87285cf1b1d1f3e6428ffb0ffa203c2fe83fb0f9e3784169943d8be20f24371857506c215ac2b181d517a2173c6d08db50d161b2c6ed4de185a617f46f0842f223d37866c286d11ae91f3e6428ffb0ffa1de4894880f0bfa0fec16987cf1bc22f428f6c6c51e61378602985cd0b9e35446d08dcf086a468421c900d18552f4621a86228f9f0fec1698c851ff61ff440787cf086a2f42642c80f086a0fec1698c8519ad329637195fa990b203c6428cb900a646744019129227a17f410182e90d8a32946f0519d8f9e2f426f0c6e11b1240fc6c04c859972014c40785fd07f644f46f0812905a6) (q (ReplayFast.packedGroup 6 0x15d432090892b2257ac24b860b0c2e333465a8c6919721734012846e81bf183433e40959b8a2f0c66681d51b8a0a241ec85ef010602545e182a700ee312424b80df08d20c3c6a88ac50d8a11545e38d54861f1b0c3e087352599037e0ea8dc505120f642f78bc301be3714144808309ea0c3c3dd4289812a37145e182a7092e1c7c2e687b71a7234540298289103a09fc6528d808f6f025424b82a71b8a2f0c38f86c320be1ffc6d8880f17b11c7e6bc8d451a4200a42eb846902520c4e6c283da812b37145e182a7092e02546be8dbd005217441898d251a9211be2fe812922890c4e04a81d50dc21b8c6e283cb08de373430a85c90bde373c1538d7d00522f0c6de849701063d546a48c5b0252013c03e872f20be34bc6958daf19020654189446f812a37145e18dbd03aa11bc69283d90bde373c3688daf00e61874837851523d911be04a8d7d1b8a2f0c6de85d1054e125c029881d1a9102562378dc517860f2c1538c49092e020c37081d51b3e17ac5ff937907b2185404a846b183e309c6088c0d0ba21c7a04ac1d51b8a17ac5e18095185635e2237cdc51892020c1af835503aa11bc6be8c330bd619a41ec8d39053e34541428aa688df22d46e28bc307960a9c62484970dc2075401487b71b7a17ac5ff937908de0f646a285f50c2a34846e08b3d850a321a3dbc2a7005201dc6e28bc3116a115424b85d1216e1edc82f8ffb0ffe2cf48d18c70967b37141538b3d1a4a17f4029820305d21abc1fd8f30967b37140ea83d90bde31fa45acc49092e020c562477ba0f63492153cc49012a0d7c1a682a717862f7c6838b3d04f2335c6ce88b50ef5335e33b8da8967b02545e186791b510a9e1538dc48ef7124462742a781060a9c59e877b17d62f6c6cf8c71177a17dc6c34c718796020c37186e103aa367c2f585c90bea18546c38c2698670f2c37186e103aa35f46c085eb0c2a17223bdc09503aa30cc63883cb18921b840ea877b19ae1b443658dcf1bb62ffc30c937899af0f2c371857506c215ac2b181d51b5e36d42f586c50d1636da638cc49092e020c1aa835b0882436466b8c71031a13d42358c8d16c632d4664c2ff19b531c60418cd11b3e301259ec2a70796312424b80830dc60d7c370835503aa36f46bc8be71b3e17ac60f83d90b9235142358d210c2a049c6e0829f050a2cf404f89e0854f0a9c6668cc101060d541ad8c7109ea332466bd0d9031a065c18c4cc998e233240ea83d90bde335a664c1d518e20f642f785710ac613ac2348c491a5a132c6644d2d81062b3a638c4690c820f2c62484970dc61b840ea867d0c2a17242f791371a5a31c43688d1c98e334b42b185710882064c63884f31d8d44de2fe86150b9a1b8c31187ff20be480c00095e10cad0a9e15383cb0dc61b840ea8be717de18542e485ef225b2fcc827c6c50da22fdc5e38be2854f1904a0941cb83963672144c0530cad072e01d8669092e020c1af856b06aa575ca0680a51a32313c15380630512277c0e580eb1499374e1428c309b8b02546624d858f725702643c12300a649ea63fcdcf0d8a2f1c7984c339afa17ac615cd852c1d2ffe37186df2ae522de33a8cde916b00ec09590ec916340c43884813891a360204ac09519811eee6c28d8887af42f47fd9603229d0256624849701061b8c37081d507ae02542f28c32812b0f5c4098033028e312424b80830ac615c43dd85ef09e622c4901904f012922c66e2846909a22b3a3ddc3d70bae204c01984970f7617ec31187ff20be480a3ddc3d70bae1904409803318920fdc24b80830dc60d7c370834d08d22b1445a83db08a21edc3dd803b101607e412991711b823d4413c88f324ce34821ebc3d70ef6204c0a383d727ae0fdc24b8083116218842268ac7099a13446da48b19026051c1eb93d718920fdc24b8083190e30ac2688ac7116e113c226846f11610f5e4098c49092e020c5ff83d71ba6321c61585db09a22b1c45b846f1b7a22c463f446f81061b8c37081d51b3e17ac2378c1e990f020c2358acf09a2373c64386731b89374e2fd8d8710262ffc1eb85fb092e4a4c61543d78dc21b7c1eb4bff9026051c62484970106158c2b884f317fe374c2a28543158a12745654dd3892e020c6e9912d0d5a2b242a7849d15b544b63568ad09ba735a46e98dc90ce612346eb4dd38dc2477c35c86131aeb12346e04d699b7a477c7984bff898e17ec89b4813902605645ff4c2b8106373c6cf8c2a98ff125c0418d691b3e2fac6a48055005245740949294986711a456288b508df18942e4402f805e11ba5ffc08310260b6c5ff846908d631fc6ba88b11b3e19e461948b18bca125c04186e30dc207546e788b10b92182c6c6c48d1b9922c645888b70896132c6d74d758106179416d84970dc61b8436f81d51ad2367c6e78beb1a92176c02a8029025201f4397905f07ba12346e6860b0b921a5c4604d69984619cc644c48d184d31fe235846905b60b4463f808305b6367c6b08d8d1b7931fe6098c2b0da6307a5ffc8131892020c5678bff032a312404186df15aa1a5c4098bff0106312424b8ac505b60fdc63f819308a1321e2468dd298ff35a404188b50dc61b841aa835b03aa17942e486110c1a0c5c6968ddb05ea2ac25ffc08318921b7c56a88b5092e2b141fb86e30dc215ac1aa835b0ae2075422685e505a2) (ReplayFast.packedGroup 6 0x119c05e88d10d2219043bf84b3096e05346e5958d24ae1d048e18197031e37cc3894bd18a622f144af89690a9625ac2c987ef0ea23fcc6a78d3f238a4c94233877f0992151c4b14bc5879212042be896b290e164a240c3cd07924fa42408641178702dca0e4b3d899613349f846ef879a0f241e7858109d6392c24086910c8202dc37743df89a20f7a47cc03723d51d9e2ec876691e7013c08f843500f922d602888b48e770154013873a916b009c03f48b18b161672400c6a126451f9e98c94be83e311ac0f8402f8bae00ba24bc4971e3a106c78747cf95921f1e3e38eb109fe3c623e3c4fd09f63ad23e2c7bb1d46132c75447bb899e1334784476f891e3a52398c4ed269213ba345c5d92bb516ae7c086cf1f71138e84480d71a19125e21884191e210f5e2bd859a85eb174c6c742898c1210740948d82839700d41ee40958092017c68992b080bf02541a6835b0396017c144913309c616aa144c3d705ea1af404a95eb07ae184c14486210d024a9418742f5812a57ac1eb86130c320bd4144856b0ae2149c35b84968b5336bc36b8d60892f125c6ad848d1ac9125e36b95f9091a36ca1ebc28905ea579c1448c0f05eb017c2b185710b51020e6ce8dd709f636ca02fc095254e17c40e590c500be020c68682f50cbe36ba17ac0950be24a9c144805f0106343437086df0d4a1b4432f8dce8513072c04a828908923332144c1cb18ee017c04a95eb0106343424b9089252e0a2417a865f1b310bd60ac834d0ad60d6c2b882e122660bd430685250cbe35a46b086cf1b5d0bd66af8dad05ea348430d86cf1b910bd68b9848d1b92184c6e04289812a4a5c84481cb0ae20b4c16881972325072e02f809503960a2416882f507ae1f1404a95eb0bea125c0418d991b2a31ec6cf860b0c22009460c8d3d1b3a2cf468c43d785ea020c04a85f105120b4416981cb00be57ac2fa8d0d04a60f2424b86e30dc20f5c6cc8da118f6367c2e7802518321f3c69e846f17a2346440088031ea21e4c8948d9d0562503c67d827f189e327c186939a87af075404a85f107b20a245e280952bd6185404182f503aa17c43e7856b0792158c371857506c21a2c14482d30396017c2fa8d0d04a60f4424b805307ae01f48948803287a188c21c85cf223623e46a842f585120b4c0e58bdf17e62f0c8278be68513072c04a95eb0be20f2404186e30aea0d842b583550ac60d6c0ea828917be2f5c1ec868b0c2a2f3c18b8bf705ea1dba144c1cb012a57ac14486110c3a1f1a144c7cf0396020c04a8d0d04a657ac14487c51b2a34f468c860b00a623e46ce42898f9e072c02f80952bd617d424b80830e62367c1448c191a7a356c68c8023190e1b341428da50c263672144c6210f9e0254af585f50106343412985f10792125c371857506c215ac2b181d50d1618543dd82890fce34d46b28b3d1a211f9eaf480530d9a355447c8dd68e63020c04a8d0d04a657ac6cc8d491a4a185402988f91b99072e04a95eb0396186c37183c90dc217c47a886110e6235d42468dd70d9a3592398c09505a6072caf58611199a0254af581cb0c361b8c1e486e10be23d4424690e48c0f12346a641cb812a57ac0e587310f9e017c04187e70c16184c6de8d211b92367c14486068fcf0a9c3e7805f012a57ac041848d1b9a37046cf860d1912375c01186068e632f9c305880e8397072c407862107ee0254af5861f00be020c24b8055054e1cc43e7807d004632246cf8d8c8f9f017c0418129024a35246cf8c108e631cb4ae29142854f123469441cb812a57ac30981cb054e343c69887cf0d9a3442153c0952bd6184c02f83d71972125c09482a72b810f5e3108083004a0a246cf8f3119021b341688d60854f0254af586130106343412984970e5a1cc47fd90bd0f26453c87082b506461ac48698d6a8513008cb0582d10f75072e04a95eb0c262fdc3668bd705a6374202fc0952bd6190414481cb00be0a9c5ef8095092e57ac14481cb00be2f9c2e685f507ee1f9c5e788b10c26188c5fb83d70ff91f9e0e580950c8217c41e486e30dc23d4433e405f8396020c04a8d0d0c820d7c1a682792bd6125c4798bd90c2e22d402f8c4f1b2a34f468c85cd2bb1017e5ec8083012a3434320835f069a09e445a95eb0c26185c0e585f5092e123c6218c6518ae017c2e686230fce1ff461b8ffb217a06348a395dc97b319040e5867c916b025402483c906b615c40ea88b491e7020c04a8d0d087a549c06b9088916b018409580ab1eb6424c13e923f0289072e04180951a1a19041af834d04f20a24af58bc30c1622c42248d0301ae548c0e5848f091a317a458cbdf101f12345f7430f8ad6158caff42898c820a2418747bb983e30bc3668c12861f0254af5830f01060254686835f069a09e4af584970f76182c30886252112035c1af8355053e26f455281290cd635323ddc083012a34341af834d04f202dc03b95eb092e1b7c229867d0cde2a94566837103621ede88792ec8a33014c28c471f85a2464a144c0952bd61c7c30b8289088a19042fa80831a1a125c2ba856b06aa158c33787b70a9e4a9c24280d721ba043c47985cd0c461ff47fd95de8f6f025414484450c820d5436f88b10d051c7e04a8289088a190433e42898c820254af58289061f2f0c153c6150cf90a261448cd5091a3312144c095252e)))) (q (q (ReplayFast.packedGroup 6 0x224c338895f1b3f040c6614893921a224c4afc49d0942257a449cd8d121a19a46ce889307263dc2449c49d1125367629884b69b1b2434433c4a5093a219a632c34f20612f56afa82dc933b097c5ea490d879a0f2426d890d08fe120c632925513393616073946a933b319405b855d0cd217042dd899d0ce2303e0818c0e98cb119c632490d8ce6197c26d8d8508ce19a4471836d07960f24250896f089a14c42c993d51ee21fbc43d83910ea224340d88103016e04ca6c2c6730cea136c33483cb0792119c45283931ee214c4adf915312dd26764ce939708ce20cc4718d838ea256826bcc46b08d2396a465c8cb1a8e24e26b5c38307552476357891c9ad3017c13a4d6186da09840d84d5f80be0d7c1a682749ab70dac8524d3d9a7a25226a2c467121934f61fc89309a5b428c1d44cd781923982661c09f0269255e233895698cb129443d499d88ce22924c4c49d127125ee02f923292d70e740b79282929f0f2c2c6817127c655e245ec37d20c121d60d787510f5621aa00ec875133a007426dc58518c900764ce801d131212be0ac84f2803b12bc661894f06d2003400e801b002a25ec0d787510f561d4c3eb874f1fce335c29888bd12d60f4c26d83872b664dc245ec4811179335e5e884b712d532fe353928298ff1f1475349938cba36fa491c70b0df1227e1b98c7e90830bfc7c1475f86f60b82279c3c9079e1a842c184f2895f21d4661894f197e14c40a38d2d1a7a06640ae8cd712d615342a98993131212cc2578323124605bc44f83850d5a1d7a257ccbf1986253c43a8d2d028e34f40cc8cd712d615344c98553131212cc08a884107960efc1e48eed1dde37ec019805500f61cbc82f836902921c542578ef317f631d405e920e895f0f2c77783c91dda12bc2468ef50ce63bda66bcd3d07960f242078cd70646248c15d81770aae332c4ce4d3d813a22f2696c3371179346620b8e0299af37ec77684171ddd330e4ce870b25d222f265fcbd112d612dc43a4ca58b1a544264fc09f034532261e483cf0b0613b2640cc6b1add31fe15d832705c124a697789288def0df432e86f6931f119c4c74c7785ca065416f4c65879a0f249dd48ffa67e1c1433588fe918331dc632862f0b421c2423388c098f7119c45289990d5a3cd4248931498ef2f442d0870918bd31262bf86df079a0f3c6244c718afe317a624c1a5189131962d0870922a63192634d2ed206e3182632cbd118bf119c4b74c5b8f8e3aca61bc5890a4d30be7b38f3d04c639a2615c35104e52f46615841907922f441e58efe933b119c4ce4c2b87960f2461b95c7185e19dc2468c2a989f15fc2c485989893162c2bc4c43873e4f6a61bc3cb1e1d30ce12e8e78985f106c2088f9c985710447d04c1387920f3ca694c119e023c3c20b8e00981f0e7c0e44bff8b162fde447848f091a51aa59ec3cb167a2ffc5fb841119852ffe1e590cc97ef2ffc59e83cd079e2f442ca85970af12f461e58bf6967b0f2c1e48cc11e1a3bfc65f8419167a3c02233c467081e16ec2d98c0f17a218c25fbc42508223c3a5e8c467181e2ffc1e583c90cee19e4608842917a210447898dff1dbe3c542eb82311d8a00d412f8bf72bb530461e583c91dfe12347834c0f87960f246078eff08363c0a607c411084e3c425ffc3cb07923c342088f1a97ef44bc8b84bc5884a106470e498785760de49af497da086351a4bac32b2acd205e0e881d30ef91bbe7f392ec896f0f2c1e4809f089d12061e583c92295119e23388170dde25d425b897d090112de4ba84b7079225f44c3898919823c3465f8b3d8b2e165480a4987896e25d42a6854f17e620cc4c985bb079617141e486b90d5a42a42468f9892fb1b942d985c5098e1a941e486971e1125d625b853112ea2fcc85f4975896e25d43f7898692eb12dc1e487511fe634fc99280b70c82120c9828974902f119c25b8bd1102e25f424089870fde3fcc99283c90ea234fc05b8641090625d62a98974930f14c42c9497d896e153c4c38974890326244be85810901205e2338bc50fde205c37784b70a9a1a5c25b853107960f242c98bf71326114431086ad0db11bbe2aa84b787960f2422786ef013e12da435c387075112de2e286e50b6612dc3528987079221ac59e88670d2e2f447844b3d896e21ac2e286e50b661a941b883c90d2e4c1c41583af1a7e049c7b08b3d1edd21ae006801b130e03741e4886b12ea03045e88e548ddf0f241e586ef089e2fde04f8874930f15f42404875817221d2468c46d1e091bbe1e486ef0fde1d447f988d117e634fc8e29325016e1904241869712e91eee29c89868ddf164c1e483cb089e1bbc29e809f0f752fce1b887511fe62f664838d3e8ddf1bbc1e583c9089e129424e809f10cd23463a88ff3200e353a3ddc4a510d5119e3dd896b08ce23444b186ef093a257a5e8c46b08d25072468c7bb12d6119c1e488d11e0242fc5e2c7511fe6353c26891c491a31eec29e896a8f77119c25b89630d2e119c25b89630dca16cc2e283c9238a20ac1d78d4f0d4a1eec79044b787920f3c2bd84b709da20fe348814727e112de1e483cf2b75119e5e8846712c613dc37285bb0b66171435286b90d2e1ab479c44678aa22f442988bc512be20fc1e583bf003a0054006801b12d6164c3f787511fe6353c69f8d47238a4c940a3802b016e) (q (ReplayFast.packedGroup 6 0x34e464a8d51039e180c3198469006a0f0417f868516e61e8c34b95b68623017c68a8d7d17b633b46c082a784be1462041ccdf198a020c18886770cf2065c02f835f069a09d41aa829f101e107455282a7152d0c460068cc500be1b8c1af86e1069a0d5411986770cf2189c315829f04ea1724407841d119e23c4153c66b10263532041ccdf0cee337c1888cc5054e08cc1af8355053e00342b8856b0a4a1b8c37086270c5630ec2e4896511e219ac04142a78ae215ac292805f06be0d341aa86770cf20a7c13a8607054e10344098285154a0fe4554481380be340412f8dcc881b2a5c1fc8a9a865b0a1412f8a90862315ac2b881fd110a0c442938cc5001a221427b81fd05d2183437186e1081a204c119832d18a61b042f185430b92002c1f94813a4fe19dc2088812881b103465a48858dc2220630686b890d704641e5483d80be1b841a686df06b617845ea4211801a0e6c12282bb0526402c0d4834b0422007ca8794908bd70d5c1a482dc895f495c68643cb84ba2fa21dfc00d019e550a03cc00d0bd6369a00ec00d17da01e200ac33d075100361e5801d002a00342988bd10a7a22044b143b9828e3f62006c86b0d4e0ee400683cb003a0e1c83a815d002a1abc1df8557094224521dfc4af077200341e5801d29de0e1c83a85930fde1d4402b8f7109ee0efc1b48fd90362429409c802b01520a1c0b2883d2301220625780150a8e05645e88c8918bd21ae0068387079631f400e45c5a5da3fa485543b9895e00540068387079600741dc888f17a2151c44b95d318fa1fb435388851fce05dc97688810aaf0cac92e44af802a0f2c00e83b9001a171444785412b6a2f4445284af0aad171600683cb003a17149b888390f4e21ac2c983cb0a720072435c3cb003a003400a838712d2150463e45c58d5a0f2c00e800d002a25a42a095b5133224741c3859329de41d43f680e702ba3f9c47f839b10d5006e190948c802b00341c383cb003a226c00a8d9d18fa1714a7780e71b19005600d80150772224a44dc3b9002a006c49c889382163632442c3b90d5e22122e2c3b90d5a226a2ddcfd90f7613ce0a3922488cf140c78743cf855e50b21e5c5bb0b8a23042a586b911960ee444983cb167a223c4b486ad262a2fdc2488fbc87730ee41e7801d0aa223021e7c00d08ce0f3c2c987ed1fce13cc494884d26e224c61ce816f064232fa279c00d079e0ee42c987ef0ea23f640a384f291df164c445c7ed10bb3f9c9b943cf8a622f441dc84670a720f3c3508c12879f0f2c1e78999194a317a26dc729096f0da48a443cd873a05bc1959282877312dc00e894f07720e740b7801d077200341e685bb0b8a1ae4426832125050ee60068387079a0ee225bc8cb08ce312459e896e801b00341e583cf11de12dc6528949119600742dd85c50d721ab44c48da909b61c4225bc00d111623bc42e89310fda3f9c67284b70a9a1ab44a4493191de217449889398a9a12da498c8ef119600344a495ad003923be006893117a214c449c801d0a9615444a489410d5a12cc477888b19ca20d482b8d3d0a0923be006893117a224e400e854b12921ab42dd85c50d72217444983cb25d623bc69e866b1f7924e600684a11261243608193de91c70aec74f48cb8aaa230242ec8cb10ba0072465c00d1182155459e893090bb232c006885d001a12ac26d893891ab1a5c41748cb801a255a43dc3871ab521ae3fa87290fde1d443f68fe7112641cc2dd85c50d72003426d88cb05464dc41ab891d06320c843dd48678cd63dc242ac58d181d21362c987f50e521eee1b4886a8b83039c2e04481872a1202390c397209116ce29e93e4801b00341ba88930b7648442d98397048a4e848bb45b3a88200342d9837524221c8400a801b0226224c749866b1a891c8600a85bb20ee039c4498d450b833b5477345b3801a224c32e870b0cfd12061939282879b14f43dd43c982160a821dcc91d18f900362d983cb001a17141e483b90b820f3404f844f0aa656bc24086a503f20dcc6328c76879b215400e83c9077250dc2418641079a170485695af0e420ee4ad7846711c51c864c7853d27aa1c822e0c5c110aa128400e4721909a1c8443d45c1877256bc62f43b990aa00744af8855003a219c1dc85c10896243409b45c1912617042d986810cfa1c2c33343b990aa0074006801b11aa0ddc433870b01c604cc00a801b25f20ee41cc811291ab17042d9866707920f2c227844d1a0e215400e889310ce36746d8849d11aa36d42468f6504be3d026dacf6d04be3d1a6d8c89307963f242468fac9ad3017c67a8ced09963412390c36f0e421bb242ac70f10a931ee1af8d6890ab230400a801b10aa31ec99994ab02260eec0cb813498f731ec2bf85b3112615f42e08db090ab31ec2be801b001a03742bf8db50b7600542e2801b06ea4ccc1dc810d072a42bc35d88550d5e36a26dac8930b8216cc6d8c6670cfd31ee2cf858918f637d42dd85c50d72247479d4da991260f2c7e8848d1f7d36366c6889307963a2c2488f149b4303ac7464d8d9126123c2468e9298f7224c2dd85c50b3e16242c586b918f531c681b90a697ff49cc099489391260074460855517fe1c2459e8c5e97ff224c00e8c71118215542cf83cb167a2ffc78d4c719182155459e8c70921b003400d80e2912724342e085bb1b1a) (ReplayFast.packedGroup 6 0x1464864856b8a320c3c310808300be08f436f8acd19be03e41a6835507661b0455c83870aa2152c5638ac92912318228cc08301f2017c1a6835b03260b7210bc03d07dd07369048319042d03e607c830f01060734370856b0ae220a465541cda0f603e61878519039a0c3c041805f0a32337c1a6835b0fca569402f80f90dae2f8c6a08cf51a3a174c10240f980be35746748d3517ae34446ac85fd00a603e40fe8d650cea16a228cc30f2b920d54041805f061e188411b835b0a32061418a8aaf191a32d41798cbc8a33020c275c05f069a0d6c16e440da5c2149a1ecc00d2a6646f2187cccd0106337c02f834d06aa0d6c1d982df107a0c3a188c6110456486a15acd530f7235b2153c0532b85080e37086df0bda32b20e6c4351bc1020e0418cb8824f32846c8408399be15ac1aa85630106065c2cd90310d81020e0e683110106337c02f8127054e0ad41ec8cf9179633c421a8a970cfa08e42478203187d0f6602f83d921922a5c11c840d0ffe421c3a3802717be12343028bee899717ec95d440d85ea4aec3558c591b490f666de8be71b2a04a42ec832d883a1cea15ac2a706221b8c36f85e9201a199c33a82b51aea365215ac00d056a017c37090c9119e2a5c32582390bea082c95d8ae50ffe19ac84392a9184d0ad602f832c854f017c153900d0cea0ad4196ccf1091a340215ac25d183e2ef46108c18854f017c15a8129054e33f46de8c8f1b310a9e15a812900be097c67c8cf1086a173460a8d8e84071b8c30b82990ce1049e0e6808319be017c1538127056a080c67c825f1b790ad602f8bcb04be2faa101ccdf01060734153812700be10d41018cfd0ba6009c237877a840710d402f85cd04be41ec67195d90cfa459c61f4127854e049c8b3867c824f049c18882a7040641ec5e0805f06be0d5411c829d17c22f3a101c4350252273c33e91670269049e09382a700be1b8c67c8dbd17ce1764094802721721da43b6880b0f2644a415a82b1074209fc101846522e257ec6e0420380860c441f78203258e315a101c05f19f2009c094804f050601f4690843319fe36b42a186c0824f0a9c18885750ac6121410181271b7a2f9c60f846d025227445f8867c824f0a9c10185630aea1214188805f065a2fac5de846d024e2a6446985ed07b208e2196c43502520cb2093c203024e0cb421a912c8407017c206820319f9103612f825d18450cb633e8bf1139d0a9e188805f0dc61b8436f85e9201a199c33a956904720cb41af8355053e0a9c02f8bcf19c634a494d8c0c854f017c2fe840d054e2f2c6808c09086a0a140118c86854f174c12e82a71779103654b8a91086a0a145f7432d80be33e45f38c1f1b823484094825d0ee10c4602f835f069a09cc8068c7a839b020c66681cd19be330433a8cd50f2a017c65842a7886a0816013846e839b33042b1857508fe020c02f81cd040a17cc153800d0622017c37186e108d2109c0fe895b0cfa34142e486130d8a3422188c00d00be0d7c1a682750dc61b8467c825f08d22c1c46984110cfa207c2e442a7801a158c2ba847f00be0d7c1a682750dc61b842fa85c9054e33e412f846911a50a9e213846912b5081604181cd0ac615d423f805f06be0d3413a82a7040a17e42fe842708d22c1c12f8d0918b2338a153c69100be0d7c1a6827501060c842b5835519f2097c2348b070822109433e86dd1b2a19a48b3881503923f9c9cb8a3e840b109c2eb81fd08d2017c934803305aa31b20fec5d7006a097ca0241cd80be33f46de80350bbe109c0e685f90bfa3cc462c8d24839b2f3488f4083801a337c02f86e306be1b841a6808303ae18441148c590b9219e489285cb0bc619dc13a81cd03fa334402f8cb104be2a5a0fec20503fa314c83d8d70840b104421481fd20f62f7a0fec19103f9080e1308c0883fb017c1ad834d05c9073602f8ce71a9a352469c8d511aaa073401a863308d20f042ff86850f461efc73383df085231cc0c88bd28107337c04186770c1e15d42b18571040a07f48b08679224a13ac23f82031a82352469c8d5108d210942658b9c840745848c8835f06aa0a7c02f834d04ea0c4410182a7084a10a45f142a7952e0a9c12f87fb1a490a9e2b8856309d6017c6718d69050a2cfa101c05f06be0d3413a8bef1b66204c2198a9683fb081402f835f069a0d541198679053e09d40fe820317de36cc4098433119e0cb2101c05f040633d468e8be3054e36ba101c05f04062f3c5e58beb050a097c461832c8407017c21981290406349467e82ff850a180c02992792b85080e196805f119e23c412f828519c507f6119805f1a82343c6738d4d17a6352430180530866009c31985d924fa311c036883103fa46546aa83290d5e073c10189130ee61aa43fb41fd80be339c01380530ad615c429481fd05d24f0c03f420586be0d545e38205053e32e41ad835522420c7c65a840d05fe336a206d12119190bfe66a828505fe2394196c62b293908165e3835b06aa448418f860f00be0d7c1a691610cf24494318917704ea172c206832d1a02338c67e8d09192233b468282850c0618cc02d83c104090cb62b1857508fe0d6c1aa831f065a34c46928d1504be11a43578af0865b14646648ca9065a329a28ccaa115260a14409440d8ac615d423f835b06aa0c7c02f86df1a1e35246738d4d1aaa))) (q (ReplayFast.packedGroup 6 0x1d440d781471782235c4be832512e12f464058337117e045c40583210656407c441c37f27b6220a405c11706d2075c49283452ace4f6c4418bd310162f44450480b97a6075c08b8925068a559c9ed888303aa202a5e9c117124a0d149ed83791572075c49283452ace0de42a585890b7a16d400585c703aa006435d93a9222a157c2be86a50a52038c1718185026d202e1b483ab10163d725e8c3ab0f5221fc99048d3817e03044694bcf83b2076c6698cd506c52f36a62875c9797229c5e3c37913292f060ed81d523092506194894090171a443d5880b05c52ae69f79548932b076c0ea881f85be20fc16e42598f521eac3cf875104b2568208bc1170b8e16f435c81d703b6207c1908317068a24960ed81d51571207e1c38925103e2652492c38706d207543c4880f0d22051c19582e292330e1c40f41178b8e16f435c8387022e1eec3d48fe71781045e1c381d50646249448c86ad267e56f408b8833118a1d44765825d1a7d2f162bd855121dd2f0699f92ef12312ef62be90ee967b1ea47f68fe713112ae616e8159263d2a862a485a09523258c72d81e392be078c726499984ba364a3c4c789075109460b08250931f0da40964989a1f651c49cb412d8752564c3d480b71fda04b40dd4883870a0e04441496f828e3fd23dfc1d703b20e7c3df479d866a07543ce834503b60b7416f85b50b8e4e0c0ac86a492d319ac07b938c92cb15049f2479d9fc61e7243fc6af12491e763ce92a5115a171c2de86bb0d5e336a3cec37310fe1e740ec81db06c60754657825f196d21fe7f08339114d1efe081829c8f3b021c1b9902c8eef042c857476583b2076c1ba95752ada0d8a289c66506fa55d2274c10b2a4913961ba800b03b2075400c8c412ae903e607c8c10864b15f4993431d813a54ca08bd371298a20ca088c15d265d04260eb81db03aa144c08486910222045c18a81ff830a0b8a0f1c25f1ca1045e08486910a260754ac2411183c6144ca9941098222045c1ca839d0736045408481d70016006406d8e4f1c8a21fc728411792ca144c08881150b6a075c00581d90b8e076c0ea801905d20c5c18a80db180a39347278c032366131c0ff84e509c2391c72a8e490bbe045c3b2876d1ff61efc8a783dd1cae103c8ca41ff82220454005801912ca036c60181d90b8e16d460282e903c6144c0ed81d7062e0c548d98e531c9e07547268e5909d2391c0bb8fd503460c7472b914f0ee61ddc843879d1ace07fc19244e9898e13a472a8185006a177c6f1842d2a6a45724b2c111022a002c00c80db1cb921feaa4828311d5144e19881e3914e04440ec81db03c630146018513115e0e541b983628a2704440f181ff855e39420f1c1150016006406d4111817e229c1948111022a078c46181ff073a21fc08480e91d0d07fe0eb81111da2075476188a703b60ba418b831503fe1d948438ffb0ffe453c7779195081e18bc95e8ef283ff00b40ef41e383aa044476181d71da2229c0ed82e904fe0e6c663831703fe1dcc84381e30a263bd20ffd14f03fe3bbc2fe8125232a3bcc2218dfa8a27075c0ec94b10ce60a7a088c0bf064204540eb81db18de21fc2898317072a0e6c46488c3021255240884513817e0c842de85c70d721a9c0eb81db18de21fc0bb90ff0a26230a4b1c95f1d920974772495f84c60984760495b868a0c524abc16f0d720c7a0f4c09703d208d24a7c6a124a5252630791a69283081c84b49398d5e27d2494c49d1355247605c8a0a922b02e44e248ff854651b408348f1801e001c06e48e587324e72128c53504a1233e60b81b89053003c003882891970aec19582e091830304ac948a587f24bda44dcefb1de21b2c779489787060aa480e4893870a0ab495a93348c9f0e7c7c24119870a0da4419883910761d443b08729036243ec08c83aa849b0934327488f873e040c0e148859fde42aa43ac2a9104520f61e984709053162c13e80ff038920962f09066903f4cfc37fcfdb0f75122e245848d0efe20cc37f481586d64d441d5481386d2516203cc24520e60a74815807904e5203e1b488749017051c3a88d4e8ff705743fbcfed1fad1fce3a88ff3201d1f961c38c7c8f73009c094841d18591e8e04c808d003d0c4e014842906251e56055803f00191dee2168080890f0b8c68684868d330abc8b793ce8ccf091464c904880b3016489e4307860e18e434c86668397177c26681ca8ee3013c3f9473b80da101a36ed13521b64b42362ce95023e381a176c13f05da1cfc3a581648d5720cc41c87510ec206ec342cd4f104a34fa31dc16902e60efa231c63b015e118a006c00d1fed192e00695aa8c930034a8d4633801a50aa303c00d24711816006923e82ff00340bf427d801a09f2083c00d020d17fe00692368bf300348f345cb801a49b22e4c00d18cd16a60068ca2860f00341834575801a4de22b8c00d1b75055e00681568ad700343244519801a192a1fdc00d27cd0d6e006935c86ab0034873434d801a172200fc00d003d0c3e2148e668407019c8df4127808a48d207cc4331789020e66f8083061e03e428c856b024e44c4093835506b60c541fd834d040615c42138d888ae3109c101913e869b049c1aa835b062a0fecaf2412786b60d348648621024e44cc37083550766063436083152bca1aec35e85ad222a431228cc30f20f6) (q (ReplayFast.packedGroup 6 0x2261028f19054e381c17f8f0b180e3cac1898e9511523cd41428089022a04ac1e58e5e81130bfc78582a71c0e081478c83131d2a22a479a8c071e5600f421e806703ba07ec0448be108623c8a189c2a71c0e081478c82ff1e16301c795843d050644d443581210eea397c3c9900d0562097c79842ff85fe3a541538e07040a3c641898f3522ce103c22181f11e56397c2fe90d086270bfc74a82a71c0e081478c8603062607c472f812b21a23cac2218be28627081478c82a71c0e019c2078427210a3caa17fc2a71c0e081478c80670912417479542a7854e3c2c21486091e560a9c78585df02520bfc1898be79e6a11a45f34609854e3c2c2ef8027085e11ba153c02700a6081478c82a71e56174c2fe8609227a44d479a8e9522ce103c2374609804e1dcc7fd908717ee4aa4345840f1cbe403479842a7804e014c1028f1908760a9c3048e9505061dc4397872d210e3fec34582011e62169480692651cbd18261028f1922ce0bfc79a42a7840a3c6421d85e30c1e014c1538e9522ce3cd40948433227a3c8c3bc8d272b1644a47558cfb1d690a9e15384331e450a9e08e82051e3210ec2f1860f004e349cac58eab1d6a33ec3978d57210e2fa479a4205854e081420e8e06840b0a9c10284111e15081610285e3054e103c01e83f3098e1064791818d2266453475a8f391d5600c409c876a854f0a9c3048e0698033cc45fec6731e690a9e0138205091a04a479a82a70e5e421c5f442059e56174c5fe8c01040a381a600c60917fb106c7954bf78ba61ff43114bf19ff6499c89a8e948c1318242478e9517de3cac2e98d8f01361ff49338e5e97df12345f6cf350cee3cea5f4c68b17cf19cc7984be3a3222f9c0c68f23030a2f8a5f3cf1917ce08cc0cb8f230f9f14ac3e74be79d6a07ec77d831b0fc60bcc3b989ed20be127c69d4be3a4823aaa5f0c06703ba07ec603843d1e5602942e9881d046e062c02d8eb485ff04a417f4bdf8bee04a421a8bfc80b3088c1378ee91dae449c02c8e9497bb1b4c77d4bdb8dae3c8a5ebc6d71df50ad615a8c011cbe1e547554bd5800e101a5e9c32f0d791c7e169871e97a3069c1ad834a8e031c046bd4bcf8a96064c90b86b880f30e6c122829d04261b7c1be807906b6069ca47407986fa1b7c1cd824506960b0c03c4bcb86d242924a7c3690cc922de2a3894e84a30e2c128412780be049a1efc03307bd18b631688b69783017c9584b3d80be4a424cdc05f1b15260602f923490030dec400435f86a20d7a23bc05f249d118e23b84628ca7194c82645a983ea16a23c6c7b10f1924d60fd9222921305549e248f5aa5e5622469c34f2b012326191946481870dbc06148b7866e4922441c02d25910b1602f82c48b970cdc9fc435f86be172a427c39519151c06a4687a88ccb34b42c944e586fa199498d43658e1e52aa13dc37d04f509c606b9450835b23241b2827106ea55d432e81d903aa0dd413980b72aea19040d6941d121106b61ba95750c8207640ea8273016e50740ec81d506ea09cc05b84e50e0206b40a38883066622fa380c74f1fce07640ea837504e6035c4c09575093a266c38788b711a60dfc1ca887f0e011c861ba8273016e55d4320941c84e323240ec81d51fbe0d94464872104e20d141bf81d903aa09cc05b86410cba213c49a88f5121124d6156887711eb0dac376882d0e520ea41908924909f564ca0e8321063a22fa138c641010e07640ed81d51326213c1388909283a02dc80c427183b607643208087132622dc49a88bf04e24efa427c64103b6076404389930cbe213c156893510ed213e0ed81d9010e264c42788f493271b7ca654935870619046d58321178d213e484884f11430304a0e47218c82232439080b70cba228245bc641010e40b40eb8cb519be0a1433a8bce914350744a94721919207640ea827306f223221b2c8c911421c844c981d903aa3f7c42c81d903aa190432f893506ca402413943658026254c1b294b30dd91c8646481d70e422f4445b8d5e93271efc443899312a6075c0ea94c510661d744c4499383aa0372450c8c903aa264c3df80dd070e2284190831d179622fa450c36903aa0ea43d594c5117e228404e812c932707640ea89930cbe3f7a4c9c1d503b2402480c48c99192229a481cb3d1af5237e0eb81d9053e0a743348d849193232419b88de850f43ec143939691bf16f42e3831d1096042435d9439118923263ce88c906420c8c4628109063a212a469c1d71db20a1477548c3805a2f7485c47778aaa43ba3b2c5c11781170e2ef831286ef1d943ce427b8cba55d2009c77706ee004c0ea80dd094a0454005801901b6252c46f82af289103761be899280270454005801901ba1ddc00984a501da240a009c27b022a004c00c85c311a6043472245c384f604542e185bd0026075400c865b021a3a447408e4504c619c485888c284f707640ea837d0cba09ea5e8c3970ec92f067418e93050a3a124c5c369280d22b619188ac92e3152ca3147778e1225c42bf8115002600642cf858b0eed0dde4b881d903aa0ddc139879c92e30454289c00b0032037606d851301b925be2bf90ee91af2f1c4ca83731191220e0ed81d506f20b72405d473096d16d6348896e822f045c88a811710160cac44183210a960da42da85c70d4a2f444c58dab0752564c32087ab016e) (ReplayFast.packedGroup 6 0x8e0c98f2300063c2c11783f7082614ac56440038046381c04d8f2b000645ec76b40039dd201c4001809b1e56453479180231c0e032c0c287c70a563ad40448ecb05a224d477d40cb81363cac0118e0704620d7204dc2ff1d96008c7038205088e3c8c20780711e3217ec00180cb0ffa42f48d6848f1d6a3a541428ed703ae1e54774809b1cbd032e17f8ecb04d601c60118e07180e10f41028f2a80470a9c79583cb1d6a008c78c80712121008e00182a71e560cb476582d11df6336402383cb1d6a266c76b8053039e050c8a68f2303aa051c66d83c30842047474a80690f2a003472f80a70166008c95f871729424b6c397872d09ee13e439b8ffb229e0ba417882eb03061c6c0e09103254e119409280cb06da09041a1411d865a3b2c1538f2b19b2000c02383cb1d6a266c76b914d1e46108477487f1023a4b143bc43cb80060a9c795914d065a3b2c168807702ba0682196c2a71e560cb478c928b037d0cb600182a71e564534791842100aa009c1968eb500fe1cbc3969087217a46b43008f3517d23ba2196c2851dae075c00182a71e564534791832d08ca009c03b8047028601bc00f8d97014e1cbc39b876f03ae1e547748e5f1bce4a32196c003054e3cac8a68f23008e49c478c8c0b1e72177401392b31b2d0a9e19682a71e323084774435d850a3b2a196cecb05ff000c1688efb0da60b6c79c42a7840a10e479180030dae1b4477d82d51e71081600191d11e721b4c77d800323a23ce40ca81df8da23c8a0dfc2851dad02060c88e068007000c774404fa0f63b5a001c2051e32000c795841b00063cac0df81df22663ce42e782051e3217ec31180811d9617c40df81df218a131c223804f1d2a01840248eab0ffe1d0c15380a5031a04ac75a8e5f027200ac0a642a780063cac0df81df22663ce40408ecb045a2f720efc0031e563c8c0408ecb03be0b4c14441df83be3caa144c6d11e7108160df80811d9617c40278e9500063cac21e852d211208148e78f2309761c7c5eb42058be2081429641bf80063cac7558e07004a06fc1448f19086a381c76b80531e5611bc09485cd00fa3cc43968ffb1ba630c479a827f0c2a0cb2144ce07037e3b5c0018f2b1d560094211848d08de3cd42e682ff1e6106fe0018f2b1d5600941448f31037e3c640948804837f000c795835d1e6a17dc1448f310b9a013c74a861d054e188c4019129037d0d761448f3100063cac0408ecb009e3a547558f5504423bec1ae8f1922ce10e45ed435d884617ec5f28c9a85130a24183cf3505ff19d479d428980063cac0408ecb19b217dc1449129100610d424686231e32173c5e08f3904423bec36b96011e450a260018f2b037f10d49664081809e3a540018f2b1d5600c404485d31dae020470382ff1e6217a40df87ff210e4aa43a3835d1cbe094c79c847d21ae0c1c5ef8f34837f381c7958289037e3c62144c0891dae3cac30e82a70512187414c832d8c7219c217fce0701123b5c795803103ba1a2c3b6908722521ffc0df8f190c3a0a9c95d88b50bee3ad479a8f5518524b0a153c40f05cd06fe21184ca8103022476b8f2b0102421c3ff81bf04d70bd478c41bf80d6491a040d2a90e8e1a2c72f82531e6211f4893404f8102013c703843d0099013e040840f037e3b2c0448ed700063cac7558031009e04743b892c104d61cbc8948e5f1e62421c40185e908fa435c3a3835d04a63ce418382899e6a17dc95d426b80063cac0df8ecb1d5600c4345876d2252022476b877119f6323c21b8eb51e32347c7914081837e3b2c0448080845f41ec78c41bf9d5606fc012822e837f06fc117ce07009a000c79585f1009214b421e9089045e3bec1358bdb087a44c2135cefb00063cac3698f3922660672117c067045a062c0fc952702a60d54166931c837f000c7958cd90dba3b5c0df848f1e322f0421c822103bf2f5c79141bf8dba020676b907b009b123c78c40039d56000c74a8ee9009a3c6421d8c071c0e009408e928b1dae02247659091252e01c42638eb5027233ec3978743029901363b780039d56000c034806100da01ac75a8e071e323b5c1428ecb1dd2009409c804d0e663c8c2229297098e0a2477d822f24fe182c79a814d0e8a44f2001ceab19b2000c7658b3d1dae3ba404082311c0e00940948d5717d902060408f2321223c6417f860b24fd02068488f191dd2000c76580811c0e336459e8ed71d560094029853119b61ccc96d84211d6a13dc03f872d1ff6504479a805300fe1cb47fd914f05d234dc13f9189038206fc339804903be08bc0d141df9ff634dc13f924d06f2077c91090dd2979077e1bc813701f609ac30340818462301c78c848d22be3cd2001ceab050a3b5c77480310bc60204791844522f6381c094927504520a9c27083ed07e611940218e5f04ba077c3b4876d0e72000a153ceab1c0e3ce46dc80550332448478c40819d560a1476b80811dd20a9c1968e07045600f4052432d8a6201dc0948433137a08a40d142a79d563ba401882a681033ba40188081054f103c224843b1c0e3c6402a848d0ece3002040c2a71e463ba40408e070456301c7aa83139e320bfe2468f34810304540188077086604dc040900d0e5e3cc4843868a854f0454774844522f6381c09b900d25163cc478c85d904be0cb2142c0891dd1081621e85470e75)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cac0018f0b19b2019401a85f50bf63c642208f2300a6013c7988469133a3b2c111897b0bde0a22027c0231e5600d42fb8306806b00d402680031e16008c79585d124d211942348d871e62397c02784411e32123c74a90d1224e09bc765404f80063c2c0118f2b006a174431187ff20be421c79186d11e7201ec0f28eca806b008c79580031e1600cc01a8eab1d960b6c79c8bdd05a63ce402680231e56336466d82cd043a3cd42468f190882077a026cf3b009a381c0018f0b00463cac014804f20be2fec2358e5f24063cc423285d100aa3cd42fb8623100644a44798e95015601647658041177d016684380031e16008c79585d103c901560018f0b009a381c014804f20be008c79592030cea3cc2027cee90ffe1cbc0018f0b009a381c01480231e5617448d287711e6a3a548b38d8f1e3101360018f0b00463cac2e8804f1e3201343ff8d8e809b000c7858055009a3b5c02c81931d5600cc0118f2b0ba2202482f908707ba34ac2638f3900ca000c78580231e56174466c90b31d963cec01d85ef03f225ec12986170b723cd437286f10c8a3cc202cc04d1dae013c78c8ee900463cac2fd80031e16088c76581fd1e62089c77d86d31e723cec37880590ffe0bd202cd05f210e34ec5fa8c4b08ca131c129913a80ab008c795804d1dae3c8c02a822717ad015679180231e56013c3e7818b17ad014e0118f2b00063c2c01b80390076397c7558ecb099a2662027c04f009b3ba40268f1900463cac2fe80031e1617446c787fd1b0e2fc472f404d850a3b2c77480231e5617f40018f0b00b23a54026805300a901660018f0b00461224795404d850a3b2c0268f311dd2008c79585fd00063c2c2e891671e6a20748d280010ffa49a47fd846500b201566c38e5e809b0a1476581d500463cac2fe80031e16174431187ff0ffa417c7fd802f1cbe013478c8053045a3ba477d913522ea3a5475a8795031a3aac3da8f2280a7008c79580031e16549c0958ee909123a52026c0031e16008c79585fd0ba2188c3ff905f005e397c3fe8bf11dd1008e0118e07244e2fbc78c402380463b5c0018f0b009a3bec0298417085a3c647918ee901123b2c2f28d6280a7008c76b835d009a3bec0118ed700a6000c785802905a23aac03f872f20be34ac1698f38809b008c76b805300063c2c0148055223a013202ac00308523c2a026c0231dae014c0018f0b0052466c0268ecb00463b5c02980031e16015478c80771d6a44847918d2f1e7201ec2d285d700e2080203dc0031e16352c16d8eaa80ef008c76b80031e1600a493087eb0c062f9c1ed405580463b5c02980031e1600a43e180231dae453c1758d370fc6013476590e100aa01c60388f3080ab014c0018f0b0052073c2eb95cb07b601543978d9a80e3008c76b8673283e3ba202ac4591d6a07540018f0b078212cc1ea87a120ae141c6a58eab00aa011438a80a701e2003474a4055896a050463a404d837e008e0018f0b004608ac703842900063c2c011822b1c0e00a477482251d96013439790870d16032a026c04d1d56000c78580230456381c0148ee9044a3b2c0eb8771116a3a5475a879500e101360018f0b004608ac70382251d9601dc2148bf8807f01cc4c04023807e008c03b8055009a3d5479a811d091a3c6421f81a2809b00fc03b80551c0e008c0018f0b08523a5409a89bd034610fc02640779c0e04a47744055807e381c84d8eb500a2000c785842900463aac019861100f61cbc82f8d2b1e7244941698ecb061e072c7988f230ce610fc189403f99b211dc765803f00aa3ba474a8e5f0236000c785846b0152177c12e88c280ab01947aa8f35091a020201fc0031e16336423b8ecb0bbe01949ff861124360e6c17480231d5600dc01f8f55052204ac2e4922923c23c64207844b02d23c8c75a805d00ed00fe74a806500aa00fc040d05d1e3100fe75a805700063c2c66c84771d96177c308921b05d2008c75583f7082201dc7918197007d01de3e39178807f336423b8ecb00463aac308819d007e112c8928f3880ab000c7858cd908ee3b2c308921b00463aac9698f19082206349208f22807f000c7858411011d008e01184f7007e381c0c991cd1e4606143e3403f80063c2c66c8077005210a401f8eb500a20154765812705b601ac79c86c50bb601ec397905f07b611a42358f31186a397a02ac023007e3ad402884f700aa3a547aa8f35091a41b478c405580063c2c214811e807f008c27b861100de00fc8378f18807f336403781271d96000c785842900ee075c1fb8055056a3a5404d8189089d008e011808100063c2c01182d11d96177c01a909b1d6a014421481251d2a3ba4441812900fa342c72f872f04a602ac01f8958824b000c785842921363ad4028811f823e3ba4685825f1e6212445fe409b823e039c0018f0b085201dc0a1402380063c2c0118e07013604943628429028704d44de4125813604767aa8f35091a08ba04dc02303ae000c7858cd9081e026c78c843f00e63c8c0938ecb023a3ba40f88e5f0f2a068208ec0031e16381c362877b0e5e417c18780cb9e6219e479d409b8046381c02a8cd90ede01ac7aa81271dd23cd476586010f71008e0c2806527fe184490d839b19b211dc765803903ae000c78583190582007c011840f08863c642478e9501563ba4038c1f11cbd) (ReplayFast.packedGroup 6 0x4c12117c22f04f60f1c1e287990efe2084419829f853e4712153c09f03350a7e3638ce4853b0dac1e383c50f321ea44108d7b05131b54374427b845e09ec1c98589132e15549b388390ec23e1c43c809f0512039c09a4289872616849b388390ec220ec39481bd02ba068438783210f76255213dc27b132e442c29a898c84fb47540dc427b8aaa166c2d0855f0afa1c3c4c18955070a0da48ac8879013e33cc3a787a9035e1eec0a38321034508be117827b132e1624885827b0aaa09f4140895484fb09ec4c683850aaa0f041e383c3078a3c3c780855b0f4210f43b187d703724d3426a427b845e155413d825904fa0e141b583c7078a156c3b187290eb206e47c38d7b1a9e05744348321028e0a1604f819e84fb08bc13d8555078e0f142ad87970e5220ac37494d10d221904916911512ee429c0ac88db06f212dc465891a84f7155413d827d05031c3c2d0427da22a251a13dc26b045a1c3c49f426b8aaa168212cc3c1078e1a5c8638c6084870dac37486c91af507e61e383c3078a1dfc0fc422f878e0f0c356850520ae20d49b3422d87820f1c1e2869725f61e820fcc7db03f107ae0f5862b0479089614e8aa284470e6c103829f12060d5c19082fa843b3fb47f3828684230aec3af420583ce43ca100c3c5078e1dfa0fec1d104aa090a0fcc6ad0a0906ae14081aa83e316049f891c5028e20aca1491da810301b4418407f80fe02020abc58b02ae071a0f2c38706d656d41d486cf0daa4c0c9b841e38682096c12b92b90361077e41988390ea21d840d893c921f5076e12580b480f30b8c68381a28017002c03c41d980162f420ebc00b0f2907560058828839f002c3d141cb801618ea0e0c00b042106fe00583be801b002c00641ad8016192a0c1c00b0c9105fe005860482af002c0bf4143801609f2083c00b020d050600585a8824b002c2ba411f801615c208bc00b02ad0426005856a8197002c28c40a780160fea047c00b06b501ee00587e880e3002c1a6401f8016007a02dc05b22ad00c60ac8553003342ec2b7907080271614a53400b8062075c0ea800b0f3a0dd41299575035a32e47758377076219e411b400b8016004c08b8709023d004e0188109006207544a98371002602dc69f8759105a47149838691127a0cdca30401392a6075419b88d7063a078c90e8858801700c400583371296075c0ea8235063a028c42c84ad1259002e00580a70062075c0ea8337046e08d418e80a300260064065943080330da443b887110be15048528925178e0d1455c401383aa004c13d85131096078c08f80190cf2396a005c0a7006201ec2de85c7011e1aec000807104f6002c35788c480170da400c800b0756360c3d5400b803209ec092800a8033004c0ea80b70192258c32d93bf10c9002e00581d5003205047264125823e09ec005801904ba097c0928e5b0283036c18e81278642564a092c6792b260c84a58411f84f6002c0ea80191dd63b340d6825d04be3984799865b01c501c60ea871100e23bac76681ad04ba097ca0e407b80f6252a08dc6b1000101ee03d89450a72023c9f2891080f716f42e393e300f62442084c27b0f3a004c42c8337063903c62a883d6814f03c408483870f3a029a084c79d02120e1c42c83930722221c3df88ea81e300c40ed838701e20e3448883930722221ca6488ea81e30dfc1ba9032814f0e34488403181e222bc0188845002622fc1c3811a806303c445780310f7e22ac1c18369023622fc13d88a7014e50b43d5875103aa03c4018827b014e3bac45381db036206bc4b181470de61bc4172411b81e222bc01881d50236229c053942d1d8220543d582631b0504762c5910881e31e74018839906ee094c0d68cb8806300c407888af04f61e72078c87d03ae0da407881ad055222ac48188df073622b2078c87d06d20e140eb83ab0f523fb47f389890b8a22aa065c2af035900c645f887d03b2075406588b9006203c44574031870a046c453836b03ae00c415488ab1206237c1908345132900c61b5838503aa3b047ae83ab280e0964ae7803102761daa08dc36b03aa094c0d683ab298a1eaa065c0cb117e07640ea80f18e421e72065c117115d029e45388af2aa20aa442287bf1155026e37787a8811f16f40eb85c703b60e749ed89568113221484a40819af2395203fcd7911a101f6334872a80a73f9c7f68053037101ee35d80778d5e0002038c5bd0b8e1aec43f800080cb1ab4000405998c221744104055a6064d9a029d35519c9013e25d85430a5101361cf8992808b343402284f0806b13d483c402f8d0218e434140298a92444a011c1f30c65000e09c80570e2500060118f2b00063c2c2138ee9005e3b5c0008e0700063c2c0148035100644a43b88e9500d60134011845108aa04a430e804e806b00d479880231e56000c78591a5060d00d601a8f23005e3b5c0118f2b00063c2c8d28f350c2e000470380290ba2188c2fd8f1900e61b0c09487c10e6a013e03e805120de145c75a40358046000c000804d0a621152017c0011c0e000c785802900463cac2e8846e800300047988ee9006a3b5c0448ecb0076008c79585fd00063c2c6c384891cbe3a54095826f220100060118f2b006a3b5c2fe8ee900063c2c2e886232bb21ffc74a905f00c200bc72f812b0156480c000916b0cad00d6774804d0046)) (q (ReplayFast.packedGroup 6 0x22ea1adc35b0f521eea141c1d508de2484222890508ee21cc04e82830b8a2272141c1d5072a25340b7839d27b60684141899088ef07541ca894d06d20e1c1e383c5055a0eac3cc87a8888b07542378921088a0754747890d113911be0ea839510162532225c6ff26e108b61e383c50459111643981d501710e5681881d5078e0f141cc8395113a24843578797286910fe0738498886f0da40b088ce8843130491d440f870652e21fdc6c70dd50f7629c899687b714f444a430f8a720c3a1eac09f026d0c3e29e898485eb151c845422f81fe08ba12cd3df03f208be07d801e84030e7c08381c283f303fc9ec41d583f20f5438681d504b208bc1ee820112cd07e612c822f0b4214c417a81f912cd0bd62d0853103f20f540ea8259078e0f1424d89770f4256bc3eb830f132d0806100899683ab0f5411781d505ea0f1c1e281f90efe14ec41983da85eb0754ae6815d05e9075612c898504b207544a3855105010f761ea822f078e0f140fc82f50efe14ec0ae88332b9a0f6e9b3888c87ab09640ea822f125e251c29d81f885eb0f1c1e287dd05e90ec62c4857f0b3d0d6e1e3835a84b3152c12c435b878a1e6219ec58922110c4e9cb849121f5096614081d50b120efc4aa859b03aa08bc497857b040224fa116d1fd1a9d080629f822c83bf15fc386859c83ab0cf412c8201070e0c4c1b481d50afa0f1c1e290ef0b420d6c44c8709132e1e640ef87a91042090c38143438afa4e9a12cc5890a964d8c0eac20103aa08bc1c3831312ee16242a583bf130609644b983430762224212cc53f04b10d6e251886c840308bc0ea895d040220cc1ad93630b1616244468967070a4cfa1adc531045e152c1ad896687973fcc3a88d4f0b6a47121e1c7090df1013e2c4804e86870dac0ea897306860e1418985c512ee23dc2c484bb19e61ea417591490642245c74788b28783045c00f83e909d90d0e0ea855112e50a760218ffc84fb101420385ad000e0fc20eac29d04fa0752189c53b068509f61e283c7067a1e5c41c838704fa445418943b1a7ba05c489c84bb069b149c30c82e6853b162c0ea833d07ad075619e822f053a162c1d881d5077e0d320eac29d03aa12a443492eb11f60d061e383c506810efe2bf83be83ab0ec41e08709053a0cf487783b1053a162c19e822f0abe09641e1835b03aa0f2c4cb43c1867a119411783c0878712a443c43c187820f0c7d28fb507de0fb4003925887630a741d8858b045e14fc08e896d1ffe31849a9891287630a742c5833d045e25841d8886921de157c29d898503aa0f2e88881712376149a1d8c22f0952258214ec3b10796225419e9341053a26321e5c22f079614fc44643cb867a09f21d8c3b1078e0f141b487990e9e2084abb8d4711b24d0c483898c8763096419e83b0877f1c242ce43b1a68209f4451434d92da09644b0433d867a0d321bbc2e902350d7635e8000869b14c42a5834d0b163ffc35e800106b61abc48d434d86b6226219ec3c7078a1e6410087a90fa620cc672853107820f1c19e84d30d921eea19ec5310aa2152c1ad8984860f0f1c1e292fd1a850c160b8896685ff2f541f7427d86d20e141e383c50f2e1e6413e87b10e9e05746bd84f3035d0a0e298835a845f0d3411783070b16303c17f83c3078a0e1c1ae890b25da19ac41a883710761e6c39287290932039c7c291d3073a057449386af06460c0c182833d05060e9a1aec3070b16442c607835d27c6080441992ed25de239a1aec2ff070e0f1c1e282f111fa31a44c2422f869a08bc45182ff070e08bc1e383c50efe1e5c419882b267e318444c911511290d3608e82ff070e15fc1178029268222642988342860f1554183822f069a4d04451434d8aaa0c1c117834d0aaa25bc17f8555060e0d745de898286bb50cc3a887ab096e4c64493435b870e0d0a1a6c84312de21e208dc6bd02350d0e1e383c3065b1ab4971933e83e30f840f88691245a56e43208bc321590c76191901e860f0bfc1c3836b078e0f143cc877f0f52208441983a90dd61b249b842f18efe0bc217fc2ff063a2394183832d10f2162c8858869045a14d467b886c865b0bfc196853105010cb618e858b05fe442c60795cd02ba2394196870f15410cb61e383c5065a08b447d8341a5fa4bb2196c3c707860f141a1431d845e0cb445182ff060e210c1e083c7063a225434b9305045a209c29887d709b2027c0a3833503450cb617f870d04d50bfe117888905fe04744aa42ff860e216c11788890b16442c49f83c1078e155404f8697260a209c3eb84d9028e134c0cd853505fd0c3e1e083c70d2e134a183c22f060e0c3c19688a32b9a05741a0822f1146162c1e383c3078a15f49b180290a620d0e4cb87dd0a110d06183830f065a08bc4518399022a0d0c4c1432d865a0a04298822c865b0cb42c5910b2b9a05741cc8115068225cc1a1c0c10e1e52a49fd4341a2160f0c2be9363005214c44c2850904021f6a196c22f078e0f1418e8895260a1e64410431d8a9e0a02189d33f11310c3e1838955061e127c49b430f845e22242c5857d0b36442c298822d127d0c1e183822f023a2222183c22f11ca56bc24f889085ff05c44a342f5878e0f0c356850a845f08bc2aa934084fb0f1c1e2827c85e320cc99f42eb86d635ea166cfed0ec21ea441c8d7b056b1b3c9b8427b9042) (q (ReplayFast.packedGroup 6 0x2982289c5d10b9e0e7c3f3931900ee000406c8387003218242e440778b9e091403b8a6d0a261d3c4108d3f282e4c92289cfe720fe4bbc289407780ee17422efc11919c9173e00c84450c0618142ef82ad14a6173c87d81e717991826a1988c10eb21b2441686e88bbf177c59b46058ba24c6422280190d7a01dc00082ad0b99180e55f82ad155118060f88a768bfb1abc55940b9894a02e2283cae9055a2c02222c4450bfa141c81d832f0a31141e2fe844500322e6428393190a3117f622285f7803212945dc45f58bda4f022ddc8f11eb511162e884450ba200642fa85fd06d617dc1c38813102a0eac32087a90f563fb43a885bb2aee02dc92b45f78bee0e7c98c87e7070e000440980d90bad17de1c385f728963d744098691162605641bc847711962dba2fec5d10bea00642fe860114da0a2c3ae87511fe64f3c69f9325282e2c02300c58b073e4c640e481c716ba04140a192ef10663fcc8e293050d222e442a887d08bfb006424f8b8a8beb174400c85f526f61ea47f68fe70bfa173c87d92ed14a517f698c86bd00024bb42e645f7a8963d7434b8bac8beb2cdc2e880770bbf17145364077a63201dc5ae43e387c6120a2e8c5d1017200622eec55303e117663a88fe48baf1abc57a45d1894a00622e7c0eb01da294a2e6c6af192d17263578b6e8b8f0dbc1ad40c1818202fc5894507951a0e1c28387ac8b7b162c88545bb8516290a161c6e1058516d60f38fde8b530abc90a937a83fb026c83441d583aa07f2001c1d5000516960ea86aa8b3b0754342400583aa00122bbc1d50e2515d60ea87148ae30e0c156880c8557054c00f40c38556090406140d9873e069432f8379048a07d492b91551abe036408f900b11fd15ae1e884d28ab719a4813414186f205040f3864d1b7d14b61998c448a3301dc5bd451387362d72283c7190f510e5615794e4864f0c9c1ca44f9a91a1fb2279c6af14c1136e15d941889b33f9c2bb44d5873e193c0e38167020d133e9a9930689971eac25b422386f2079c15d881e8033088c4d78019143a132c47289ff0afe162c38484cf13ca0e7c98c88b1202649dc4f944cf8996006450e934313aa088c4d788e5090227fa265ca1f099627fc00c8a1d044626bc98c847713e5132e00c8a1d0996088c1b289ae8997287c4ea8223135e006450e897d142215f46414481870e0d9c97682a91fb90d6e983807da0b6574a00cc07d00321c2c4ff835b0b26574c50b854114121274a218a1086b70e1c1b48223135e1fb43fa8fe70e524bbc9b883a9126227ca03ec481143e00642c8871106b61fb43f78fe70ea23fcc9778d4f238a27cc0a38691113d006603e8a1f00323144240c49d142101f603e89ff090228445f987ab03c912d60f394c4890301f44ff835b2146079203ec019044652ac4d7401980fa27fc4ea8387003228446778d470e9e1d447f387ef26e21b3c2c9401993aa006450f83bd86f60ef203ec9d500fa0064ad78a1e80fb12044ea401992fa284425a89ff070e1284504801900fa18bc4e14019870e55544c5881510f6133c0a386410a62006450b407d88de01f434044b586b61fb47f392ef270e27ca256d0ab1fda0a263d487ed10420ea4144859289530e1415495572155122634891928447088c2e289e485fb0e4c7f68fe705fa1e7a1cac373057633841ca43dda82a40c217dc2bb06520bea111c22307b911de1b5945687b709141cd829320ca45546af82150249088e23b8a1f272627fc1b4837b07b627544e1848914220ef432d8f690e1247c434d869f143a285c08f853d04464f944f94489872633bc6a380c9078e0c843a7948d13e5120650880e119ad11de23b83db13a911de9c989ff06d20e4c23789c31fda3f9c4c4820713e64fdc17e932503c61e7a1edc3db138511be3a788211ac24c92222c70f1dd501de35e807687bb0e4c9c989ff06d20eac3d48fed1fce43ec248870487b70914a60901b13e602dc1e3924b13fd0f1e1c99593197655da1e2c3511d3d0e563ae883319ca4cbc353815d09010d6eae98593142e14c42a081f114110d0605b9592861f1d3c4108bd8860f136c3fa43058a9a4a5a142c5ed07d908b62a9828483ab0c1c1168583116e08b418381d5078e0f143bf87ef241a56b42a0849d12ee510c4b3422d860e0c140ea83c7078a1dfc3f7920d0a621e5c415835b0eb20c3c1a08cf707ba0dc41168d3f238a1bb44838147016e1a4432095871e9e56b44bb4341860e07541e383c50f2e20ac1ad8759241a228c2a08371045a34fc8e28907111a051c348909911210c3e1e383c50efe1d744198312860f0c140ea83c7078a1dfc906875d10660c3c67b831307b50c161828307078e0f143bf875d10660c4c444430583aa0f1c1e2920d0a620d6c3ac877f0f560c140b78341111e16ec1ca434183aa0c1c252885a860f07541e383c50efe48343d5883306d20e1c9b886cf07510c160ea83c7078a1dfc906853106b61d643d58305094a128442d885310c20da41c383a91fb20c1c190814710da211c0b894a2860b07541a084a1060a239c6cf8912860b07542508341060e0c144768855128d0c160ea8307071a0f1c1e2920d0a620d6c3ac877f0f560da41d48fd90642051c64f830503390e561a088ec86b70f1c1e2855a8507196c8f841d585060c840ea839506b62532141c1d50506) (ReplayFast.packedGroup 6 0x27744fe83910a7a219a0fac8330df620e20f0c5930dde1fb2093c49d166504362c188b6820f2d6c5ac83d316ad00c61bc8031048a0434083865f24ae09d420180b701a2188c10292510a62007ca8f806100ce3a5c2478f1a820f00c40868cdf19ba0a4c13f84a506f23bac225812703ea151479281e1020e23c462185bb05424abc30d86250e9a0002083c1f5094a00c40868cdf19ba0a4c13f8eeb06f2112c0f08159024e111432e8641211a07cc0838297070a0a6c09288d30d3a0b841908dab0e250a6e3128680852f26cc1c3953083c3094c0f3862f05623b3479687910ba607820fac031021a33741bc84a519be0a4c225854d0dba3c92093c10d00623bac0fa8cdf19ba09fc25282530cda19bc2ff829b052e3a5c76c81270ce63cb48c69134824f1294018810d19be19b466e81f50cde17fc1bf811f057e0de492b80b7040a1b740ac869d024e0b82225c75f07020c8c25b95930f5602dc82086450e251116122837924ae09d496c867b11e207cc2fb440386f24042086c031094a0de42c885330e2255ec06e864503e602dc086858501a20e941028605140d08162228592821b0de432280dd03ce07cc32e957b03ea09144788d3321da0a4c8b1834f08061a9c086820488071b743f242058542260433e410d8cda19bc08f80a70c9d03962af8ddc80631294018853101ca100c32e8c51040a0432201c0310a6212941bc82050e2a164c15d87ef0ea23f640a385470a9a05dc19594ed06360b74aeb8198840b00c429884a50b1a4f8c2a695650cbe100c32b40e5806214c425283790b2208142998711204a1a7c928854d01ca1c540878593057605dc19587ef0ea255dc7ec80b7028e066416e91332bae07cc6b9831b0ca2117433140e58a9a409434f869b0b0a55ec32f8531034a16349ee817101ca1f9414686a70add100ea2d85b506a24372102c0310a6212942c8854d0e22197408693e32ac9043638a810d06f2079c19490f480631294102865f0e7a3c9420184bb02b200c4a1291932a121a7433585c51e6e40fc888872e88071cf47928205094a100c9f1844a8e7b081425285910e2255ec39e86f50b261fbc3a8871506560ee46d14715a7ca1c5239ed0250d361614abd93e302e2112c3f286a70a564f4c39e876a8897281c379873d0d4e0c8c225472b82b251ba201c10f24a208142528a070e320cdc7ea80a302aa06840ba8650840b12943958403021a05640f3833728c2368c102860d22fd100e2018f25094a281c38d810c8e57100c79284a500021cac25d81590df244443b487630d8614ac0cd843d27d91d8e0ae83870ec51da60878e97094231723b1c71312520dac36788ce8e57100c79284a50dea05c43b1440388061c6c252810c8deb1bd434244038b22100c288d57b0e21100e2528a070c9a1294503956502ee0cac8d5852a821b12744df40e58a9a197c288872b0806117c08680e48e7b05c436193d30cbe1cf4242876901c91dae812869f0cbe1cac20180e5051a04341f980d120a50396928837901ca19441a890108e57197c0389083000e1caa3b4c0d102191d9e1bc8ef88ec71b0c45e87130dba56d23afc9ed094e27ba30cc6190c1a114a36ec49d0db917b61f685ed11e91d363658f2c8e8f15045264745870e54acac94605a4a218123a1c58503051ce63a887ef2ba51cde1568d6a8e6b513c41f946e8e6715042c9472f894226a2396c5471e4915be7fe852f0ade553a1a6c1710b1a0d34888472b87e63f4a026c24500991c862a089f88e3f18ac33e442f807a4112211c423085e105468c442f9e2210bc6ff44239dfe3c0c2118dfc8ca31944068801e8e370cdc6e147198a7a270238bc453089e178c1fa471593d6276c4d280f729dd1c4e24e8a148dff14f459a46f58a7a17144f146f38a7a27c236ec53d141d1b161c387ed207a1fd2361c55f24b51aae29e89fc8d1f26b44d38c6113651a1629e89ac863f0aec18f46518ca2007a331c6b70d6a307232bc4a11379135e34b84d68593017c1644653870e0e44ad4465186aa4722327c4c10d1d193635387e48c9705dc2ab4649866e079c04593bc8c4705d431146458cba40aa31dc2c1132505ee8da911e820f16341cf81c9038e05ec08346398a7a29aa1ddcc8b0cba1c2c37b835104ea0b4c1dd462382d6007a304c3ff089d18162a6801f039e4ed2301c53d172917463488f6888ff481c14540c180ee174406086030afe4d0c32d87090dea00642d0859f0ad24d6423f953b22663d6c6f4460380ee04742e840c18ba2006403b9343018203843848e608bef260415045cf8a7a2c62289c65300e11116acf87ee800b05943a680048487198c328807080ef006403b824315ba0ce4252903b1771090e03b844500322e6415782ad16422d4c56e82430a324c641cd820720ca2a321cad481096d090e2fb8077888a00642e88077072a40ec19c832f17a6090a25ac33920750e561ca84b50a264c6419885cf055e0bec52145cf960229b49e7948d0e9d144e35e80010bae0abc283c6af16b912d654d82af157d0e561ca850680ef174403b837524221af438792e9048717f400040778ba2173c03b8513070e091400c8243146204642ef939725de18243348ab315a20e6c2be865f20ca0a8ca3e821320b21212121c387096a177c7c3875d1fda3fcc3d48242896b12d43d584b711c2)))) (q (q (ReplayFast.packedGroup 6 0x2d445558177063107de4008b4c82e73114124869b07b102f60fc82bb06560e7426d81f7041e31ba04dc09f24c5006e1a693dc802b006c04d86df017a2bdc1bd832306d2005452281a51886223c1cf8103163e057487b82b706aa0d8a05ec09b003605cc05e926f04b3310c12bc6bd16f2000211fcadb114a2b2a0b9c0c9078e03241bd8d470e9e3fb499790fb00ae1d4c3eb87550f963f9c1c2836719de339480e933f25960bb45bc86c9013a08fc12b810d20fe2dd41a783d30b9618b45b4401b8136243400d8a4505f62a7200dc38719de0c841cd890d003628cc1bd82bb013a081c6bf85db27ea331c2e58975046a189c0b9801f0d72007412582c28137026c5758259165a0e1c1918cee84b32bac1b3838706f6200415d8b4d019202f4555809d0b964eb45a8925104b229546a3901d0e9e1d543a98fed1fce1f2c3eb932f21f64dc402b82ed0d92095c1e98b430c5b18b4317854d22d902f61c38cee81371da404d837b15ee0e0c1918a9d066e02f422c866b0f1249443c1478995ee1abc58f86bd05e23e4c7c78b1b0cea47c205ec8dd017a29123c1d3db27ba0d3c2e5822e81370dec064824105520da41c1809b06424bb441987510f064e643be4663822e066a04dc09b0cc51da61c1889710022c6c2e28a4527c64eb458f474d81f60274404819885db3f9c3cf8ce50d520bb2397c2450e5d118619b8461029e1d322adc0cd011e188c04281a089b312cc97e945e899713643b441d386d207440e9891f0efa132a00ac0150646156a1e2c357078907de198837d03ce0aec6b782dd0d36053c0fb472f911e24341cf810302ce05b43c4808f25c907a61038d7f0e5e0cc40f4481f81fa007a40ec085003d07a608080fd03d2007a230c24508c120260a78155003d19260ae940a88c319242304805810a067a401c14f003d1ffe0648b02886f0c8c21b47fd83a2074c3cf47f188b219ac3f847f38d5a4ec49be47eb8fd604da3f8c6ad25fd140628084988fd7566405581128fd311641c982f089af12cc26b43d387a614fc8db883c8fcf31c499f443f87f219ac284850502ba156421f91d28fc709041548ff88fb73f8c1a885b485f30be4abf47d38af613ba3e8d4c305d50f6e047827686030de41ed4015870a1abc191931526e2039c41a883b05421e6c39481fb002a0c0210ec3710fe508160f3901b040a20fc2f540c7870e1d3c3a8821d280502f61c39593018e02f43dd880f0f521f3e7f68fe701e7509c07947a38f46101200dcd470e9e0e1c00d8cee85e312cc17847c38f520c8c33147c19a8e1efe887933e81e74cbc87d8ce5027203cc3578004872b1abc1ca47b9811e04c2365c00120463c843658f288f6b039c73f47ada1060b9ca8347a38e761e7231dc245073618ea266cea1099a3b823d0c38728951e7630a907b05411e5e22a860f089d167609c859c8f2b057402747938702253a3c8cb17279e28523c7c24b003d0d5612583548ec70ca49ad456584961d8a1a4c35706920b821d2c6df052607042b283a48f1b351c4e64789820650fc447477b8d7a01923bcc6ad29c1078e1c383fb06d64fdc17e81e326490fee3d4846f285907961b583872b6a079414487ab1fce3fcc1fd93708eeb0e041c28a5c8ee307b411e476f811e19123b6c0a1026d1dae33794668ed33f9c7f6932f1312057470d47638736437a3afc0fd0202007a25cc4f90b25129e9778a64861f0dc41874355826604d401b80e28567129c2558a0c848741ecab7413d827a0acc25c878e83ef023c121827904ee09241aa81f700e11c7e053923a8cb30d9c1b58b16852f129414b44ed808e13b221bc38b086d00ce019918285af196438f42c985ae0b223a6c37926d9055e1ce815686ef13dc1bb464586fa191239ec03101811cbe1228c78807f344c01f45db873625021efc5db07bd169e08a85a68e5b0d9c3c6471586d21e22389c385119d07061bc81c08dfb0df432e86fc8df712742508b7e8deb1644a1843198cba0aec2da81e706520d441248c6306321adc05346ef96c2429c57646dd87060aa4a16467b86ce4522331c36710e91186047901a849f118412743dda92606c2018c031272600c433d815907ba129467b866287bb0cd41ba81e707b90ce619c80a30c5e41acac14339814618bc19c46c18d5e276a2eccff30bb119ee01883752422129467b903106fe1bd47b893e50cd6276a01cc03b007119ce68b8fc4807300e42f592008cc726dc2e2899e87eb00f41fa45d9a6721762288c5110a55195e3158070876b357c1ba908107690ce619c823a8c9f188c0cf4545842a15122d3c0870b4e190469946058aba45022ffc357028a0d522fbc60d21951306260833e8b7716c4823456f84f219f412495ee8a8b1adc18d451189821aea276d04523a21bf2268c03d007213b2225c6b500e101d61ff8074888b41ec970831a880700f4ac742b1848a4bc488b80a4853731fc79084d11e0108160f3926b203500be340802f0ce100c6018820505621be42528a0305361cd4390872c8563081401884a513fa0a6c6288a0300fb01f4982429b894a00c414bc49d13f507d61b881f4840b164428882050062164425289fd0a7a0a5c06c89a70e22574c9f285850fda27ac1d2948c852f00c425289fd0a7a1644360820506f21c449f286450cba27ac6998292840b16442888031094a) (q (ReplayFast.packedGroup 6 0x1bbe3778b58890f3fcc3a883711a7e353c37680b7028e190424346fd8a721de230bc0d70cbe55c413843bb8776185c36d83870b9a05c429b80d50a6202440aa81990642253a2e6c6bd0b9a0002330cfe707f5185e30b83ba8c77079c13845ed8bda54a230bc6db0cc2185c35e80010d5e1ab424e8b6e8c2f185c31d46db873a0aec9ef832b02de50640fc874c8cc3070c31d86db06f6198435e80010d5a12042eb46db83ca1bf429c853d0db605645da46fd83ca2134a7093e506421a9c356896b16f51b6e29885392a8a14641958c9e8c7703549ed81710a6e05541a783450f5e14c4190884c87c706fc1f1462d8a6214da30bc37901aa4f6c06981f31855070e06b83790cbe070a124c3790742164432f931d0492185c338860b1965185e38895d08a6f03540aa85368c2b4efca3a453781aa05c4048819a87770eec25286150a6e0e1c086817113c614f43f2894f27ca1a9c1908dc713b518561dd84a503ca27a2304cd6129a115be8a880648ad756b403b43bb894a0eec2b5856e8bff222cad6456f83c214e429e80c1021a12044e9456b806214de06088ef07d714e406043c1ab5a52943f643bb878207941c183eb13b21cf429c894f06420eea1f5c36907060aa480e90a51316285429c85410a7a051c0608a0d28de286a1ecc5031e350f061d085910e2252ea1ddc73d07060eec63e8537141a1c6c4e343bb8d4e1acc4b589f6869b0e3c99e43158b020f02182c1cb02a206fa17ec5471b450be60b494ac85ab0fac00f42c3847e387a12cc34723d108fe2128431086638820e6c0d32169014e0e68314802b00541be865d00a6035c8128271263a40ac1a8824924aa55eca2d80a705a64a5c312921f0ade19a430b8615212e070c04f813108a6039c2a68ab514664e3456d41f786a20d5c198831480a700541be83bb002a55ec02980dd074a1cbc95381f7171a2e4c5af8a6f08b208fc5cb92510ede050c24d8b84847f12cc3ee938883ef005402983a502e64b2c32280b72b29050e042854d0c11014e00a8173158200540b9865d06fa014c0fb92cb04b2070c06680d3017a050c06a86fd0d7a2de49b888350e461a4436d8531047e068416a819a847f14c404f91cf047d070e13b827903e60d441238143038e070c2b380ff101217fa12cc015146605ce32e85b5013a0cdc0b98c8083ef014c161839516e1014e00a865d069a014c0fb8ad28017002c080876f03b218ea06ad3dd24a208ba05ec1430abe15740e381c5069e03fc117817f0289014e05e801586f600547b486910cb647c4ad7805316062c6c1c38457163e494412c8af7072a0354522425980a600541bd8f690cb61a448f88b1b2b5e2c0c1c38457163e0cac9f18177148a18b42e28aea83a70e4c120866b01ee1df417c828e80a70054029837b0cc2095c92880d5a7ba08bc04880d5026d014e1bd80151ed21a6c34f86910cb647c4ad7805314de2e4c1c98457172e171459c811f049a19f43a1860d0c22192c15087b516bd014e1b680150ad6014c0e9945714c5074e19581770c5a120452a405389ee005432d91f100a6074c1ca8b7483a70dec00a83870cb6074c12c836d1ed21a6c34f83950f6e2cb41d4811f156a0c84126867d013a0f6212cc36d04821b743d482fd0f6d014e00a865b23e20cac0bb862d00a617145a64053802a0cac0bb862d05d213dc1b6837b0cb647c40298259060918b61bd8f690d361a7c32d811f0a8a09343a14305870e0db4480862d0f6e0eaa029c17706560aec9288387013a172c029874f2aee06bc05b814709060b74182819e80a73fb41e2805321f6083407381bf2392007a3dbc36d0f521eac7f6875121f64cbcabb81af00ae031405d80048ad70e1c1bd80151ed21a4432d91f10f6e15ac5bc86bd19ca3cc4419883b0ea21ca46b0942c8ad70cac2b547b7950e115c545456b870e005432d91f10ad62ecc99f883b0e522b5c36e82fb169915ae1c3837b002a3da4348865b04b2115c5a882fb15b5115e29a84b3267e0bc441984570faa15acaa74259870e0db412082a90dba031c3d487ab28ba06bc7f68fe7102e031405d80f2802b096458a84db002a2c0a12cc25909b71c2c9c0425984b20dec26d8661266d1cfe19b8f928cc30aec9ef816f03f20cac07d88090f5d096626d801509022d1c486825889b7198426d8b5f14de1abc5c6838b1a8e1d3c7f68fe721f6124438344db8cc229bc5c6836d06f620045c9873f16721164195839305760bc45cb864b02ee1a9c3d78ce5028e20cc3a884da8e7f20045c9836d06f60cac1c982bb171a1cfc5cb81770f5e051c3db84da8f5f06643c4c09d28d11cfe9d68b8c8d5312cc29a8504827f04fc1c993670e060594354873f0e950a1e419875d050d198600a8a810f120e543304789870a00544bc836706f60cac56982fb168e090415480c70dba51740d787a9018a02ec3e74783813e0244822476990664d9a071d59901c6045c96e476781fa4faa160c34712b505461608151268d1d4ea4087ba8cc32d7c00a8b708c5b0aa45554149837e052226dc7ff03650f4e59c85c514dd0f1e40f82a08293120c24283e908be007a002c14900090d56330874284cf090436e87af04cd02f632e80bd14660d3619585b503ce1d9c18cc2a5048e2022161c01503ee17141ca8b2c83ef0b0c2e281f685870e142e2845905e2) (ReplayFast.packedGroup 6 0x15045ce4757942a0d6c50747478062280c4be89cc8e670dc49e890750b261f342ce41e180ea17140f046ffa7a241d42c987ef0ea20dc403e88170b39193e4e685c713f90786077812700ea193c0f281e1093a2a0a0f0c10d03c21274a79464f824e03bc324c49d14d1074e9768833106e20e43c5876103a517660ac85472849115e29e8b1c870714f44e940ef81de171403a42498a822e1a077c075024e03ba0eac0d707aa185a077c0ef018229b40ea838304920da44c583ab028e1eac3d887511fe61e9cabb80b705062a34267873314ed0926aa981e083ab0aa4518863b148503be12485810976176407781590a8e1cac8c9869108ae075439e44578706115c32482a90a8228f2324cf5d094229ea22bc38317960aa452384571479092607785d90c9e192412486fe8e6b14f4520464f806253f4a7c87ab1fe6129434745d981de29c42ec84bb0a8e1cd42c08219843a086453345d986e20d6c53540ef8bb20dec7b4865b23e203bc3a3931d04e2185c12382db03e60b4c04f854d0c9d1d1e32486ff8a7a120452046498706219a077c383006253f45e586850a7a03ba31bc4a51359176632d91f10c7207822adc83325d912ae410882b1fda0ebc0dc86491a9d03d604e815d27e503be3ab8a40800b0da41c2853d2ba653bc33290750fde03d407783230ea200140d84457843a08662a090be827f015c3ee407580ea0cd41b9813f024e086422b84ab02b217649089031069e0dfc16e82e10b9a07cc34892510a8e156c0ce923102ba19043ad81b88bb30cd40ac8373254a40c42e6834f0a8e1e2480044ab866a0dcc9529031069e0dc4670835b10664bbc5944457824e04fc03a821908ae0f1439e4457824e04fc03a8219066a0dcc37284570bb2272431b85390a8201dc572872b09562b9a31bc371139205642c987ed0fde3fb43a88ff319c2313437582bb15ce1a443da8581296d176610c8457066a0dcc372897d0bb214c429c854100ee12ec19c89e10e56277a19cc159066a0dcc96b86912646518427891930be20124686833907e117661b7859327aa1fbc3a88ff319c206c437682b70576096c4ed838b0ef9115e22b84a51391115e1b7835b0c6d086619a8373043228dc9088a490bb220cc977421984320cd41b7835b254a294452485cd02b24f943a3822d8a9a327a10cc45713460dbc1ad8a5127aa4b5c4be85410d22293c8f98a4c83ab12ec928815906f24c74138865f0b02464c12381f302920b4c311880480eb04fc0f28127027e07543db85310a72150437f87cb16620564928872b166625f41878ae31fda1cf438d809f00ea0cac0bb822c80eb2c9410c838b037206ec0ae80e700ea1ee23dbc8e9024e04fc0ea85930fde1d447f98371036206bc8e293050d222cd43db837926462c941c590750b3a4f423dbcb35028e02dc1b88ae312fa2ccc26784a11661167602b859d035d07560f28a4a827f049c09f833503aa136c9528b2f0b9a4bbc357883922321e9c0ae95d328762d3a3dad53d27aa2ba474c8ae083ab136c52b413f824e04fc0ea87b50a72150429e8b53168a2d3c395849d16911ed63da87cb0a7214f45a58801072a2caa3dac10d0dfe14f40868541167e14c431b809f072a2ca41958177033e051c7ec880f0f4b1d3c36793208c6f12944f141d594ae14e429e8a53021a294209fc127027e075431b8b3b0f6e2d4a31bc7a5070a0dec2c987ef0fea1d4439487b5078218da3dac3850782164c3f7875129de0e1483a80570fda2ba41b48bcb129e55dc12a82ec8f4b2cdc1e2d36904f31fb4ad641d5949617fc529413f824e13dc3e7813f16760e141b48bcb129e164ca7790750fda1fbc02b87511fb255dc09c802b01523dc40ea82ec827f09e42c987f527ca1fbc3a887ed1fce53bc1c2907500ae3dc409f836917963f64abb87a5027200ac05481d484f304341bd925109ee23a459a95d307264f949e890750fda1fbc59280570ea20cac1e287b50fba2b8c32e931d04f23f7c59992a7011e050c24d8b308fbb0db4ad080bb000b06bc01580048f9f49445258a5706f60434528838727ca574c63e8f7114921fbc353866905760cac0bb875106363f640a38a2511964c3c2e5820d041e1a6c00f8109049e01c23e5c539166d1ede1c283c08c6f2aa47ec84b7066e079c0a3920b165518d619581770d6e0c6c30e852a83ab18dc0ea44cf87c24a8431a91d888af28dc01892a50b990eee24a93b883f7140c0004127877607ec3db944108ae070c09344578db62c942c88ae306da1abc97788390f4e1f3c59b86bd0a72115c59d8711099e3f3459a85530f95115e36d87cf166e194c093837b0506115c59a47cf8db62c9497788390f4e14dc2a687cb8e662cc23dbc1fb0776510425289dc8f6b277401893d515c51de604280ff02691c9e5e980648bdb46648ad43e5aa2a0f94258429783de54e20fdc3bb03f6510414b450781a607cc2f644b18a72551a14bc6db052e0d74245c6ad0a0d115e32d8f690d22115a14bd2510a6e03542a6800701221bec0df813683f70eeca2084a503f600c414b41fb894a07ec14bc0c10d5a509c41a883920ae1e9c29c82970e6627e414784b1096648144fe428f891614120fdc9cd04820e4433592ed106e20e43c587a70e6627e49ee80e7220a0a3c55181fb066e1c9a3a6d21915fd1d0e576853d27a9))) (q (ReplayFast.packedGroup 6 0xb340888531094a281c0288337014606821dbc59d265d0bd61038974831f202416e407d80fa291a012c02500a21b7c1bd818f05ea04343da42f585ea1294082802500a20edc34286df06f6063c379853d072a27f21dbc05128fe129401280510dbe0dec0c783b7077213dc9f2800593d627c442880048773164c3f68fed00323a644dc43b7894a009402886df06f6063c082957c85eb0cd4028837b0ac9063e15d832b05e901461db815900a2063c25283b900ee4e4c390874728de27ea1dcc539031d0ede2528051272605b21c1d2d703c10d5e29e8488840314f4579418f831e0144082820106ae4e4c2c987ef1fe61d442638a0310ae1a7c8e287330d220e2c243832b13d50d5e4d989a1134e25f419a89ab217e0c2e7f99375090d08060c78051004a05b41b983350b261fbc3a8820113b214440a39469057616ca100c75109e602dc7f983711a9e4c940a386410a32080439c84830ead080698289d2831f063c028810527260d5c10093d50b261fbc7f98751098e231c399830b238a0e2c57e86912a420cac2434357a7aa28ea0c7c051031e08041cb833506e6164432783b685eb0fa4a344201a7aa2c120c7c18f0b261fbc7f98051004a080417a833506e6164c3f78ce106ae0ba41c593d101ce0e5c94c42f5872e0cd42c987ef1fe61fb49ea82f486cf0b7c02f83e885eb238c9828af284034f549828afe831f04149ea8a2280a30e840288531094a0fac38c8159284a136a0bfc0b702fd058e3ba87a682371a4494f405186d21294028910d0b261fbc3a88ff3138e18244da4051820a267a012c201066a0094028810d0236058c25286aa82c7080419a811b06564f94a90411b82360094028810d04020c841c2870b0a6212941c18367031e0ea208dc02500a2043410083350642041408d86ee80a30144298802504020cd4190816305ea05640cd815d075a12943a387210e5627ea1d6c3690e250bd60b1805104020cd419082f5094a05b217ac53106d255340c7c7130f5605743a883b90335058e028802504020cd419081050a82046c0b18a711476299c4be872b14d1058e0288531020a080419083350236056401284bb2a1a0eb43d587511fe60784374869123261294aa5411b8c721cd434c868480a3009410083350b220bd40288201066a0c842c987ef0fea3fcc394954d29c501461008335020a0c843774025840204140608539066a030419583210e86009438586bf2a4100960ac84c7066a0304195950d1dc23a846fc818f004a3abc09c8051029a1d043a4811b02c51d0e377870b0b261fb47f68e9916b61d0c4f5470b870a253a377d50d0b261fd439483ad14764f544d346bf8716058483a45f5a5de1e3a1e4c53d16b5080610081a3020a1afc36f837b07d251fc0d0815d20020f242fa84a513720e544dd43c987923bc235fc201034216443278f250d7e4e4425284da8d7f05dc1f5464fa1c61c422fac53d145d159638591fa8a3334342fa82e289b726e44dd8477138d0fa615d90cf07be20221e4c3e92a55080610087b50a9a136a108d5610c6108062c890e30a66041415d90cf04020dec1ef88090422482c987869b023e0e6c00e85f9042a0f221efc1a90ac9080629881050b221c4477584b92a1905b63278a0282cf0e2c3774105820a040e100888f02da059c4868103073e024404e8518840304140818134808b0b4c0224105873e1afc15d816f079a0cac86790ff042a4f6c7ff93df0ace04144048199028a080401d915105c500ce09c83df0f7a00ca3c6c54d0132067a38fcd4316b11afe1cf93db0f691a7e3c689fa8c3714f457f45fd8d7e478a18fc215063d171e51d85c714d5172625289ca87d30e4c83a40b5849603f422f80cf0169024e2e485fc809706fc00f83e902b6024c025460789ea486c30d852a841308ec11e8209003a1a7c11d801f0c66181c10590d506be131438f47b7837e120a1aac5ad0b5e0d523dac5c901811ec620e8faa8f1f12944fb47718abe4d3a34fc0930ee1172627b877a8a331e3c8b1429786ae0a5c1af418386f6196c7b485850d3e1a6c08f824d0cfa189c0c1451186da06ba26dc591094a136a279cd3f2b42276226dd1cb13790ece288852684f30dec32d8f690d3e1a6c08f824d054219f430880a682ff092c8e441739d323fb413c414fa21e1672077c17301de0dcc093814f0e7a136c19a92110d7a0ecc28c8001069e0dfc2798ce10eba1fbc0dc81bb0b2605740738531034204cc0ce8085019a05fa0a7c17301de0dcc093833509b601dc95290310a321af41a7837f000213cc2eb897d19c217243ae81b90376057407387af029e12b20b9c49d02e51ce64be8d470e72286a2d9ca1b0b6627da31bc62f08a512b609a8133010a06fa0b9c0750b8a05ca244c541161105ce0778075024e05ca1c7d30714f90ce6048881c82e705cc19a837309b64a941d9834f06720e3ca0492ec871f29944b28a7a86731534116809f07aa04d40ebc1d7034105ce0188173135628fc9ea853129e6248c25d8339150505ce0b985410a7a18dc39584a5135105ce1c7803102e6164c1b787ef06b63fcc31b95a30976151c0ac8488871f56bc0f0c4a5136505ce25289a081df12740f080c101de01d40938a7f17160e3c1b48173095a2eba0b9c4a9162605cc56847a7806226ac4098a3e8f130e545bb475b8a7a) (q (ReplayFast.packedGroup 6 0x5ce25881f116b205cc5c542ef92fa0db49c984c70fda1fbc7f687511fe606c40d786eb0dda02dc06280bb0d2219040b0946105db0e2c30a8b58852f2e640b98b608413082c04e83370dbe0dec37c91f1199619d433c86550d7a0d3c3b38208833f00140889393066e0274105815f02b2151c25d810d033e057414b81670b260e4c2a0897d06da06e4255875d1fda1bac10e846f0daa1b442c08f590c5e2dfa0b3c7ed0fde3fb47f9821d037216040b3429796c20e2c0dc90750eba09243a8946f1a8e2e3a0afc15915da07441c58547021a067c582815d0dfe06e42a0875d17e6057a144c369070a056426382890b2614c494f869105da1bac08d829710410bb6ad68b2085130da43f687ef1fda1d447eb8289153d0b3608d8289870a090c14442b583e256b45c54161837606e402b8139029a1d042bb890f02c2250a159c11b053f0e141fd829784861fda08dc1590ea21d643d5882d2a9a1ba4190811a84f31ea43d582558ea2090a126c1b904873fb40dd87fd0b39082e19b82bb040e35fc86794d9003e03f46ea41fbab5a2e620f7cb9902c22d820e8caed02e62c020bfcfed0f520da414484b715f1057e57d946f15f90446012800502ca04440af8fed0fda164c1b482cc82bf53341c283a1066e05642c88fd7041606ec0ae80e7033a06643b585470116102c03b87110d7a07ec78d411182ca057c03b81112b59057e0888025000a057ca668593094a1c820afc373000a12ec2a3815f004a0cdc0ac817f06de074441095a30dda1a44320946105c213c48c981ef057e422408f8fca82ff009403e9251000a151c19b816502b207443a7817f0ec220e42fa417fa65e43ec0ae80e7033e025c051808b0566007cad0817f0f21044601281650fda3fb408880771d32082c0e885392a4107460128337000a05640e8420b866e5262088c7ed1fda00940028547066e0564088819c83a30e5c1b98fe71fda41fc4c4820b03a1057e0b282430ad605941218593004a0cdc002815900fa093429884c70a82172497786af107244643b0815d033e028c466837102bd093625289d8848705943f68fe704864d9c03b4243804a01f49b585c8840305cc57c41d1852e1a741a44165800a043440087b480a329946a18a8c803b07945324005800a0594082805128fe28ec1c3873527ca0f0451c801d14850596002816503a214e42e741d1800a05941ab805106f61b7c92881d105760cac86783e907be05dc3c6801e83a300140b28201072a001412a8165800a0144053c5930fea1ca43f787510fda3fb4a3f816503060e141b494ef1fae3f64abb954d060e015c09c802b01520f040534183878a2c020b2c5930fea1ca43f787510fda3fb4a3f84f7003a565c1c2836929de3f5c7ec95772a9a0c1c02b8139005602a4053c1650e9615d40e882ec800b04140028051048604fc29881050486554c928838710261a1405394f31a8e33bc3a78fe70569029e1bd865b06aa16147b482790d36040408f81bf049a19f424280a70c1e17da09fc105027e060c00e85930fde1d446a38387078229fa00ec37b06561b7c1f488cb0d360aec987920b219e0e6c0bb8545003a17e20c1c36d0b261fbc3a88d4728ae297209fc10506f60d547b4869b023e0934053818305760cac1cd8215027d060ea3f8387129e060ca954243a8fe18e406fd47f0b261fbc3a88d4714d2196caac837b0dbe0aec195839b219e0fa4465920b261e1a6c00e85f9023e085406f8316827f193418b400585de04fc02882f506da090c1bd947f094a14c41c286df07820b347eb90fb02ba039c002827906b61d6c14f8b6c86b70e146a387a519dd001601282fb00090bd61ca813e85df04fc29e838506da164ca778f7120ea1fb43f786c500ae1d4440b83bb0fb904fe028813f28fe0bd4a7b82ef13fa00943a6905507910bbea3f82f529ee0e4c1e08b9124a20bbc24e8b8885eb0e4c63e907527ca1a9c0ae855716b504fe028853d027d0bbe32d8279016a04041f1801e827f0e4ca3f859318fa41d43f686a702ba3f9c2ab848b09ee4bbc09f429f813e0cac1f4819e827f164c3f7875106da4f4483a8057102e1f7203ec39b05e901460828051027e2904082807c827f04fc02881e506e24e4c1ad8afe80070e141b8859329de41d43f787511fe6205c0d781b10b3a1bac376814b0152175426480030efe201c22d84590c8d09569c9861a827f01449c98b05070a524c22b94ef20ea1994073815d06420c8c54f949515f1014602881e52726014409f81050b8d01461b6813f00a204149c98a710b261f944268387053e1fb43f786a70ea228d4ad085db04aa2994177879e853f0e1c5e5413f80a204fc9c9836d0b261fbc3a88ff30dda358437a413f80a24e4c121813f1729090e2c987ef0ea256841b687ed1fda0e1488694ef129e3f5c12a80571fce4cfc176413fa726164c3f787510fda3f9c7f6895107264f9499790fb267e04fa028c051020a540402881050a7a4e4c0f28a6a82bf053c3538393265e43ec0ae805702be14ac2d2907b1311053e88c9315029e33920b6cce5265e2624353824280a301449c986030a7a15043c48ba720aa2b62028c36d12fa14f49c9805103ca2e24a7b9515013e49440b6875d0ec23fcc41c829e82db24ec99790fb0b3a039c3a781311fce06fc977898904260f22028c4a502da) (ReplayFast.packedGroup 6 0x4e4c06e800b003a000c002824501de03d41bc871b263a053c1c983c125de050a0a7c83320820bba0a1cb6116b22d74187854d099503d600e800301de027c1c2898f06461c6c0f28ab681bb1644005871100060704002400b833e000c002824509ca0074077864501ba002c05b92a701ea053c0a1951527c9050e9288142829f12745ac401d800a4e4c00180050e5e00740a78a7106f2074452c81d7a5de410441941d18e5e07a4514414f80060014397801d048a1394324401d829e000c002872f0b221c441bc801d03830cac66f81c0829f000c002872f01de002c1c38645029e0d0200ec1d1096e00720e8c7a90f563f9c82084a6833f55ec001414f8e3654aa093c15d030503be0779393094203bc09381d100061cbc0cf81d7072a4bbc357892b170e07d41b8814e83af2dac0f28b5683a3000c397819f01060e6c0f49065042a084c0ec92ae824f128400180ef0e5e0914322800b09ca02dc09381d1072a1bea0e8cb5701eb03d4abb412794ce202c52d40ef8942049c98b83c101dd067e53381e514f5049e09380028287050c3b741838aa6198a0bfc32b038105d632f81d501ae05cc7a781c3026604dc22f932882e7197c06b925682cf0fdcaaf40c5818a0c520b2c32b07d1058e1548266808b07cc02241498b0205220b0c90d0db501360d2804c824f1cbc09340ff813e154c1f080ff089e252422a415f82be39ac1308e6482bf3d146198f6a82a302749df94df027f075c0d14139813e1fac661412fa6ce2e6208dc177200504462a39028821b35fc0124109804a04160b48150818b06a406240ff813e0f84a37844f07fe045a07ac74f01bf3fb47f38312818b16042bc845f062902ee9ee80ff01f6045c0b88547054e12ec00d40a7a5da277203ec331276d01d69f180c080af0d7c31f404b98e24bba012c0b5095a04040df9377003d000e001800581de1bf403a4003800a009402585d904160cac03e80570006041451a897d145a0c2c3f795ad0b2614c42a086008097015c025836900060414a2b801c80fb015c0258003020a01f202bc1050006012c0028801021a015c1b4813f0a72515c5304057948653ec51c85390f2500960b28025066e012c1d0859100ae03043888efd1dd60e8c1e0407d83ca291a02bc005004a041402594cd02ca0cdc00181590a8e12ec03e81e1014e25f40b185812326087434887ab0706015a053d4fb147a150477840578cf62692025c003000a0564082939314760db40258a7112fa29a402b8a6d2b5a1fbc3a88ff31a7e02dc26784a114cd015e2c08a7102b2151c25d946f0431012e9c9810d14da14e406f400382120e140028111098e0da40018057041603d4088805704160aec19590cf07360014400804b0212056405d929f0d461a7408f876729ea0e1483a80a702ba024415540bb80ae0cac29884b880af000c025810906d20e140888005098e02ec062805701eb0fec14f87fd023614c43994057898e059c02b87a90ff6054a062c00502220424025800301760da41c281590d4247c41418139070a164c4a790750fca1fbc17b87511a8e2ac205dc369070a131c10480bb07f61ff47f687331fae14c407a40bb813a0564053853102be05747eb875d1fda1d443f695771a8e02dc05d94852b5a551205dcb73086e2eba053c59329de1fbc0738751025e55da001c04b02120014088800310020cac10582888007012c0848369070a001426380c5014e0a2405d8321000655341d685310f52046c12140a782120da41c28111000a056435091f10506029c09cc531253e13c4190878302590316025810906d20e140888005098e0274104812d0176000c12690ea81770804590404b82120da40888005098e151c928810d0bb2058402582b300af0e140b387a90f563fb43a88fd703763f64abb8d4701ce015c09c80b7018a02ec0a681310e8202440428577003e02d44bf4167896e2ada025c10d24a2151c1b48385013a057c096815d02ea3f5c3ae8fed0ea20fecabb8d47016e04c407e804b06462dca0b0c005021a151c0848369070a0444263817f1fae05740af82cd000a0424086839515f1057e04e93f2821300149c9810902be17640b0816712fa05cc2c98531056a12c20b9c97d000a20049c994930bb20aec19590cf02b21fbc3a88ff30dd61bb43488d61090e4a7c5c58553080e50bc5bf4167a726200419584f903f505860028109272617640c1410982be04449c9800502b2059c0e88109052e25f40cf816102e6164a0b0c1d106da131c3f687ef1fda1d447f981b1035e1bac37680c501760984131869102c213c41c58d0d16ba14e479f419f92fa0db40889393000a131c29885930fda1fbc7f687511fe606c40d786ed016e031405d895f0c820bb40b04109a72605642c186a10df247c414186750cf21af48748109033e164c37d8531013e114c22a84ef09ea10041f284bf078d067e3f687ef1fce1d446a3871f1715059e0af9393000a0564263854709760434a49819f049225f41c981670b2609343758691232624cc363814e849b20844158fed075e09320b3d493098e059c3f64249821a151c9c9815904aa164c124946f05df12745c7425589961fb20cfc4c715da231c582838b0e66150457d946f093a2bf20b3c7ef04aa059a0afc00502224e4c19b809d0416057c0cf8209052e25f417785930a62))))) (q (q (q (ReplayFast.packedGroup 6 0x12e41b4820f07020e541d6937110761ca41d3804d2a2e0c2a026c0152af60fa432e869105964c04026853f09621c6c0f74013802a004c45e86f70b060fa43488467094a0e541d6805d00324f6c9ee8c4306a20a3414b830a8027005400986f907d1004e0098691002a0d840e2c467094a0e5402e83ad003216340b881c51886039c3f184a0802700541b0801301c202fc1858015041e0cdc73945b188ce12e428c45658d2e14d49c745618f3a10222a9c5610aa6159471545a58d5a175a2c9c5b12be516462aa83d5013e13c409a45858afe005222fc39b268902fe05f80c908bd160612980bf140915de31386568aeb0e1c1c882ec8ad71abc21f44b189620c2a2b2c561083638ca2b0c553086210647164553886a10cc3d844418882473a2a2c55f248515069ab832489fb445401483f289f713ec27e8ebe8a7b1af429cc093000114ce1b5940681130f141bb8267011206f2269c56123ad0ebe36193a884d315f4134936285fb056417e432d904220ac7f683af1f124f24abb417b8a6a12cc196405d870e4cfc41a9057276614d425986ad0a0a017439188330faa20bc98084d30db20c8c90985fb082a05ea28cc38728a51446353821283bf16242a581de8a13010c8f24501a7c2131e0218136849b131c2b384ef049a4dd227cc35b002a0d82279c69710310d9e15d836726b513c6095813e89cb059490542a5856a079c1538987019a0a944014317841e005418b83cd84160c4a18bc20f121a0e6c190820b057607ec74f81e507f60c5a15cc71d0571083e272820f064602e4252420f89ca02e41858321041e0eb417d85c50941083e15d83cd27be4f8c6378e7d01ce083c25087e322a235bc1b044e58172119a26dc0cb0f6d13562f185e90d050ede4198839262a1d447f98761260a0eda267c5b92249086e042809d04351126224803d07e50c7e1cd86b7063d000e001928e802b000c00a44cb80062472264c003122912e600189388963000c61c44ab80064b2a253c00310dd129600189f48943000c4f3449d80062baa24cc00314a912260018b54890f000c5d844678006280222fc0031425116e0018b2c88af000c5b8443f80062da2200c00316bd0fae0018b7c87d3000c50c43e580062a1a1f1c00317250f5e0018bb687a7000c54543c980062e5a1e3c00317710f160018a788783000c54043bb8006298a1dcc00314dd0eb600189b08713000c5cd438380062e321bbc00317090d8600189d686bf000c57b435b80062c8a1abc00314890d560018b14868f000c581434180062b6a18cc00315550c5e0018a9c862b000c55a431380062b7a187c00315a50c2e00189c4860f000c56542f98006288217ac003168d0bbe0018b5085db000c59c42cd80062a3a133c003175508760018ba083df000c50541bd80062d0a097c0031619049e1c983cb10661d7467281b90d4e1e52084c0ab025652ba07ec0031736042407e854b173103f60018b9b024e29c49758b3b021214c407e8b870d5a509c41a883720ae1c9421f4127824e000c5c78109173615440de412781fa2e1c1fc81090a62049c82b8835025d04261668a7104ce2e6407e8b8707f20bb45c783930a761ab499f8835106e20e482b87250ec214142848559096608740f78b9502122cea176c0fd09362e1a166c00304ce2e645cd858b26c62e3c0de80031736162c1eb4267800603f45c38b9b0b124d8c24d8b8e838315242c4936281fb000c5cd81c10eee00a407e8a708383000c5cd857d0af62e3c5ca81c105da2e620e0c0031736152404f813719860b3409f416790721d8441b872501ee19ac1a68167093106f61768b94824f000c3568b9b0a0a12cc2a88b9481fb2e641c981c1000603f45ca8b9b0fbe027c2aa93b309ee05740f7832b034103f60018b9b0ec20e4c27b854f221616842b4809f0d5a03f459d8267171e42ec1f086790f2e430a07ec09f1986039c08080fd024e06f2133c39308b219ac133870685db1fa453880031736162c0788b9526322d849758b3b07121fc2097c003173615f49d4812e859b0cdc56142c38dc21b8c03842b583ce0de480d831924150ace1a2922e8557019c2054247854e0a5c1228247298e541400f42a786f20cdca5a89090b96189c15f8124853f43f46f4429d821e42ba12bc00304ad0a5e2da931120350a261c3936907f50a0e1cd82f9004909e622c92ed04cf20cc41b88390efe1c943b0821c84ab01b48fc42498f8e119c0004243870a0da43dd82790e2508fe9c292ec843b0d3433580f70a0108663568752842b196c0098605053a4d62109c2130ce6345c7c586cf1f9d084e34887e11a2e3f1c36a8f8c8413478c2954201858608fc21a84291f3907d60fa80030f0107ee0018a3283eb000c50089d70552279a0f9c00329a907a60018ac083c33ae403841d1893e2dfa0b7c00307a501962c584d480631a3433786b88017081ca4b400596f2000e00180050016091401881d1073e01941bc8f4d02de0cac1e68c850fb10746002939303a207840f485ff06ee29620f4c003000a4e4c2c8853302fd0796180836102fd07861e281d080cb1af403281d18006002c39e41c190724cfa0b1c1631359067e308831a82c703b4528414f868e56720a1c00720ed03d6065867e81df462466140dd8c82058a00ecff30ea20dc499281b30c8202dc918400b800a) (q (ReplayFast.packedGroup 6 0x54e149803482a31ab406040bb811206f40a980bb02a215440b694df01ce43ec98a875d0d5a3fcc5d48c611749054604481bd02a602ec123859b019a0e1c1b4832b02a22b340b681590499091e04480cd0af605b41958150817702242c493a90a96157c67980ba82a702241c381532752152c88a855f003629ec53a901f26de0c8419181471b4600d20a9c15301120e1c066931914f629dc51587e706620a9451e41538112054c12380cd263229ec53b8a2b00b2537c9df833114ea15442784247a752152c2af857d003629ca0a9c08902a616249d4854b222a157c2be8cf3174609ec5ce4153870e03340a98b9f17522b2404e863b277e0cc40868b0b039606645a082a9028e14ca0a9c387267e1ab441c93150ec2039c0dc94df02ba2b140b68153095906f604483870afe442408e870926824ea42a88215037a2e745398b9f02f61ab42479314837b02249a085510afe4ea408e8387037a29dc9d68a74837b037c044870922124d042a882150afe4ea4066874f2aee0cac850846b1e1902ee3a787a9048d02262658089006a0c8c00a83a104ce0dac05d4089802a0e841338161078a0e1404481bd062e090e80f824281130584137812f002a0e8413f82a9011109be00a8267010609bc0de872f078a0de40bf846109561f42137c0150742099c1b5826f006a0c8c05d426f802a099c195837902c20aec67083c50eba42aa123c3951fb21eec01a81470642368a027c3931fda3f9c997870326ce0574353804f018108fe4be826682e700d4041817e81870454a199577043a02dc06193432866045411f87ab0e5220ec5d18ff302e631845ce423f97460e1c1b483a9064208145624173974608741c383cb267e03020b6cacd158e016456440c38b025002047d2972b4d00d60618b57006a05cc52d403581862d5c0478b6b006a10fc9758b2706d6033488a823f16c9030e21f870f0b42152c0664035806a2d5c0618b6b13da56bc24f8b6281870dc401a8b5713da10fc0b68b63189a1d3c3aa87591fda1e14416870f01862c9c1cb85a7214e22845778641048a0ed2061c03516ae27b421f80c315de0d948558a5a82db091c52d803516ae27b46498f870b8a1d74593875129164f3c577403582da09bc01a8a5a84df05b4123c43f045b162c1a180cc82db08b45b589ed16c62044577816d14b62abc12393dd019908b621f822d26862bba116c9ed055e3bac384843e82e710fc0b68b630afa05ca0fac6c90dd505ce9d480cc82db0da41c3915913da10fc0478b6b019a0cb4093930516c9023e21f87090afe10fc99580cc806b1714593803513da10fc0b98aef02d6023c5b5416b8e120ef2047c5c5164e10fc1c3828907f62d9c7f68fe70a9605b201ac5c5164e10fc1c38f870eba3fb43d483cf15de4d0c81a8b6a803b0cdc84d81f5031604dc00e816b00de04d418692c3037e023c9568035002a4f2a01ac5890a8a00d20fac01d061a09bc00e818b213601d4116915b03ea188a137c5890a8a0cdc01a422d80ea456c47c80430402132a0fac0ab031d06ee1f895d507dd063e09a8de900e90076836909b0316114c00e830d019b4cb41ae401da136062c2a9400b8736002a002c1ef06ea56c419a9031069e0dfc0fa80850026007415980cd011e202492882e1000a1a44984401d83ea0214818834f066a0dd400e80cd04de063a00ed3810cf21904818835103ea0dd4ad8801327260dfc1a79441066a09cc09981bb028e064c16d801d1066083c2888ce48377039c17086910dce20847f68fe70376083e976849883eb083c296903106a20dd498e95b1002651049c98335063207ec18781f504f2051c1a0822d09360c1a107d0312b62004ca209393066a4e0433c82b30fb604d4066856d0332051c18c81f5803a156a0f7c0b900eb01d41d681ef08ce083c1c2836903ea07bc03a83ad08ce0e5425282fb061507d660d84a083df07bc95284a483df01d41d682e9094e004c1b884b9076e4bba03ac1ef2882119c1b4820f0a321ab403a41efa882119c1b4820f0b6107ae3848c4e83ab1c3c13541d38d4254620e2c54b033506de1c4838312fa0d1a07bc0051ef102fe1b5836f068d02ee1bb9455087d004e05c8012809b028ca4d4013802601343888013009a0be418980bb07120fac19b8323017e0f1c358947a81770e2405d82cd06d212241f583810626027407b80e703860d6c12082a9036e1f0a0e1c33717923114035956281ef0fac2448313066e027485580f70ec21cb41ad8bc9054e1c6c0f381eb20d6099c138832307e23a746f584171d3502ee24483eb0386056405d83c70d6619aca2f883520ae0c4c04e8337299a40040cc82670a62057497a41c389120fac1eb8389070219ac0e283c709b2517c22c8837090e1e2c0e1835b0552441418980e729bd07161c493dd0a6e0354073854d01221f8c1ad81d50a0d02fe6218395059901761a282a2809b004c17c83eb009a0d6c9c9944109120b341b681d2809b0dd43578335272640c4a20848906a20b34672931d12d220e424383c70ec20d3424d815d0136099a009c013002a533c1854013802a12942338381041e004c25c8369072a0eb49b8883b0e520e9c026836103ea310c18586bd06f60cdc02e8f3123e209841f48e71038a1744070405d802a19e4378865b1f22038405f8e6e809b197400a8467094a) (ReplayFast.packedGroup 6 0x97e19882a484bb0cdc15a42018402542a0f6c32b06cd01160f6804484a3442400a4249a6820052123c0fd140508fe0b580d8845b0f0c06c42238bc6112208ec11d002908861b8859c843f06345e74203a39e4a140e441ad8a9e1514838417d884a00d20a0d297011103b627d8ebd0a063f1a075c24918b502ce75d8fab09fe3ee204ac0eb01da2892039c8d509ae1a5c19d87d7267500fe84490a128c2137435183f109a24002006c00d044618741018073026a01d2006c049007e025414c800d0cf901ce2f8804900e61874837805f8b4613f2006c61d234e00349538479012a0a4414a822300be0124689861d047e05042b380b3057a0b249d1414180be050204ac00d254e088c04a822100be0124689907b20d605f40d6821f08e6206c28d8dc7001a087c08790d7012a1db483d421f8be2025483d8223001a4a9c0be81ad087218748d3906b0c3a087c3b89359090a14a422e844a843f01cc055821f022506b62be847b035905f6835861d045a05f48d3422d8092344c00692a70446017c83d80950c3a01cc00f80ab045a0c248d3823f8a3a148419f422d8afa06b63b68074801b088c02f80491a261874101823f048e137c0d68251001902ce6898073003e1d7c0598075045a15e20d6c61d00e6017c0248d13047e091c26f907b0446080c0d68251815602cc2bc822d026e01d2123c09504421874101907b0872068a11fd07b08720254110861d0406139c0d142238c3a080c8ad81150092344c30e80730be2017c11180ab003e08fc8cc824708ea427c83742478986131412a8512847f0454876422d8c3a01cc2c4906e844718741018de8843b02248b3868084030abcab541fd8eca17320fcc4970069074e059813283a3133476e41cd889e03e607c80348023005c00881128393080422a803482b7056c0e941bd8b0a15fc0f7418187f200d20b6c16d080d05e6544897d1481040604f8cc30aaa0f54080817927c2435c02195030cf905e633b91f9019905ce3568018825741b48fc906f080e05b4150862508fa04ac22a416da3f24c2c837415789160abc2d24153985e054c731825f1ced054e12e82611e85050626080ca81f727044e38059137503a62578276819b114c2a98034818713541f940bb89c646a4044c451084600d605d808901860ddc01a83c3170e03a42bd80cd01f602dc69f874f009e43bc53340fb8112030c07480fb064a0dda07dc0c301120ddc01a83c3170e03344fc8641243a228457d865f16fd03a6061808906ee154401a40bb8112030c06681d113f100d60618089006a299c06689f906ee4c6411681d0806b030c0448b81019a27e41bb80351706162405d8b870d2e020c98292d710422bec2a58fed1fce33cc99a92ef0ae6054c59840bb8186022401a8141170500d60618089019a27e40da80350eba02ea01ac0c301122e041288035019a27e43a893cf15f61ab481c9315170e03a41d28b30819b055c07d80cc82af03ec01a808901860ddc0ab8a67023a44545c38b8126a64c120abc08901860ddc88a80c301122e0404480c306ee162407d80350d5e33944198ff3260a44245c340fb8112030c1bb80fb14ce055c5c3816d1706049c5c0936f028e152ca12416d8112030c1bb80fb02ae2e1c5338371072640e45c0857b0aa2056412680f082af030c04480fb14ce0ddc2bf93a91706055c2988551170212cc356839326ce4c54178883520ae124c28241578112030c9a0837682830ddc384808901860ec41bb40fb8112030c1bb858b25d60e749f181f90392071c8259109170603ec0ae817902ae030c0448b87267e1fcc4198b811fe64c9432081cd02922bec3f38b7e8187030c9c0412f8716456206cc01503dd030e061870f002603642b59441078a07bc066897d262a0874073925109590366002812e81871c3c061821d000a04bc427823e81871c3c06195af04cd030e1939441078902ee044828b14cd02260a080d901760e1c0b98089139e1984381408982e644ac0c08173028206f406c9017070e02241d081fd0e0614640b6883306422b943a88ff307ba4c948e28a97018602dc32086910906556c032418182e603641c38a3d27560f3a0b9c18102e61a9c0a081bd01b2405c1c380890742204c51e80eb05164564a35875d160e19a43a88ff30afa0f7499291c5016e190434884850ee248ec33e8a9708ba15da0c0c1730d4e050406c80bb070e02244e789a90952277c1fd828903c63fb47f380c1006a43ec99787050b12039c24a815d0cd240bc3cc907b29b905ce0c080bb01b2273c240817313bd06060a080d902da07f45728173873e02242c580bb038e1abc3568035030203020b6c5a9028306f406c901701760e1c5068b0f055e0eac3d48fed1fce4cfc060918b119229ec9f1803481b305b40de822301b229ec1b48893168a0e540b940d9837a088c06c8ba3034a05b42078b45159a0e7c0a040d9837a088c0b680d906d215c45a24223844611dc01a422386d605b405d8387011207941bc82bb04461ea43d58fe70ea23fcc99f8d3f1a9e4c948e280c1016e051c320869107960b94ab880c28447020c0b6873702fe2a920f2c329044505b60b68035064602ec0de8a0d070e1eecaca8dab0f5202dc3208fe724ae4bb44ef416d811202ec1bc81bd141a0dac1c383a126320aec19589a9044633840f295372805))) (q (ReplayFast.packedGroup 6 0x122a091ce010246396214ac4f704a5099613280b8850302e41cf93db04cb4c64129c1150f69055e35e8157000109463598400845f0a640be8e12845b09fc14c8e1484530a6470c42278b5a102210cc0a30051081606c9066840333fc18d41db800e0fca0e8d1151e3a06ec1458f0e839f3c0c0be8f1c807f164401f41bba39e1cec09a41459e1a0a9413881451e5906ae08181ab0376115c191838106d60ea43d594c503ce0c3a0ddc1030356079418741ab81b2121a081c1ab1622040c3d581bb1fe6318458b410382060d541b4838722920eac578820115324c6417d8a3e83770d543d48fe726e60cf458941ab845a0d542a88159035506b635680768357040c4e883550cb2515c5789319284a28fc03b811d82324dca081c10315ce04740d58af0823b0d5419183950d5e28fc08e8bc5162e2c4402c84f30c5a2c4a0d5c3552632171451f4103820606ac51f81ad15e20cac1b48700835b040c1ca8a3e83570c8c578820b153106a61909169106505e61b481aa82eb089c11480cc82d7127c553412b825629ac1f284b5145d04ae05089ad025605ac3d08a7c82d70f940ba816b151105d63728175025702844d682af03522902086c54903d5028651783e5096a29ac0508a51035229040d682a902e902861f28d77035229040bc8a7d0afa043405093a914be1af42038a850d5e0c8c0c083371f0502861f280a10c5e1554066857d277e4ea46bb812a82f306b41298178835b0e1c1f281ad14fa09442c487c1150906b60b583e483530f949a18a89035220b48e293250d2219040d69595016e516c51741ad8642320451741a98e521d643dd8d3f064202dc1028a2e82eb2a241b5838702ea26b440983ab102a29043d487ab0c823f9c3a88d3f016e4bb492b8a5082eb2a241b5838707ca06a4520817914fa15f49d48a85267e1ecc419883b06463fcc52f8a2f238a04349df869114a202dc0ba41a995120dac1c381a9101a29420d4ca2f0c760e1c53e944b135a11840bc417584821ca43ac8787104606cc1328321250d058e99f83c8828b4a1478d40eb895607a202ac05513fa01d42c480190b16269c2a880eb00aa27f41e1807480ab015403a85890032162c4d39039047e091a02ac05513f601d42c4801908b2162c4d38393028a0bc44fe414580ea162400c858b134e15440a280eb848e4d9c81b80ea828b01d42a8858900321ab49a18709139a03241358297030239d428f8e7a80ab01d40a289fd0aa201520a2c07513f611642c589a707261624178801880ab02dc03a85890032162c4d3856701c24d0c123936706e220cc02a87510d2206cc0a387d281d701d42b391c50d2205643e9407ba3ee1f4c309807a805300a40f98197050100a60f98197032200a40b180eb0b124d8c0dd40eb805205140c58197065603aa0a2c163007a00a40a2821903e6062c0cb8191010a168426985450612544c2be8175037e0ce49d491cf064a076c33c94f11dc63b8414a8ede82c700a40a2821903e6062c0cb8191248a058c12482f90642473c13984cf053629ac48c8a8482c700a40f9818b032e0cac0b193a901d5058e0cb832b005207cc0c5824d01d703048e786bd01d500a60a2821903e6062c0cb81910642027c0d4826b0e121514a8981cf035a058c12591f7065600a42b1857d045e0a6c3489447058e0b3c000826706c6122c0b9837f11821c545414029813e07cc19580290f6906b60cb81f3013e062c21e830d059203020b1c09f043205140c8819703e609ac3848163065607420b1c1ad02c507460e885890f690746a7f832122160744117ca6b0652297a0a2c1f30316065c0c883210b164c648e98145038e4d8c1df837f073e08bca0687772216157c3da9111061a511c14d8abd065a2d3c23b8b28865b0da41d487a91fce0cb497789f0865b103c567429b8f8a0a6a0b1c10f29fe3a140e8816286530e041b484b70f563fcc34788c1071e2a0a13cc151000106a60d481a7039d09ce13c8f111e3a09cc7814327854a03b478042c9864e03aa0ddc03d037509e613c829505923bfa13ccf0f04f23c0210cc21906310c9e19586bc86330cac29e4219843207cc0c5819705f109ee995824d8abe1b0c9708c36843307cc0cb8191013e09ec060824d06420862126c26b0e1203046d0824720720dc41c989fd0af6093488543138642246213dc1f30316065c13d80290d861a9c895427b8322065c0c581f3013e0c4c2c48321005244242af86c30d4e1d4c4fe824719e609ea18ac75313750c4e2bd93ed061b162421e85450a4d0c2e1508aa2861300f40af83ee860f0c1c13f82711f450c1e7d8817d1f2d057e2bd873082a7057c13f815285f316242a2840d04cd076e3af81da84d3150413442cb893e2aea117c191032e062c0f981450b16071c1cf828d23a505162c581c7069e474c048822f0a8a0512121c6ad0a3107ce1958197066a0c840f483150702132404f808503e607ec06c8243062507ce06c85370e2207cc1a086bd080e06047df4035885a00d2164c42b00690af62518034856b126c01a42b3885200d2152c42700690a662198034852f14ec01a4295883e00d2148c41d00690a2e20d803484ff106401a4279882a00d2139c413006909c6208803484df10d401a40ed886200d2059c0ed016501ce29a807284cf152c1d7417b870e05ea130c32b09c9) (q (ReplayFast.packedGroup 6 0x471434882e505be051c190865302f2029a00dc065139a055c1b4801b13a601d409389a1072a272c0ad89c90e122764675930682b7049c4d082fb1369049e03a931928ae272a00dc15700ea1c24022801900ea12ec2bd854b13b2049c4d087770035055e022801900ea055c97389d282af01944e6815713b253a49838ff300ea0e1c18e919713964c644da89a105f60a1c4e44157808a00641d8807480cb055c03a404580ea01144e684b51369011602289d902b6268403284771395056e9b988390ec220cc3a8804513b201641c386ad109206e41109314808b01144e59373106601944d0880113a612cc0bd8e8d09261dfa032d31900e901161bd86df09ee01d4174838106461ac421b89a1034a162c35e9373106a1e6c82b8281073e01940e3815d06064ecc15b89d306c6332c2a8804502b50a061d0807506d21ecc55187090e7d03261ab80c90781078e1c181e308ad09961ba824521c60e5c162908c84bb0e4c1c383b884a7171422d424d870e3f749b8416182c207ba0f9c09d03e5092e34b812a804f009ca0d868a848337f41488efe846b0acc702410382062bf2103c207048d08be1178dfd054a380a117c26f05663c0a112d37f066e4d94404420d841a09c41488e28841b38c41598f9a840f190c54a420185660a647cf41e1a8ee0b8c2dc8630839f085c08b8308806b00d414c8e2883673c347928035806a38220d8cf0d04e23c6a0d5c60f0f5905a69558217026d03d61178f5f0566385a05ac0b50a9605dc195824d0341032e19381ce816b07bc0bb832b016a41ec222831b0a2a068205ad2a5037a1c4405a81770aba157c29785270d4e1adc35a85470b0e185c06580f529261a0c412866901964a942ba92510ce216bc3188c3d2aba136c241820d016e25d41a28763028e06cca22874e816b05dc928832b254a06f415d855d0abe155c867831f0e221ad484185270a8e161c07a80b509b60b5408f413b8aba157c09d414d829a3c0c1388f10829b0a941458efe827743c42924119891225f424e400380061264166835700571b74120802b0f5504363158dd880570dc43a88ff30efa353c69f91c5260a00ac09d814d0d260ae2084cff10f7503a600a8074812b202404a816903960ce409b409586560aec0cc87af013a0d14029407d83560e0a03bc12503c101a603b81152a1a0e1455180310bbe1a9c08c933f0c960302018c07d021202e401882bd0d7a16240348077022a081a034c6bd00c201a40368619076501f603e811500ee0254a7f850f021101f615e810901721af40e08109057a37a404680b90d7a043408a809901d201f48b1837f016e01dc09782010e89042612982bd017207040d88de9005204220d8c1b100ee045403482079eb603a20d8c0b9022a0a5413380c0821306c497981211d0e042476d41b180ee54ac05c8077022a03a40709343025e0e8c1004181957a1a5c56140e980ee02e40c081150362081c074950d044a11fc54a4225855e0e5454940e98cbe03a4883420780ee045414e41b180ee06c41c382011016289a100c3690402515c558420186d245620d8c181059504be5148ac3155a2aec1b8812e831319e40e441818172055e19a903a8287000444d86cf0d9a3c72018c115006215540f74031817200c481d854b00621c9c08a80c080734a5caae8143046900c60ab80b90a96154401c80310662050405c80310072189c19881150a9601dc0c081b10016176c103818922a208d41a485ed18f106c608a915b1cda37a20c0c62b0c4e0b0c08a8bc902fe0974106829e82af02e42a58252828308ec11e8cff028100e605c854b02ae045405c854b007200c403b915b1bd25134880837904a607b408741578656094a01cc11503de04542a580c10aa200c403b80391546094c15d832b219e055c2dc912522a2102c00081811dde1b34788416ba9b654920abc2bb0656433c08a86df06f60f7c0b292b709d100e62a5855100624d0c2dc825306560de415d808f224a10140444031822a064c0c68197006202e42a8854b09d6055c0b591330b7244940d8803906f20294a0690af11e208941588353040108962be865f243e3f4c33842018526094a0d8c1151546094c8a8855682d7045417183492a46575c0b5834506f208920b5d35b04a5055e05c8031022a055c9a18aa282af02e42a5803100ee04540ab8d23204242ba0abc11506fa0ac41cd8252806302e40c68031215e04542a58551012e022c0cb819300ee101c0b58157042e06c409082711d1106c60908e8a82af42bc0ab8115018219440d894950ef506c632f829b23ba039486285ad0b5e19c416b4157816e045406d80ad02ae31e4a758393292631540d8416b8e1215fc9a1859f042a038203ec24b048a036a018c077031a065c2a58c2504a6002e005807d0062331a091d0d9040101de14080b9263201dc091854b031a573414d412384ca02e42c5936319ee048c16580b90502048c2c59363055a05aa091c0b900ee05c405182f880ef0a5c091833700ed048e14b80b92632162c140854b20260e6414d407781724c642c58281022a4d8c03b870f15460a6c1bc93db02e24f741a8951f051a41f203bc0b90b164d8c1df93190502045413588b10abe006c03b829b06ca03840914297817240ec163931905020a6a091c29702450b1e2a5905085371af42e68001055a) (ReplayFast.packedGroup 6 0x44698c8002821b40ec0014109a22a000a07ec5a3000503de2c4800281d7165400140e98a86000a06fc551000503762a5800281b315ec00140c98aaa000a063c7090005030e2c58002817f1c3c00140bb8b42000a05cc59f0005026e2cd800280fb166400140758b2e000a030c57d000501360be8f7a806b000c01a9363013e013478780f102d209c4780404d800600d49b1809f000603c40b4804b84fe05f477f4035a44e000c9b1809f01e205a4065402f8006074413f80ed1e210096356824c80273c7c13f8f14802304547608edd1bf2170c7674005800a0acc1528e3e800b3ea41378e268007000c0128013018600141dd838d25de20cc3a88d3f016e00bc1a582650006004c00280c307764bbc0088832805f1d4469f80c306ae00bc06440119fe64c9432080c3238a092c3a88d3f016e02e403a8133026e0044030814917e60f02017c37106e61d447f98d3f264a02dc32084831ac2098c12d8ec10efa343415b833319c10016001802506e6004c05c807501d2001419a939304ae40c4928834f19c220cc3ae939721f619a407394df026a12b486080350b820462001d2a5000600bc1a380b901d21c4406183b9048e3bac06f846e805f000c05c80752b62097c0f4400380960e8401282e900fa0dac05c80e9070e030c01783d304864dcc1908317106645a4001402f80960e840128387009a0c5c2e2802f293e0bba026c3a100fa0dac05c80e90e220e1c81386690cfe19046d5404b874200940bb8015017201d4195809a806b171417a402f81720094061802f00fa0e1c03a80350096005201ac0c3017200bc012838700fa01d401a804b813e04c405b8d3f2b2a1d3c7f38317041d00d619580c301720e1c03a8083006a04c405b8d3f0e9e1d647f3882d041e1c14374839b0f4605fc10586690d2202ec93582a2806b030c05c8075013a07ea017c07d017201d45ff874f0eb220b43a887ab00fa0dac7f382eb03ea3392012c02f004a02e403a803500963e2407394df0955012e05c807500fa1d743a8804b24e64efa025c0eb005f009405c807500fa00d41b5810901b207cc0964025818607ec0618035017203a41dd802f00ea01f404e871125de20cca6f93bf1fe63184095846106ae429c1e08025009a069c25f808301ba11d4928858e805f02e403a804b017e027401a804b0186126405f80b900ea00bc15483570386537a05fc0c303f500e61168e1705223d92017c0b901d21c4407b8039018e18bc01740399c3215342a3826f05663ddc7b183370c4e00e2025c03500fa11dc12940358802030c1dc8035079225a41768251021202e403a80e90e22058c35e88390ec24ff4073848f1986063c2b08fbe806b13dc03e837101860ee420080b901d21c4497788331fe64c1c37583e30d221a4c2a384bb02b2464c2778383006a157422c804b1ee63ab43bf8167027901f605c80e900ea03f400980c3059a01f427c84a9079a122203ec013017203a403a80c3059a171424482450602117c0ec40358026030c01a807d03c60f0201ac0bf006a03ac08640bf817202fc08480e9006a06dc5f980eb25450436009810901860de4086840103ae05ba086d59308da36aa01ac337017201d404e810d002603a438880c308ca25f401a835706be0e540db4035854e1c6c1f880348213030c12e40d9817203a434a402fa8f200ba06ac0f32ab9030e061816104ae15340b08257017201d467b93dd01aa036404880dd01e700f426340c382c202e403a853704ad01962f483f480a7006c6a38018809f05dc00a854d0e12013c18d867d23621fe2027c17706361adc1ac80150a9a013c33885af20ce1fe2027c589097615ec31e8670802b00549a5804f002a014c09a813700ca037402180c281bb0834940821c80cb04dc09a80ab02ee151c0888117023606cc03684d504120332029c2bd00e9013e05482fd03de005492882bb02ee02a4222804f010a027406e81930c6a01941a28053004a42840d84065857607b403240dd8152232c17183791a0e54fc34140c784523dca015c63123c6067a00ac02b0a960052015c1770056031c0d0832f02764ea406c40c7a54a031c06cc0d90e21031e0bb82f8805705dc015844501530cc4014402b82ee41ec015831b065e096436182670336031c0e4860f0151031e02787111ed213b205ac315133d00ae35b802b01530b9c0c7408f853205f4712404f8056013c00ac1ef002a4a94388404f86560bf402781ef002a0aec2dc81770152192c18d814f043641ec047820c8153081441285e70d050196108802e809f0cac027854b22c9013e2a5817704f500ae05a93a8803301944d588630032285401589ef25de20cc41c87511fe61d849828e7f04424cba015c02b254a27ea00cc02b13f601d43868019270e27ba00cc02b13f601d438686f9141e01944d586af19ca20d482b938903be0062015c06513560da403a802b142a0dec1ca89ef009e0c844df82fb13c2031c0d781470e124d0c905906313a2077406e404f80ca26ac1ca89ef06d20e1443180750a32090c6bd81090d4e00643d48fed1fce013c507880f2b26052c054864b01e62782015c06513560e141ca89ef137e0bec0f289e100562742032c15700ca27ea0abc07506d24c64a2b89ee824f09dc00d40a78c82516c05b8d3f0eb220b43a78fe703ce0de46df8c6b03ca)))) (q (q (ReplayFast.packedGroup 6 0x32c0d88010800701740078021054a0374310844d07fa03dc04d81bd0ac602ec084802901ba050c3fc852320ce45fc0ce85ef05b200d40014021801e017401480dd00f23bb2007c05d0042003c781403581ba00a40ce860702ca4b7a007c0dd001e03dc01a8057007600c40524057a44e037407b809b037a058408480290a4a149c41281fe8043017403180210063069c0084021804203740ad802f031e03dc01a803100ce0062018c0dd0052113401882db00c900c606e8029021a368c0ce80310a463d5a010c0dd017600a4086844d07fa03dc04d81bd0ac6056c017818f021200840c2816300fe1ad400192df00ae17cc16c826080af01c408f805680070b04130800280ff037401480f7013606f4084944700c9008601480f701ba00d46d1812d0042019e2348f268043008400c406381ba017400a8063244e032a031c16101ee14948c38272801f017406e806300ce023400a800f04e501e636b8f0080bb042403c80f701ba00d402e80291ddd01e611180f701ba00d402e8f110dae03dc06e803500ba088c7d5814908061b4c7d8405d807a019c21e80a48083036c07080af031d003e295860d01ee0eca004c009001e0292010c12f15aa2ac404a8ace8023037405d811b037a03dc03c814900ba110c21d83ff24a200bc3178677009a202400f94250336068c01084f502e2148c190807f016e0104047811507b600440618e051da6355c79740c3ab2a070a008c0111dba11a4772408f821637a415080010eca1b0203fc13722b601fc00c404d81ba02ec33b80790c5203dc0a4805d088610ec307802f007e093c038808f00f6066c291842105a60132047c05d0c1e01e4314802f01ba02ec33b824f00e2110c01f80f7029210ec0d181a10a46108416d804d809a027a03cc05d0c1e03740478631066e01e4913805c813f09dc03f8a910205023e02e80dd01ee18ac047802900ce51dc01a939e811f017430780150b76027c19080dd0bc2178c047862b0bca05bc084802f0176058c33b818701ea4c34a8c952d22ee194c5518137016e564c0c0409f81ba01e694481a080bb042401780dd01ee058408d8525037a0184412807904464a9c02f80f3008654748ad805c80f303dc06e81610a4a027c2dd810901ee03740b08525023606f4412860d0186027c01786bb0d1a01e4318844f00520b8c170837925a901e619b8ddf00f1030e06e80f702aa05842938185039a017e2f1805e813f03740bb8161034902561c0831c801b08ec006823c811f023c71c82b31f4500be06e80bb0cf2046c084802f012a037405d81c9032206140b191b100cb03743fc402f81ba02ec33c802f01ba02ec084809f018646c40a1402f813e030c06e819d023601840848065017619e406b844d005e06bc36a830681af148c10940c382360184084806501ba00a410c82330195027e06e811b0212066c0d1817102ee0c8404f90d7211e03cc19b833522b602b68e080b4815719e405d409f81ba062405d4095808e423a03dc32b032a05840c380f70a4e0ffc40482d102aa06440b181490b76017c0e48679007e01348ad827700bb2a4400d404d81c202b47ef403f87aa02ac09a402f809a0702009c07b002619a404e8029005e13c4042809f006a03dc203855d0ace02440a684e3012a00fc06b80cf037e18cc404951328d217ac0e5805d2715025604e8029006a03dc03d8085013e101c2ae8095007e053204ac0130cd20274014802f09e20a8401a808501ae033c04a80b080f7004c334809d005200bc2788035013e0244042807b1a065574182831101630a8407b81fc809b09fc026404b809602c203dc085013e00d407b840700f602c678082711e1d01ee01a80f7010a027c203804a802700d407b80bb00f6027c33b8085080e004a03dc085013e00d407b8407018600d407b809f00f602440428407029a0fcc2c9809d00523ff4109407b805e00d42b3809f01220414058866d013e021401a80f7080e02ec33a85690ace06dc08b818f07ce01ec874811e820b027c042803501ee101c0178567013a00a42df91b902660ce408281c701263f1c1458fb28267027c04880b1819e04ca017c09f006a0244058802f0176159c33c9359026705640af402f8162027c042803501ee101c01740c3818603b41458fae81873f0c13f8fb68163027c048817902d2021401a80f7080e053405d80bf013e02440bc81690266030c0588085006a03dc203809d0cf24014926815300fe040a061c1330176021404f80350186159c04e80290122044c12481cf0cf24d640e2880924ae0784a3b92d4839f00d4042809f01ee101c2b38091036e00bc0bc41c78d7a03b413f85aa836f06dc0a641c5822e057a0e1c207157507067bf82711ef906be0d78f9505163e720d7c271054a3eaa027c1af097606140af4003809e000a0dcd1ff000506de0e7800283670714001407b80f6000a0d8c4b5000506be9988002834f075400141a5986e000a0afc15f000500fe01f800282030404001419f8382000a0c7d1f5000505f63e9800282f309a4001416f83d6000a0b3c5910005058e133800280bf017c00141618a8a000a0adc4d30005055e2de800281e303c4001414f8eee000a0a5c26b000505269b18002827b2f14001413b843e000a098c325000504b64b8800282573274001411ba752000a08cd3430005) (q (ReplayFast.packedGroup 6 0x6840d1806f022d003e0018005019a002c05d86770072020c05f80c7004603e480680c10086557409e85e32a7643e406d800f002e093c02280150c6201c425e80c500aa007415093cd02ea4e9200ec2a929d60a244f440158c22189c185400f9bde04a4090827f1bd9002e07c8509019900160018005004654ec2034005800600148e39285243d00160118078800703dc06e814900060054002810907da16ec002800302120a1484e80dd0d95002619b823c800b000c06e8005001203e49448003002a03740b181a1066e461a004c003000a0374004400581ba0724005814c80070324084819f000a000c0d181a1001e148c01881c9008e563c109400f819a113c023805e800703240b081a70132000c1fb81a502ee188c026800e80170fdc00140058192086400281b300f602ea002c0c9003a067c0848219006207249538239033e042410c80c9006207240668523000a23e4ac786ca800b086409b819f021203240bb80310392033429181710642069c365958f02d602b2000c00100ce000401380c901be001400580c700ca0a14019400b800a000401380c901be002ca978285037200ca005c001004e032406f806100c60192002c001019200b2000c0270002001402d80c901ba037c86c8593218a053406f80dd0b26431435e8111031a065c064867922fa1834005810f0906025c045813b0ca20102002c0df00ea000401380c900d643640a680dd0d7a037c03a80c9000a065c086818d22fa08ac11882c103ee09d4070802a80d7009c02dc0dd04f1000606e8441004e01ac0c680dd0182016c000406b81ba032406f8593218a0512032c0650067032406f80dd00ce01ac00086bd06560004019802d22fa556caae406b81ba06b2033c0c901ba021c942822e80cb009c03280dd0182037c2dc856e80cb032406f8061018e018e10a80b880bb12f4343817c806700cc148826f1e21016e1ec8eb6806b01ac08540339c060a2c6ff402d848209c402d402b8906027a013c0c901ba00ac013802d013a17f429c402d81920374019802780fa037c06480270326024401692971ffa0b8a016c0c901ba0192013c0c901ba037c03e802b028204d408a86bd00ba4a5c07993570cfa00b48b392c30126018c7a48e0f1eea009c71f402b80fa037c064802b006a027411e929700fd00d6015807d01be0374064803500ce020403f406781e60fca01ac02b00fa037c06e80c9006a04dc09a859300ce05a42f481cb26c219f201ac5af0b5a00ac03e80c901be0374155814d02d217a433e86710b260a0a015c07d019200d40c9818d013a51dc015403581920374019c03501be03540194081831a048c0a640338066090203fc0c901ba019a03ec0dd010100ce1e8807d0066120c06780e5019203740dd82b304e237fc0c69513067100ce06480dd03760a941388f1100fe0324138807d01ba06ec02d818d1d62064c04285e11d4a00cc78b40858192065c04e810d031a037c06e863123c600ac30586110cfe031c042808905ee0bcc7a9408990823d2a042c10716da2dbc02c8b7280ff032406e807d037609c42348f1280fb032406e81bb00fa03241e880890cf2083203ec07d0326032406e81bb012202740cb82a504e2196c32f93951e22037c06481e080fb032400280dd00fa06ec15282711f7501f6064800504e2037401a8f1a80b70acc6ff402d805a0a44702402d9e2608d4016805b00fa01fc04382991f8101fe03e9285210a001c084955c80fb00b47d3860f00b604ac100405b805a388c71e85e30c1e016c5dd83f080b7018430785e3250a421417380f7000e37c41f980e900fa19dc2488e40805b09bc711802d01da38d2016c07f010a03a494b8e0b0ba6145c6fb85151e62143407b8beb199e11d46f2907b005a384402d922b0ee5021604284e11c86346c8f64085880e0214202408781ba037c0958407010b16b40ed407f81be037417f4075888e085a031c28b04de38ba02bc6ad1f65008e0098022809f19e4098402f805e0a6413f8e30805f38ec1488fb4804700bc05d8137009e008c066867700ae018c1488f0e80c738dc2468e2a80af00bc09b804f00460a6413f8dfe809f036403092aa805f032c0d5804a8047026c07b81ba8013489c02540058cf20024027802f01be0634a978089232a001439d813502a1002602780eb00ea19e406380630046015c0a6802f01be065c0c9800900fe33fc155823703ce16da03fc193032e0534a9382e28013190404385e7224644ec35283790d120b740f38009278d015e027802f0046030403180c70cf202fc044807f00ad020619b831880ff33fc06f8195047603ec8ad807991e2101a02bc02f0cf2015c060405d8d7a024c002405783320cac35e8056804700bc0dd804f01be00bc0318675018e19e4044819703260274048805d05c609b446582e10d7a0afc048809d010a0b8ca9f826d024a4b3c465861f069e008c3b394d680bb037c3208087018e03ac03a85e70d4a0174344406783760222032c1bb0299018e02780df2a5d017623181d3278d015e3568004809f013c33c80ca809f10bc33c80cd03920084a97403b857a0ad400c4035a39a020409a4021821209f41014011aaba088c02381a2801f03dc04d8161089a03f42dd8524800703dc06e8149001e000c051809701ba0fc41f78227009d003e00180dd0146) (ReplayFast.packedGroup 5 0x2c00181110ef5002e00080030182059c19580030182002c29e4009800203240d38003001209240b3800f065600440a78013106a415c00b80a1096614d4356828e802f000c00081a7019209240b3800f0656330c0738feb00274d9c050805100b2566a008c001019200240098cc3001e02ec0b083d5007e000c0308101002204e4069871700da007ca898009001e0004064806102ce0cac05d8003020203bc008c3d50192004c01f87790a0202f2007c001019202ec0ad816107aa004c01f8cc301b203fc071800f0c52189433b807701b20564a73400f81b200040648013007e330c07f83d502c2000c0ab80e3016e039c12481c92b060f441fb906d00da09540c18117022605b40ae84ef20921904348837f0d5a4cfc419883510721f247f990570ec2142cabf85590dce11c4541400b80020324009803f044a0012004c00b001e00141fb8001034e00440048061029e005c1c986ad26ce20cc41a8fe71fe6415c35489fd07f64c94053801a802f269c02c89ac80130044000800f0c5e032405181c9254e0022008c00b0002003c31780c9014607240d380d907c2053c00c8011134e0e1c3f3871b1341004600081a70016003c0088371000218bc06480a303920014001800d064205cc28c400b801e00141fb80010c5e032405181c90016069c1238387267e05ec4198a1b0ea20f8438d8052801f002c4e38017036a003c00081a70ed21d4402986ad016a0c848b44017801600040d380fb027a267a00ac4eb02fd004602a903901e227f2007c00f0002032400581a703e203ea007c9c700170004003c0c70295001600080c9014618da000c00b0002001400180bb000e003c07c80cd0cf204c48ad9089002d003e01180c1005202a40c582330d7a0052003c003250a473c0018001000a07240078131080e3834003819b02b24d5a007c02105fd002e008800f0016000c94291cf00190056059828b01da015a005c00103f2003c00a80490015005600a8001000a00748ad8016803b000405540178046054c0934015802e003e00180010406003a008c00100060044101800f00230004011803b002200040fc8015002f00f400540158002001400880cd009e00ba008c00100064c4c8b08142801f0004025400b8002056c05d80050022479433c8f4e800b000400281f9001600dc007955d000a012a007c003001e000c0118278801f056402e88808017008c00280f9201a002c02180cd2aba04f405d8677001e034400a810f1eb600d4333918f05a204fa00ac0050016033405d867701f2010caae80150c220524aa080b0802b001407c8043019a557400585e3001e03443188bc902ea))) (q (ReplayFast.packedGroup 2 0xc8400a8a3a801b002c3df8005001a002c9e78008801b000c00081a70016001c51d811914e24cfc2ee8833275e29aa003c00b1b420022002c001000e002c1b480250002002c064800f014618bc00281c906260032007c00b0012000c00081a700d2003c51a86ad26e60dac0d48518801f002c08e80088007) (q (ReplayFast.packedGroup 1 0xc00081a7001600240028007093e29a2006c005001a0e4c0018001034e002c00486ad07220e345258a59047e29c42ee8a6b00e61a5c2b2814725ae) (ReplayFast.packedGroup 0 0x1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38026 : (runProg 6 (evenMask 217) (s38026,get4 s38026 0) p38026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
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
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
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
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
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
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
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
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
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
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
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
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h40 h46 h60 h63 h64 h76 h78 h80 h88 h90 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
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
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z959 u20 20),Z4854,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1801,Z6038,Z1801,Z1801⟩,⟨(R u49 Z2587 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z4200,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1149,Z5280,Z1149,Z1149⟩,⟨(R Z1972 u104 104),Z6216,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R (R Z7068 u16 16) u80 80),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z332,Z4401,Z332,Z332⟩,⟨Z1382,Z5458,Z1382,Z1382⟩,⟨Z2204,Z6388,Z2204,Z2204⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7446 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z557,Z4614,Z557,Z557⟩,⟨(R u29 Z1554 29),Z5710,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2360 109),Z6556,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3527,Z7699,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨Z1017,Z4896,Z1017,Z1017⟩,⟨Z1827,Z6082,Z1827,Z1827⟩,⟨Z2628,Z6842,Z2628,Z2628⟩⟩,⟨⟨Z186,Z4246,Z186,Z186⟩,⟨(R Z1197 u88 88),(R Z5328 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 (R u39 Z2035 39) 40),Z6268,(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,⟨(R u90 Z2991 90),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u40 Z363 40),Z4495,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1413,Z5497,Z1413,Z1413⟩,⟨Z2233,Z6428,Z2233,Z2233⟩,⟨Z3331,(R (R Z7471 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4769,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1606,Z5756,Z1606,Z1606⟩,⟨(R (R Z2486 u80 80) u104 104),Z6592,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3591,Z7750,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3954,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),Z5215,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1853,Z6118,Z1853,Z1853⟩,⟨Z2734,Z6874,Z2734,Z2734⟩⟩,⟨⟨(R u14 Z262 14),(R Z4308 u20 20),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1292 93),(R Z5368 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R (R Z7399 u16 16) u80 80) u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z429 u13 13),Z4528,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u29 Z1474 29),Z5545,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2259 60),(R Z6468 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3412,Z7532,Z3412,Z3412⟩⟩,⟨⟨Z768,(R Z4792 u20 20),Z768,Z768⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5960,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z6660,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3641,Z7818,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4011,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,Z5252,Z1111,Z1111⟩,⟨(R u109 Z1917 109),Z6158,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2777,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2777,Z2777⟩⟩,⟨⟨(R Z297 u78 78),Z4352,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u90 Z1356 90),Z5419,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2176,Z6350,Z2176,Z2176⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z531,Z4563,Z531,Z531⟩,⟨(R u93 Z1498 93),Z5661,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2315 109),Z6516,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3465,(R Z7649 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z4817,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1749,Z6002,Z1749,Z1749⟩,⟨(R u113 Z2550 113),(R Z6712 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z968,Z4862,Z968,Z968⟩,⟨(R Z1814 u103 103),Z6048,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z174,Z4211,Z174,Z174⟩,⟨Z1167,Z5296,Z1167,Z1167⟩,⟨(R Z1976 u104 104),Z6228,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2927 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z347,Z4414,Z347,Z347⟩,⟨Z1388,Z5466,Z1388,Z1388⟩,⟨(R Z2214 u47 47),Z6396,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u120 Z3304 120),(R (R Z7450 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u76 Z595 76),Z4656,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u29 Z1564 29),Z5718,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),Z6564,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3536,Z7716,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1024,(R Z5197 u20 20),Z1024,Z1024⟩,⟨(R u40 Z1831 40),Z6090,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u120 Z2666 120),(R Z6847 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4256 u20 20),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1203,(R Z5334 u20 20),Z1203,Z1203⟩,⟨(R u40 Z2043 40),Z6280,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7199 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u40 Z372 40),Z4508,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R u90 Z1441 90),Z5525,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨Z2238,Z6436,Z2238,Z2238⟩,⟨Z3339,(R (R Z7476 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4774,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5777,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2497 49),(R Z6600 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3614,Z7757,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3989,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),Z5223,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,Z6128,Z1860,Z1860⟩,⟨(R u120 Z2762 120),Z6907,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4326,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u90 Z1341 90),(R Z5376 u20 20),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2146,(R (R Z6324 u16 16) u80 80),Z2146,Z2146⟩,⟨(R u60 Z3056 60),(R (R Z7406 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u14 Z466 14),Z4532,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1486 93),Z5557,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2273,(R Z6476 u88 88),Z2273,Z2273⟩,⟨Z3422,Z7555,Z3422,Z3422⟩⟩,⟨⟨(R Z774 u80 80),Z4799,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5974,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z6668,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3672,Z7823,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4023,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1119,Z5259,Z1119,Z1119⟩,⟨(R u40 Z1936 40),(R (R Z6176 u16 16) u80 80),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2787,(R Z6973 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z308,Z4377,Z308,Z308⟩,⟨Z1360,Z5425,Z1360,Z1360⟩,⟨Z2182,Z6360,Z2182,Z2182⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z541 76),Z4568,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5667,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2319 109),Z6524,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3491,(R Z7667 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z921,Z4824,Z921,Z921⟩,⟨Z1756,Z6010,Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,Z4870,Z972,Z972⟩,⟨(R u40 Z1819 40),(R Z6056 u88 88),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2605 113),Z6813,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z178 76),Z4219,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1186,(R Z5313 u20 20),Z1186,Z1186⟩,⟨(R u40 (R u39 Z1987 39) 40),Z6240,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,⟨Z2946,(R (R Z7077 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z351 u103 103),Z4470,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1396,Z5474,Z1396,Z1396⟩,⟨Z2220,Z6408,Z2220,Z2220⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7455 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4675,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5732,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2435,Z6576,Z2435,Z2435⟩,⟨Z3546,Z7730,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1031,(R Z5202 u20 20),Z1031,Z1031⟩,⟨(R u40 Z1835 40),(R Z6098 u64 64),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2678 u124 124),(R Z6855 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4276 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5354 u20 20),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2083,(R (R Z6296 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u60 Z3009 60),(R (R Z7298 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4516,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u76 Z1447 76),Z5532,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2242,Z6444,Z2242,Z2242⟩,⟨Z3353,(R (R Z7481 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4779,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1639,Z5809,Z1639,Z1639⟩,⟨(R u113 Z2508 113),Z6638,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3618,Z7779,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4001,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1091,Z5228,Z1091,Z1091⟩,⟨(R Z1867 u104 104),Z6142,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2769,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z283,Z4332,Z283,Z283⟩,⟨(R u90 Z1347 90),(R Z5384 u20 20),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2156,(R (R Z6332 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u60 Z3066 60),(R (R Z7412 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u76 Z489 76),Z4545,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1490 93),Z5572,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u76 Z2281 76),(R Z6484 u88 88),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3452,Z7599,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4804,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,(R Z5982 u88 88),Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6690,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3697,(R Z7851 u64 64),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4030,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1141,Z5266,Z1141,Z1141⟩,⟨(R Z1949 u46 46),Z6184,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6990,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u39 Z316 39),Z4382,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1365,Z5445,Z1365,Z1365⟩,⟨Z2186,Z6368,Z2186,Z2186⟩,⟨Z3195,(R (R Z7437 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z545 76),Z4594,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5675,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2323 109),Z6536,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3498,(R Z7671 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z925,Z4842,Z925,Z925⟩,⟨Z1761,Z6018,Z1761,Z1761⟩,⟨(R u113 Z2558 113),Z6743,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z984,Z4884,Z984,Z984⟩,⟨(R u40 Z1823 40),Z6068,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2615 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u76 Z182 76),Z4231,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1193,(R Z5318 u20 20),Z1193,Z1193⟩,⟨(R (R u39 Z2003 39) u47 47),Z6254,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2978,Z7091,Z2978,Z2978⟩⟩,⟨⟨Z356,Z4490,Z356,Z356⟩,⟨Z1409,Z5488,Z1409,Z1409⟩,⟨Z2225,Z6416,Z2225,Z2225⟩,⟨Z3321,(R (R Z7459 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4688,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1582 93),Z5741,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2482 u104 104),Z6584,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3560,Z7739,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),Z5210,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1846,(R (R Z6110 u16 16) u80 80),Z1846,Z1846⟩,⟨(R u113 Z2708 113),Z6866,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z249 14),(R Z4294 u20 20),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1278 u26 26),(R Z5363 u20 20),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2107,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2107,Z2107⟩,⟨(R (R Z3046 u124 124) u127 127),Z7323,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4520,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u76 Z1456 76),Z5537,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u60 Z2248 60),(R Z6456 u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3375,(R (R Z7486 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z4787 u20 20),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5855,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),(R Z6650 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3633,Z7785,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4006,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1101,Z5247,Z1101,Z1101⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6150,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2773 120),(R (R Z6939 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z292,Z4343,Z292,Z292⟩,⟨(R u90 Z1352 90),(R Z5401 u20 20),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R Z2161 u46 46),(R (R Z6342 u16 16) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4553,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨(R u93 Z1494 93),Z5654,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2306 45),Z6496,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3458,(R Z7637 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4811,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1734,Z5990,Z1734,Z1734⟩,⟨(R u49 Z2529 49),(R Z6698 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4043,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1145 u88 88),Z5272,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1967,Z6198,Z1967,Z1967⟩,⟨(R u120 Z2877 120),Z7017,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z321,Z4388,Z321,Z321⟩,⟨Z1374,Z5452,Z1374,Z1374⟩,⟨Z2191,Z6380,Z2191,Z2191⟩,⟨Z3207,(R (R Z7441 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z550,Z4601,Z550,Z550⟩,⟨(R u93 (R u90 Z1531 90) 93),Z5693,(R u93 (R u90 Z1531 90) 93),(R u93 (R u90 Z1531 90) 93)⟩,⟨(R u109 Z2328 109),Z6548,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3505,(R (R Z7687 u64 64) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z932,Z4849,Z932,Z932⟩,⟨(R u39 Z1770 39),(R Z6026 u64 64),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2577 49),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3799,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z960 u20 20),Z4857,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1811,(R (R Z6042 u16 16) u80 80),Z1811,Z1811⟩,⟨(R u49 Z2588 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z4206,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1154,Z5283,Z1154,Z1154⟩,⟨(R Z1973 u104 104),Z6218,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R (R Z7069 u16 16) u80 80),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z334,Z4402,Z334,Z334⟩,⟨Z1383,Z5459,Z1383,Z1383⟩,⟨Z2209,Z6390,Z2209,Z2209⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7447 u16 16) u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z564,Z4615,Z564,Z564⟩,⟨(R u29 Z1555 29),Z5711,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2361 109),Z6558,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3528,Z7703,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1018,(R Z5193 u20 20),Z1018,Z1018⟩,⟨Z1828,Z6084,Z1828,Z1828⟩,⟨(R (R Z2651 u20 20) u56 56),Z6843,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u76 Z187 76),Z4247,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1198 u88 88),(R Z5329 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 (R u39 Z2037 39) 40),Z6270,(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,⟨(R u90 Z2992 90),(R (R Z7192 u16 16) u80 80),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z365,Z4496,Z365,Z365⟩,⟨(R u60 Z1420 60),Z5501,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2235,Z6430,Z2235,Z2235⟩,⟨Z3333,(R (R Z7472 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4770,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1611,Z5759,Z1611,Z1611⟩,⟨(R (R Z2487 u80 80) u104 104),Z6594,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3595,Z7751,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3983,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1065,Z5216,Z1065,Z1065⟩,⟨Z1854,Z6120,Z1854,Z1854⟩,⟨Z2754,Z6875,Z2754,Z2754⟩⟩,⟨⟨Z263,Z4314,Z263,Z263⟩,⟨(R u93 Z1293 93),(R Z5371 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3051 u127 127),(R (R Z7400 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4529,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5546,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2269,(R Z6470 u88 88),Z2269,Z2269⟩,⟨Z3413,Z7534,Z3413,Z3413⟩⟩,⟨⟨(R Z771 u80 80),(R Z4793 u20 20),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5964,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z6662,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3642,Z7819,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4013,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,Z5253,Z1114,Z1114⟩,⟨(R Z1920 u103 103),Z6162,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2778,Z6950,Z2778,Z2778⟩⟩,⟨⟨(R Z298 u78 78),Z4364,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u90 Z1357 90),Z5420,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2177,Z6352,Z2177,Z2177⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z533 u12 12),Z4564,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1499 93),Z5663,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),Z6518,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3467,(R (R Z7651 u64 64) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R Z906 u20 20),Z4819,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1751,Z6004,Z1751,Z1751⟩,⟨(R u113 Z2551 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,Z4863,Z969,Z969⟩,⟨Z1815,Z6050,Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z6801,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z175 76),Z4212,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1169,Z5298,Z1169,Z1169⟩,⟨(R u40 (R u39 Z1978 39) 40),(R Z6230 u64 64),(R u40 (R u39 Z1978 39) 40),(R u40 (R u39 Z1978 39) 40)⟩,⟨(R u113 Z2933 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4415,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1391,Z5467,Z1391,Z1391⟩,⟨(R Z2215 u47 47),(R Z6398 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u120 Z3305 120),(R (R Z7451 u16 16) u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u76 Z599 76),Z4666,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1565 29),Z5719,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),(R Z6566 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3540,Z7720,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,(R Z5198 u20 20),Z1025,Z1025⟩,⟨Z1832,Z6092,Z1832,Z1832⟩,⟨(R u120 Z2667 120),Z6849,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4258 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1204,(R Z5335 u20 20),Z1204,Z1204⟩,⟨(R u40 Z2045 40),Z6284,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7200 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z380,Z4513,Z380,Z380⟩,⟨(R u90 (R u76 Z1442 76) 90),Z5526,(R u90 (R u76 Z1442 76) 90),(R u90 (R u76 Z1442 76) 90)⟩,⟨Z2239,Z6438,Z2239,Z2239⟩,⟨Z3341,(R (R Z7477 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4775,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5781,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6630,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3615,Z7776,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z87,Z3990,Z87,Z87⟩,⟨(R u93 Z1082 93),Z5224,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,Z6130,Z1864,Z1864⟩,⟨(R u120 Z2763 120),(R Z6920 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z270,Z4328,Z270,Z270⟩,⟨(R u90 Z1342 90),(R Z5377 u20 20),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2150,(R (R Z6326 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u60 Z3060 60),(R (R Z7409 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u14 Z477 14),Z4534,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u93 Z1487 93),Z5566,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u76 Z2275 76),(R Z6478 u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3424,Z7579,Z3424,Z3424⟩⟩,⟨⟨Z776,Z4801,Z776,Z776⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5976,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,(R Z6670 u64 64),Z2522,Z2522⟩,⟨Z3675,Z7830,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4024,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1127,Z5261,Z1127,Z1127⟩,⟨(R u40 Z1937 40),Z6178,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z6975 u88 88),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R u39 Z309 39),Z4378,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1362,Z5426,Z1362,Z1362⟩,⟨Z2183,Z6362,Z2183,Z2183⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z542 76),Z4572,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1504 29),Z5670,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2320 109),Z6528,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3493,(R Z7668 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z922,Z4838,Z922,Z922⟩,⟨Z1757,Z6012,Z1757,Z1757⟩,⟨(R u113 Z2555 113),Z6737,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z979,Z4871,Z979,Z979⟩,⟨Z1820,Z6060,Z1820,Z1820⟩,⟨(R u113 Z2612 113),(R Z6819 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z179,Z4220,Z179,Z179⟩,⟨Z1187,(R Z5315 u20 20),Z1187,Z1187⟩,⟨(R u39 Z1990 39),(R Z6246 u88 88),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u60 Z2947 60),(R (R Z7078 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z352 u103 103),Z4475,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1406,Z5475,Z1406,Z1406⟩,⟨Z2221,Z6410,Z2221,Z2221⟩,⟨Z3317,(R (R Z7456 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z606 76),Z4676,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5733,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z6578,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3547,(R Z7732 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1035,(R Z5203 u20 20),Z1035,Z1035⟩,⟨(R u40 Z1836 40),(R Z6100 u64 64),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2682 49),Z6863,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4279 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1225 u56 56),(R Z5357 u20 20),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u45 Z2084 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 Z3018 63),(R (R Z7300 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4517,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u90 Z1450 90),Z5533,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨Z2244,(R Z6446 u64 64),Z2244,Z2244⟩,⟨Z3357,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4782,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5838,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),Z6640,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3619,Z7780,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4003,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,Z5229,Z1095,Z1095⟩,⟨(R Z1869 u104 104),Z6144,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2770,(R (R Z6935 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z285,Z4334,Z285,Z285⟩,⟨(R u90 Z1348 90),(R Z5385 u20 20),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2157 u46 46),(R (R Z6334 u16 16) u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u60 Z3067 60),(R (R Z7418 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u90 Z495 90),Z4546,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u93 Z1491 93),Z5575,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u76 Z2283 76),(R Z6486 u88 88),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3454,Z7603,Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4806,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,(R Z5984 u88 88),Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z6692,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4031,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1142 u88 88),Z5268,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1956,(R Z6188 u88 88),Z1956,Z1956⟩,⟨(R u120 Z2867 120),(R Z6991 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z317,Z4384,Z317,Z317⟩,⟨Z1368,Z5447,Z1368,Z1368⟩,⟨Z2187,Z6374,Z2187,Z2187⟩,⟨Z3199,(R (R Z7438 u16 16) u80 80),Z3199,Z3199⟩⟩,⟨⟨(R u76 Z546 76),Z4595,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 (R u90 Z1527 90) 93),Z5678,(R u93 (R u90 Z1527 90) 93),(R u93 (R u90 Z1527 90) 93)⟩,⟨(R u109 Z2324 109),Z6542,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3500,(R (R Z7672 u64 64) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u90 Z926 90),Z4843,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1762,Z6020,Z1762,Z1762⟩,⟨Z2574,Z6766,Z2574,Z2574⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z985,Z4887,Z985,Z985⟩,⟨(R u40 Z1824 40),Z6074,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2616 113),(R Z6838 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z183,Z4232,Z183,Z183⟩,⟨Z1194,(R Z5321 u20 20),Z1194,Z1194⟩,⟨(R u40 (R u39 Z2031 39) 40),Z6256,(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,⟨(R u90 Z2979 90),Z7118,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u40 Z357 40),Z4491,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1410,Z5489,Z1410,Z1410⟩,⟨Z2229,Z6422,Z2229,Z2229⟩,⟨Z3323,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4702,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1590 93),Z5745,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6586,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3575,(R Z7740 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1040 u88 88),Z5211,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1847,(R (R Z6112 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u113 Z2713 113),(R Z6868 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u14 Z255 14),(R Z4295 u20 20),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 (R u90 Z1281 90) 93),(R Z5364 u20 20),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨(R u109 Z2110 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7364,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4525,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1468 29),Z5540,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2250 60),(R Z6458 u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3382,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z4788 u20 20),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5954,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),Z6654,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3635,(R Z7786 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4007,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1105,Z5248,Z1105,Z1105⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6152,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u120 Z2774 120),(R (R Z6941 u16 16) u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4347,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u90 Z1353 90),(R Z5403 u20 20),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2162 u46 46),(R (R Z6344 u16 16) u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R Z7423 u16 16) u80 80) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u90 Z505 90),Z4554,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u93 Z1495 93),Z5656,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),Z6500,(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61)⟩,⟨Z3460,(R Z7641 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4814,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z5992,Z1735,Z1735⟩,⟨(R u49 Z2530 49),Z6704,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3718⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4044,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1146,Z5275,Z1146,Z1146⟩,⟨Z1968,Z6200,Z1968,Z1968⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7020,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z328,Z4395,Z328,Z328⟩,⟨Z1375,Z5454,Z1375,Z1375⟩,⟨Z2197,Z6382,Z2197,Z2197⟩,⟨Z3208,(R (R Z7442 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z551,Z4602,Z551,Z551⟩,⟨(R u93 (R u90 Z1533 90) 93),Z5696,(R u93 (R u90 Z1533 90) 93),(R u93 (R u90 Z1533 90) 93)⟩,⟨(R u109 Z2356 109),Z6550,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3506,Z7688,Z3506,Z3506⟩⟩,⟨⟨Z936,Z4850,Z936,Z936⟩,⟨Z1789,Z6030,Z1789,Z1789⟩,⟨(R u49 Z2578 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z962,Z4859,Z962,Z962⟩,⟨(R Z1812 u103 103),(R (R Z6044 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u76 Z172 76),Z4208,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1155,Z5292,Z1155,Z1155⟩,⟨(R Z1974 u104 104),Z6220,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2895 49),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z340,Z4403,Z340,Z340⟩,⟨Z1384,Z5462,Z1384,Z1384⟩,⟨(R Z2210 u47 47),Z6392,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7448 u16 16) u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z593 76),Z4651,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1556 29),Z5712,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2363 109),Z6560,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3531,Z7712,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1019,(R Z5194 u20 20),Z1019,Z1019⟩,⟨(R u40 Z1829 40),Z6086,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u120 Z2660 120),Z6845,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z190,Z4248,Z190,Z190⟩,⟨(R Z1199 u88 88),(R Z5330 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 (R u39 Z2039 39) 40),Z6272,(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,⟨(R Z2993 u124 124),(R (R Z7193 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u40 Z366 40),Z4506,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u26 26),Z5521,(R (R (R Z1434 u12 12) u20 20) u26 26),(R (R (R Z1434 u12 12) u20 20) u26 26)⟩,⟨Z2236,Z6432,Z2236,Z2236⟩,⟨Z3335,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4772,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1627 u16 16),Z5768,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2490 49),Z6596,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3596,(R Z7753 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3986 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),Z5217,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,(R Z6122 u88 88),Z1858,Z1858⟩,⟨(R Z2756 u56 56),(R (R Z6886 u16 16) u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u14 Z264 14),Z4322,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u90 Z1335 90),(R Z5373 u20 20),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 Z2128 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3054 60),(R (R Z7401 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z455,Z4530,Z455,Z455⟩,⟨(R u93 Z1484 93),Z5549,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2270,(R Z6472 u88 88),Z2270,Z2270⟩,⟨Z3417,Z7547,Z3417,Z3417⟩⟩,⟨⟨(R Z772 u80 80),(R Z4794 u20 20),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5968,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z6664,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3649,Z7820,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4014,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1116,Z5256,Z1116,Z1116⟩,⟨Z1924,Z6164,Z1924,Z1924⟩,⟨Z2780,Z6952,Z2780,Z2780⟩⟩,⟨⟨(R Z299 u78 78),Z4374,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u90 Z1358 90),Z5421,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2178,(R Z6354 u88 88),Z2178,Z2178⟩,⟨Z3158,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R Z536 u12 12),Z4566,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1500,Z5665,Z1500,Z1500⟩,⟨(R u109 Z2317 109),Z6520,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3488,(R Z7653 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z4820,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1753,Z6006,Z1753,Z1753⟩,⟨(R u113 Z2552 113),Z6726,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,Z4866,Z970,Z970⟩,⟨(R Z1817 u103 103),Z6052,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),Z6809,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z176 76),Z4215,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1172,Z5301,Z1172,Z1172⟩,⟨(R u40 (R u39 Z1983 39) 40),(R (R Z6236 u16 16) u80 80),(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,⟨(R u113 Z2934 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4416,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1394,Z5468,Z1394,Z1394⟩,⟨Z2217,(R Z6402 u88 88),Z2217,Z2217⟩,⟨Z3306,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3306,Z3306⟩⟩,⟨⟨(R u76 Z600 76),Z4667,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5720,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2421 109),(R Z6568 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3542,Z7721,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1029,(R Z5199 u20 20),Z1029,Z1029⟩,⟨Z1833,Z6094,Z1833,Z1833⟩,⟨Z2670,Z6850,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z226 65),(R Z4266 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1209,(R Z5352 u20 20),Z1209,Z1209⟩,⟨(R u40 Z2048 40),Z6288,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7277 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4514,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1444,Z5527,Z1444,Z1444⟩,⟨Z2240,Z6440,Z2240,Z2240⟩,⟨Z3351,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4777,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5796,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z6632,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3616,Z7777,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,Z3992,Z88,Z88⟩,⟨(R u93 Z1083 93),Z5225,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1865 u104 104),Z6134,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2764 120),(R (R Z6932 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z276,Z4329,Z276,Z276⟩,⟨(R u90 Z1344 90),(R Z5380 u20 20),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2151,(R (R Z6328 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u60 Z3061 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4535,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u93 Z1488 93),Z5567,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u76 Z2277 76),(R Z6480 u88 88),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3427,Z7581,Z3427,Z3427⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4802,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5978,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z6676,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3684,(R Z7832 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4027,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1139,Z5262,Z1139,Z1139⟩,⟨(R u40 Z1940 40),Z6180,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u120 Z2817 120),(R Z6980 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u39 Z310 39),Z4379,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1363,Z5443,Z1363,Z1363⟩,⟨Z2184,Z6364,Z2184,Z2184⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z7434 u16 16) u80 80),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z543 76),Z4583,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5673,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2321 109),(R Z6532 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3495,(R Z7669 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u90 Z923 90),Z4839,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1759,Z6014,Z1759,Z1759⟩,⟨(R u113 Z2556 113),Z6739,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,Z4874,Z980,Z980⟩,⟨Z1821,Z6062,Z1821,Z1821⟩,⟨(R u113 Z2613 113),(R Z6820 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z180,Z4227,Z180,Z180⟩,⟨Z1191,(R Z5316 u20 20),Z1191,Z1191⟩,⟨(R u39 Z1993 39),(R Z6248 u88 88),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u60 Z2957 60),(R (R Z7080 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z353,Z4476,Z353,Z353⟩,⟨Z1407,Z5476,Z1407,Z1407⟩,⟨Z2223,Z6412,Z2223,Z2223⟩,⟨Z3319,(R (R Z7457 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z607 76),Z4686,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1580 93),Z5736,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2467,Z6580,Z2467,Z2467⟩,⟨Z3550,Z7734,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1036 u88 88),(R Z5206 u20 20),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u40 Z1837 40),Z6106,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2688 49),Z6864,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z244,(R Z4280 u20 20),Z244,Z244⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z5358 u20 20),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u45 Z2090 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3041,(R (R Z7305 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4518,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u90 (R u76 Z1451 76) 90),Z5535,(R u90 (R u76 Z1451 76) 90),(R u90 (R u76 Z1451 76) 90)⟩,⟨(R u60 Z2245 60),(R Z6452 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3359,(R (R Z7484 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z724,(R Z4784 u20 20),Z724,Z724⟩,⟨(R Z1654 u88 88),Z5841,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2510 113),Z6644,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3620,(R Z7781 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4004,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1098,Z5230,Z1098,Z1098⟩,⟨(R Z1870 u104 104),Z6146,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u120 Z2771 120),(R (R Z6936 u16 16) u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z286,Z4336,Z286,Z286⟩,⟨(R u90 Z1349 90),(R Z5388 u20 20),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z2158 u46 46),(R (R Z6336 u16 16) u80 80),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u60 Z3068 60),(R (R Z7419 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4547,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u93 Z1492 93),Z5579,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u76 Z2286 76),(R Z6488 u88 88),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3455,Z7616,Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4807,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1729,Z5986,Z1729,Z1729⟩,⟨(R u49 Z2527 49),Z6694,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3708⟩⟩,⟨⟨⟨Z139,Z4032,Z139,Z139⟩,⟨(R Z1143 u88 88),Z5270,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1957,Z6194,Z1957,Z1957⟩,⟨(R u120 Z2868 120),Z7002,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u39 Z318 39),Z4386,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1369,Z5448,Z1369,Z1369⟩,⟨Z2188,Z6376,Z2188,Z2188⟩,⟨Z3205,(R (R Z7439 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨(R u76 Z547 76),Z4596,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1528 93),Z5688,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2325 109),Z6544,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3501,(R Z7676 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u90 Z927 90),Z4844,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1763,Z6022,Z1763,Z1763⟩,⟨Z2575,Z6770,Z2575,Z2575⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,Z4889,Z986,Z986⟩,⟨(R u40 Z1825 40),Z6078,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2617 113),Z6839,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z184 76),Z4235,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1195 u88 88),(R Z5322 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 (R u39 Z2032 39) 40),Z6258,(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,⟨(R u90 Z2982 90),Z7119,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z359,Z4492,Z359,Z359⟩,⟨Z1411,Z5492,Z1411,Z1411⟩,⟨Z2230,Z6424,Z2230,Z2230⟩,⟨Z3326,(R (R Z7468 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4704,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1591 93),Z5754,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2484 u80 80),Z6588,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3585,Z7748,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3918,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1041 u88 88),Z5212,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1848,Z6114,Z1848,Z1848⟩,⟨(R u113 Z2719 113),Z6869,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z256 14),(R Z4296 u20 20),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R Z5366 u20 20),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u109 Z2115 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7377,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4526,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1469 29),Z5542,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 Z2254 60),(R Z6460 u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3408,(R Z7503 u88 88),Z3408,Z3408⟩⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R Z4789 u20 20),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5956,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6656,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3637,Z7792,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4008,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1107,Z5249,Z1107,Z1107⟩,⟨(R u109 Z1905 109),Z6154,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2775 120),(R (R Z6943 u16 16) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4349,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1354 90),(R Z5406 u20 20),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2170,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2170,Z2170⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z512,Z4555,Z512,Z512⟩,⟨(R u93 Z1496 93),Z5657,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),Z6508,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3462,(R (R Z7642 u64 64) u88 88),Z3462,Z3462⟩⟩,⟨⟨Z883,Z4815,Z883,Z883⟩,⟨Z1736,Z5994,Z1736,Z1736⟩,⟨(R u49 Z2531 49),(R Z6706 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3719⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4190 u20 20),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1147 u88 88),Z5278,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1969,Z6210,Z1969,Z1969⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z7025,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z329,Z4399,Z329,Z329⟩,⟨Z1376,Z5455,Z1376,Z1376⟩,⟨Z2198,Z6384,Z2198,Z2198⟩,⟨Z3209,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z554,Z4604,Z554,Z554⟩,⟨(R u93 Z1535 93),Z5700,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2357 109),Z6552,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3521,Z7690,Z3521,Z3521⟩⟩,⟨⟨(R Z957 u20 20),Z4852,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1799,Z6034,Z1799,Z1799⟩,⟨(R u49 Z2579 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z967,Z4861,Z967,Z967⟩,⟨(R Z1813 u103 103),Z6046,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z173,Z4210,Z173,Z173⟩,⟨Z1158,Z5293,Z1158,Z1158⟩,⟨Z1975,Z6224,Z1975,Z1975⟩,⟨(R u113 Z2921 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z343,Z4404,Z343,Z343⟩,⟨Z1385,Z5464,Z1385,Z1385⟩,⟨(R Z2212 u47 47),Z6394,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7449 u16 16) u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4652,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5715,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2381 u78 78),Z6562,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3534,Z7715,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R Z5196 u20 20),Z1023,Z1023⟩,⟨(R u40 Z1830 40),Z6088,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u120 Z2661 120),Z6846,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z194,(R Z4254 u20 20),Z194,Z194⟩,⟨Z1200,(R Z5331 u20 20),Z1200,Z1200⟩,⟨(R u40 Z2041 40),Z6276,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2999,(R (R Z7195 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u40 Z369 40),Z4507,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R u90 Z1440 90),Z5522,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2237,Z6434,Z2237,Z2237⟩,⟨Z3337,(R (R Z7474 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4773,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1628 u64 64),Z5772,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2494 49),(R Z6598 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3613,Z7754,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3987 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),Z5220,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,(R Z6124 u88 88),Z1859,Z1859⟩,⟨(R Z2757 u56 56),(R (R Z6902 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u14 Z265 14),Z4325,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u90 Z1337 90),(R Z5375 u20 20),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2136,(R (R Z6322 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u60 Z3055 60),(R (R Z7402 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z459,Z4531,Z459,Z459⟩,⟨(R u93 Z1485 93),Z5554,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u76 Z2272 76),(R Z6474 u88 88),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3418,Z7548,Z3418,Z3418⟩⟩,⟨⟨(R Z773 u80 80),(R Z4797 u20 20),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5970 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z6666,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3651,Z7821,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4016,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1117,Z5258,Z1117,Z1117⟩,⟨Z1934,(R Z6166 u64 64),Z1934,Z1934⟩,⟨Z2785,(R Z6959 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z300,Z4375,Z300,Z300⟩,⟨(R u90 Z1359 90),Z5422,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2180,(R Z6356 u88 88),Z2180,Z2180⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z7430 u16 16) u80 80) u88 88),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z539 76),Z4567,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1502 29),Z5666,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),Z6522,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3489,(R Z7655 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u90 Z920 90),Z4821,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1755,Z6008,Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z6729,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z971,Z4869,Z971,Z971⟩,⟨Z1818,(R Z6054 u88 88),Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z6812,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z177,Z4216,Z177,Z177⟩,⟨Z1174,Z5305,Z1174,Z1174⟩,⟨(R u40 (R u39 Z1984 39) 40),Z6238,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,⟨Z2942,(R (R Z7076 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z350 u103 103),Z4469,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1395,Z5471,Z1395,Z1395⟩,⟨Z2218,(R Z6404 u88 88),Z2218,Z2218⟩,⟨(R u120 Z3310 120),(R (R Z7454 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u76 Z601 76),Z4668,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1567 29),Z5723,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6574,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3545,Z7728,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1030,(R Z5201 u20 20),Z1030,Z1030⟩,⟨Z1834,Z6096,Z1834,Z1834⟩,⟨(R u120 Z2673 120),Z6854,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4270 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1215,(R Z5353 u20 20),Z1215,Z1215⟩,⟨(R (R u40 Z2056 40) u56 56),(R (R Z6294 u16 16) u80 80),(R (R u40 Z2056 40) u56 56),(R (R u40 Z2056 40) u56 56)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4515,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u76 Z1445 76),Z5530,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2241,Z6442,Z2241,Z2241⟩,⟨Z3352,(R (R Z7479 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4778,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5805,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),Z6636,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3617,Z7778,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3994,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1088 93),Z5226,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1866 u104 104),Z6136,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2768,(R (R Z6933 u16 16) u80 80),Z2768,Z2768⟩⟩,⟨⟨Z277,Z4330,Z277,Z277⟩,⟨(R u90 Z1346 90),(R Z5383 u20 20),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2152,(R (R Z6330 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u60 Z3062 60),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4536,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u93 Z1489 93),Z5570,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2279,(R Z6482 u88 88),Z2279,Z2279⟩,⟨Z3451,Z7586,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4803,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5980,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z6680,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3691,Z7840,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4029,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,Z5263,Z1140,Z1140⟩,⟨Z1943,Z6182,Z1943,Z1943⟩,⟨(R u120 Z2820 120),Z6986,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u39 Z315 39),Z4380,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1364,Z5444,Z1364,Z1364⟩,⟨Z2185,Z6366,Z2185,Z2185⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z7435 u16 16) u80 80),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u76 Z544 76),Z4584,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1509 29),Z5674,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),Z6534,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3496,(R Z7670 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u90 Z924 90),Z4840,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1760,Z6016,Z1760,Z1760⟩,⟨(R u113 Z2557 113),Z6741,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z983,Z4883,Z983,Z983⟩,⟨Z1822,Z6066,Z1822,Z1822⟩,⟨(R u113 Z2614 113),(R Z6822 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 Z181 76),Z4228,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1192,(R Z5317 u20 20),Z1192,Z1192⟩,⟨(R u39 Z1996 39),Z6252,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u60 Z2958 60),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z354,Z4479,Z354,Z354⟩,⟨Z1408,Z5479,Z1408,Z1408⟩,⟨Z2224,Z6414,Z2224,Z2224⟩,⟨Z3320,(R (R Z7458 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z611 76),Z4687,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1581 93),Z5738,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2473,Z6582,Z2473,Z2473⟩,⟨Z3555,Z7738,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1037 u88 88),Z5208,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1838,Z6108,Z1838,Z1838⟩,⟨(R u49 Z2694 49),Z6865,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z247,(R Z4288 u20 20),Z247,Z247⟩,⟨Z1254,(R Z5361 u20 20),Z1254,Z1254⟩,⟨(R u45 Z2096 45),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3045,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4519,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u90 (R u76 Z1453 76) 90),Z5536,(R u90 (R u76 Z1453 76) 90),(R u90 (R u76 Z1453 76) 90)⟩,⟨Z2247,(R Z6454 u88 88),Z2247,Z2247⟩,⟨Z3373,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4785 u20 20),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1655 u80 80),Z5845,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2511 113),Z6648,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3632,Z7783,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4005,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1099,Z5233,Z1099,Z1099⟩,⟨Z1871,Z6148,Z1871,Z1871⟩,⟨(R u120 Z2772 120),(R (R Z6937 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z289,Z4342,Z289,Z289⟩,⟨(R u90 Z1350 90),(R Z5398 u20 20),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R Z2159 u46 46),(R (R Z6340 u16 16) u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u60 Z3072 60),(R (R Z7421 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u76 Z500 76),Z4548,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1493 93),Z5653,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2289 u124 124),Z6494,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3456,(R Z7636 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4808,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1733,Z5988,Z1733,Z1733⟩,⟨(R u49 Z2528 49),Z6696,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3710⟩⟩,⟨⟨⟨Z141,Z4042,Z141,Z141⟩,⟨(R Z1144 u88 88),Z5271,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1960,Z6196,Z1960,Z1960⟩,⟨(R u120 Z2871 120),Z7004,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u39 Z320 39),Z4387,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1370,Z5449,Z1370,Z1370⟩,⟨Z2189,Z6378,Z2189,Z2189⟩,⟨Z3206,(R (R Z7440 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨(R u76 Z548 76),Z4599,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1530 93),Z5691,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2326 109),Z6546,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3503,(R (R Z7677 u64 64) u88 88),Z3503,Z3503⟩⟩,⟨⟨Z928,Z4847,Z928,Z928⟩,⟨Z1765,Z6024,Z1765,Z1765⟩,⟨(R u49 Z2576 49),Z6774,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z988,Z4892,Z988,Z988⟩,⟨Z1826,Z6080,Z1826,Z1826⟩,⟨Z2626,Z6841,Z2626,Z2626⟩⟩,⟨⟨(R u76 Z185 76),Z4236,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1196 u88 88),(R Z5325 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 (R u39 Z2034 39) 40),Z6260,(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,⟨(R u90 Z2990 90),(R Z7127 u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u40 Z360 40),Z4493,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1412,Z5494,Z1412,Z1412⟩,⟨Z2232,Z6426,Z2232,Z2232⟩,⟨Z3328,(R (R Z7470 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z615 76),(R Z4768 u20 20),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1593 93),Z5755,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6590,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3589,Z7749,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3934,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,Z5213,Z1042,Z1042⟩,⟨Z1852,Z6116,Z1852,Z1852⟩,⟨Z2731,Z6872,Z2731,Z2731⟩⟩,⟨⟨(R u14 Z261 14),(R Z4306 u20 20),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R Z5367 u20 20),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u109 Z2116 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3049 u124 124),Z7386,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4527,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1473 29),Z5544,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2256 60),(R Z6466 u88 88),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3410,(R Z7505 u88 88),Z3410,Z3410⟩⟩,⟨⟨Z767,(R Z4790 u20 20),Z767,Z767⟩,⟨Z1659,Z5958,Z1659,Z1659⟩,⟨(R u113 Z2515 113),Z6658,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3639,(R Z7796 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4010,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1108,Z5251,Z1108,Z1108⟩,⟨(R u109 Z1906 109),Z6156,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2776 120),(R (R Z6944 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z296,Z4350,Z296,Z296⟩,⟨(R u90 Z1355 90),(R Z5410 u20 20),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2171,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2171,Z2171⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z524,Z4556,Z524,Z524⟩,⟨(R u93 Z1497 93),Z5658,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z6512,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3463,(R Z7645 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),Z4816,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1737,Z5996,Z1737,Z1737⟩,⟨(R u49 Z2532 49),(R Z6710 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4194,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1148,Z5279,Z1148,Z1148⟩,⟨(R Z1971 u104 104),Z6212,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R (R Z7053 u16 16) u80 80),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z331,Z4400,Z331,Z331⟩,⟨Z1380,Z5457,Z1380,Z1380⟩,⟨Z2199,Z6386,Z2199,Z2199⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7444 u16 16) u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z555,Z4613,Z555,Z555⟩,⟨Z1553,Z5708,Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z6554,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3525,Z7698,Z3525,Z3525⟩⟩,⟨⟨(R Z958 u20 20),Z4853,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1800,Z6036,Z1800,Z1800⟩,⟨(R u49 Z2586 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38026 ok38026)
