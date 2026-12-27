import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s26860 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913528579162128) (lf 57349) (lf 57349)) (node (lf 1279038238836817932) (lf 918820090991149084) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140750441922744) (lf 11007123492) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990851) (lf 129755526299716) (lf 1990851) (lf 1990851))) (node (node (lf 40134926082057) (lf 112163272884268) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833158153) (lf 7379508364282998194206) (lf 31338833158153) (lf 31338833158153)) (node (lf 972888033719779464) (lf 134155989114984) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943791) (lf 1099008062457217060) (lf 16040943791) (lf 16040943791))) (node (node (lf 96216999387271) (lf 7895909104260166680592) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339638464533) (lf 918833285130780716) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553310987325458780586000) (lf 1062924286098538504) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211529) (lf 1062958370958999622) (lf 3211529) (lf 3211529))) (node (node (lf 47832447049751) (lf 711652306692849688) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107974297) (lf 7896125303430559924288) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311374549144) (lf 1153040261795479572) (lf 119311374549144) (lf 119311374549144)) (lf 3539277))) (node (node (node (lf 1597579) (lf 711654507528044572) (lf 1597579) (lf 1597579)) (node (lf 855771350710796430) (lf 7379481341585722294300) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 918844288368394372) (lf 747687708499165220) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443547813) (lf 1998928) (lf 16443547813) (lf 16443547813))) (node (node (lf 900799099506311300) (lf 100060793061411) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315234829) (lf 8265105202209998159902) (lf 7315234829) (lf 7315234829)) (node (lf 44535388872717) (lf 8559964864919107715080) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880275) (lf 8560262118987189125158) (lf 16577880275) (lf 16577880275))) (node (node (lf 5435957263) (lf 864770297587630096) (lf 5435957263) (lf 5435957263)) (node (lf 134702859460757) (lf 963882476215304236) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254295) (lf 9395896332) (lf 65426915254295) (lf 65426915254295)) (node (lf 3473693) (lf 1071984262045827152) (lf 3473693) (lf 3473693))) (node (node (lf 118208171532423) (lf 1008889885857480728) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564861) (lf 1044920334828765192) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 8560027923010472411158) (lf 1663131) (lf 1663131)) (lf 3473751))) (node (node (node (lf 13221568645) (lf 963856087936163868) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 7896107269240841109532) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453701) (lf 1071947981182058534) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 17181802604) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932939) (lf 1008916280780783688) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071961176664260774) (lf 963865983540641832) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1062970472097464460) (lf 8560027915313891016712) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7986815033) (lf 1044936275599687736) (lf 7986815033) (lf 7986815033))) (node (node (lf 12013707411) (lf 7527055287578597376016) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 7527136368864564609070) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 90169483231246) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326247) (lf 1108019664321953896) (lf 3326247) (lf 3326247))) (node (node (lf 48929945329673) (lf 6715425574329711493144) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074925) (lf 134150821609484) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 101166076067876) (lf 1827031) (lf 1827031)) (lf 3285391))) (node (node (node (lf 4764917767) (lf 95668450738216) (lf 4764917767) (lf 4764917767)) (node (lf 1035923583015338118) (lf 783713199668428830) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333810761) (lf 1044943975603830854) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943819) (lf 8707691955289546227748) (lf 16040943819) (lf 16040943819))) (node (node (lf 7526974222789667537028) (lf 6641512492847125954576) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 368681) (lf 109956397858856) (lf 368681) (lf 368681)) (node (lf 53331750412365) (lf 828737103596027912) (lf 53331750412365) (lf 53331750412365)) (node (lf 140753999085758) (lf 1098987173883461700) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 86321931657349) (lf 900799095546380304) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772813337) (lf 8265006135112823734324) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401625) (lf 8781397854696597929998) (lf 5973401625) (lf 5973401625)) (lf 3195205)) (node (node (lf 828746454143238280) (lf 918817892102406168) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575599) (lf 738675560972320788) (lf 12953575599) (lf 12953575599)) (node (lf 140752589652184) (lf 130853024677926) (lf 140752589652184) (lf 140752589652184)) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620398571544) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103914386137229) (lf 783712100156801052) (lf 103914386137229) (lf 103914386137229)) (node (lf 614467) (lf 13154607172) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 13288210502) (lf 7047258181) (lf 7047258181))) (node (node (lf 79791760605869319544422404) (lf 900815593925050414) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7046897705) (lf 8264952079822667284510) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 76974940848136) (lf 1663051) (lf 1663051)) (node (lf 7449976913) (lf 8560118003799113007142) (lf 7449976913) (lf 7449976913))) (node (node (lf 6420178585566483398790) (lf 6641539514444890226704) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973740197) (lf 864791188308672556) (lf 101716973740197) (lf 101716973740197)) (node (lf 1089988771729391762) (lf 8707908112678497615880) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3522827) (lf 1098997069622476870) (lf 3522827) (lf 3522827))) (node (node (lf 100615582834835) (lf 7379409281792660979736) (lf 100615582834835) (lf 100615582834835)) (node (lf 105565532897460) (lf 1008916274136858696) (lf 105565532897460) (lf 105565532897460)) (node (lf 778315) (lf 90170020102166) (lf 778315) (lf 778315)) (lf 3457359))) (node (node (node (lf 872488965) (lf 85766403620892) (lf 872488965) (lf 872488965)) (node (lf 8191210140077751713934) (lf 7084360458003596869660) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 891802896575283236) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 129756868477016) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 105558351282211) (lf 1006739467) (lf 1006739467)) (node (lf 3154436111) (lf 105557411594280) (lf 3154436111) (lf 3154436111)) (node (lf 12248998395249496195084) (lf 107761266884616) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16443654324) (lf 8707908129171172032550) (lf 16443654324) (lf 16443654324))) (node (node (lf 5435957257) (lf 963849490866176016) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424759956) (lf 6715425586424339398702) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151174) (lf 135249326424076) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3408159) (lf 1071986461069115472) (lf 3408159) (lf 3408159))) (node (node (lf 7895918115861830975622) (lf 864774695634173976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 698140415009931276) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 882787995705966614) (lf 14832738461) (lf 14832738461)) (lf 3391835))) (node (node (node (lf 11074183301) (lf 86865915248670) (lf 11074183301) (lf 11074183301)) (node (lf 125355399856260) (lf 963856087936253980) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852103) (lf 891813891691561016) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 16510779510) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 963882476215304259) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154485289) (lf 963869282075574312) (lf 3154485289) (lf 3154485289)) (node (lf 61028331806791) (lf 1153011673687425032) (lf 61028331806791) (lf 61028331806791)) (node (lf 206716105719864) (lf 1107986671322398776) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 7748434236364146507923) (lf 7379508356586416799760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 7527172397661583638574) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 118756785979406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3359031)) (node (node (lf 10330573028832560988168) (lf 810731501045317656) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499757) (lf 738675560569667598) (lf 499757) (lf 499757)) (node (lf 1585320401457315920) (lf 118758262374436) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375481))) (node (node (node (lf 11208302727) (lf 109964249595944) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174565) (lf 918821190502809630) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485877828) (lf 134153707413574) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1941613) (lf 8560172045895129923620) (lf 1941613) (lf 1941613))) (node (node (lf 918820095555379332) (lf 7526956208386795044880) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4362412049) (lf 963882476215304232) (lf 4362412049) (lf 4362412049)) (node (lf 5436465225) (lf 1153022668803866632) (lf 5436465225) (lf 5436465225)) (node (lf 17248821441) (lf 1062957271447371844) (lf 17248821441) (lf 17248821441))) (node (node (lf 6641530511650192507012) (lf 963849490866487312) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772715033) (lf 7896125296833490157620) (lf 31339772715033) (lf 31339772715033)) (node (lf 729161) (lf 101165002326036) (lf 729161) (lf 729161)) (lf 3162439)) (node (node (lf 972878684850667656) (lf 711654505716105244) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819292319) (lf 85222083919892) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 108863999754296) (lf 1892581) (lf 1892581)) (lf 684626312694005776)))) (node (node (node (node (lf 1335429) (lf 900827138058944536) (lf 1335429) (lf 1335429)) (node (lf 990895282651873420) (lf 900805692213264412) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1663171) (lf 1269840) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 130855172161606) (lf 15906709733) (lf 15906709733))) (node (node (lf 110510650499207) (lf 963865983540813870) (lf 110510650499207) (lf 110510650499207)) (node (lf 3154468875) (lf 8264961087021922041886) (lf 3154468875) (lf 3154468875)) (node (lf 15772262603) (lf 6124958618387998687240) (lf 15772262603) (lf 15772262603)) (node (lf 909393) (lf 8560172046994641551398) (lf 909393) (lf 909393))) (node (node (lf 783713206245908614) (lf 7526983229984559317008) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702322573461) (lf 900825483422728236) (lf 134702322573461) (lf 134702322573461)) (node (lf 186922882973764) (lf 1153049057083326472) (lf 186922882973764) (lf 186922882973764)) (node (lf 3162383) (lf 1153049061244076102) (lf 3162383) (lf 3162383))) (node (node (lf 118208171548823) (lf 8264852997332330070040) (lf 118208171548823) (lf 118208171548823)) (node (lf 105565532881048) (lf 698134917183275016) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810643) (lf 127553416003606) (lf 1810643) (lf 1810643)) (lf 3375445))) (node (node (node (lf 1409392645) (lf 819740898585133084) (lf 1409392645) (lf 1409392645)) (node (lf 417827) (lf 7527091322972686172188) (lf 417827) (lf 417827)) (node (lf 127008023060679) (lf 1107975678689460260) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798631) (lf 129757942218856) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476770955) (lf 1008913531800387648) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 117653515894824) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 127552476479496) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880279) (lf 1099008062591434790) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731948684) (lf 819734300642869264) (lf 9731948684) (lf 9731948684)) (node (lf 1499191) (lf 810743595673223214) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 8707691942095406694412) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3195173) (lf 1099005866923589720) (lf 3195173) (lf 3195173))) (node (node (lf 7896026205551422750854) (lf 1008889885857513496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466523) (lf 828747552983023628) (lf 1466523) (lf 1466523)) (node (lf 6510338127) (lf 1044917583902015510) (lf 6510338127) (lf 6510338127)) (lf 3318163))) (node (node (node (lf 1006706695) (lf 864777994370547742) (lf 1006706695) (lf 1006706695)) (node (lf 30239724216359) (lf 810734797835272222) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964745) (lf 891820488761327684) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108541542600) (lf 7969741127546529169444) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 86321394720907) (lf 117660831105102) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362461225) (lf 918834384642424872) (lf 4362461225) (lf 4362461225)) (node (lf 61028197523471) (lf 7969741112153366380552) (lf 61028197523471) (lf 61028197523471)) (node (lf 3113068) (lf 8781695115361749106744) (lf 3113068) (lf 3113068))) (node (node (lf 29139004497941) (lf 8264952072126085890064) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 7896125293534955274286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 6125057700878335901710) (lf 1777753) (lf 1777753)) (lf 3506491)) (node (node (lf 119307280507029) (lf 7527091320773662916632) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685058205) (lf 891797947900542990) (lf 12685058205) (lf 12685058205)) (node (lf 193520556769360) (lf 16375906340) (lf 193520556769360) (lf 193520556769360)) (lf 3506553))) (node (node (node (lf 13355835527) (lf 95668450738220) (lf 13355835527) (lf 13355835527)) (node (lf 2751782921) (lf 6641611579735509680158) (lf 2751782921) (lf 2751782921)) (node (lf 128107668906183) (lf 129749620490267) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315497005) (lf 9076689887159191650340) (lf 7315497005) (lf 7315497005))) (node (node (lf 43433863553039) (lf 702640709391581200) (lf 43433863553039) (lf 43433863553039)) (node (lf 11215908652483279650832) (lf 1008923970718318632) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 5436448841) (lf 8707745983091911983112) (lf 5436448841) (lf 5436448841)) (node (lf 3219847) (lf 8707836088069808390212) (lf 3219847) (lf 3219847))) (node (node (lf 810733704834072708) (lf 702645107706527768) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543157) (lf 7896071254737473241142) (lf 4362543157) (lf 4362543157)) (node (lf 6510288921) (lf 127553281785876) (lf 6510288921) (lf 6510288921)) (lf 3342663)) (node (node (lf 253979) (lf 6715326497336932417564) (lf 253979) (lf 253979)) (node (lf 1564831) (lf 10403102742) (lf 1564831) (lf 1564831)) (node (lf 1876131) (lf 129754720993336) (lf 1876131) (lf 1876131)) (lf 810727102260609040)))) (node (node (node (node (lf 1335431) (lf 83568118751256) (lf 1335431) (lf 1335431)) (node (lf 10551960982613777399830) (lf 1008892084880769052) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 15838961772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 14496235600) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370117) (lf 963869282075697204) (lf 110511187370117) (lf 110511187370117)) (node (lf 1053937981793255562) (lf 8265042151815214858270) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1679437) (lf 82472499068936) (lf 1679437) (lf 1679437)) (node (lf 860241) (lf 1044926379995037734) (lf 860241) (lf 860241))) (node (node (lf 1140973581) (lf 79167790317584) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 1008911876090232876) (lf 101716973625493) (lf 101716973625493)) (node (lf 186922882859028) (lf 82472767504396) (lf 186922882859028) (lf 186922882859028)) (node (lf 3424537) (lf 134154914824272) (lf 3424537) (lf 3424537))) (node (node (lf 100615985488019) (lf 819738698689347608) (lf 100615985488019) (lf 100615985488019)) (node (lf 516147) (lf 828747552714588168) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 135249997512726) (lf 1827019) (lf 1827019)) (lf 3539285))) (node (node (node (lf 4630814725) (lf 918820090991370268) (lf 4630814725) (lf 4630814725)) (node (lf 1466531) (lf 864776895597117468) (lf 1466531) (lf 1466531)) (node (lf 1035937878814244998) (lf 91269867634726) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 17181769832) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624500363) (lf 109956397858883) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971407) (lf 864786790262095912) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 17180983304) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577650871) (lf 8560172056890246201400) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 963849490866208784) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 7527091332868290822190) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881943) (lf 140746884251660) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211559) (lf 1108019663248212056) (lf 3211559) (lf 3211559))) (node (node (lf 31337759301641) (lf 7379481339386699038744) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575925) (lf 972862741059141644) (lf 4362575925) (lf 4362575925)) (node (lf 6375989279) (lf 1153040261929697302) (lf 6375989279) (lf 6375989279)) (lf 3473761))) (node (node (node (lf 1543626759) (lf 963857187447791646) (lf 1543626759) (lf 1543626759)) (node (lf 100617059360903) (lf 918821190502776862) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120437257) (lf 1071964473856475204) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638249672) (lf 1098969579549671460) (lf 15638249672) (lf 15638249672))) (node (node (lf 112709673787525) (lf 5829855753602429288464) (lf 112709673787525) (lf 112709673787525)) (node (lf 532527) (lf 105558351282216) (lf 532527) (lf 532527)) (node (lf 100949364644900102929465358) (lf 1098969577670623240) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 25502253116) (lf 1099008063799394360) (lf 25502253116) (lf 25502253116))) (node (node (lf 3557007381) (lf 7527136352371890192400) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651826838) (lf 7084369478396991160372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401625) (lf 8781388847497343172622) (lf 5973401625) (lf 5973401625)) (lf 3506497)) (node (node (lf 101715094446217) (lf 7896071238244798824472) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362592287) (lf 1062934733740933134) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095064) (lf 11140726822) (lf 123709958095064) (lf 123709958095064)) (lf 3375485))) (node (node (node (lf 7305658333200028598407) (lf 105564055535660) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 783713201815928862) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 135250333057104) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906717900) (lf 1153040262869221412) (lf 15906717900) (lf 15906717900))) (node (node (lf 81605370723237347941498886) (lf 7084252365015470014480) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16308936883) (lf 918829986595848236) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 8560181037701221892104) (lf 6510223433) (lf 6510223433)) (node (lf 3514795) (lf 8781695121958818873412) (lf 3514795) (lf 3514795))) (node (node (lf 47830836387863) (lf 7084252369413516525592) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543145) (lf 918834384776822838) (lf 4362543145) (lf 4362543145)) (node (lf 119311441666201) (lf 7305649324896429572116) (lf 119311441666201) (lf 119311441666201)) (lf 3375437)) (node (node (lf 1269907) (lf 85764860084252) (lf 1269907) (lf 1269907)) (node (lf 106115624304824) (lf 891797948437413910) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892515) (lf 108864805060676) (lf 1892515) (lf 1892515)) (lf 79170072240144))))) (node (node (node (node (node (lf 155653) (lf 702645109250031640) (lf 155653) (lf 155653)) (node (lf 1279055281468424212) (lf 85767141785628) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 140750441906360) (lf 11141341222) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990819) (lf 16376168516) (lf 1990819) (lf 1990819))) (node (node (lf 79790579942186610048679940) (lf 13086867500) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 7527082316872943042590) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044945627757707400) (lf 1108013062084804712) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911023) (lf 140753864261668) (lf 16040911023) (lf 16040911023))) (node (node (lf 96217938927759) (lf 711647908646338576) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363464596172608782372) (lf 98961281417260) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 712787) (lf 140746615816200) (lf 712787) (lf 712787)) (node (lf 3260681) (lf 1107994367903793222) (lf 3260681) (lf 3260681))) (node (node (lf 84023517438318590189256710) (lf 711652306961285144) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115288719513) (lf 8265105220901695832128) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008925627905540248) (lf 8707908119275567382548) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3359055))) (node (node (node (lf 1335443) (lf 89620666974236) (lf 1335443) (lf 1335443)) (node (lf 999886538786652302) (lf 7527055294175667142684) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412634141899923931268) (lf 828752501791981604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 16509747280) (lf 15369543845) (lf 15369543845))) (node (node (lf 900803497552822404) (lf 900825483422752832) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926403915789) (lf 95660598984744) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 90169080578056) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880243) (lf 8707836071577133973542) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140957193) (lf 900799095143464976) (lf 1140957193) (lf 1140957193)) (node (lf 134702322458773) (lf 1008918473160097836) (lf 134702322458773) (lf 134702322458773)) (node (lf 47834326425623) (lf 118756651761676) (lf 47834326425623) (lf 47834326425623)) (node (lf 3490077) (lf 134155988697168) (lf 3490077) (lf 3490077))) (node (node (lf 118209782210711) (lf 783709901133545496) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548467) (lf 1071941932593037320) (lf 1548467) (lf 1548467)) (node (lf 999920077649821850) (lf 8560036930209727168534) (lf 999920077649821850) (lf 999920077649821850)) (lf 3490135))) (node (node (node (lf 10000375941) (lf 1008892084880957468) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 8265042150715703230492) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 134151559929894) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 16376512622) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957921293) (lf 112161125417036) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071952929991475342) (lf 1008901980485435432) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854107422429315212) (lf 8707601867903835865096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986683961) (lf 1062950674377605176) (lf 7986683961) (lf 7986683961))) (node (node (lf 14161191059) (lf 783705505234534416) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 864786791201767470) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 91268994875406) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211569) (lf 140753864818792) (lf 3211569) (lf 3211569))) (node (node (lf 48932092846101) (lf 7084360455804573614104) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094074909) (lf 698139315632504846) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 107763145932836) (lf 14967038111) (lf 14967038111)) (lf 3457393))) (node (node (node (lf 4765048839) (lf 98966985670696) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981061849222) (lf 810734797835304990) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 1062958374113345606) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943787) (lf 8781478931584518651940) (lf 16040943787) (lf 16040943787))) (node (node (lf 918813498284261508) (lf 6715299469142098378768) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362444817) (lf 963880277192015912) (lf 4362444817) (lf 4362444817)) (node (lf 5436465229) (lf 8560117987306438590472) (lf 5436465229) (lf 5436465229)) (node (lf 140753998954686) (lf 1153030369411907652) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 99516339658901) (lf 8265042144118633463824) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655861) (lf 7527172400960118521908) (lf 3825655861) (lf 3825655861)) (node (lf 6510288969) (lf 7969876223440722624526) (lf 6510288969) (lf 6510288969)) (lf 3227973)) (node (node (lf 972861642219094152) (lf 7896125281440327368728) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575583) (lf 747682760227078164) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 135251071254566) (lf 843877) (lf 843877)) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 783709902542848024) (lf 1106053) (lf 1106053)) (node (lf 846763051944411276) (lf 810733698323677212) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 680003) (lf 13288128539) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 118760544075846) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760605869320014209030) (lf 918829992434565166) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7046766601) (lf 7084369466302363254814) (lf 7046766601) (lf 7046766601)) (node (lf 5302231115) (lf 630578719991365640) (lf 5302231115) (lf 5302231115)) (node (lf 909421) (lf 8707691956389057855526) (lf 909421) (lf 909421))) (node (node (lf 711647915559436422) (lf 6715326490739862650896) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101716973740181) (lf 900819985864507436) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973368901) (lf 8781695088973470040072) (lf 5973368901) (lf 5973368901)) (node (lf 3178765) (lf 1153040265150922822) (lf 3178765) (lf 3178765))) (node (node (lf 118207768879251) (lf 7526983234382605828120) (lf 118207768879251) (lf 118207768879251)) (node (lf 864792845495992472) (lf 8265105225299742343240) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 680011) (lf 108861718052886) (lf 680011) (lf 680011)) (lf 3539279))) (node (node (node (lf 1409359877) (lf 107212853051420) (lf 1409359877) (lf 1409359877)) (node (lf 303139) (lf 7379508363183486566428) (lf 303139) (lf 303139)) (node (lf 47834058006599) (lf 1044925283906158628) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927751) (lf 130856380121176) (lf 7449927751) (lf 7449927751))) (node (node (lf 5033287691) (lf 105558351306816) (lf 5033287691) (lf 5033287691)) (node (lf 7449468967) (lf 109955994976296) (lf 7449468967) (lf 7449468967)) (node (lf 12249124497688531386380) (lf 108860778528776) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16443539636) (lf 8781695105466144456742) (lf 16443539636) (lf 16443539636))) (node (node (lf 79724190736521) (lf 1008885487810969616) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 7084360467899201519662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103366625961301253300994070) (lf 7305649320498383061004) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3440927) (lf 134156257165392) (lf 3440927) (lf 3440927))) (node (node (lf 7896026205551489900690) (lf 918817891967926296) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564843) (lf 10403020812) (lf 1564843) (lf 1564843)) (node (lf 123160135041180) (lf 8560172038198548529174) (lf 123160135041180) (lf 123160135041180)) (lf 3440987))) (node (node (node (lf 13221666949) (lf 107212987269150) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682161262724) (lf 8265105201110486532124) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874311) (lf 101165472284728) (lf 57729796874311) (lf 57729796874311)) (node (lf 860233) (lf 2097396) (lf 860233) (lf 860233))) (node (node (lf 81000833945388945089052676) (lf 1008918473160097859) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362461229) (lf 1008905279020367912) (lf 4362461229) (lf 4362461229)) (node (lf 44535523106831) (lf 6789149491433807593480) (lf 44535523106831) (lf 44535523106831)) (node (lf 206716105588792) (lf 8560262128882793775160) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 1220629) (lf 7527082309176361648144) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 7896107279136445759534) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 127552879132686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522871)) (node (node (lf 10330573028832560971784) (lf 7896017195049270280216) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 499741) (lf 747682759824424974) (lf 499741) (lf 499741)) (node (lf 1585320401457315920) (lf 127554355527716) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408249))) (node (node (node (lf 13355786375) (lf 112163272884264) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 86866653446174) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125765) (lf 1107994370387132486) (lf 119310502125765) (lf 119310502125765)) (node (lf 893005) (lf 7969885242734605287460) (lf 893005) (lf 893005))) (node (node (lf 1171471) (lf 684626313432203280) (lf 1171471) (lf 1171471)) (node (lf 532521) (lf 1008918473160097832) (lf 532521) (lf 532521)) (node (lf 6510223439) (lf 882780299124572168) (lf 6510223439) (lf 6510223439)) (node (lf 17248813248) (lf 134153572581444) (lf 17248813248) (lf 17248813248))) (node (node (lf 702645114753925252) (lf 8265105194513416765456) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3825655849) (lf 1008905279020580916) (lf 3825655849) (lf 3825655849)) (node (lf 5973286937) (lf 108861583835156) (lf 5973286937) (lf 5973286937)) (lf 3211591)) (node (node (lf 972878684850651272) (lf 711654505984540700) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564855) (lf 972862741596012564) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 12348686392) (lf 1925349) (lf 1925349)) (lf 711647910458277904)))) (node (node (node (node (lf 1597573) (lf 918817891968114712) (lf 1597573) (lf 1597573)) (node (lf 8117414155484147122316) (lf 918820090991181852) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 14496235547) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 16376184902) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370119) (lf 864790088998453300) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745452171) (lf 7527136360068471586846) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 8559928836122088685576) (lf 13758980235) (lf 13758980235)) (node (lf 7315726417) (lf 8560181054193896308774) (lf 7315726417) (lf 7315726417))) (node (node (lf 783713206178758790) (lf 711647911196475408) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447589) (lf 918839882200645676) (lf 103916265447589) (lf 103916265447589)) (node (lf 1531272257321074708) (lf 1099008060578168840) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3244303) (lf 1044953867785797712) (lf 3244303) (lf 3244303))) (node (node (lf 100615582834823) (lf 83565836828696) (lf 100615582834823) (lf 100615582834823)) (node (lf 516157) (lf 10402988040) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 129752439291926) (lf 1810635) (lf 1810635)) (lf 3391829))) (node (node (node (lf 2483134469) (lf 864776894858919964) (lf 2483134469) (lf 2483134469)) (node (lf 1351843) (lf 819740899323330588) (lf 1351843) (lf 1351843)) (node (lf 118210990497927) (lf 828753601303609382) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 130857453863016) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 918844280247222307) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 123151745122344) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 129751499767816) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880247) (lf 140753864278054) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731948680) (lf 864770297587662864) (lf 9731948680) (lf 9731948680)) (node (lf 31339772698647) (lf 7896017207143898185774) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 7969876222341210996748) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227941) (lf 9076843038133824847960) (lf 3227941) (lf 3227941))) (node (node (lf 1253401) (lf 6641611576436974796824) (lf 1253401) (lf 1253401)) (node (lf 1400987) (lf 882790748511567884) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 1062931982679932950) (lf 6510338079) (lf 6510338079)) (lf 3375457))) (node (node (node (lf 1543577607) (lf 918821190502998046) (lf 1543577607) (lf 1543577607)) (node (lf 88858040197222780681601030) (lf 819741997224230942) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 107762542051396) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638249700) (lf 8560036937906308562980) (lf 15638249700) (lf 15638249700))) (node (node (lf 112709673787531) (lf 123151745400899) (lf 112709673787531) (lf 112709673787531)) (node (lf 3154452497) (lf 1008906378532012072) (lf 3154452497) (lf 3154452497)) (node (lf 100949364644900102929465414) (lf 8560036922513145774088) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 25502253116) (lf 1099005864776106040) (lf 25502253116) (lf 25502253116))) (node (node (lf 1946361877) (lf 7527091316375616405520) (lf 1946361877) (lf 1946361877)) (node (lf 9076653869361651925158) (lf 8265060175009817395246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 7305649321597894688782) (lf 6510288983) (lf 6510288983)) (lf 3350935)) (node (node (lf 101715094462601) (lf 8264961083723387158552) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565801316508) (lf 85221681266702) (lf 105565801316508) (lf 105565801316508)) (node (lf 141302345490649) (lf 135250937036836) (lf 141302345490649) (lf 141302345490649)) (lf 3539321))) (node (node (node (lf 11208417415) (lf 107214061027372) (lf 11208417415) (lf 11208417415)) (node (lf 7046766631) (lf 6715398556030482104350) (lf 7046766631) (lf 7046766631)) (node (lf 119310502125705) (lf 129752774836304) (lf 119310502125705) (lf 119310502125705)) (node (lf 130307833233612) (lf 8560262117887677497380) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 25840603750411) (lf 702640709660016656) (lf 25840603750411) (lf 25840603750411)) (node (lf 3691421747) (lf 810743593928343596) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 9076680864566774104072) (lf 6510223437) (lf 6510223437)) (node (lf 3416479) (lf 1098997069488259140) (lf 3416479) (lf 3416479))) (node (node (lf 810733705035423876) (lf 6420169582758764707864) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 31339638497305) (lf 8265006136212335362102) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973286937) (lf 129752305074196) (lf 5973286937) (lf 5973286937)) (lf 3375433)) (node (node (lf 221195) (lf 7379409283991684235292) (lf 221195) (lf 221195)) (node (lf 1581121) (lf 738675561106538518) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 130854232637496) (lf 1925351) (lf 1925351)) (lf 864770297789153296)))) (node (node (node (node (lf 1597575) (lf 107212584894488) (lf 1597575) (lf 1597575)) (node (lf 10551960982613777399822) (lf 6641611578635998052380) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840344261) (lf 15973179502) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 15570108496) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187435657) (lf 1008905279020490804) (lf 110511187435657) (lf 110511187435657)) (node (lf 24741897609229) (lf 918821190637289502) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710789) (lf 7231799291609604079624) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657385143260479568) (lf 1071947978161913894) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 44531361898509) (lf 783705503087001616) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025317) (lf 918844280247222316) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 90169349013516) (lf 1761367) (lf 1761367)) (node (lf 3375389) (lf 1108004263508508752) (lf 3375389) (lf 3375389))) (node (node (lf 118208171532435) (lf 864774695634141208) (lf 118208171532435) (lf 118208171532435)) (node (lf 516123) (lf 882790748243132424) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 17181098006) (lf 1826971) (lf 1826971)) (lf 3359063))) (node (node (node (lf 9463472261) (lf 918841536836894748) (lf 9463472261) (lf 9463472261)) (node (lf 29140078370853) (lf 8265006121918684200988) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466154191170060422) (lf 972868789379727398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 130857722298476) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 109964249645128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458746023) (lf 900815587817930792) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062970472097464516) (lf 6125057697579801018376) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 135805189939383) (lf 8707746009480191049784) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3422724115) (lf 1008885487811002384) (lf 3422724115) (lf 3422724115)) (node (lf 93696104703966975552176150) (lf 819750794927980590) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415303) (lf 8707836057283482812428) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227943) (lf 8781713156148537688168) (lf 3227943) (lf 3227943))) (node (node (lf 48929945346057) (lf 7527055291976643887128) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575917) (lf 1044920335097200652) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 8707908120375079010326) (lf 15101321431) (lf 15101321431)) (lf 3490145))) (node (node (node (lf 2617368583) (lf 1008893184392585246) (lf 2617368583) (lf 2617368583)) (node (lf 127005875364007) (lf 86866653413406) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745221) (lf 134153573195844) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638233288) (lf 1153012775078117412) (lf 15638233288) (lf 15638233288))) (node (node (lf 112710479126669) (lf 684626310882066448) (lf 112710479126669) (lf 112710479126669)) (node (lf 385041) (lf 963875879145439272) (lf 385041) (lf 385041)) (node (lf 100949364644900102929432590) (lf 1153012773199069192) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17249001711) (lf 1108019661100728376) (lf 17249001711) (lf 17249001711))) (node (node (lf 86321931657363) (lf 864770298527350800) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 7527091336166825705524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 7305658328797149446158) (lf 6510288983) (lf 6510288983)) (lf 3522881)) (node (node (lf 119307280490633) (lf 8265006119719660945432) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309023) (lf 1071941932995690510) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942040) (lf 118758396592166) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391869))) (node (node (node (lf 1122313) (lf 105557613084716) (lf 1122313) (lf 1122313)) (node (lf 3825541157) (lf 7895990176750040891422) (lf 3825541157) (lf 3825541157)) (node (lf 128106595131529) (lf 1044953871208480856) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906668748) (lf 8707908128071660404772) (lf 15906668748) (lf 15906668748))) (node (node (lf 87420906365067) (lf 7379400270195359711248) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282388627) (lf 95662746484780) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 1153030365385375752) (lf 53331750363153) (lf 53331750363153)) (node (lf 3547567) (lf 1099008064604700740) (lf 3547567) (lf 3547567))) (node (node (lf 47832447000599) (lf 7379400274593406222360) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543129) (lf 7896125297933001785398) (lf 4362543129) (lf 4362543129)) (node (lf 123709622395033) (lf 1044916484390387732) (lf 123709622395033) (lf 123709622395033)) (lf 3440973)) (node (node (lf 1269899) (lf 783712100156768284) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151800) (lf 85222218137622) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 13153992772) (lf 1990891) (lf 1990891)) (lf 107212048023568))))) (node (node (node (node (node (lf 90119) (lf 711652308504789016) (lf 90119) (lf 90119)) (node (lf 1279055281468424204) (lf 963856087935942684) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 565315) (lf 12349300792) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 135253084520516) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760533807327459983364) (lf 117660831105068) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112224777) (lf 810734799580200990) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874296258696) (lf 1071986464089030764) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 131407344877742) (lf 7305739406784581795878) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96217938911371) (lf 711647908914774032) (lf 96217938911371) (lf 96217938911371)) (node (lf 11363464596172608782356) (lf 963869282075574316) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14430134419) (lf 8560262102494514708488) (lf 14430134419) (lf 14430134419)) (node (lf 3293449) (lf 140750776565830) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546404981246148614) (lf 6420178589958019465240) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288703129) (lf 918844280381472840) (lf 106115288703129) (lf 106115288703129)) (node (lf 123159866572952) (lf 1099005862360186900) (lf 123159866572952) (lf 123159866572952)) (lf 3408207))) (node (node (node (lf 7158066364012550996100) (lf 85766403588124) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 999903581552459926) (lf 783712102304301084) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026930679425286276) (lf 882795697320525860) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041038983332) (lf 2097232) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 900803498022609030) (lf 918839882200670272) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1433647) (lf 98959536521256) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 91268592222216) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443654372) (lf 1098997067474993190) (lf 16443654372) (lf 16443654372))) (node (node (lf 44531361882121) (lf 918813493921382416) (lf 44531361882121) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 117653516173356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232641372183) (lf 127552744914956) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522845) (lf 1108013059601662032) (lf 3522845) (lf 3522845))) (node (node (lf 118209782145159) (lf 810731499300421656) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548459) (lf 698136016963354636) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 828744800177422358) (lf 15101305037) (lf 15101305037)) (lf 3539287))) (node (node (node (lf 11074117765) (lf 1008913529384468508) (lf 11074117765) (lf 11074117765)) (node (lf 98967120789636) (lf 918820091125661724) (lf 98967120789636) (lf 98967120789636)) (node (lf 57729259987013) (lf 1107976778201088038) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 135255903092846) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 112155421147203) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176664260750) (lf 819754091852234792) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062970472097415308) (lf 8781388844198808289288) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7047159865) (lf 1071957873766563896) (lf 7047159865) (lf 7047159865))) (node (node (lf 12013723795) (lf 8264925050528321617936) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 7896071250339426730030) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 107761669537806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3424565)) (node (node (lf 48932092846089) (lf 7379508360984463310872) (lf 48932092846089) (lf 48932092846089)) (node (lf 499765) (lf 698140415144149006) (lf 499765) (lf 499765)) (node (lf 1826975) (lf 108862657576996) (lf 1826975) (lf 1826975)) (lf 3482023))) (node (node (node (lf 9597689991) (lf 100059182333987) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 819741997224263710) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 1071965573368102982) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772246187) (lf 7305793448880598712356) (lf 15772246187) (lf 15772246187))) (node (node (lf 918820095555379338) (lf 7084234350616960499728) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 532525) (lf 1008916274136809512) (lf 532525) (lf 532525)) (node (lf 44535523155985) (lf 8707691939896383438856) (lf 44535523155985) (lf 44535523155985)) (node (lf 140753462083774) (lf 972885277557784644) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 99516071190661) (lf 918813494055895056) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953558553) (lf 8265042163909842763828) (lf 35737953558553) (lf 35737953558553)) (node (lf 794713) (lf 972855590743834638) (lf 794713) (lf 794713)) (lf 3293509)) (node (node (lf 972878684850667668) (lf 963853888912998424) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1581247) (lf 828747553519894548) (lf 1581247) (lf 1581247)) (node (lf 827427) (lf 17181229094) (lf 827427) (lf 827427)) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 819738699561877528) (lf 1138821) (lf 1138821)) (node (lf 990878240020267148) (lf 819740897712635932) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1614019) (lf 13288824902) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 127556637229126) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605869320014209028) (lf 95668451000366) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999369) (lf 7527091324072197799966) (lf 57728185999369) (lf 57728185999369)) (node (lf 5167996939) (lf 78074452492296) (lf 5167996939) (lf 5167996939)) (node (lf 7449944145) (lf 8781478932684030279718) (lf 7449944145) (lf 7449944145))) (node (node (lf 783705509597364358) (lf 7084261372214724771856) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702591025331) (lf 918834384642424876) (lf 134702591025331) (lf 134702591025331)) (node (lf 5570600981) (lf 1099005861554880520) (lf 5570600981) (lf 5570600981)) (node (lf 3195149) (lf 8707908146763358076998) (lf 3195149) (lf 3195149))) (node (node (lf 87421443301511) (lf 711652309242986520) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717040857240) (lf 963882476215320652) (lf 101717040857240) (lf 101717040857240)) (node (lf 1558297153620230170) (lf 10066984982) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3178833))) (node (node (node (lf 2483101701) (lf 783715955829489692) (lf 2483101701) (lf 2483101701)) (node (lf 319523) (lf 810733700068573212) (lf 319523) (lf 319523)) (node (lf 98531217785703672605851654) (lf 1062939682415673380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 16376332376) (lf 7449927719) (lf 7449927719))) (node (node (lf 80396297311661228071944203) (lf 963875879145463872) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7449468943) (lf 112155286667304) (lf 7449468943) (lf 7449468943)) (node (lf 12249124496039062568972) (lf 9127460872) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023543) (lf 9076843010646034153510) (lf 2023543) (lf 2023543))) (node (node (lf 79724123619464) (lf 783705503087034384) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857884217955877012) (lf 7379508373079091216430) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 7231952416195958210572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3522847) (lf 140753326932048) (lf 3522847) (lf 3522847))) (node (node (lf 7896026202252887867526) (lf 83568118562840) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564827) (lf 738675560435449868) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 891795194960723990) (lf 1826911) (lf 1826911)) (lf 3473755))) (node (node (node (lf 13221798021) (lf 810734798842003486) (lf 13221798021) (lf 13221798021)) (node (lf 1026919682161262724) (lf 86864371712030) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453641) (lf 1044936279022436408) (lf 44535120453641) (lf 44535120453641)) (node (lf 860201) (lf 6789149506826970382372) (lf 860201) (lf 860201))) (node (node (lf 81000834017446539126980612) (lf 1008918479804039244) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154485265) (lf 864791188308672552) (lf 3154485265) (lf 3154485265)) (node (lf 52232238784527) (lf 7231871349203642138632) (lf 52232238784527) (lf 52232238784527)) (node (lf 1693418338057388088) (lf 1098997068682952760) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 15944596496403) (lf 810727102998806544) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968418967) (lf 8265042160611307880494) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061472918) (lf 130851414065166) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3359035)) (node (node (lf 84122774184073) (lf 8264952076524132401176) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559221) (lf 828747553117241358) (lf 12953559221) (lf 12953559221)) (node (lf 193520556818520) (lf 129753378816036) (lf 193520556818520) (lf 193520556818520)) (lf 3424633))) (node (node (node (lf 10134610055) (lf 13086867496) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241189) (lf 963857187447603230) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 118757658394704) (lf 128106595147973) (lf 128106595147973)) (node (lf 892973) (lf 8560181053094384680996) (lf 892973) (lf 892973))) (node (node (lf 25840603766799) (lf 7895891089861657165840) (lf 25840603766799) (lf 25840603766799)) (node (lf 335889) (lf 117653516173352) (lf 335889) (lf 335889)) (node (lf 53331750412305) (lf 7969876220142187741192) (lf 53331750412305) (lf 53331750412305)) (node (lf 3162371) (lf 140750642348100) (lf 3162371) (lf 3162371))) (node (node (lf 810733705035423890) (lf 5829873772398985314328) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3825655833) (lf 7379562420672666271798) (lf 3825655833) (lf 3825655833)) (node (lf 729113) (lf 9932767252) (lf 729113) (lf 729113)) (lf 3227975)) (node (node (lf 1269787) (lf 6420178592157042720796) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 1044920335634071572) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 118759604551736) (lf 1990885) (lf 1990885)) (lf 107212047712272)))) (node (node (node (node (lf 1138823) (lf 918841536568459288) (lf 1138823) (lf 1138823)) (node (lf 1302559) (lf 85767141818396) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 14496784472) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 135253218738246) (lf 15638241477) (lf 15638241477))) (node (node (lf 84122371432581) (lf 98961281417251) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772016811) (lf 864777995108745246) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 81372987424776) (lf 15772246155) (lf 15772246155)) (node (lf 893033) (lf 8781541983078813581350) (lf 893033) (lf 893033))) (node (node (lf 1187857) (lf 7895918111459421437968) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 105558351282220) (lf 103916265447573) (lf 103916265447573)) (node (lf 186922882973716) (lf 78074720927756) (lf 186922882973716) (lf 186922882973716)) (node (lf 3277079) (lf 1062968266563715152) (lf 3277079) (lf 3277079))) (node (node (lf 118207768879239) (lf 783709901133512728) (lf 118207768879239) (lf 118207768879239)) (node (lf 499763) (lf 738675560167014408) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 130851950936086) (lf 1810587) (lf 1810587)) (lf 3424597))) (node (node (node (lf 4630618117) (lf 900805692213452828) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 7379562406379015110684) (lf 1368227) (lf 1368227)) (node (lf 1035945575462789314) (lf 882796796832153638) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 16376463464) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 918844288233209928) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 810743593928343592) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629957) (lf 130851011411976) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781975) (lf 7305793459875714990136) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731932296) (lf 918813493921415184) (lf 9731932296) (lf 9731932296)) (node (lf 65424767508519) (lf 7084369475098456277038) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415315) (lf 8560181039900245147660) (lf 135804250415315) (lf 135804250415315)) (node (lf 3309861) (lf 1099008065946878040) (lf 3309861) (lf 3309861))) (node (node (lf 13745439023113) (lf 6715398552731947221016) (lf 13745439023113) (lf 13745439023113)) (node (lf 855787295240175770) (lf 891797947766325260) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6376054863) (lf 1107967979624726550) (lf 6376054863) (lf 6376054863)) (lf 3408225))) (node (node (node (lf 2617319431) (lf 86866653634590) (lf 2617319431) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 864777994169024542) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852101) (lf 1044942876092203076) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108541542600) (lf 8707610890496253411364) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112710479093899) (lf 1008923970718318659) (lf 112710479093899) (lf 112710479093899)) (node (lf 385065) (lf 900825483422728232) (lf 385065) (lf 385065)) (node (lf 100948774286038799349235726) (lf 8707610875103090622472) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 3113020) (lf 1153049060304551992) (lf 3113020) (lf 3113020))) (node (node (lf 3556974613) (lf 819734302253563920) (lf 3556974613) (lf 3556974613)) (node (lf 9076653869361651925142) (lf 963865983540903982) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 8560027918612425900046) (lf 5973401673) (lf 5973401673)) (lf 3375425)) (node (node (lf 119307280507017) (lf 7527136356769936703512) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592311) (lf 972862741193359374) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474265) (lf 17181212708) (lf 141302345474265) (lf 141302345474265)) (lf 3187075))) (node (node (node (lf 13355901063) (lf 98960543219756) (lf 13355901063) (lf 13355901063)) (node (lf 31338833174537) (lf 7084333437505344225310) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147913) (lf 130852286480464) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906717924) (lf 8707836070477622345764) (lf 15906717924) (lf 15906717924))) (node (node (lf 43433863667727) (lf 6420169578360718196752) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282405043) (lf 819750793317302316) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395921) (lf 891787498379329544) (lf 53331750395921) (lf 53331750395921)) (node (lf 3449251) (lf 1153040265016705092) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 6641530511643681980440) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 7527172402059630149686) (lf 3825639465) (lf 3825639465)) (node (lf 123709622509769) (lf 16375775252) (lf 123709622509769) (lf 123709622509769)) (lf 3424585)) (node (node (lf 1286299) (lf 7526983236581629083676) (lf 1286299) (lf 1286299)) (node (lf 1441187619047702584) (lf 747682760361295894) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 16376070200) (lf 1990887) (lf 1990887)) (lf 900827137522073616)))) (node (node (node (node (lf 1204363) (lf 1008889885857701912) (lf 1204363) (lf 1204363)) (node (lf 86441664369572064459407374) (lf 6715398554930970476572) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 112713432342661) (lf 1999003) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 15838576720) (lf 15906676901) (lf 15906676901))) (node (node (lf 684626317392527492) (lf 1008913530995081268) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3020201997) (lf 7896125284738862252062) (lf 3020201997) (lf 3020201997)) (node (lf 42336231399437) (lf 675614716265152520) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577896691) (lf 1107976775717748774) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973577) (lf 810727101253877776) (lf 1140973577) (lf 1140973577)) (node (lf 134702591025301) (lf 1008916274136809516) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254343) (lf 101164465455116) (lf 65426915254343) (lf 65426915254343)) (node (lf 3391773) (lf 140751984590928) (lf 3391773) (lf 3391773))) (node (node (lf 118209782145171) (lf 900803493189976088) (lf 118209782145171) (lf 118209782145171)) (node (lf 417819) (lf 891797947497889800) (lf 417819) (lf 417819)) (node (lf 1728715) (lf 6125057705276382412822) (lf 1728715) (lf 1728715)) (lf 3408215))) (node (node (node (lf 10000343173) (lf 85767142006812) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 7527172387765978988572) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 1044926383417786406) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 16376496236) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 963880277192015939) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 918829986595848232) (lf 131403384938639) (lf 131403384938639)) (node (lf 990904631520952460) (lf 6789140484234552836104) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1112522164304265398) (lf 8560181064089500958776) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5570207763) (lf 6641611572038928285712) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 8264961095818015064110) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 8707908114877520871436) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260711) (lf 1099008067020619880) (lf 3260711) (lf 3260711))) (node (node (lf 48932092846103) (lf 783709903281045528) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575901) (lf 1062934733606715404) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 1153051257046138902) (lf 1843423) (lf 1843423)) (lf 3514795))) (node (node (node (lf 4764852231) (lf 10939105320) (lf 4764852231) (lf 4764852231)) (node (lf 819750800901554310) (lf 963857187447570462) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166948361) (lf 108862053679174) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 7305739405685070168100) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093893) (lf 684626311150501904) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362444841) (lf 1008911876090232872) (lf 4362444841) (lf 4362444841)) (node (lf 100949364644899552838074382) (lf 7231952413996934955016) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17249001663) (lf 891820483728162884) (lf 17249001663) (lf 17249001663))) (node (node (lf 99516071190675) (lf 7896071233846752313360) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 8264961099116549947444) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 747675608838094862) (lf 53332287348761) (lf 53332287348761)) (lf 3547567)) (node (node (lf 119309428007061) (lf 900803493592891416) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228243487) (lf 134150821625870) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668572) (lf 127554489745446) (lf 140752589668572) (lf 140752589668572)) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 112161125400620) (lf 22541666230281) (lf 22541666230281)) (node (lf 2751766537) (lf 8264925058224903012382) (lf 2751766537) (lf 2751766537)) (node (lf 128107668906121) (lf 1071975468972752984) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 9076843009546522525732) (lf 1957999) (lf 1957999))) (node (node (lf 96216999387275) (lf 7526974222785304559632) (lf 96216999387275) (lf 96216999387275)) (node (lf 8929043885775664726162) (lf 1008901980485435436) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436416017) (lf 972852292208951304) (lf 5436416017) (lf 5436416017)) (node (lf 3383707) (lf 972886377069412422) (lf 3383707) (lf 3383707))) (node (node (lf 30238650327059) (lf 702645109988229144) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825541145) (lf 8265105215404137693238) (lf 3825541145) (lf 3825541145)) (node (lf 123159866687688) (lf 1062930883168305172) (lf 123159866687688) (lf 123159866687688)) (lf 3457357)) (node (node (lf 1286173) (lf 810733698323644444) (lf 1286173) (lf 1286173)) (node (lf 1153027620231151800) (lf 1044920335768289302) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 118760409858116) (lf 1925315) (lf 1925315)) (lf 963849490866397200))))) (node (node (node (node (node (lf 155659) (lf 107212584583192) (lf 155659) (lf 155659)) (node (lf 10478020865789331144716) (lf 1008892084880736284) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 581699) (lf 13153894427) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 17181474884) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605864921497911300) (lf 123151745310764) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3825541129) (lf 7896017198347805163550) (lf 3825541129) (lf 3825541129)) (node (lf 1044953874296242312) (lf 134156391768174) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449976937) (lf 828753596270444582) (lf 7449976937) (lf 7449976937))) (node (node (lf 96217938911367) (lf 6420178585559972954128) (lf 96217938911367) (lf 96217938911367)) (node (lf 11363464596172608667668) (lf 1008905279020367916) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16309182611) (lf 1153040260990173192) (lf 16309182611) (lf 16309182611)) (node (lf 3326217) (lf 8560262136579375169606) (lf 3326217) (lf 3326217))) (node (node (lf 87421443301523) (lf 6641539518842936737816) (lf 87421443301523) (lf 87421443301523)) (node (lf 864792845495992472) (lf 963880277192065096) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778323) (lf 140753864130580) (lf 778323) (lf 778323)) (lf 3440975))) (node (node (node (lf 1089541) (lf 107212853018652) (lf 1089541) (lf 1089541)) (node (lf 999903581552459918) (lf 7895990175650529263644) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1026932878448541828) (lf 891802890870751259) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274567) (lf 127557845188696) (lf 7047274567) (lf 7047274567))) (node (node (lf 900803498022609028) (lf 918841539252813888) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 4228243495) (lf 100059182366760) (lf 4228243495) (lf 4228243495)) (node (lf 12249124497688531386436) (lf 101164197019656) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 134706416615604) (lf 1153040263003439142) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 5435957261) (lf 79170072018960) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759972) (lf 123151745400876) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 129751768203276) (lf 65426780905495) (lf 65426780905495)) (node (lf 3359007) (lf 140753058463824) (lf 3359007) (lf 3359007))) (node (node (lf 6715326495144419672198) (lf 819738698689380376) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548443) (lf 698139315498287116) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 8560117995003019984918) (lf 15101304989) (lf 15101304989)) (lf 3359067))) (node (node (node (lf 13221601413) (lf 89620801224734) (lf 13221601413) (lf 13221601413)) (node (lf 125356406513826) (lf 7896125283639350624284) (lf 125356406513826) (lf 125356406513826)) (node (lf 40136939708425) (lf 882806692436803640) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 17181818990) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217707533) (lf 112163272900684) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664227982) (lf 864790088797028392) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523139599) (lf 1098968478158979080) (lf 44535523139599) (lf 44535523139599)) (node (lf 206716105719896) (lf 134152767275064) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 14161207443) (lf 7084360451406527102992) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 8265006131814288850990) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 9530114062) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3522869)) (node (node (lf 10330573028832560988180) (lf 7527082313574408159256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094009373) (lf 10403037198) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 11006509092) (lf 1843297) (lf 1843297)) (lf 3252619))) (node (node (node (lf 10134560903) (lf 105564055535656) (lf 10134560903) (lf 10134560903)) (node (lf 2751782949) (lf 864777994169057310) (lf 2751782949) (lf 2751782949)) (node (lf 57730333745161) (lf 134153706717211) (lf 57730333745161) (lf 57730333745161)) (node (lf 1071986469458493610) (lf 7969876235535350530084) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 918820095354028164) (lf 7379382255796850196496) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 368657) (lf 112155421147176) (lf 368657) (lf 368657)) (node (lf 53331750412361) (lf 8781478916191355863048) (lf 53331750412361) (lf 53331750412361)) (node (lf 135255903944894) (lf 1044942872669454404) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 99516339626117) (lf 8265060158517142978576) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543159) (lf 918833285265195060) (lf 4362543159) (lf 4362543159)) (node (lf 6510288921) (lf 8560262105793049591822) (lf 6510288921) (lf 6510288921)) (lf 3342661)) (node (node (lf 7969822186296669536392) (lf 8265105198911463276568) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819292335) (lf 891797948303196180) (lf 12819292335) (lf 12819292335)) (node (lf 843843) (lf 107764488110136) (lf 843843) (lf 843843)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 864774695835664408) (lf 1204357) (lf 1204357)) (node (lf 990895282651873428) (lf 864776894657429532) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630403) (lf 655387) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 129755660517446) (lf 6778560549) (lf 6778560549))) (node (node (lf 84122371432583) (lf 95662746656814) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 819741998834958366) (lf 1400875) (lf 1400875)) (node (lf 5302214667) (lf 6051171642093026263048) (lf 5302214667) (lf 5302214667)) (node (lf 909417) (lf 1153022670817132582) (lf 909417) (lf 909417))) (node (node (lf 783713206245908618) (lf 7379409277394614468624) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 99517816152213) (lf 1008906378532012076) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973254165) (lf 9076842994153359736840) (lf 5973254165) (lf 5973254165)) (node (lf 3244301) (lf 1099005865715630150) (lf 3244301) (lf 3244301))) (node (node (lf 100615985504407) (lf 7895918115857467949080) (lf 100615985504407) (lf 100615985504407)) (node (lf 105565532897432) (lf 1008918473160114252) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827037) (lf 118757322850326) (lf 1827037) (lf 1827037)) (lf 3244369))) (node (node (node (lf 4630585349) (lf 810733699330375708) (lf 4630585349) (lf 4630585349)) (node (lf 352291) (lf 7379517370382741323804) (lf 352291) (lf 352291)) (node (lf 98531217821732469624815622) (lf 1071946881670430756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 17181638744) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 1008911876090257472) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 5234851880) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871749) (lf 118756383326216) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986667575) (lf 1153049059096592422) (lf 7986667575) (lf 7986667575))) (node (node (lf 79724123619464) (lf 810727101253910544) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424645268) (lf 7527082325669036064814) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511405016791359471638) (lf 828739302619283468) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178789) (lf 8707908156658962727000) (lf 3178789) (lf 3178789))) (node (node (lf 7896026205551489900678) (lf 963853888912719896) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466539) (lf 747682759690207244) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 972859988790345750) (lf 6510338135) (lf 6510338135)) (lf 3490139))) (node (node (node (lf 1105927) (lf 819741998096760862) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 783713199668396062) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 1071957876786708536) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047028777) (lf 7305658340891777351716) (lf 7047028777) (lf 7047028777))) (node (node (lf 81000834017453136398098436) (lf 117653516173379) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 385069) (lf 900819985864507432) (lf 385069) (lf 385069)) (node (lf 61028331806735) (lf 747672310303211528) (lf 61028331806735) (lf 61028331806735)) (node (lf 206715166064696) (lf 8707908139066776682552) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 1946329107) (lf 7896017190651223769104) (lf 1946329107) (lf 1946329107)) (node (lf 135801968320663) (lf 918829986730311726) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 135249460641806) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391803)) (node (node (lf 101715094462613) (lf 7084369463003828371480) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559197) (lf 882790748645785614) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818512) (lf 130852890460196) (lf 193520556818512) (lf 193520556818512)) (lf 3449251))) (node (node (node (lf 11208351879) (lf 123158389325864) (lf 11208351879) (lf 11208351879)) (node (lf 3825541159) (lf 1008893184392396830) (lf 3825541159) (lf 3825541159)) (node (lf 110514274869385) (lf 127553751547984) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315497005) (lf 8781541981979301953572) (lf 7315497005) (lf 7315497005))) (node (node (lf 43432789811215) (lf 5829873768000938803216) (lf 43432789811215) (lf 43432789811215)) (node (lf 532497) (lf 123151745400872) (lf 532497) (lf 532497)) (node (lf 5436465169) (lf 8560172030501967134728) (lf 5436465169) (lf 5436465169)) (node (lf 3195139) (lf 8560262135479863541828) (lf 3195139) (lf 3195139))) (node (node (lf 810731505810817156) (lf 702645107438092312) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953542169) (lf 7527136373262611120182) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288969) (lf 118757188632596) (lf 6510288969) (lf 6510288969)) (lf 3293511)) (node (node (lf 237595) (lf 6641539521041959993372) (lf 237595) (lf 237595)) (node (lf 1564847) (lf 1071941933398343700) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 127555697705016) (lf 1876163) (lf 1876163)) (lf 79169333854224)))) (node (node (node (node (lf 1204359) (lf 83568118489112) (lf 1204359) (lf 1204359)) (node (lf 10551960965571011592206) (lf 963856087935975452) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 5167980613) (lf 15570526312) (lf 5167980613) (lf 5167980613)) (node (lf 15638241445) (lf 17181491270) (lf 15638241445) (lf 15638241445))) (node (node (lf 110510650499205) (lf 98961281540148) (lf 110510650499205) (lf 110510650499205)) (node (lf 15771984011) (lf 7896071241543333707806) (lf 15771984011) (lf 15771984011)) (node (lf 1053954476615417994) (lf 666607517010395144) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 893009) (lf 972868784883367974) (lf 893009) (lf 893009))) (node (node (lf 9346855575561) (lf 8264852992934283558928) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859493557) (lf 963875879145439276) (lf 134702859493557) (lf 134702859493557)) (node (lf 186922480205844) (lf 666609716033650700) (lf 186922480205844) (lf 186922480205844)) (node (lf 3408153) (lf 1071975465952673872) (lf 3408153) (lf 3408153))) (node (node (lf 118209782161559) (lf 810731499300388888) (lf 118209782161559) (lf 118209782161559)) (node (lf 499739) (lf 747682759421771784) (lf 499739) (lf 499739)) (node (lf 1827027) (lf 16375791638) (lf 1827027) (lf 1827027)) (lf 3473749))) (node (node (node (lf 4630683653) (lf 900827138327379996) (lf 4630683653) (lf 4630683653)) (node (lf 1400995) (lf 7527136358968959959068) (lf 1400995) (lf 1400995)) (node (lf 963880284776317062) (lf 891803996086911014) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577798375) (lf 135255500439656) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 109962102161480) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 819750793317302312) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793800333) (lf 135249057988616) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781943) (lf 882806687403638840) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 79170072051728) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 7379517380278345973806) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 972854491232206860) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162407) (lf 1153051261475323992) (lf 3162407) (lf 3162407))) (node (node (lf 48929945346069) (lf 7084333434206809341976) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548349) (lf 85221547048972) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 8707836062781040951318) (lf 6376054815) (lf 6376054815)) (lf 3440993))) (node (node (node (lf 4764803079) (lf 107212987547678) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 900806791724859422) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 1062957274601717828) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541542600) (lf 8781397866791225835556) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 86321394720901) (lf 5756068777307456864272) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362461201) (lf 918839882200645672) (lf 4362461201) (lf 4362461201)) (node (lf 100949364581849158054887438) (lf 8781397851398063046664) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 25502253116) (lf 8781713129760258621496) (lf 25502253116) (lf 25502253116))) (node (node (lf 1946329093) (lf 8264961079325340647440) (lf 1946329093) (lf 1946329093)) (node (lf 9076626847213796245654) (lf 1008901980485697582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 729175) (lf 8707601871202370748430) (lf 729175) (lf 729175)) (lf 3408193)) (node (node (lf 119309428007063) (lf 864774696573861912) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362592303) (lf 1044920335231418382) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942040) (lf 101166210285606) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3219847))) (node (node (node (lf 13356032135) (lf 100066497314860) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999399) (lf 7527055295275178770462) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906181) (lf 16375832656) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307833233612) (lf 1098997067340775460) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 81604190059559036492267526) (lf 6641530507245635469328) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 864786790262095916) (lf 12148170899) (lf 12148170899)) (node (lf 5436448785) (lf 7969885227341442498568) (lf 5436448785) (lf 5436448785)) (node (lf 3482023) (lf 8707908145663846449220) (lf 3482023) (lf 3482023))) (node (node (lf 30238650343447) (lf 6715317487938654404632) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825639449) (lf 8265042165009354391606) (lf 3825639449) (lf 3825639449)) (node (lf 123709622509721) (lf 17181081620) (lf 123709622509721) (lf 123709622509721)) (lf 3457353)) (node (node (lf 1302683) (lf 711654508266242076) (lf 1302683) (lf 1302683)) (node (lf 141300197728441) (lf 828747553654112278) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892547) (lf 17181376568) (lf 1892547) (lf 1892547)) (lf 918813493921603600)))) (node (node (node (node (lf 1335435) (lf 1008913529116033048) (lf 1335435) (lf 1335435)) (node (lf 105014031999119) (lf 7084333436405832597532) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026932878649893058) (lf 16510050422) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443547845) (lf 15972810832) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379382255801213173892) (lf 864791188510081078) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315234853) (lf 963857187447881758) (lf 7315234853) (lf 7315234853)) (node (lf 59928820162629) (lf 7969669054559328321544) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662547) (lf 140748629082150) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898505) (lf 819734300642836496) (lf 44531361898505) (lf 44531361898505)) (node (lf 103915996881045) (lf 112155421147180) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 107761535320076) (lf 48934106488855) (lf 48934106488855)) (node (lf 3440925) (lf 1062977062656868432) (lf 3440925) (lf 3440925))) (node (node (lf 100615985488007) (lf 83568118530072) (lf 100615985488007) (lf 100615985488007)) (node (lf 11584834534455200006170) (lf 85221278613512) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728667) (lf 7305649325995941199894) (lf 1728667) (lf 1728667)) (lf 3424599))) (node (node (node (lf 11074084997) (lf 107212853329948) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414891845003001860) (lf 900805692616146972) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 1062940781927301158) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 135255768875116) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957888523) (lf 963880284506996808) (lf 24740957888523) (lf 24740957888523)) (node (lf 855780147877691534) (lf 95662746484776) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062962225558880396) (lf 7969732104954111623176) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986815065) (lf 972878680488017976) (lf 7986815065) (lf 7986815065))) (node (node (lf 10134659219) (lf 7084333429808762830864) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 7379562416274619760686) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 6051207674188580175886) (lf 135804250415255) (lf 135804250415255)) (node (lf 3309863) (lf 1153051262549065832) (lf 3309863) (lf 3309863))) (node (node (lf 31337759285257) (lf 7895990173451506008088) (lf 31337759285257) (lf 31337759285257)) (node (lf 532541) (lf 1071941932861472780) (lf 532541) (lf 532541)) (node (lf 15101321375) (lf 91270471270436) (lf 15101321375) (lf 15101321375)) (lf 3539297))) (node (node (node (lf 2617434119) (lf 13086588968) (lf 2617434119) (lf 2617434119)) (node (lf 1035927981531652258) (lf 1008893184392364062) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259970569) (lf 972886381565771846) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 8560118002699601379364) (lf 15906726091) (lf 15906726091))) (node (node (lf 702640716170477700) (lf 6420151563962208682000) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3020234769) (lf 918844280247222312) (lf 3020234769) (lf 3020234769)) (node (lf 44535523156041) (lf 7305739390291907379208) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248936159) (lf 8707755023276515573828) (lf 17248936159) (lf 17248936159))) (node (node (lf 99516339626131) (lf 8265006115321614434320) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 864790089736650804) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401673) (lf 8560036925811680657422) (lf 5973401673) (lf 5973401673)) (lf 3178821)) (node (node (lf 119309428007049) (lf 8265042148516679974936) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575607) (lf 10403086356) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668568) (lf 129753513033766) (lf 140752589668568) (lf 140752589668568)) (lf 3441021))) (node (node (node (lf 40133852274697) (lf 112155286855724) (lf 40133852274697) (lf 40133852274697)) (node (lf 7046766629) (lf 7084360459103108497438) (lf 7046766629) (lf 7046766629)) (node (lf 1044953874296258756) (lf 1071984265065775208) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449731119) (lf 1153049058962374692) (lf 7449731119) (lf 7449731119))) (node (node (lf 87420906365063) (lf 702640711941718032) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 864790088797028396) (lf 1482805) (lf 1482805)) (node (lf 6510223377) (lf 1044909887320621064) (lf 6510223377) (lf 6510223377)) (node (lf 3178761) (lf 1044943972181082182) (lf 3178761) (lf 3178761))) (node (node (lf 47830836371475) (lf 7895909108658213191704) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288719541) (lf 918839882334961728) (lf 106115288719541) (lf 106115288719541)) (node (lf 123159866687640) (lf 134150351355924) (lf 123159866687640) (lf 123159866687640)) (lf 3490125)) (node (node (lf 33537050976269) (lf 864776894657396764) (lf 33537050976269) (lf 33537050976269)) (node (lf 140750441922748) (lf 134150821691414) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925283) (lf 127556503011396) (lf 1925283) (lf 1925283)) (lf 1008885487811190800))))))
set_option maxRecDepth 524288 in
private def p26860 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec43b7509b881e1844023846d213312e42115097896e12c42d1507380ae41ca84ac63908da4142849c4770cb142462f68652811b1844329408b8cba19da000c08b00020232847c34904c53f5e32e8684839f073c7eb5079881a41e2846c6370ca515362a68672a117184484150238e3a1ca23b0d0230ec118c61168631066e095a844c639210f103c2388438a0f3012c83c50858c26420e31d8652a10308b43198256a0ff18ec7ef507d846a098a83dc3f10b8a1b8a83cc477084941de1548254a0eb0a940895073880e18bc28e842ea0e30fc4837c5c508053d66005801b1eb141b635e863d02e51ec63d8873e8a73166425d45378a7214dc2d1506b855609522a6c5fb0d49152e2a585970a993f0603b8fc0a0d3187c80a5067881a3d6282cc33720b141963178527085d1c163d88704a0c7075403380a286b3190c035843a86af0d5c1d48358a0c300ec095903ca0b308b482c505f87ca3e0a39dc73b0e271f1c389505d801e002c0d3505b801606a282cc62900be095a21ac40f0869415e3e08714865f01c421c432b865e0e8c19550558b7617627d0c0771f41414e29d8434a0a318543284ded877e0f2457f41c587d61b8a0d7c1af1ad207046f641af837e07146b741ab835e005c0d5504fa09e41446e582811bdd4146142828d1b81413e6588ca70506328a7b1c233008a0912355c37d06f2270a0b4c13f02d11aa635585ed0d5119ee00e80d51ec519e633d85eb0cf10936311824ca09b02bc06f4227874e0e842df8226a097178482350498b4e411e2de85d8a08b0f9c1a85043827e06a2820cec11d8a1a1c7614b8f89de13fc27b8b8e9d8f3b1c791423d845600cc151823c9d8f3c643628ec6a07f04fc0b7503d815e038a7bcc1f71ef2168a7dbc6e90bbd178620685a5084d08967db82248bbf17842c785dea077103430f8426842307d410850398b7e176281bc0af0215408602b9020a06b0f841fc4f398c6610b6203842c9db73b6c3628f38a0670bd41da5031809605aa817c2350c821812816c1110dfd40ae0a385370a1140a623d8650a04f19040348260a04b021c398c73120471f5c380478da0021e32810c407085a407e04387698ed21f5437f501d802e0074085501b89d613fc49350198a22405e3ef87958f9e1e5280ac40d08f20104212501388ee1942808c6350ca5403e50184eb140d1f6e1158f9704811bce3ed86f30f6a1732806c3d707e9402e1de83f48f9b1f7c36586f58dea1f32804c7db0de61f2c803c64d0d9d401636787cb20071bcc3ed86d08833101420c50018faa1da27ffcfff1bba099c6e54fff84fe09cc6df4ffd8b2a168425e4ffb845608f2369c3c50da53fe631a8650983f307c60a86bf182d3fde202860908ae10627fac6991c4d3fce30c86a48d3f1a7c2d14d159a2a049c08c8d469a2b34540908d209fe304fc0b540e98b8a0fc437240e581ca00340744f5f87d23d7a7f7c5c10d721b8a7f6c1f107b605dc10c4feb83e20f7407a821a9fd30f243acc6710dad1cae3dd87bd0eb1100e0fb822482e716f437483e50dc905b629680cb8f3e1caa003c16d001e05ca001c007000612840654401846600fc310831b0495029e20183a108010296053800b01491bc602584208ddf002437886ee9fcf198424b443d80ea10f238cc7cf0e3110f620785430c8610f27f2c3ef0dcd3f8e30a841e9fc3182c11e4fdf846a0d1c1314fdd846a18ec1304fdb8c26194a792c2f506a53b26025816e9d7f3c9475f8ec10d7e3b22792cfdb1e261b0c7924fdb8d8a1b0478d4fd9803a06a27ebc13f03593f562068233009a00927e9c46d1f953f4630d84b5084d3f3e5ed85a28ecb1ec43b24fcd8fae1cc27e5c6391f8d3f260a083b4817707ec05d4437881e10da7e3c40f08713f1631f864705813f062078fc08df71cb42e786fb0f7d3f0e2d985b9164d3ee600e81b08e4f3ee4393426584ca190432286e69f83191c21c4fbf8c8a098a7dec23504c93eee09f81a68f071e0c7dcc7e70f653ede0a283b49f6b190c7d9c40f08793ec67cf85ce9f5f103c323843c9f3707d47cd4fad846a191c1324fab879e0ffa387c7c70e1d3e660fa8f989f531f9c3c14fa78d3a1a927d2c5a509791d1e37d87469f471f5c3b04fa18c8e098a3cdc7e70f351e2638e87b48def1bdc3c44f9f9ea61ed27cec79b0fce1f623d1c7bd0f451e7e37a879e9f3716a47ccc3cf04213e5e3b287b10e693e560fb81fb02153e4e1e286d49f23197433a4f8f8e8a1f3c3ef465b8c6e194232cc6590bd2196a7c6cdf51c5a1b1471a4f8b8df21f8a3e1c6f70f853e261e38f6e9f0f3d4c7c2c3c30da93e0e1c287229f0303741084f7f846e08e41da4f7d8926168a37ec6fd0e920ce27b5c3d51ed53dee7b383f48e3b1f7438e4f79828e08927bbc4110826168a7bac5571ee7140c28a4f718a0614b27b7c66d0dad3db61ec8f6b87ea3da67b386d4840707bc1014f679ea61d5a7b2c3d102c6083a7b1c211041a0f440b74f6185e60ce27afc1f7031e08927aec6351eb7184c3284f598c3e109239bc72f02231f5439b410f821e0054088475b8df61d6a7abc13f00493d560fb82269ea71f743ed4f518eaa3d3e3f387268e470f341fc46f98df21c8a7a6c4eb1e9716c42e74f498bf617cc0fb82250322063c35e420f83ea083a7a3c1ef077a080a7a2c4910975) (q (ReplayFast.packedGroup 6 0xc21f8dc51b8e35041398dca9b8b000c6e28dc71ce31a646e54e6f8c224042733c5a91b11371623a8dc49cbb0fac1da4e4f874a08421a0c3410359367e31f8fb29a83016c7334d3f87e20aee2e28f5483ff169425d40038576000c03480a5014600ec098413d806a3fda001c65903fe35540018d3f027a0aec6cf41ff9b8e000c09e82b11a820aec7ff81fe9b3f19340ffce4f03fe26726a0cd9f099635024cec99d15c605e452b4e4f933a2b8c0bd8ace9b870aa412a4d9d87420d6a5c3c06901450aee6e382bb0d322e1a15dc2bb056204f432c81df1b8e37142658dc115c20a246e54d89879e083a6bcc3e3044135066ce805b1b3e368413990649a570bdc0a44c27929a0dc44ad47cf8f9e397c1398e4c970f19646aa47c58b5208323dec5e308310aee15d8d408b07171411144cd8b32176215dc2b10575131e2df82228577371c09e80031b8a132c5c38dc51b92147c6c442b180d610da157c92709ce24aa0ffc3e9044104f632c8dc7027a01ac7c0413d9b8e10dc7c0413b9852168a08dc4a10831000e001811b00ce39bc00781ad03520fa409d803b0082371c6a084cb1b85000e00180670f7a371208dc13b00ce000c3de8e6f0076046c6e3413b80ce000c3de8e6f0082003c6e387c503aa06a40d683e90b063d52001ce6f001e019c6e39077218206a40d680a520c6000c1a7834702761a646aa413b899639b473886c11cb9000e08a8215007a00ec02080271b8e350426584c7099a39b46138d2b1cca35e472780a9080a3fdc116805b0ebe1d8c00487110e1e04f409d800301ee07fc15782b10575418e86080671cde003c0d681a907d2371c020803b20c6370e6e38f550b1e166425e8b851b86128468d50c1a0ee371c73780410076418c08dc095023625846a084cb1b89046e6a0811b1a35418e0339062a0ef019c21b5063886e41dc73684571cc939be0338e6f0146074c6e04e6fa0c639ba3b7c76f210139be6e38067086e37246a08e6f1b8a132c5c3851d1ba62b841a7826f1b7d3fde2508ff6a0ef112c2208e68a0cb18cc1548fe18e823ce2211c61b08453e066e5844b1b8939be6e484491b89354e39d8d53099e39ba735c0d10049399e871863305521d023f3cf531f111f761f487d78b7e3d523eac5a704191cee26584c91ab103e607c873b04a91d063b8874104a91f3e144826f1ca51f1e32082608f8b1f1473584411ccd1f1622a84491cc91ef631c843a8f773ddc8624265846a09923d8c05121811ebe02a90768f5b018c3d847ab880e41923d4c22b1fc1086e0f8821a8ebb16a47c042418456090211fc22b047d08160f78204840f07bc103420183de080210ec1f1043908660f88218842f07c410b4253845a094a217c407085d09561168254815b1d74056474b8eba1d2a396c75d0e591c963ae87248e131ef4384477f8f7a1eea3a9c7bd0efd1c1e3a987068efb1f143be47778f8a1dda3bac7cf0ee91d163e787448ddb1f74376439f8fba0e7a3a7c7e70e9d1d263f387488f1f1f1c3c7470d8fae1c32004c7d5001116363d5858c8f4f1eb42c6474f8f4e1632384c7af0b191bb63d4858c873f1d3c1cf40ad8e1202b2004c6ed001143962fd8674a1c718cc03184cb085942ce31f843480bb017485950e18b4e40e2840c063210141ce2289072865f103c197424d84660932813c235204d08f6306823ca057104c8154f3980c63ce27f3c4111fcd3fae2dc8fea8de310343784fd1881a3f427f1c40d1fc53f7e0398fde829307e40a44299846e0a62130c23504c1097e11a825e892f104424b420b83ea082a106c1f50419084e0fa8212849708cc12542478466091a124c2330491097611a825c884310342104427881a109a21dc40f08750bf611c82fc8a13104c284424584660912111c1f7044508a60fb8228844307dc11050df87961b52211c40d0845107e206841e869f01cc1a750bb8c8642ea83fc07320fd3fbe1f58fee9f5b01dc7d650dd80ba018c6a850db875e0eac1a950d9804a17dc13050d7830e009286ac0fb00490c4618883b4a1a711bc7e350d180d63eca15dc58d073e0aec3d750cf803a037a866c06b213318fc7e3435988e6103c29d83588ea3186c84c45838b7e160a15dc7bd0ea1098e0348235204e190415b82bb04c50c561fb8314a19701a484747418ea61d02131c263067e0ed2864c04108f2418a7dfc09d001a04321a7c235069e3efa863c2350692191412f467b8b5219ea847c235211d414e32190528f271f743c950c58d3e168c0a385089f5f01dc7d74257845a095a08bc117010d430e30c8fa6a0d708b483550c18c5241da85fc0711f65423e322908ea17b18e421f8fc6a177103c03a8543087510e6207806b08711c463ea8710a147075c85150b983b600f405150798c2a41e23e0c43f0ca11d362de85dc8e2b1f9c3a6839e8e071c543e08702a02718548095077845a09c483b50918c6e424285bc47d0cb142d6308808aa16718ac268842ca16317ec34250af881e18e423a84389f4308d47d0476d8c264042212c40d08491c4e21680f90e261db2856c653215717ac3425091a1221af2854c6371fb5429e1d282bea14b0f7c1a883a307f14266206804721310c5618a8390a14714fc850c34b03550c2e18a830b0769061609c8184a13f17dc2fc8024a13b0a9408647b1880e0cdc83290810edf) (ReplayFast.packedGroup 6 0xa849098baca42f07ec0fb81131f2a0a9408a9102a42b40b4043507597b216842ca90750986220c43e5213849208cc2f78024a4230f641fa487d83f207ec43e88810049220e44184a3093e2eca441cbb7094a314a425c1f71106220442580f5179e12945d2520b83f207ec42e885f004941d690581f903f610347ea802520ea2174907d20d08f62e565ca826704fa2e5a5cacc2104e22e52906d20d04fe09cc610520d9856099c61e507583f607e420680252416483483a85f90be209fc1338655187948360fd81f91faa300283ac1fb03f2103442e802497b3482c0fc81fb177a30fc5ec8025046630b414e8c6384ce21725ecd20b187e2ef40fd81f7081a103c62b8c63006a18cc0319075185a0a7430782671ff62f6439750758bde09225ecc1111b86095483a8bd8a41716840fc859503f608d4012840d0bde130c9058bbd241a0924616520d881a315c14e888118e71284639520b8b2a168420684c3241a0a7c440920f241617bc808520f8bde1034252869520223152906c5ef081a48341508881094a0924612520d84922eb2905c695177521ce0fc81fb10e621c40125209853e2eb2903c31b048d48160648204a40719842d15201846e08d415f51ff8336068401251fd881a104425d51fb87d2170c0d18402a3f3121c24086391f6547de2e18191044547d626a91f38dee1e828f8c5c30322100a8f7c3e9033e08828f6c7890b9947ae27685b123c21e242e751e981de13b410d91e78e4e17428f2c21b23c71c9c2e651e1878e030c10251df9dce33fc2238efe8db31b6480b8f8ea2af197c24b500786fa401a7c7c5030ab214523acd1570eb10b1e7c7830685870b1c1d582c2a3870f448e151dda3023fa28edc5030e9d47661708ad48e131c2436b51c78d72471a86dd0db0581142e285874ea3af185c12551d5a2be46aa8e9cf5321bd47462d38f64a39f036c10651cd85d62aaa8e5c5bb0aee17628e4c3e50dd2472212fc64504bd25862758960a327169c1e7820f07ca1ba42de919307f947261e6838507f946968d287dea38f065c1aa45db8b7a176a8e2c3c104760dd418351c382c6082a8e0c3e11f0545ae1e3916b0e4a1f943ac46a18d4214228dfc7cd21bd1d36374874ca37302f48dc51bd80e609728ddc61d048d081e3ac8f8b040d46e60a5820a86070bcc1b18302a36f15942e451b581b63e6a8d9c56d0d9546c60a58514a35f159428a51ad891612aa8d5c5570d9546a628185570a59469e2de86e6a34b1e5428a504584b241128d1c0950269468633586d6a0c70f7c831519f8efe1f428cec5a50bb1466e30d84248e131c243f147478e8e1e628ccc6cb22be1b528cbc6d70ea71d4c25351958916129a8c9c1dd0bb546461799189878a46228c7c64104bd46362d3820ea3171c943cc5189860a1d143ef86d4a30f16ec2bb85daa30b122c26c46c98c9a1b228aac5ed22a9460e0328112a3031f8c3bf85c8a2ff0c74354517d8b7e3d7a8b3c3ed22cd45ee3218434a2f3054410151779ea63e4a8bac3e50dd20ffa858d06d0c7a42c28b9c7950a2145c61f083fea2df0f84162516d8b4e36228b5c3c1019245a60ac8206a2cf040c3eb51658dd20f947d5516382060b128b0c63b04bd457e37a87de8e431df4390515d8c8610e23a9c7530fc5456e3ef91598dea1b3a8abc7e10efa12aa38bc71d0e2d45562fd8672a2a70f7c391c37f0e4545460248244a29f185c123514d8b4e3e628a5c5a70421452603a8436a28f183c0195145839a410a8a1c8eb11be03d446c4731807e092201bc1bf006e1cc40004f5780da3d5a8a0c63304a940960198123204944fe0a082fca18301bc860513d805a048c812911ca277048c00051398b7a1b8a89bc071213144d609a8924a267011409a47a78dee1e9a832c06f20c944c62fa90b0a25f011412451178c46445a896c73f087e1c14043510d80924432895c5c31ea944a609980e4a24f185c80851258c46013412451238f3a14a2890c0470841447e2358424a23b182c019511b8c46013421346638cc60a6208bc02900a2045a88cc049064643da88bc04d084944563078419093240f2889c04b20cd444620c8503221f12ac3be87a6a0d718b4835510d8c2e0c64125510b8932442630784188237183c08d51078c2e194a092c62b005204942649020a20b0bd41aa5103810e40b412a46578c7211c432b51018c8e098287fc617210543f61898244a1f70024385c70b019943e62508adea13b00fc050430180ca04ac057909c806700cc14e8ffa806f00dc180823ea1ef188412545498b1e15220c5c18b029143d603381d3014543ce01f90eea1e3165c2ec47418e8210ba877c617049143b601f8244a1d701a404e50e980d642ba873c04108f6028286ac065013943160b183d10b52083a262c62904f2095225fc4bf0b2613127f0c63300c60aac2648fe0a13b18cc0318111213a0952860c2bd1f7b19047de5077827e43548215065857a1f1a831c38307f10fee1ef83fa9fef1734738c6ed0f6937463228260852b0a5430240038006371c738863b1fb637427c0c2ad1285395e2f98672862f0c5c1fb83909b9f198c6acc0b10531355e1f183fe8007371c00186990d2e1a446aa8d571cde3562001cdc700061a647298dc70d2e1a4472a8e6f1cad000e6e380030d2e1a446e78e6f1b99371631a8fd68007))) (q (q (ReplayFast.packedGroup 6 0x7e42ca81fb053a31fc37f9001017e1eac7ea84bd216a1a446279207190d1eae2d0859b0b2a167c09d8c2300ae053c83f908f17e61eac618414f80ae2e5450040bf98fe1bfc8008701053a00a4002913b02361ebc3088287210e053c09280bf185e42d47fe85e5140330848718633242e2f222f2c40d0c6a07e40fd8235004a107432840bf824a101c7d180290b4207e40fa859503f63f5425e90b518b210642f28c87223202fc5f7414f9f460a742d081f903ea16540fd8c291faa12f4628840508321794634911917ce02fe50080bf029d421e1439099023616840fc859503f6015c6148fd5097a44d263fc29d213244ec08d87af18fe015c02a8053186e30a45fc907520fe01246248be7050e06fc0004c7f80524264626c2e1010d22ce6178c4f221a2fba3d7c5a103f207d42ca81fb03ee2eec5d08c6f18c200a484c844d080e015c3d78c7f053a30ac1198fd5097a120c51e88b3116a02fc012804917da053c3808087010a09c414381b3036a30f49198c4c829f053c3774c7f97762e846378c6121321ebc22685a103f216540fd8c7f18563f5425e8483163531fe3d78057089a00a40fd81f704fa0494043902518fe1c042f1870d019a2f5c90b8113057a30f23d7c057089a00a40fc81fb094231547ea8c2b04fa40942f184e32041046e89d8c17000a184408d86470ca5046e00287af0236197430885a10b2a4254425411b82362e7c32bc6911745046e00287af0c2207e40fd811b04e20a1c5ca8c331faa443432b8fd3986a2f8c2878c3a823742643d7800502362ebc02a90871fa648bc04386ff022241ac7378bbea10f046c5db84591fa62eca08dc7af217a046a63ec69118a5046e84c87af000a3f4c7378029081e07e40fd811b04660094024908700aa021c37f811120d631645f7850f211231f2843c11b03f607e42078233004a012431c8c3517c6143c8438c3a823700a491c8c39186a30848a38f97023548e60148055010e1c0437f8fcd022241ac617914718b1447661c8c351842128414e8b1a9fa73f4c3d7c429227607e40fd8bbb174231bc61e8029024609c402a869118fe1ebc62a8fd518560a7448c812f018240942f192168f5f015413881230052128422c80870e021bfc7d181110832178c3d78255223a2f5a91bc12d123548d61438c4ca467315c5fe52318c6e1b9a90dc2c1243548be014802f17651f9e3f387b4a45b09f41438c22a45700b40148baca45318447fc52278cba41ce30e8674a03f015c80f9072a447488c22f846518a5488e5cf8457173548860418be8a43f1a3c632513b8d32304288ec2a52435427e3478c74a13304a40918bb6a05f04d47ca4f5d84fe4472642c41d00492fae02b842e977b07e40fa804902d52ee632e902e972307e40fa816a91070234002484b897a19da3edc1f903f6427a11ec3b3075a07ec0fb86350c760b040894033806608f2399c43f243e1f6c20c43b1824e128449a4005800a3062041c053036a020a002c84b0b4216545de80050e660a841d88b91008200f42618bb9012e2fac6298883024e24d25f5c2a1094a24d47ae812717d12ee601e8733054232142528f5d17d62ee484c8be69ebb143c60a4c8580821a5432c8c54819b02a408c80cc977316842ca84150886130c58d4b91800a2e4a1d8c84b177a00145c98733008230242ca85a10082130c01e82a1094a0e9c34b8be8874f00fc55683a7012e11f449a920d0232049c8328bd2874f0e9c01f81f514262ab490690650762054c4d543b1812a345449a43a7807e00f47ae81f514260e9c1d8832d02b22c02399cb91008200f434a8bbb0c6a2f04399847d1eb51cce5d38bb30a1e2ee2002c0051755053602b81fb03ee044c15e8baf04e218cc90b4005800a1a5460b40c1887e119489b8c6080671cd4382913a800b2ef44258027190a183413e9223000a015c812844d18ed00162d085950982488c13e860d00661cd438287330e1e1cbc1158123054201ec0139227087e001404180c1025e44dc63440c1804e07d449a88f30fde128c44180c1009600240a68be8800b001402880cd09464882913c27d0c1a00cc39a87050e661c3c09182a1204a045c00280cd0946220c5e98c5d08da44da911c27d0c1a00cc399870f02460a840139223019a0014812843f1eb948969128c5d08c6317a912c44d08a231b2911c27d0c1a009c2518883244610fc236902500ae3172911c4991fc548865e9913718b9487e0fa81591425484e20c92098ec2021a642cc8521b31a5c6e34c85a24e2ef2639c1fb03ee0af408947439f9a1d0a62bc34720b930fe0fc81f7036606fc0da8c2317e60d1c0d34c2d8b6647925f0c04b17c1061602981b503092f660898fce977b1a2c60d484ba0ea2f641d981f9075a07ec9098c2d10fa212c1608235004a2ef461f868b177d30fe2529208977b10345de8c7318ad212e61681f903f621cc4258c85055630fc11a90d8909721cc0fd81f7022607e40fd921d046a0094206884aa41310343458c58985b30b49048bbca4272f641d985a103f20eb42ca81fb0986103401282350582486c90e8873185a484c5de4c2d853a0a84616521da43a0ab41548c40a43b16842cd85950b3e2f2c1558fcea43707ec0fb8112a43330d41548bcea4272ebc5d28bad05520a7c439507583f207ec9094bd997b207e40fd9075053e) (ReplayFast.packedGroup 6 0x1dc425e80cf1cde4194092812703f207ec62a84a1006a05342078025007e00f46158bed053a183c39983a71636115463d414d97ae1dc462a81f903f6318422084cb118e2e144b280970049049606780050d3239bc5dd40cf824a033c63a868f18dd033e05f80cd046a1dc400281f903f6033c30e803f04961f6c012907d22a6053460484a1175505362d08595097a21ac17588a6819f02fc0668125047a16842ca82350ee212f40028657019e191c0a686d90762025c7e346d998fa3162067c5a10b2a12f40678b1f155e1b642508bad04fe2eea36ccc5504fe3092067c0cf0db212841d880971636110422b8c608db331442648c588caf07e40fd80250bde17f433b423d8bca08f409e45e5807e41d211ec23d17761a345df423d853a1a44617413d976e0a746e34125819a18ec441411b82aa1b62066c0cd029e0334092811b017e04f4906823d0bca04ec39d45e588de44da11ec0bf1822046c09e85a10b2a12f45d58c09182e115c2f2413b8b42166c2ca859f176a0a7409d413d847a03361d9811b182202fc00283ad057e1c3c066921d1b8a483432b829d0e263d7439a87650e7604f490c473b8082482a389cbd7055230f232bcc2105522f22066c70f075a0ecc15f8125023602fc0fa80cd0bf221c4416829d019230a444590d31ff90336608870f024e0eb41d982bf024a046c05f81f903f61dc438980cd087e009432b920d15460a7461284571855195e2d0859b0b2a167c32b8fcb0e751dc60fc81fb081a0104012471398221c3c09383ad07660afc092811b017e16840fc81f50b3616542cf81fb097a03340128713241a1dc423a873b8e7630da3b8d20d0b42166c2ca859f1f96447439dc26702751c4e3868aba8e1f0eb41d982bf024a046c60880bf176a2ebc5d28bad04ce0484154840f03f207ec32b88610049195e2d08595008212f448d8097157e2aec26f8abc824b046c60883b3075a195c15f8125175e2e945d6826709960aa455f4125875a0ecc32b82bf0b42049408d8c11017e165439d8771097a1c3c25087ab0e260a7458d809707611c4e0938c2121ba2f2431984cb01520aa438947ab83f207ec012887d0f56230a3b8c3ad07660afc39d81f903f601043ed80250bfe1dc4342921c8f570a742658bc88ee3222490788608e7707e40fd84410e1e01043ed80250bfe1a1490e8871111a0a7439d470f984a2f3c61a829d09960aa457d46578236304405f85a10b2a2eac0a7823d0cae12f42f2844b088231522f2d20d024e07d42f2870d21f23022386c09711e2249406489188bcb48342f24657a41a01042f2cc01053a482a11ec005017e184411e90b520523ff20a7c3b3075a486a0a6c6991775049600285a10b2a10342f785fd1095046e60881fb03f23f542d08595097a08cc05f803f004a03345d581fb03f208cc01f80251faa30242508441116a21ac601827304de305c602847d221a30542878bde819b103c60640bf87660eb40fd81f7023602fc5cf8c5d2132033463a8125058230e408982ab025e2f4c2688942824b44ec08d87af0c7603341d983ad04c240bc16240cd800a44ec08d8e6f0f5d02fe05f80cd029a138c09240cf819e2ed20a6c1f903f648ac7ea922e824b033408d8125176a113484c80bf0932001489d87af0c220534315808b177d053602b9021085a09c413e82870ee22ebc5d68bb10e0e443483f8085174e06d45d44125a276046c3d780bf0942049400286911cde3162092c0cd0052426405f84992276046c3d7800503f207ec7ea90b50d2213c46178c6504fa015c81085e32049033605f84992276046c3d78005216a195a05fc0052276046c3d780bf1cde195a05fc0052276046c3d78611017e10fc22686911ff2319205fd099000a44ec08d87af0c2202fc5da80cd04e2420c5d740cf89922efa066c05703f207ec0668bad1faa48bc5d980870e023e8c20c86910bc62efc81084cb029a2e92066c057000a184401680870e021bfc7d1900122122ecc3488bbf216a17945d790e30c66485c5d240bf817e033413e81f903f62174556885f155632147fe40cd817e00a484c913b02361ebc00285a103f2166c2ca859f03f6033409d8057019e0a1c5ca922d0f5608d483f908f0ee22fcc2a78c310e0e149c0428885164230fc0128be11ff9033e02b8029213218440928087185e1bfc85a90011ffa17940a740cd817e001489d811b0f5e18442d081f90b2a07ec7ea84bd019a2ab41389083186d03362d0859503f607e47ea84bd017e00a484c913b02361ebc02b870f0ed61dc43868707019a033c043808504e20a1c0d98b1f0992054c5de88b317c641945e1470f8b4216540fd81f91faa12f405f90992276046c3d780050e1e0a1c2d08595097a001489d811b0f5e1844492812f047a194a387c05703f607e47ea80290e1e28048458bcd1e7210b43de8c34979b13242658e6f0b420ecc2cd83ad0b2a167c0fd81f705822f62500d10d00ae1d9c3838087010a09c484581b303f207dc5f181b503822fd461d90a30352311428d862f17d51c3e02b81fb03f23f540148c47155a09c46198a010e0202145f287630e1e03345e690650d22313a5f2c1b303f607e47ea8c4703ee10642f18beb177a146c5f281a9036a2fda500cfa30e1a106406685e3179a10b483284c9189d02fe01480052276046c3d786110b42)) (q (ReplayFast.packedGroup 6 0x30640608001087e1d449118c168003305c0608c1903ea07ec34c8001004e00bc0bf80e680031a640008657021205f4027807104b230e20bec1090d3200040be8c3900aa18a40f6425997a6047490a87b083db195c60c83b3075a046490b82be82fb1a6484f41098d320004084909f00ee31cc09dc11d17a5042632b8001018201dc34c807b183207d409d87011f46042484f8c73225104ee03b8087027631cc84f413b80a22f4a07bc155047d00de02a8c028003030460c80f70002009c017803709723022000c1f503f6000409d811501bd04ee34c80010cae306462e8057010e1c047d180370213126409d817e806f07d40fd80e68003306432e86570016010c000849901b200dc7d1813b0d3205fa01bc03703f207dc380876b010e022408e81b3181a189c217851b1f2a06a45e181b5178900de0fd81f700ae01540288c3717a20af40844001808a010c02380bd0cae07d40fb80e5022a05f438080870002015c02a8053036631445f38c29186e2fe4304803718ae31220becc1902fa19dc30c8c5a82fb3e8c60c817d18d2186433b417d8cae07b402b8627010e408437f900104b210ba07bc0f70252427a07bc0c102fa487c05e8657183207b402b86272042021c38086ff1f464004217868f0e1e03dc12cc5b50c121a6412c84188e1f16d405e81ed008e011462c8c2f0c12442434c8259891644420bfc4b918a505f660c8027005e1a3c07bc1f503f6316425c80e6818303dc060800507660eb403782c100f607dc38740c19832197400280f700da01bc4458657018205f40bf8c61187a2ff43d6882d190505fe44580f701820014027800b019e195c0bf873f0e0a021c0008029005606cc5c88ba682ff195c44580f7018205f460c865d000a01b4037882d02fe30dc5fc905918d505fe00280f700da01bc32b869918722fec3d68c7882fb0014037804f054a05f46308c3702fe13120bec005009e033c0be8bbb187a00a4319910282fb001402780cf0d3205f20bfc005009e033c39f8705010e00a45d5417d976e30e40149215098903060608c6f08a6317207bc0f7000a306430e87328277182420c40f79116001402780cf0cae0ecc1d681f7245622cc04387010dfe3f34800813b080e05f415282bf04b201cc07b8c2b17762f5c5fe822b204a0a7405486ef0bc629340bf842e81ef101c0678005009e195c91580870dfe1c448008627085e1ea45e48bad17e602a407b817f0302219400447a9800a013c32b913d0d322eda09dcc6102761ea461448b39166114c2268c6e916731842328c5c914f1344810417d80f6033c32b9237019e01ec09682cf1231045e5e98bfb176e30e408b802901520aa40be4117822e2eaa445c005075a01c41d98077057e033c03d86571116487491b488d9f621b5a445c3ad000a01c41d98077057e046460c488598720aa45e946579832195c03c828b04fa30ac30e8889000a1cce0058248827b0a2c91a407980f204f4442888917260014039807500da39bc399888d111609c461b488d84e22f2a445c00500da0eb403983b3057e033c268921d025a250a03cc8851112001409e83b3075a07dc04686390c7618d403c82c10e1d2226022884a910b04f48458b9491071844737887da11a1b9a32bc13d172517960e6809c827b179409e908b180504f609e826f1809179609e8c050512305a09ec5e503be195c09e908f2116307a438cf950cb704ac002413d8cae179409e865901321f6c04646578bca024c034813d0c2239bc32d83ad0b361b9a2f2c6570bca01a40338bf504ce2fcc2008bfe8bcb195c0fc81f7000a00ec05187db0bca21f45f881a9034e0d2c438487da41a3f7c5f9827f17f921c62cd859f08ea11f42a246578cae21a6005803b000902fe0fc81fb017d1dc60fc81fb0bfa17fc01246579096195c3b8806500d201ac90690b702ea166c2cf88688ee3195c42581750b36167c051809d000a04ac3b8920d08ea11f4434c54717223f4c13380028ee31f6c0ba83b303f2166c1d6859f03f608d48478261004a0b14207854f000609fc7378c168caf212c32b80a30ee208d490746578c3605d41d9859b075a167c032806900d60afc907920d1cde196c2a7800304ce487461c8bcb186e311432b852716a9212e30e8248905b18f4342482788f619620bec17d0dfd179e0fc81fb046a01dc01242b38b4207d42ca81fb01ca037c02384ba84a709ac04340f9856618b426780f882fb08b4388811104aa094c07b85e702fa0022403c57b0aee10d23f6c7db1f8d030622680c08f7b002c08947af80de044a3d5cc7520d630e239dc3cb0dad1cce1388c408e1f04d4087470d95c22aec07a8a568db30e9c32bc4cf099631921d8c07722010e9e2d0859b0b2a167c5e98fcf09922f4211ec4cb157d04f660b8273180504960808684823318fc7eb40cf800a2eac08c8123178e01945c940cd8072183c11e9146817f17bc2f88024800b00140678125017e39bc63740bf817e033411a8771024a314c5db80cf03f207ec8328bd3023204f401f8025081e317422283a70512312c2008c76874f07d441387ed10d2026c4038153177a2fa209ec125176e0334067906517a6046405f82350ee2314c2d08595097a07d409e8dc704fe482c556870d082e2aaa11ecf9708310536225845718a1049634c8005019a16842ca80bf046a) (ReplayFast.packedGroup 6 0x1ea61e491e11f161b5a35bc6b70f512e160af80249577219400580411f661212555c2c111c20b12500c047090d0a567bf82950769267602290ee92533d4c11e48e180de41f2461c211041e010c81e42f985f20ed245bc5ed0bd21af2459c4031eaa01b408648a7813a120a445c047084d221600e81ac90e301942c1486985de21a2436c66b1c8121a61768adc90cb121c868847e90c301a412e47ed816a0a623edc0ef0b72086a3e0d07b105a03a23d8c30907691eb62e283f10dcd1eae34186048f531acc302477189ca46b23b5c75b07e91d761f483b48ea3060439fc5b704311cce2ce84ba8c4b106c31247139f123e2c8f0470f8cda3902386c3d1041d1c162d891e88db3114480f467b801a19ea12cc5af04b11b061f591c682370f1408d4341878645e20f9c1450681016e02d8dc2815b07cc056465d878e481232dc3cb0409195e01c91088c53018c8a0462780ce45122f3c04b223d178e02290fc8b3f103c829459b87c61f5a2a6cedb0d821afc766424d83ea1d720bec61d02f90136026824c898b0f8c8f844b589e6173a1d6c153074f0f2c10141c58b7a071219ec6eb01d10cee2d785cc82db05b410c43238b6e05e410c42598aa63dc2127c18f07d20d4211ec3bf0da907b62d4821082ff0314102417d808a092a0b8c4af096a168a0a7c33d07320cea0a6c5b50a0647d4295411780aa131207cc067027e07340d6408b8c321532041c00b1f8d00de0368112800300045c98083006e019432d4037875a0ecc60c80370116045c03482bf00d6195c07c8c5f17aa30ec154823d18d903e660c80370106022c08b806900ce01ac08a859b0b3e00dc2a383ad07660afc21f8657183204243a880f918ba22145fd851f158103e6027843f0cae3064224846117a22ed461b8c61015248a407c8c64822f10fc43480050fb61d447e38109981230542218c0c8117020c01b8657021221a40fc81fb022e0094207808b10d9045e1d682352402218460182a9178d04261d9859b075a167c0fb806b012201a4033808f057e151c55d899d029d020e43481f503f6020c067c0df0009020e0418869006e195c2cd859f00d601a4049806500ce151c0848117019d04261d683b3057e07dc48d88db120624a40bc814e8107195c01b8109000a033c1d680690766019415f891b010601ac389814d1245053e5fa82a917890536442844b08c2317a041c1090cae3064914800500ca0eb403483b3057e4874041410990d2045a01bc109006e01ac23988690fd904be0bb8bf0806f00045c98037025e3064434814f000a1d440a68c0d182205c42658871178d05c60fc81fb116e22ec012414d829a31742228c52829f00dc0a7869918b9053e0328bc70cae04bc01b83ad00d20ecc03282bf03ee1c3460c84450896314c09dc61b202900de01b8c16825f00dc32b81f903f610fc084886922763184637812f027630f411a802510e218a45eb413b825e35044388bd6825f01a40328c3d1a822f5a08bc1f503f6037a084c0011725022e6088c0d09962f1a01bc0010cb211f423b865703da00dc31a81088107033c48d40518072183c7fd4037973a2e7c5d18b9b172e11047f04001983200dc00080510c76093a028cc19000200dc21f9229006e05f4912808b00a20aac041408b986e113461c4083983200dc0be805107660eb4160843f000201ec32b817f0ea241e400280cf009e022c097806d022e1cfc3828083005200ac5d34117a0d61eac2268c368107045c2268be701062fe208bd22117f5022e0fb810f12861b641d384d118b90146632844d18e900de01b8171181900de045814f0002195c60c840f0bce426c12c80511f2a045401b8c09081e179c0fd81f9004a08cc08b81f5005e021c3808fa3242e178c313841880a3103c0a785e7027601540288bca82770eb4207814f0bce0ecc15f81fb03f2096401282330ee2022c0008c19213618e432b86850275045e0fa81fb0c4e045a12cc08b0002306484d840f029e179c32b83b3075a013c03882bf04b2222409d42598c723f5a09dc13b04b21a4462987ab005e485212cc1f503f630bc62c802d010e1c040738fa32215045e6108c35005a4824884408b9116195c0a78171000a033c08b8259009e3064000861100f62ed401480870dfe0444191806f186e41ac0458c648647033c1d983ad17a204bc7378c650db20b147c04117809e006c62e85e700ea01c408b42599ffa0004191909502e2000460c922904b10c8e7fe8171000230642368e6f04b31a446324171829e07e40fa8259005200ac32e922b174e05c41918bc08cbb09640168c011112306212cc7330002195c0f6805707660eb40fb82c104b2043c08a80870dfe044432e42598e1e10a409d9021074e1b6412c8c38827704a409d4733983239bc000471180f604d2387c62b0c66310232ecc1b20d6300a314c4cb10d9189e24c80e6849f18443e0414f8002053c0f6c63b0211053e0f6817d1832000430886571f22002c0028047186a30dc22380271882053c3158bcb023a229a0f6c17d18320004308865703da3e4412780270016053c12c8bd117a63f845ed425980aa093c08e80870dfe0444800906b0f56438c63241ed80160014023817f82fe111c22c8c5c82ff31442268c5282fb000431c8109811a3062060c0c111c2054c47b40c182b2055446b400180f6)))) (q (q (q (ReplayFast.packedGroup 6 0x29b653686711539447e06c8024a23b1874398418b85ee062a090c5b323c6085a08ec11d024232b216ec90505ba2432888c7ad07e242ec2014ff59fea38625e1cbc31d85423e84786d496fb010c5be50d19dfa3c4c2298cfca13b0fac3734e898c36107a445c61b1115397e01e832c9cbb43441bc836714a53946035909c9c9b16cc8f1821899a3031c06189f4977b00fc5de47b186261ec265ec2f51cb930864cc836713350a061408cd1197a09b41428c2099a30a041468277184132f665e82791c990a066688e5104d20a046104e519d1209ac6714cd19cbe394c13a8cc0997f444465f826d050a334265fccbf04f23942888ce731a0a09ac7504c898a7e100a093c1271a42048c6564127824e04a4644510b875e0e941965109887617d4284510185c6293287ec941059624d287cc2d10591428e1e881f517233dfc5c883b4a11301ac09942df855a0aa46f042c985be42241648aa885bf2bdc55c82df127d0b4685182d0a1ef17d42f486a483db036c0f650e3847a0efc7bd50dda1ba298416b8904a1bb0b2c17189068e4f173c393821a921b295453382df1219435e1e881f50bf61fb417c50d387ba30b2868ca5506d62a2a85ec36714c90b2616482cd124142ae2d983d923c9311e194869d174f311c5d3491b8efe1742168c2d1125a0b7448d50a385c60b5c1748aa2a13f15c4366509b8b5e14a284cc3c915ed221600a88848eb319c41e48758a11f0f2455442d185960b4448c508985a60b24499421d8b6e060410e5075a24a46ec7b184be9d9b0e0c0534d179d9a3e2263dc86907ca3eac63d49d39ec6454410549919322274a63bc06d0351264663b8990869b0d3483a4c8b991634dc0e08d1698af003462b508783a6100a085c00d0016042a83cc09d17dd41d60a282fd8d460bf263dc2ed18f541661e19168a05f16a40b0902ea0a7196471c50459a3a3d8c6e0502f81ba0832814c6a91c952e8e2cc8ba2964719ac59150258d5e46aa7e9c01d002e043279cc3cb1e712dce5b98fd316c12dce1b8836316e5407e0aa91889ffb0f148d04ff984063e2c7c94fdf8916139426c4fd585f60d525e9c3eb17a53f4e1b38b5c98730fa461c4c4f989e1c7a7e7c37107e9198e15c86629f7f03a483d8f49105931ee63d8ab29f6318747d84fbd808a475a7d8c03f04953eb630986530bea1a9a7cac669097d3e3e7668f84860b05641824f818c762382101c3c302b2080a7b8c15923113d761ea83f49e73308c7c591a08ea30f6c3a84edb8e3a080a766c7e30df20d0204ec00f002e02726e1c04521ed30be6178dee9997166425e47ab808a010c19246818d021eaa5f6cccb17da038a66dc00b02d501261948049064d332e00a800b01c53326010801301bd32ee1f683fe98970f446254c8798de00fc1924c85887e195a625c1631896470a63ec64d18fa1b52641c5f50ca531fe13b8cda98fb15b48ad4c7b8e26281a63cc6170c260caa63bc17b02ee2a8263ac5fb0be61af23e9c74b0fa531ce2e086e698df0c94623824898db18443298c6b8be619d2634c19f03320092632c3db0fb5318602180450655317e17682e71565317616282bf18b7190483e4c59996232941368ca298af002c0864c558b8a22ca331c0b50cc5314e38e91e098a314142d14c4f8e32071a5c2c3d103ea16a4862824d0cf62e143864c4b988e44bc1924c498fb21b52623c3250c420ca23aec2f50eb92e862db8559174131161e486d4988300f40b5458b8b6a3ea43cd84d90b1614b261fcf6721bd30f61f18f549877054c5db4c398b86068c1144c378d5e140c2ab81810a5930d61f18f829843332c65d828319a52fde5fb8c21194d1c5e31a923082db1abc28185b702d9072e38b81ca81c32ffc01d80e098670ef4618c153040530be1368dd69857064c8224c2982a63e3a612c3e307f9308e1e5817e98430a2c1388e889743140c0b64b999a2209fc664413d827a2e841448b98983f111467a4c1b99b609cc688487180ce21c25e0c3cb1781305e1338ca2980b1714601c40300da3d52600c09d17fe00f41054bff807602725fec067034d21f6808887c8dc3194c80886370dc12fee28485a297f32fe414082751b7d2fe6652826919452fde5fb827704ea32c25fbcddd051a32925face291c561a1c7134be384a22f8a187c30f07692fce0328fbe97df019c0d64bed801e06b25f4c0691ba12f9e16282bf0c822f96034907c97c70dac6eb40e1802a03825f0c0691f792f6e2ac8f7097b3097c7d6825d00e6152a5ebc3d506ca0fd25eac2f7027e0c925e9c6b90dcd2f463418fe4973b011c06f424f87d60e0417a818f049e0d543228b9c979f0fbc34182c1179b19143d6426587e217141324bcb8cfa1ab43d64bc983ae100a5e3c3d90fb52f1611c8b909787129475b4bc18dae3e2c32d4bbf831a435a5dec06501410aee1f880eb05752eee1ee821a976f0f2c5d88202972f041c5cb4bb58dd641ea5d9c56d23312e76127818f173a09825d8cf8b21bd2ebe7aa80af11652eb60398260975717147af4ba99eaa02d44594ba78d4a0ca25d2c15f02ce00925d1c49311652e76037858284cb099403782ba876717a48554295875e0e941d982949323279c0c0899097370ebc1d28326972f04140124b7d82ba0092548c4031ef206b24e9c9d316fa05e45484b238cda2c8a5c8c2f70049) (ReplayFast.packedGroup 6 0x1fee27584ff0ff520de2a88f95106d1fd627f84f90fe939c62298cea8b9739c42e541cb9862054c0e547b98efa1ee23c1c7830b911cae39583f4a4b313842e7523384fe48ca92bc5c924ab45dc3da48578b6216cc42b51e583ea16a47bb51e387d61714201907b0696029a8cfc3e5076923368cf86ce9163080c8c5851490df47948f18ce28ed70dc41df8f9323121f941cc876a908b036c25e4801821221142fe85ef100221bc8da8673119a22c28d6c4e3235922c62f786010d4a38f2437c8b105d621ba928c5a901b6084a1fdc37f07f549368ad823c86530f3419452498d0a1eb2922c3f123e148de2e285a2a45b075c2a751cf8b52473a8f2d1e508a6117c75a4e59888e32c2663ce5904e2331a8bac09b03d50ca617a837f06512f5e1df8bd69fbf0bd41bf83df06a13a6e27091dc9baf1e242e84d61821220da6aeccb904d6379238dcfdf1f521c6a5fccbf91bad13466b084d1099235726b0ce9b0996358240dc1f510353cf637485da910319ac33688809e573cac34c8f3ca28f36646c7512b8b76151a7c5c3cd22e9385e1f1912a85e30a7417891468c1b18349164051853e01423a1c3ed23e10bc63a182f0919b19ac4664c1d8ca611fa606c3ed1ea920fe275883e902304242fe85ef102216942d38673107619ac70e88c789c620fa408c811117d22762d291fc9037169c45f48118bde18043528c1c8213103c20688112492206c44e8109181a1104463489d913a10442098e070ba617542d14e07881e3e2c91b489d9036103c70b92450886231c717481b9036103c2068e071bf23024224889d1bf94926408840f081a49247c5924d1bf237fc227925124a724342e85251a49a10342078df910223e2c6ff844f1bfa114c654843f0036004c051840d03be379c144886ea49b20449248f8b249a493e2228e1aa49b17bc30086a5081e384a924c8112492492e207840d249637e42258dfea497110422b8e0ca4933e2c4085245881e103470384411c2d3e2e21f85f70bde194260fc45f183d380e7c5865c873f08bc118839e8ea71d4c39d4c118f861a6a408c8110bde18043528e20918f304444e8e249177052c1d3481b881a37ea408c811103522762ea85d31eed207e1e591a0903717bc30086a5081a380a40ac3cd07fd204645d881123a61ed43e585ef0c021a9440a92390aa230ec44e8579103e17342d8881a913b2edc0a58ff9247215442078013081a231c924889d09061924367835d21de0caa463c8c70b99205691c857b248a30ec40a52499876200404d881ea48b1694922480198be2002923c4a31c0148e6207840d08fe23462fb85ef0ca5231e2d885af11a1230627584f3118d22ee250849f178122d627588ba902320442f78601081a437c3f186f9074e1a9491c8e2c902315447ca88b510220f2c2fe85ef0ce619ac9128c19118222fc2ea8e40917f16f47bb4811a49222fc4089246a49316d445d48118aee30ec4084f959f2a49142d29247918216c445d4f95881a49142d288c11f2a1732922c411081a47f425e8669248702f45e052418a1e2eda500c03b140127f64fe8153132d48fe0e98beea47b010483340cd8942033291bd2371c4e38642258e0a9b3336646c585211c29366628f851d1b3148ee6ba92398a1e380a91bd2371c36113c704523788c21124706523584fe09ec6f7523384f63b02918c64d0c962b927bdc3cb1ef61cea2f2c0670bc9440e138812300aa440a917c13f03a206b202dc53d22910146319826700b61cdc028522d853e3fea915c72518454896279866b1119488e1e7820aa443316414282791b7d313e0a98c4f18613d761e4866d11191c9e2d987269e170d9c7ae4ef582a60e9c3c492089b8716fc1f1840286370c6c6e14eed9dda3bd4785844d1e393bd622884631e093bb66838d03089233ea771ceed1e0a3b8c22a8f0a9ddb3bb477a84411e393bb621484491dd9487e06d84be813f019404f4253805a094a90ec05504e2021a776ceed08863c126ebcdc11bae09ac653424180720902130c06904c1336e00b8cdaa43715c42e8521982ee0f6c7265217921a17227cac7b50e3a3d4c32d873b017a3e52811c3a7204608628dbc64d06d61b3a24dc7cd04790e5e2b285030b5e46dc3d987b50f263d4c28886d50da20e5c24d874ea42b0fb42e28d3f0806061c5cb47d187ea1cac2e847a38f461f42907c6390869483634786cca41713ac47f4fcf87723f3a904c5af0ab617328d2d1a51f2501be0378fdc986f16dc61b467b83ea19ea10ec3db0439481e0168dc6a22b00e488a4709877e1c2283bc06d20ed481613f82671d3133b667684571a0948062b18553117d47d600a800b01cd062e0ae818a8e07185438150d381da434a7c5cf8b1fd147a61ec8322a0170f648054bbb81da2eea21dc0750875323600a800b01bd222e25c888a8ccf0d3c2a2411d823a32340948d46852f0a5c33351e599ba111466f51e39d72111c75e432787520e8419351e1803a003c07151c7894a34828d5c14302d54666133827d199d45e6241840d083618128b4c3cd2069440622f8ee48ebb07dc3ae490da3a61ed2381c04708490b76486870305d20b72381d1011205062e282818a83071c0c0c145078a0e2e9a8a2c6130c2e0c9a8a0c615084927662b3855313b144f62d484baa2770efc908513582ea3932894c0c513d5)) (q (ReplayFast.packedGroup 6 0x8cc1da8005003e1a9c09582bf10e6310c1548bdc84670fdc2f882350c0608cc3538eb318c63a0a2fcc5f90be2033c32982350466471a067c66d019d208e067882310c60f342f882350c0608cc35386d310ba0a7c741486387fe208e06782370472218c1da8233046a2e54411486387ee208c1198235021217e42f88652904719b442e46d399b2331a067c0011efe033c2ffc5f90be208d411986531ffd033e42e83cf079a0edc4118863019e1c943f286d2819f17fc2f88233040a19d492e401f8022006400f81f5019d336613e826719b131669108c591bba09ac6e54f679f263d9c2fb525f81e2351a92ec2a1053a373292dccb5099232aa925c4e3230948e65cb8d3ea45b18e485f496189f2258290eced90d863cd290bc66d0cd624d290ac565242d484e27f84eb11d5480627584f313c1471e084885c9ec306041b186af07b63d820b6c55702d9005600a800b238d47fe2df8d5c8e371c6c0bf51fd8856136a8f2c1790aba39328e3c5bf177e03fc111519981f6004a88fc3cf0b4e452c88f820ea2c71ad43588088a27b157419d511f9b863ddc2cd51038ada0dec62750a38b7a1ba41f286e2a0ef16fc3eb801308053d461bd83bf1ea1176e2d385da916305644584ba182f22e825f5c34710c11da63198beb0ed24872835c0990126009282dc27120d53de6017845900aa484a7bbc0af0086004a7abcf551e970e841084f29a24a447425f4e6b80e210da72dc3f11ef1391e1df86d51ece2f5a6b0c5030b5e14aa6aec5a50bb934de0c4819310bd34ce65e86bc99a7197c05984968027004c7ab4c69802648525e2c01317892e460098b9098a7004c8514b7d80262df25d2c013174931360098c68977f004c5df468180261a025c2c01317092e5e0098b96852b004c14a46b780261ada5dcc0131771181600991fe8307004c83b408980261812012c0130049014e02981b50272060c0444c319c621a2470d4c2f8a06469260ec041084109766e8835504b902260168053011130368ae8546970719b43358b0093fb00f481f49db8c2219d24ecc63b17c9094e02a8252932f0aac014910291a3127c56848c782863de41d0820e90d713b47a543af87ca31ca103c3cb0192081a192c3af074a0c9242fc01301a6447a42bc01301ae39aa41fc83f13360dc44cb483f86ee0dec563483782aa27f2400c9d910012046007905a894b20442528d37093e34ca252c4a3094a3b92408cf151a7612847784801970615644ed47fb8ff632c41388ddc8ff70a2c1398ca48feb149c70547cf877a3c2a3b3c7950ef51b7e3da84ff0ba117de1dc836f07e917be1f691628043170c32840139022004c37580210bee17bc32986df1c8d1c1e1458e388dbf1a3c71c46778b821512209c3df0825195e1bf8f248cab31142fec7e30efe486a25dc3c71861104e1bf910488231ed47a98c44881f103c73082871985103e13d827d19c910366ae8dd484c7314c3da41098f9e09ec617405d9f26156c8c0401ba3023112009c01309761034207801b01362344241401b84c617f42f78411081a006a009c2630bfa17bc208840d0026006e2098c1c8027004c13191b510ad004e131886b1002004c00d86df0ff5006e43588010026042441f40138976006c131885f097610fc24c80210bde103c009840d1bf6382470f8677022a195c01c875f0ece4004383805d1a8e04ac6568057189912ee1318655097620dc60e91e510d620043fa8e190b82480241bd1b51ac112ee13185fd0bde104420688370cea12ea41bc65504c616a441b46558bee17bc32a924a90bf103442f84be8de70f2437986d6918315c42e648bf879e418a440c27b1b8d19de1248dc684c723442fe85ef0cee098c0108881114f3ca43478f1e913b09ec670426384c621ae0108172908b46646e3483b8a0605548d2482b84fa099c13f8cd287f70f341fd481b9cfe09cc72d465182063032300c4a1093e349a010c1090c02200401087fb0c0220040108651107e1b7e208840d10891946300880111820082300c0211036180408488c71075180644e85fd0bde19a433985a5000222fa131c8c11001008642f8013082210340108263103618040ff80e684c719442a888011056098c42f8411081a44f44408e4084c7217c13186510dbe21ac2ea86ea90d73ddc60c91fd1101217e2fe85ef0ce920ae2e887b51ea60424622882a8c0317f42f786750b7a18042d288811c3918062fe85ef0cea10442068f770986220460c426384c617bc30086a50bfa19d471e866d10af042441542638bfa17bc208840d04c6104e33a913c84c7206c32882630b0a15f41e785fd0bee1a142e08651081e104c8b890350db648b2131c3e5116a103c206881b100217dc2f7886b03ea19443298483079e098c00982491b8e229c2a88857240a217a435c6510026008407183cf0bee17bc207840d0ca6006c24181db0415217e42f91dd10d5381e3758e24914f17f42fb925a803717dc2f7840f0036004c20688a6999337ec8e38e1c914f194c4534c1d8bfa17bc2068cc90cea12fa422c5a9108922d61e783f88ca319442fb85ef081e103460e88111002381c45a46518bee17bc70c92390ca2386c71286bf0db6388a3a0cdd90c66018c3a0525b8d0a493e0818d3ea3d30efc8d04f51a3d23d44908524ba496103c2068dfb249e38227cac1791b19) (ReplayFast.packedGroup 6 0x19fc27184d690530efc33591968f33145c1778798900708f47fc8c3b0fca2134402875b0f9e213c360c2f507021b023fec821101220123f4c8410aae396a3ccc5ad0fd6145c72d856d0aae1fa492287fc8a5f378c3ce852a8a2f145c29785511f6d14be80f85ad0a2e14bc20284090f321fac41085a71f3246d442480bd0ce3214c256cfe90ce21f843be84ac8f33145c202840b174a200c28887950fbe311441445178b5a101420588510a2e20cc870855110f60f2480c86d48a2f14bc3f985ad10a210142058c3b101e15ec04d90df0fbe1e5428b814b0a22078c2ab8f7e8a5f14bc7418799106616f48ce8ffb11493a0e29787991066101420585510af63a0c40747998b5a14bc42885a721c204342a8857b1a7e41c4456880f1076224c1e8870d1a3e452a297c5ad080a102c20386e921461ab43cc874d0bbe169c2a88575104221046e181750a5e1e6c611c7910a211e6685186ad0dd216b43a685df0b4a15442ba8c2302ea41c44298e4924561e62611ce490816101c3c887990f361c942978c2311913a0e74183aca03f1014205901921bd200e2ab856d108213144014ffb880a102427b87529fc316fc2d385dc9eff06444564e458bb620f22d6c5ad1c8a177a711c5b703e2102c20485590dda388a759c37b227516b62d68c3b1d653d2e33588c89c471e747114eb38b5a3acc2dc8f671e953db62d385d89ecf0f647b34eb39c8a3db48248eb29ecf0dec87145d78b4a175a2d6c5ad1ecd3dee2d290469ecf3d9c72285df03e216f42ec85a71ede0f2c7594f679c8a3d9c2ef4f779eee138c27787f69eef231427b87f88b5b0efc722840508123db42d685b9233a206446291a10cd61f843be84ad094e02f427b87f91eeb026c09a4f6f88161024624c74f18913db60f8840b08121d3c3ec823c9ed71ae42a54f678b723d2e37488aa9d671ba44194e83a2e61c7a3a9c66b0ea5396e202840b1c9f406411e458d8b6e1632724c40508161442722c5751c8a16e42db88ce9c8b154471bc1f10b1b1014205840922e61632711c40b080e05e429546b7879a40ca114c6b7045138562b889d684eb3b5468882751d5d08e61b882389c0b3e4c4f74de38812102c37645678ace3e4c8d287e30b0e1dfc4604dd786ce0db41b189c29ba70efc7b5463590ae393c05d46018c6a18026e5c15b10ad35862df8d4f932e100a463c1f5118e168a6a0c3ad0ace375a69bcd1b21e9304660887e0938b27140aa815912f527165158153138934a60958bfe8c33186432f808890e709fc11f4011802221ca68fc0111eed00560088014996f00448354c69802234da626c01122c52fb60089076977f004491c4ba58022447a42bc01110ad217e008885e802700440094b97802231a25c3c01122f12df60088b7c970b00445d2499780223132433c011177d1a06008868090bb00445c246b780222e5a318c0110d6d18160088604830700440c1408980220222012c0110049017e02f86308c5b18b44cb45ff841608341d0856f8b1e100a008c5ff0021139e2b785b109ce495a404c5a723950046404801110cd2026172885c8ebf0f440f6472f8c9a3aa4684826b1cf518063008d1e8ccf19ac7bd463599921804923460d89fe3d72180d02b0b4509561f7880884a73e84333410d8aea4152004c13900b20022066c10d001a05ba02ac72f019a378c02a86171c46404472286890ca638fc2fa8ff31c9104a630a842680ab01546e9411983be2e1a08bc041084903368428e4880ab015465b80cd1c2a01ac7118699215e38da02ac1171c0a094c02a8e37022e381430782671c4604a45f68f791c8a126424f90b51c7d015608b8e05019a385434a80550d1e38fc15281191c89045e39780cd212a385202ac05504ce117c08b81110601094e22c8e22819b03341298cb7089a388a129c0cd04a638142208e2284a7033421f872f00824502066c253019a32da129ce23005a1cbc319806304ce3f840948e4504a618d438086ff1f9a044430682551c7e0a947eb472f9c6e1a6471140cd819a388a180c02d0c161bfc397808705ce3fea066c0cd0d3238da066c2671a82353c03280cd1a5200ec180812b0ebe44548738e04819b099c7f08e45019a381423d86991c6e18d413380cd20a238125f6c12904a640b45f6451582b214526a6c7cd1f25350e11182210b1e3d2a68dc00f001606b266cc03f170d0d061a087892279334e2d885af15d9331e9198dc698c7154c6b04c4f8b8a396a0b6c3db02d9310e0ac8f74983f115c60f4bed80aa416a2f2c03d0bc9195e1ef86568483183c120429587560a525eec4b319a52a466018a90977722145f64b9587823dba182c3cb060921e62e2911090ef1bac7f74873a0de466469f472b8e56173242ec01110f20bac42e48638302366a16fc2df1a9a0aac6a1484784ce09fc75748238b66006427f86fa901316f437246c983ae0e3a353c6f50d91180e35e907a8937155c24d45f9877e0dc47b645f1847a0a867cf92088537497469382a1053e346a11ccf670732407a11bc2f3203d08d62d98fec82db06040b642338b6217320d3c5650b9904be2d988c0819f15b4627402385361c5200fc3c9244900662d98bba80230f9406785f9046e0064011823900220e148a983cd101221dc1da81f7108e069c09740118bf2208c2f88235002208dc00c86030472))) (q (q (ReplayFast.packedGroup 6 0x16c426a422189d617220a6c4690816101c26b814d108616bc11088210b8a41c47af8175106214ac25487a507360e743a586af06720dac4124221829a088441983e503e211a442185af09ae102c20484a902ea060441883830ffa1d3c35687d9220a3e4c41744a9829a11a442185af0a5d08860a68469108616bc254880d10620fac1ec840b080e39342e687b902ea1ecc1ae879b21361ab411044a9829a2084234814d108616bc2058407081241c469f883d02ea03ac29587a10dee13ac26a4221a20a0dc4417414d89ae088426e814d095216bc28987f709be47743f745138b5e144c45284f523ba21ea289c5af0a231734272c9290f6912a6294814d8a2611a42028409244602f40a687ff11961bb427284a8829b144c0a687f7072e137e27087f8829b137c0a684ed118905362d7840b081205342888852829b36242c784070812176c1f18f5502ea03ac0a688c489bf16bc26f922289cb1394469451382c611a43b98161080a102c20384090b5e3fdc6098c070c6a302a288c1f10b95137e27a8405081202f43bb41938312064c42b44dd89ae088426f85110296101420585130f221e6c26e816308d219c43b9c803113519c60b1815b02c2052c2038c6302ea1fc42ffc8131a85144623485ff119611a4202840b110e144480b8fe88bff16bc205840709ba470c3b9879d0a5605d42ff88031099137605e80d701a2137420284090ce22122376c77b0f2a392231ac46b0841137e2db8e368443135c23485a90dda036c7b291cf205e056c0c6822110b6137c71b4221829620143f8418d84220e8440982211eae063431a8866902703fc07d80248fe3102c8d2884c8ddb135c37690c510061fc2376c6ed102616bc2d484050816101c20490c5205e20d44018893109a36247cc814b01aa206444b483590060b8c43a48198a26219c27687911af23ea407584d490272014376480d8816101c409480583e216bc204840b1fed1bb623484df0dda38dc42d46ed89be11a4862889b0816101c83881750a5645dc3ce44df88d216d446944dd90ce41c226bc4df08d22074203840b09ae1ab484d879f0f6e16bc2e484eb1031135e28d84d7101a1bb40ba81ab07e21372376c469103a16bc20584070dda14ac0c0883489af11a440e85af07d6137426b880f10091bb620584090f3a1bb40f88835a0e2201226ec469103a16bc2058407081214ac29787a103e21bdc40285c50f5a3d5433e80eb09ba2062414c0ff23dd203e205840903e23fda3dcc3bf0f710a861508f928f73102c204872b07363fda3bbc5cd0f7212a231ac5990c69176e1f1856f1b111636234885b09c2215228bc14b239d137e71184690816101c28b884309be208228bc4690b1a145c42d458d8a3611a42058409100615fc2c68c130b5e3fda2c6c46911360f4423484070812317c3ff907103da34fc4698175119603ac271814c8a2f16bc28b85cc8a5311a472d88ae8a2f1dcc3da44df8b5e17343d9879b0a56135e0ba907088d3145c23484d70eee137c4208835101d137e2ed84df0a2e11a426b8173214619f435685290b1a20a441ad1930b0120a628b81730cfa137c2ed90a30d5a14a43bb883c8b1b1ddc2c68e448bb71ddc2c684d70aa2203c2aa85db1069203e3bb858d08d2176c420458d8dd2145a26fc5170dd211a426b84df117a177c2a8851721461d3435685a7106a07bc41487fc89bf145c3a685a70b4a16342ef85510a2e137c40785b521461ab43fe480f8b4a13c446244df88d2232426f88ce8b1b07bc41c84df10fd145e28b884f101e135c203858d03de07c4419885123a221e43548c668b1b145c23488ad09ae228c2aa858d10a241c40ba88910a5d16362348517115a135c45185550b19213e28b8469115a213c41981ef02a6101426b88a30aaa102c2898791081222443a7484f911e11a428b88ad09ae228c2aa84050816101c427885120e205d428987910f3614ac448c5b51155223e2d38517029605543868892909f11a428b8e23115914a62058407081216d426991f30a511ff620584070ff91fa62c085de88d311a43bbc7e90aa2407a234c4d70eee11a441a84e910791e5e2d2874c8eef1fa42a884d708d220d472487970eee213a234d16508d1213e20284070f311dce3c98e4888d311a428b84d7114613a445544698a2e22ac28b846910a21fa426b88a307e221e4325884e88d3145c3f485510aee203c26b88a30b7616e4203840908d21dcc7a78fa91fda134c44f867d17a51fa67db851709ae228c3258569080a101c3f4487f83de20f2297c40b080e14ba28bc88f0a2e0b9443f488f8b7a169472d85510bb1213e2de8405080e3b744278efe90f334fc89b8878909f1c5c80948298b6a22e2234c405080e192c2748468902706043a880cb0a55202e02390669007101420590191f251ff66f191228fd337f471390951c15145e28b87e88ecf129c3b385108fd3101420488288f33192c23445ad87e22fb228bc4d709e2138c45c44d78a2e16b426b8e5b0aae15b442c88030ff9135e3cc85bd07e234fc8388c0301d603ec40584d70aa2396c28b44d78f32194428b90e1233a135c04d886723f2012c8ba835d0fd207bc1de8813111e22442da8f6e90270ef461f900c901734fc07587990b7a19442ba9245233a135e28b84070812396c11e856d0fb2202c40988191f52) (ReplayFast.packedGroup 6 0xa5e24a82968863170c21885410a86168c3d686610d09048e0918ca69a8715347984d339d4e099c73c4d2b8b661b7a674c3b1218e0d1c2a54cc9a40a371a63fc041084d319e6ed8271195d09ce70d82731bb1318e6ed89c104ce1c5c8838dc898a305d426f4c3f851609c47574c1f851609f473f4c138d2a3cb2605c5b12309301e2e086db0a9d195e35c8656972f065c7b5496fa1be25ba11aca4f046a2ada29cc58f0a712d662c8858f0a8d2c862e08bd295c31214240861520212a7e30a908c94f732b41388dd893cf13b427d8ae093cb1a3c70f49399f26286a455c8ab050e24e24e0ce2704e6376a146c041207509d613a828d19d209e4747496b9b8e25ac14182691d3125ae760826d1d0d06be0d78c95194e070c65749698bd2395a453c8a712bb1a2c34a8f20929f07e47e440f181da03c44c6493984de333a460c46708b633aa114c5c3032208a23c4c8c10f120eb2494c47f00821212399c5910e65246e2b28e2e922b0f541eb8b3a9203161470c44d58b62122c27084d491db080c38e87b50aca17342c388b091ab15942e548d38d720d5a467ceed00823b8a060c007018235da465c041084523262d985cc918b231446484451cb12326706845f195523166fc8dff08a632a245ec1f918a122e627584f312c922be2d985b1122504a62428129090122b61ec8fce915733841388e86914b17a421348a3871e0c9a44fc5b12495226e3308899816e125a448c891110f375c44348919bae224244bc5b31535224e2e3887691230dec1b889c0911f16c436f488da0ca21d2443c9cf06ee2d6243fc36d159915262c8854890f71614717487585ea0d6a146c28d04e9216e8ef8c1f1ce23b72114c3ed0451159e0aa8566819b213c7e980cc8b13164c05d44f589da13d45bf425fa31e097c1d7450b8cfa1ab41d744ab8aca12aa253c48b0a16129a255c4f30cd61b443ef87e10fc61e543be877f0b9216242c384ab237246ba42cc3750c9a456242ac3752011214e2d89258846f0d8411b48518aca30b2427c017001605ba426c5650ada279a424c5690d9d12ee2b284ba908704e417682e7156121062f690e4907b15ec8ce4839883a12fa41ad02f172d20ce2038f9a8f2316cc3c84831a4aa21aa417c5cf1f3e3fa2412c64d06ea1b3a146c28d18fd20862b29252903b0f2436f46fb8b661bec00c48198bea17ec924480f8cd619b4590480d814a0a020a6c149004900260a680088ddf0534377480587b20f5c53d4803a19e06a2300c60119911c6e2dc80ef0e351ffe1ed817702a6408a3fec1bb1b351fe62b6808b9e2a022c78c46f1a2421bc43ea474b87a21d2a3fbc5b114911ee609c87b905da2bc23f9c6a91c591fc62d889e48fdf15942bf8e188fd713d48ee47b9827215942bf84ff1c311e962b883771a990be617c8d328f430f1491247918b622a7a3bdc57118591dde92a812e8ee715b48ad90de8e97169c8a5820f00861bde1f48d61015e1f5a1ced15f236d04e649c8139073912ee2bf8e2e827304e448a84bb174a1bdc48044bb897625ac2d88968897704e448a84bb12d61d2c4808ba50ee51d2e3a5877392ba0b9449c474b897625ac37bc9390cda2f0437481731c82489c14e8dd48ddb0dec39546df8daa3e7c0d346719f0e1ed231ac4eb1eb916363da866b200500c638e8f53006114be1ee84eb0a5303d43934139927204e41ce45139fd23e7c92c4139827245944b585b3097724e433683c9111a13ac4b44139927204e41cec2e512b904e6480893902723fe44a7413992023e243f186f9027225ac8e484bb11d904e67c487e30efe3d344b44031829a0f2c1d38205234204e401890fa87370e6c4948756829b0e742b2814c887b190c21e414da03e053226fc6b9082510f67d9843d09bb01c42c144ad90263d52234c3eb0d661b9a205c1f70b45102617983631ee10e760a6846908120fc41ce88d523e230ec40e439d88d20e74469440988d2216c46985b9029a102420581ef0e9e1f6423484de873b16d40a68409081607bc3a787d921bd0536234839d029912a60598024829b12a4457839d08d20f940a6856d103a12b47c1889a895b11a41ce814d0aae23542b6881d248a216c0f8840b081214a2254c469073a05342ab88d50ada2074922885b03e2102c20484dd047910161f185c3080a385a1dcc3b91e15101e06a80dd004900461f88010873b15940a6418da39e036c2d4902f02b606321afc35f1ba506560b1818b2386215c0ca808f03c506867cd8d1f1b1105361ce814d0341101668f8402834311a40d088d51cb622b41f284a910b217146018e4910061e5444c87df10ba3d2c36843398b623a6a0d0c5130952144c297858d0342101420490711a7e0ce405e80af0c0a03743fb84ad0fdd0ce669f80eb0342396c72487f30f223e6c7d487f91eee0ce20d0d0710342066c69f88571026101c911820b07a2396c4018892880f1014203804b02ce1aa4779853d1dc116362c68e5b10a116363f58405081246d4429858d0cd61bb4253452f8a5e144a2e5c91b0fc514be72487930dbd14a67c984dd8fb213743a7451388d239243ca87df09bf311444344dd8b72234a26bc5050336057c695439d88d2210c1ce8821095316cc407439d907a0e7423484eb10850e7623488430ba21ecc7d48d3f01d60ce441e439b877e3c2a19cc4070812)) (q (ReplayFast.packedGroup 6 0xfc45d449d58042210a0bfc39302fd25961708ada9273198c44b490b8bd63e9a480c17b02f2242a25dc5c7097523a601085c70cf215942bf866b1c51235613e8e78912f31d43d6477b85aa2b1a3b4c0210ed21dea449c8130b051f464cb90708ed315742e387688ef7171c42687698afe1fca26ac29309a916ae0bd85aa8a5b05ec357852c89e70f748f24021804213cc15389d505ca26aa3a0c5b1112d1bee17789348cab254c1718b0c804313cc01086fb0ca913d62d98be0819b0f541ec8a8c8043008427982a712b215c427a85d108222c4a010c0cd00420a9c2798a93054e13cc2b886570df70a9c4494657a4322dba32ac2e5163e2c342d883d517c110c627587d0854f13cc21882a68b5701f41b481c8886303342d580210b860f8427982a50a36171c61e831f0862100c2b88e190b0a14fc29e843f1fca382417682bd0e8110c621889648b5713cc2d5826509d62c7c2e5c411025d16ae27985cb0b5629a22e5c5b30caa15c42e887b31e9e3fb42e5863516f119562b885d10f6a3d4c8a98c451f262c022e5ca691fda2c32131c2630ba116ae62287e30efe18d464485d089e713cc33c866b1c3914a64d482e1133513561f3903289a723bc0648904877303f40808024861f3d4c8f442bb871e39746fb42ad8076028a11ac83f06e61aaa0cec4f323b903360ce8235019a2be44a089bb055313fc32a42a389fe172c62240cd846a067406688e905ce26aa066c2bb033a08d4154831f055a170c1f181f70cf20ee461e8baf116647ec6908e1d244602d4066830f0616371c6f582a306da2c321dcc3b905b610c631a89348773259458f871314890ab60878a9b24be2442154c235033a0f7418f87270df603d44b24235833a08d45a7863515f108d60ce8235054f278431a89aa846b0aec0ce8235054e0aa42b885b107c617343db86f50f6a3d4c36f86d1076e0fe434a835d0d9d0aa616a8a58854f2a6c2b38c3b16ce0eac522423587ba08d4900852913c108d61ee877b0ae204bc90c8e4d0f6a2de40ba8f530d7208d2132c4eb153508d62098f9316cd06762798265046a067449682ed154508d60ce82db242e08d4132c8d51fd108d646e921b20061ed20d2c0c72251067615d823512020aec0ce81a505520f8c2e184031c2e03ec302809723f607dc21f81150b8e09946b085ab054e15c40138e1701d6146c2e88caf1bb6319c3d98769157e3ea426a42a993da0f2c54a41a58576069411ac3cf095506962b281a5033a240421f81150576146c2e385c107ca08d40fb8e1701f609942018605004e025c2d58431054e376c65787691c150a9e29f85371fce0eba11ac3e50b8217443da8f5317b2097c6318235054d06960ce82bb23f62c842b285d10f661ed48a98fa91ea6302c33e82a9113d06762b282ad0b66173c3d98f4f042a240415d819d0b820f9412f81a518c609cc11ac47d14f5069611a8994833b0aec1568b210cfa16cc2e787b51ea61ecc7d483b90916227c26980eb0852301c0d2819d0cae215c09846578d722c8415d86571271301e7f786b91642104c60389390b2214141e782111b12213c42b43b98f42454c59842ad87ba1c9c67482ad077134a61c688b499d30f743938b21055303ac09982a9204e3762644c57113190ee607583b898173e4c54249018aca2402332c665092d0a9e3da8f5304e637645ec8c0b054e0aa43934c0b8f6a3d4c3d98f4f046a375a32bc3e506fe195c8828bad8c822eb25ecc81f13d10ee615483b885570aac6ec4939903e24e2480c5c71201199633283b492c33224717495d83a634da45ccce917b121ce34b895c907713fc4b0431f89fe22e2187c31f061d18d62d886348c17182c43946b787be1ada2acc55910752c260328d2893fb07344fe4837836620da55bc57106f60f6460542bb96120aec55b82d9169d302e1df872a97c30efc376c5710dd90aee27582ba961313cc15d477b81ea1dea55bc2bb122b13ac2798b7e8d0b1d6c75942bb8d0a0aec48a8ab707b2378a55bc5b30b9e1efc3ad913b06f22652527c2eb156d0aee34282bb122a293a54ad2250b6229e2527c2eb149d245616c8684905f3fa4584468585761a1453a85b30b9e26dc2b887b70dea26dc8038ab88d0b0aec2fb85cf0f663d3c24a8feb181517de2d885b31529125616a8a54877304cc70f8be11bb10aee1dc82bb092a2d3c2d884e50b9d125616c82ba87730aec6bc83b9092a1a1457d82e31fd2250c3f283ab0eb647ec48a85f68d0b16c492c87b30f7e3ea43ad8685105e385224ac9a3092a26f21dcc2bb1af20f5c6f183b9059626b21dcc5b124b21ecc3df8fa90eb61a1416589a707720b5c4d283ab11b917de2fb8bd7165138565eb8af49af335e416c8a251a8226f26f1c3bf0fa315c41bd87d09baf207c4b94d798b6249643d98fa90d0a1efc3ad87b51ea60b646b0881f17ae28726b0c82112e52f4e4d1865d12e50aee15d8b7f1c2a17443da8f531fd22c522a0c54112b50aee15d8b4105aa2b5a342c5c317a630e433e8684857716c42e386eb01d2496433e82ba98170b5456c42bb8f663ea415d8c0a8bff181420144d7847a3e7c42943ab8b86135c1d580d701a2204c30282228757170c26b81670bfe181440983aa8d0b03ac605416787a2059c105458986ce26d22a0c2cd162912562d8882e87573d541d585891ead) (ReplayFast.packedGroup 6 0x7dc5b78167079a194417a837f0d6e265c024897512160a62328cd3f01f60fc42e28c0320e2346c3288011178a31ba0b3cb6f10de34fc07d83f10b8a300c0b34b6f875614c661d82cf0a610e7650a8a3314060e74622486f987621ba527ca390c6a283a437c2cf141d14b6281852c85a743e442982d310de293a55ac2cf11e521be16789e085a70b4c4374a4f859e23724f0cc3b11e51c5e38b90ac90df159427f85d10f6a3d4c15190df13f1214e1e685c507e207dc69f82a720e2300c4f08fd30d6e06b2417cc4513511efe490860d1551162e4178b6e8a630b544fc42a7880a0a9a272cc4511e510162d48d89080a0842127c24f05b20bac55a44d786ce126a127ccef05b2139429884d719fa093c5118a1d06ce491469f9071144e289407581750b5e156c35784e10b921ecc3db858b0dea483226bc4e5019a26ec26b89bc8a631394298824f248a214c3df875b0f9e293a429d20916a2214c5aa453183fa00840668531137e26ec19d87b50e3a2f4a41cc65910dd139627283f30ddb171c54944e58ebe13944b983bf0dda289c2d786de8ddb0efc0d18a1d07aa1bb42d88a248a6315c42ad89be89cb14c42b284e5107114c60d183f30b8e1bac83d86ad1876159429891be911b18d44d148398b9a0cec2d88b5482cf059c5c285c507e2300c8388d1b178a34fc1e890d70ca22e9a07fc0ff1026217c41c47f18b5e1fc20d1c3f118722c8435c81a3111933f67b291c301ae03441114cf585de24f2677c2ef05b2250e49686351285126e357849a99db156c4214c5798ae40f219cc339128533a65798635166132261728b0282d305a4021803d025919460fb81f30ca20ed23e9cf610fa64092631c2950581053604a81d90299130e7b184c2858f3e4c0ac82c698a73f5c2f48f9084f309e46a84c4b83123f52624c3e91a9d1ef646087bc85070e8c6ce41b1801e002c0d84277989209dc14182691d5109de73d82771ca931267678e6104da3a2a460cc4911821aaa624c45508c2118c6774c0b9c5232cc0e08d72806f01b47ec8036980f33fc868844f19e91ef66768cfc801b00343de4bd9812e02440124bad827e40c21a8c25d06a12df602a8d6f0d7e35c22bec1b317590ea60f281e1013615f2111c8670b22163c2018223075203fc4098b7d02912f5e64381e0917b22f442f47cb9ec643b409646fd95960bcc56946cd8f961b321cac3950df9033e0bb836d019d2eb62b0884c898701348dd84c2970313a48fe474798861d1c1824469a26211a2042c43f01092d5e1da82b706b5032e61b80cb04392c362458b5693eb0e044fa4abd8326078255bd0592316310a549c6eb13352a36047802493eb0bd4625499b8b8a0fc47df497587d63c948828bad0dcd05760ae8165004922c617582d9158508c62818557116108be11782310e2924e61e6838d871a029a078c0f1137a03bc4c2486392da06044bb483f87960f244b8482d878a0f2c4ba47a3815e044a3a4c50318911c862da823d1f3a46a2372c89b0f591b8e2da91da8bff140c8d845358dca1b8c898863d105a1af429a92028217170c2ff409f8216027a2d5c5ab086919761e8870d02be215c10840c98cde032432e872123591c3e31886e68daf1a4471946ab9dce3c4c22e8cfe8caf3f1c19790888b5739ac2d5465592f205644e145ab8c7e3f041614589907e0dd435545318b1226da294c2d905aa266a0e3c1c713620b844d041c7824219e40e386e90e1e26aa0e3c1210cf21ba4436414f8356218a090c52905ca0bac4c940cd91d2033409085c700421ee436b913d0f6e1efc38c875b029e15745eb89590b562b5a0a7c65516dd048601080cd0dae04845ec8d3f20e2221468d80131776488a090c5c7004203343dc86d711d204842ae85af2432053a090c7410aba04820a7c741151a1abc1b68bdb0f4646ca066c7690dae23a4010814f038e14c406683f10b8a41c469f924f1806221468d8c530ca324e414c453196f6391c5c041c7829e1b5c47480210b8e15c42bf8ab7227a1ed47a981c702f6363c0d588851a36171469f86510022204c0a28a92838f311458640cd8aba16bc32b83bf019a1bb20a7c1150dae23a40108ab713ea17143288d3f20e203ac0ba8c0706da23a436b855d180e44f43db86f50e321ecc3cd87490b5e07240e3802b0d5e053c298909f0c66114c13c9021157a13ac33f858a980f2ce416a8ad093eb008447486d7156e44f43da8f530aba301c90c90df13e9301e54685cb16192ade5bd857124322a742e2865116a20b545744121951a254c09080ef16f12a8e3578d4c95270fc40fb83cf24460ed43d5c2991b9e225a3a0c17b02f22a3232bc65715251b5e5ec86d70ed200843a08167108615742e387aa82cf41c44148d3f0332215c0b388128f571bac55147418dae2f640fa8d3f079e1da417a837f0d6e02d43e887ab02cd1b5e36b88e90e822adc5498be1877e1b7a55bc8e90e82008436b8ab723ca0e4c36f4ab7956e2e0236bcbd90dae2da61f5837f11691b5e01088e916d244f43da8f5317c247941c986d705422e0a5b4ca9d0eee2da25f0c2a1150508863f1877f04412f66474802117b244f43da8f5323a631145094bd9948e2e342b885b1175324342e64b678526009255fc3cf22e12a2e0bd817915152a8e18f857f1e392a561758ab094f70bac56049e18b8a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41c417f80191a7e040c17f80191a7e041c42e82130a36454c83c85288a5b1ab48df45298426146c8a98d1b05fe00640838105079a0fb40fb85c70afe15946578b9105720ad48268e2b1bb6348c31684f91c3112562e28c3c8827280c31a89f8855f171c4f382af1245084e17f8019249e210c10983cd054e159420985d10f6a3d4c40b852905da1252294cc4513c1104e209921289e70af45e688e0892b15942e887b51ea61c744b78495075a0a8c4fc44959a8223c203ac0750879084e10982ff249e0062109c2130b8e484c703421385fe006442185c70dd6084a209c4eb09fe086661d88fe8427170c1f6907b0ae22582078c0f1228500662b184df092a084c00c804904322da427983dd06fe0bd41e685651c9a05d47ef8413188e336c6e844f38a520c8a10cc37f05ea0f342d7856524121ecc3da8f4f0f2613cc1ee821902ea3dcc209814b188d006600c8213092a0f3426f8563009220fc19183dd0aca14b4726818109562742191c323131520fe109849509be158c02491b50a520f74296c565241239343da91d310c514a68da85af0b1a25b200cc21309be158c024801905b6236200cc0191e9e1ecc90440198ea2006447144f38b5e236430689828427137c24a8563009213cc066855d079a44f43da87931ea63114294837f23a60bd44f58f7303ea16a40a58213197914a62d7855d227a1ecc3cd87b51ea631142968a648427084c5d385fb1ab1125626f85630092125429448018b8e26a462287e30efe20042e6449589e6125226fc0490ac6137c41f852f059e2c9241fc2d514b91c1e0998131011e217a26fc70720be137a1cec5650739208e40e88f289bf1c1c474882309be158a298c531102f20fc36a45318b6648643c48a0d0a6228ba26fc021236a045442880f50aca0f74726817509be228490c897d102e00c2450c8a1006228ca428c3dd10a110462d984109047208c2b1494191ba48644984823904614bc47585cb126d24fe04a8a8c84bf097c5f141e99a3e07a249ec905115e2072477c2a311dd24b648982a314d523a62b1804911d1241e31a898c91d30b3c16a8a4c91bf03344f148cd903a24ca454c7cf0d822a3a44fc5b30a21220e40e8b1490a704d40988065014520be0989183026917de1e485f70dbd2086066898e8f7331144f540f392da3e244c1403187ba16cc7268c2d0b9a016407987b51ea600c2383c5630f72012487c870705b215942b183dd0b66045440288211c9a30b42e6805901e61ed47a988a900633e240184821947220167f584eb23cd1ee602484950ac51c1e24a870705b216cc40e8b168e0f0b642e386eb0b661ee40c591c3032a215c2a88579011e173465c87b51ea6423c32c87068f730f742d98565185a173407a87b51ea620bc2e58b14892b0b6424a458d87961b7a2b1c24f19d114c62b1833883270bd41e881632386064c5eb4339988a13e48c042a992820ce4496424f8552417c127441188221732127c049049e0aa2054c0a90061093e12785b317c214c2127c58d0f7227b412788208f730f440b19251095629da2c6ca7505de241a27ac15d03d512d61dd872a85530aa44d9804914e2172c57942a9809213d425a82a90b1a15944b98049130a19fe2d98ba88b1b0f348da84ab137512d615480cd096a46d42d98571243217343da858d23a61b7c1c991e51c9a3144513458d9876287225ad1b5187627b2154c2a9019a27544dd83238b5e163425a42a986460aa42d9867f0ae204bc3da91d3110623d235bc3930da90c8e15485b3064619fe46f860d13450c8e2b882a90b66171c90c85cd0cfe1ecc7a786b70f720c8c1c98d2a8d6f07d435b8b211b9e3e6a33fc5cb15e90aa64c289070552298212ec25d1fbd13d602485c70dd619fc27a89850ddb16cc5f044f589ea0efc1bd8e470dbe438c5398fef0b5e201227ac3d909e914c653a85b30a6119fe2b289b7157217dc2e6837d0c9a23321cbc2e51411093e2758a7880930e5c838824f009219fc59584c516662eac59486af02ea156c59885b109d617243d9879b235119fe61a86ec872f012433f839710a60124127867f072e26cc59591b51876286a1cbc89f004203344dd89bf24020e5a44fc89f132a0b844d1489f8ebe30ec5048a250ae231142d8822090a723a4597467f809219fc49e89b30ae20a8c579467f8cfe012444f88df09fe214c6b0489f819a0f3444f88530b8e1ee449f892d0822482249fc5c70f72157477a8882913f10142b8894309fe3504441c2a3141119fe024824f136e24fc2b882a315ed14c684c86de8093012429888831a7e03ac9228c3909d616c41678b010cfe2c12441c531178a1e0e8388d3f01f6219c04a81870b8a0fc4601877b90be04d23b4c0ff083a220c2414531809234fc075853100421da44e487f11396271c900867f8cfe227c2ad87828a6301245e2877b0a622f4a61cc2cf160514c68da853097a70b3c4d2477b8092093c3bd4bc580920b6c167892e803716bc505855b09fe006a5b7c2e715fd264e4978635129925d68f58b5e9217210c2d7860c90df183450547ed821243b45fb471787c622d2024c3f100923e0c376443d887a367c3d642d39a7e17141f887ed0cc63d243d64049849e012416946518b8a0fc484887170f590a6601e81348093012416782d51325059e1678970809334fc07d90710b8a) (ReplayFast.packedGroup 6 0x2a600f805102c6171c08291c1239e1bac48a8e2480b30e040c9405181fa01640198051006616344f540598b6603f400f805923822f84507405981fa079c13a856507b20f2c2d981f10b9a42ac72687b500b21c741cf80a9040909d62b285b301fa007c2e687b51ea6470413a40fd80660abc07e83c9111e27da07ec01f00660abc8e082b901f9090e2e68f9f04850ae61e3801f0daa1b7c3f285af0f2216c43ad88a8855f159420841e7822a04120c8c9eb0796014436f418f8b661832082c565020a063c00f90c50cf2485c18f8e1c831f04140c785b30b9a1ed42d991d310450416082818f0b6617343da8f5303ce0644441429382c60f4417a8381190d09d686f8a0e831f079c019818f003e00cc8e08273903a299a121d0df0f71079e37683f303cd06960d28cd114d108a655489ff23d62b620f3c03305b9041e2d781e7020e05b456641078b5e0f64726872b0302041a0f3ca55149a294c1ea84b483231adc382418f8b6224b2083c3bb154d014e17a8c2b00a60572082c3e104e50266172891880a707ec26a4033a49e34fc2e38293176a007c019805310e217141f69087020a05740838191034608a404c86b5007e45745f281e72152042437588cf0735041e149803310e2007c082815d0b8e2ed42e283ed210e041c45b873106560c9434e82ae820f2eac00f405383aa41c2019c293003e171c01983d1248a34fc3758528806734fc083801f020a057413a85c705262ed4121818f07da08540fb86eb067a0ae43d880332122196428d8191087e159402940338526171c19e801f0dd62ed4121818f036623543a185c70dd6210c45b85531f22341c2e18f37114200cc73c4275803e090c13a8d3e87372b3c1cd8ad484eb041408384f4831f0bd40c783811856160c0f5810502b9090e00f8bab0b8e0a4c5da801f1a7e041c082815d0b8a0fb45e4824306560c9434e8275055f2f3c35e42759a7e13cc2e38bb50b8a0fb45e485510af21ad429d8f5b1f4e0a0430f82ae8487171c1498bb50b8a0fb412188b710fa171c1498243108616bc00f8d3f09e617141f68bc90aa21bac13a85110f7d090e00f85c705262ed411486b104861a0419e42af855e174442d87b51ea618b2188c3210621014e6838db91b0239e442880528453062c11441e782ca079c04c8bbd065502662bc809903cd0aee144828719fd0ad6170892085270fb4139cf83003d084e02a8d8d0a4e3822100c25b10e903f62fb8a6680a316c4535401f8426014401080cd003e16bc90487b51ea603f440082e523d226aa07ec051019a084c00f92090f6a3d4c07e87b31e9e1d448a989d11fd2269a07ec98b1fd2260a00fc0cd004220844f189af0b66007a028c56500a203f42e3887a81fb15940288e251c5e03f423e86991c7103f617f8019097604cc0758051197238bc41d82130b8e03f47f7857e81fb0e3c15d8df7050e42ac61683db159902ee14980fd0926034c05d41cb97b204cc09a810110bd0726329887d0be619d429c40518aca0142079cfa117ca19142a540518b8e01448a986ea80a312ec028875f0b8e15fc10980f30f6a3d4c0e481cb040217a44708be5026508068418e2704fe0a2c6e48731195d072e6ed89c118ce099c8798dc88393334c209878912dd03ce90487910b99014625d821305fe00642e3875f0dd6454c34185310976171c37591530cfe106c07986490c2e184c30884bf017a072423e89d921d204ac6fe8ddb1b9238a470580511a91072617f8019097645a41ae868322a60f343af83ef0266161447083af15561ab4885814b0d9a1c741008413073a13ac42240f38cfe106c10984bb0ebe0bfc00c85c70dd645a48a986830bd617b41ae83ef01e60ebc555893d01d60ad40e4807b02563ca47ff84130ff630b41c983db039626620e4cb870a76121a079c67f042612ec3af82ff0032171c375916922a60d741e685c107de1b6c48f8585012e024405f80f301fa198c5c840f38122025c03d81311fea20fc05e84730a0a153c0ba80f30b6639342e6839307b61ed43db871d0e3208140e4897681e71fec13980f30cb613ac1ce40f38e3e1c9438c87e5039203ca3fdc91b08251616099813501fa040433180d9017e2e42298c6590b0a14c471389c105162f94657467f85fe00642e386eb0d0612ec8a9875f0b820fbc109887d11b20ebc48f87fb082619fc48d493d82662f94161491f857a0adc5f381328ff73ffc39887fa8a63104c48d85b30b9a1ed47a98530923730ec4c048d987de1b6c35888d88d071a0c35a83ae908f407463b483b87c2205225dc2ff0032211c1f784bb1fde205448d883b071e247c6fb48478aca084c2e386eb22a6211c176893d05c2250246dc2eb05c224ca423c213203617443d987b51e9e3d4c42385b311b6258410d83db188a2a9a4b0c0ef08222aba48fc91f050e0a2465c847d1c71247e80d8e24920f241c4c148db91b6247c7f68902908f3114526481b908e206a4a1cedb0f69248e7e290be91d3113478348d9852a2aaa41dc83b1c49235660f8b989143104c66983cb23da0812431c03f1cbd217661f8c1a90a32354683483f96ce317240bcdaf0a4e3bf23f7c27f1c3518b611e8ad48b8713e478e452987da07dc2e180e8842714a4109851b0975170e83d82b90d060be2294c529019a4804109851b0b8e1fba294c5c70dd6)) (q (ReplayFast.packedGroup 6 0x2e020f0c02111bd069e1e782a6832315444604171a402071a083c3cf0809006617f8018819b06cc066410588561e6207ad21d1c7d006e2b280f5003616cc083810502e2495a082c107003616cc07a8033125e069c36f87b30f6a0e4c7a78f530fb60b7207ac0f5020a041c2b28325236a0f3c7c984ab0fbe2164556410581ea0c948da83cf020e00cc2558b0081eb006c08380f51ff2006c2d981070aca093c92b40f58b6600cc2c68a0a8037006c083803314c60c940c883cf03c2241427f8565020a03d20f0c325020e006c0c883cf236a03d20c8c01b0322041e157801b020e00cc0f081e90d5213fc48585790aca3c620f4c2e1120507860f085650545041692b85a90b0e041410741e1820e006c01981e1121e0c7c4a441e18066041c2b2832503c2006c0f485b3067107a61e789090672161c25591a51222052c73341e18aca006c01981e9079234ac0f041e983d213ec1318107003600cc0f585b324ae21ba0f5c4fb04c623ba0f4c107003600cc0f481eb078e34ac48484e7122507ae01988f709ce23fa0f4c8fb121e25241e3815904c9078619d8a80833b07a40f541078aca00cc19281e10d52006c08391b5079e19e41a68f930fbe1f8437a87c305c20d6c2d9866d0552067479a857915bd0d6e2558a58869b00cc00d8b83069a16cc379434d85c22942154c64b09f21b1c285869a820f006c019834d1f261f8c3bf88c9003600cc0f08325069a0d6c7c987e30df21f7c3a283e5072e0cec04d857922d641640ac80bd0552471420a8a59090e041c25f43979f261f7c37a87950c9621241ba89e90672161c28a434d88220b4a182c1331a3e04d2132c5b3128617320f0c2650b6606740f0426583c2006c0ce85af072d078619281e1236a099418282e115d10c161928033069a0c948da8305117e0b84568434d8b6646d462283390fb21f7c5b1879b0f2a026c7b98c3702962d6c91183831579099619281e1236a006c019826483c300cc00d834d03c216cc1cd86710b990e6e00d8033069a07842d9839b24ae13ac524439b803600cc1a681e10b66171c1708399a01e01720f0c35b03c20e5e1708a5c86b70b844f4434d869a16cc1ad87e70b990d6e1e486d50fc61dfc1198a2c869b27bc54385af242a0cf62758a8486773fe44f943258066171c35486eb1c950c7e2d983c10dbd0c161b187d284cb2a0c54e85af0aca099492b42dd9f262c0a169c63515090ae64578f5c85533e4c80b851884eb13ac581427385de23ca12cd2550b9d093e2758a1484530fac1ad42058c8642fa101c4ff0409079e6da8f1b0a3e3c0a00dc5c70036079c5d5924504060b4c12c884320e205d469f80eb07e217140fb8033175e08a41e79223076a44fc1a688188453093c11442598b8e080c00d9071030e34fc409816107e21714601885724462a4a127c04904b2093c16b8540849f154c2d7824e84b3154c2d78259169e1fac57d42598aa616bc024824f89da495a114c5530b5e09cc15490fd049e0b2c49b42038b8e006c0f3907102ea4914019924f1086154c3548203063e1c5c0eb8f188407171c5da86ad04b21e7c3db920883cf41c40c383f10b8a300c92281f7031a16a441a8ba3080e168c7cc86a1176904160a591a48037079c00d8105040623b413a4203820a079c17783bd0452080c38f871d0e8a1d5c1b883f507320c12114c0330525041600d84c50066041451481e711f21594114410583ce0bbc17288f28037079c00d81051085006e0f385650036210a149c2eb123909d601984c5128e25d457f4229947221ac3db86f5104a08a20f3d24f00923fe4922924f03921e0c0f38a171492144c52342738b5e2564127895a83cf072483881751a7e03ac0248bab0aa609cc12781e7146509ce5d581e71461093e2a984e1091617243d98fa90f3613645e58258840b13ac4a6401b840a16bc01985c90f6a3d4c27292570035090e1b19024840b13fc90541e182b207820f3c363154507862a98c2e83970bcc1b18746839316bc3fb419585b20e5a0c9c1b123ea3ee407341818176072a0b8c4ff09d624da083c611039103d62558a6881531f34622405981761c1c080885f23460092019c2ff0066137c2d78049049e007c05480f5020e05c413983d70596437402c81e682e3417c00f4107903a27aa07ac2ff0066137c2ad810701ea0bfc019824f07ba02a426f85af003e173472687b503023d4c0b88163239e016411e858a82e305c41658a4e82e308f4507410785fe00cc26f851b19da0bfc019824f09be03d42d790d30be2233207ac2ff0066137c2ad80f505fe007c019824f07ba137c2d7851b0b8e173472687b502ea1e4c2ff810681eb0bfc01984df01ea146c67640f585fe007c1c28033049e0f7405484df0b5e30b48698e4d01ea208c0c0816303c20a4c4aa40a985fe00cc26f8049015215940fe85af048502a617f8033049e0f7426f85af0aca30b407a80a9113e220a054c2ff0066137c28d856524121ed438e824f07ba39340ba80a9003e171c45d8107870a0ea2054c2ff006602a426f4105921a4822054c51b19da243419d40518cd200040b84033803e0144082805902c6473c05483f3032600cc2e386eb0cf239040ca856514da39741758106832b06542bc86590d2a38e20f3d0bd21c507860f581e10aa244d20c9c565113e02a207ec66f1c81) (ReplayFast.packedGroup 6 0xa862ba85bb23390a5e07d807507e206644cb8bd90ed10a4e14a82c4820b13a408241238246347213ac5b50a061554215852a84cb122c3d3924a84c7169c3864259969e459c54d421d8b4a40e20d3c2e5034d07260388d9e834f00640d38371043a09645258f8503921f94550875b201509660d3821d04b2459c16c8a7a84b309647c283710fca1d6c805826484b30bac50242339b321fd402a42218136196210ec1a7043a08c400c82eb140d08760d38231034e08748be84d7141908762fc8e050fbe155c37a882513d1080e1ec90e28393493c54941a7834e0bac56441a780322c1c35485571c4238b434c86910d2e15ec71a8e43245238f2024c021108647dc02491f083431b6c14b8c4c8323350c2a68ed30d863d020c7c19711a505c635f805481ff1ef40c880ff0d56116477740ff88ca440202ecb2d23222cda019c0330b4e00848e58842806700cc00c89510042210c43b895706be257a010c05d01fe470401040ff80ba47444fa803301fd017602e916502c605c4177829282e32dbc4a3416382c6459402e416382c60bbc054416381520b9c0b141678b6e07c43a44163878a155c36a87df0dea209455440a981520b94175891881530ad4499405d8032058c05483cf13a6017400c81670d5219e45918e8104760b9c495416780320f14559855710aa1b52054c01f00321bac63d82e51275007e375801e804302a48b280210152059c8e88cf51655059e054916502ce0bbc0b380a923a200845b74167815247440108947059624ba097c6d50aae405c7b940a9803202a4076894481ff006407f895e8153008405483f1025e3e0c0b3412f815234fc09790c518ae470a097c019015200845d58b5d16e6126c5b040ed8032317a054c0a9004203b445f812e82cf00640b1cb0705ce2542076c1f501da0f440b182f5197a0e045d385fb1ab2470a097c01916320b344af40ff8032135c4ab40ed80320b5c4a840a98032317c48b816d12ad01261d088c28043146c0108049003203b40108bab167a1abc1b1855701522bf2076c02105b600645d589570d5e0d8c066d1d51f250126838818707e234fc2d385bf03ea22cc05b85a30d4220642844033803221a2010c2d10042459487c4021803200845a38a7d03e216dc2818f9300921f643a7814b1b1216a45868b528043006401080331f26155c3ef86f5104a297a019c01918f61bac076803280bb16a46c4814b0093140c2ab91a480673e4c3ec87df1e9e1bd410e88bf00322b4c2ab8824804300647c985570fbe1bd4412892a803f006463d895e80370e8420140198066006400f805d0036493c0c7401b803e008400d8ded034e01241ec84311911017602482ef003e0a4a024c01f00422d7c31a8afe8033007c2b182d9003e158c02480210036006453f89c30ae220145af403187de1ae45ab8b20803f159c02e801f0062033428b876a819b006c01089a90c6a275a02ec01b0042171c150884300ba0d7c43b89a705c6238a02ecf930fc61dfc00d802111ca21ac4eb4031803600842e38ff912f20a84018897f06e22ed435c8dd312ed00c602e8978804300cc01880cd0042493c00d81a701fe0cf42e5827481ff00c400d801f019a069c01991b524361ed47a98c4504650336018801f004246d4927801b019a03fc2758f8f068103fe27588ed12f903360b880310042493c07f403182ce00cc01881a1039203340978203044208ce6a08a0a844318d43898a2c8393006c0d3c033134a18d44e441a1806600c44c9418f85a6298a0b3c03102ce00cc0c782ed1549063e0c782d282cf00cc10182b9125d04be69f85a9034241c2018c12f064600c2097c031025e006c1508843034e0b7400d8f850fc61c4c3bf8f4d135900c60978031019a0a8442181071f1e482c0b8412f825e00c427f80ff84b216cc18f40318036237431a88ea804300840d980cd00320c948da80ff0092158c01889ef0a5e28b2018c1150ae2059c54288950061059e297826281ff0ce40b38021019a0c948da833b20e234fc0e4819b0ae20ddc3d28f930d5a1f7c3f187ad0dea1dfc62986cf046603fc3258a3e839329240e4857104423e4a19dc3390042033419291b506760d063bb89f6867713ac0b843399f1e00820b3c325004203348da83410aba16bc2e3816707310c96010832500920c8c1928021009203341508843020e3e3c55a88f4864b0c942b180210366006416d89090b9624ba192c021025f04bc191c4ff02e104be2b88f930fc61dfc0978233122505c62fe8f9282cf21547c940218042006c01985c702ce069c2bf86a90aca38b20b3c01b004201247fc81668043006c18f832307ba0c940b88ff90042059c8da921301e21c9a192c01b006614bc4e44323803622344de431f8036241a0b8c01b02e20a8416789ae85bb235c418897c858f019c0d442af9b7e09c4651416782ce25ca154c1530ca90a9e2f490be854747cc26d41e1989e142202ec5f912d9007e00d80cd004201742d982a303c2007c3d089ca8547033400d801f0546006c00f805d0b66033491283b7095620b2151c2a1138d017600d805d019a0084191898e80bb493c00d80cd054600843f8805d0f4207820b8c2a1137d017600d80cd02e200843f8805c85470064024898684cb0bac52e426385aa2942029c38100a5093e1e182c683d70f9c86d41e98b6a))) (q (q (ReplayFast.packedGroup 6 0x12c4da89b90ad20d9c11e864b22b5012e8fd808b030e07a4838817501d2459c11b804b144228742b5864b06ca4932025c5bf22ce0fc48fd8d3f01f6042c838819b10f2300c2d383ab10ae22441c5820d0296012c01e883900b908de1de910283d303a48b381e9021a15d42d285a7038e30ec5128a2309c619ac3fc41e981d2459c4df837b077e31f45604187811603a48b38187137a1564151823d16621f7c3a58795185228920c3c08b20e205d40f4867d030d07a6045907102ea34fc07585bf07e2300c2da851b01d2459c0f4823704ea169410e8297152248bc24491cf05f2135c50e42f9877e07bc3a4427581d616d40e3827524960da42ac823d165e1f7c3a587951852288a13ac1750b6a1e143c3871d1ea61e7c6198bdb0d5a1eb4898889b04ea47a451142758b7e07dc2d3830121c108de69f80eb01d2459c139823683d309d48f981e8846f08dc5a442738b02087211bd24b061e1e120c3c7ad0d5a1c82045d16701162d0c8fd8b450b6a061c2d285a71682287c24581ef07961d220c3c08b0b7e0fa4201819923f6459c5a28b4308d214243eb80fb01d207dc2d181871682125c32f8272830f0fa43eb85bf080647ec10e82970b01022e8389167011641ec3e085df0a7e31d2045c18722ce2cd407489b70b7e0fc45a18c0306da15b404585d50cba287c8df87730d5e192c5a28575167d022e8b380e9136e15b410e8b410cd6138c0454187a2ce2cd459580e922ce08dc4db40e9a2ce266c374818701d249148be85bf061620f417c836886172cfc26b8b3685f30a8c24c830d04e719ac28182730fb21b42139c5b509c6122c638874e830f03a483881871a7e03ec49f9245002a45f48b385bf16aa2d2c41e857b1f6e47e45a88b45082a138c17c40e9a0e2061c69f80fb127e491400a830b01d21dec13942a39686135c59d4273a2ce085412c842b16a103a6185907102ea34fc075924522ce085413991ff01d209645a8867d09d216d4151827484e7459c838924500ea45f43748e0909d209cc5a143699672135c5a0430d87e225a47eb87ad1e9222dc339430ba2ce4914278866b082e45f44cd86e905f22d145a185690a06122c3b342f98cd647a43f0877d232a09ce59d84d716a909460a981c6832b2ecc1ca87c8819b0e6418589eb03ee0fc40ca8dc30dd205cc851859b0c7a198c0668a0b23920fec1e68971141a430465d83b505f20ff44fc856d14120c3429f82511d4903361cc830b13d6065485186ad078a09cc06684c5176625c2066ca1704e60e640ca90a30d5a0332139c30b13d60e641bb836312e245f45064195941e09cc18589eb0732283c8b3819486170c2c4b8839906d207c42de86e9141e0f74508857b107a284c33c91e90cd61f643f0877d142a16e427184a71e290f761b483990dd2283c3258569047a1f7c37a86cf06f227e20cec12b03390da61cc85bd1aba284c33c886c86173d9c507830b0683284432583990dd216f46ae8a130cf219ac32c8f3e86170c2c2b68f67141e0e643748e2e86173d9c507839921461ab43748575142e16dc0bc8bdb0f3a3d4c36a839307322e840b686ad038a2832159c6a70fbd08966fa8fad1bdd08462f48c6a835f19b43358af8833f19ac3368a68820f2f7c5c981b517e1000600280010cd20aca081c3dd05c20d02009c19f0026131408381c723f62e940d784db06820da4081856d0c9a40120d7c3e3002613148fd83ab1a51067e0098ba5020e138433c8b8f1c3902d60fa8b85016a0c2a0afc03d0076488a009c3e30026210c010819f02be41c44428c5482bf067c1f183cf0e2e057c10885050b1e300a0afc225008606bc0af8bbe835f06bc112c19f0026210c0108d890bb616a45dd41af8026210c0108043207e41c20cfd0711a7e004c42180210332067c41981c7174a08949119061035d12d66f88cb3037e35ca0d7c57f035e0dfc2804225833e004c4218021033220cc0e38ba5079e140427f8b84820719ac25a40138a1634fc009810301ae034440987ab0449004e1f183cf041608442c78c3d080603ec00981611a35142e1f183cf0a16082c108858f1ebe30f420182990305142e06b80d10fa114161058211039e15ba280c57f0afa1fca112c3e3079e07d411283e3079e163c4a78d8889ff02d43ae44fb87360b941d4430389560c0c18f44f990e6229c34886991e7513d616a833c829b074c0a644f38cda0f0a08bc47b022d08061f386bb040113b635690a28033006437e44eb803222c20e3c019038d139e00c923089cb00644c844e180322c8a26fc0191361136e00c895689ab006457e44bb8032140225ac01912cd12ae00c8b76893700645c5443180322a62209c0191511104600c8b06880b00644e643f580322d821f6c01913bd0f7600c893a87af006458743d5803229ba1e3c019164d0f0e00c8b18878300644d043bb80322bc21dbc01915950ebe00c8ac287530064559439f8032297a1cec01915a50e6e00c8adc8733006450c4397803228ea1afc01914850d6e00c8a06869b00645754341803224aa19ec01915c90cee00c8aee867300645b5432580322e22191c01912c50c7e00c8b6485c700645a642dd80322c7216dd0f71eb50b5e41b8d6885a7446c24142d19c721a6471242cd997206d46bb42cb99721ff471742c58b4e3d9401942b98d523bca15ac6b517a1) (ReplayFast.packedGroup 6 0x53c4f980fd148245f418386d522be090a0a7c0fd14820d5451a835f06ea0c1c3a887290b7a3d4c0a7816d239246745158ffd1479053e1aa8a3506be085407e8a4106ea0c1c374814e86eb0d5451a835f0dd240a41aa8a3506be0dce37483fa8683147c70940fd86aa28d41af80fd046e0c1a07ec35f01fa15dc4bd855106e627cc1aa8a3507b605dc276819586da065436540fd86be16ec1aa8a350dd246741a0867901fa28f21b9c35f06aa28d46e190a30a7e3eda0b6c57702da29021aac2e523990c1e1aa830716d90d561aa8b75095645945178e0316150d563cb84aa869f0f8c2df81f70b4a1ba465d8534860f0b9458542b58d323cfa159c1fd138a0e9a151c2a30b820d1c03988b9056a41f2151cfaf20fe0acc24282a3060d0ce63a88430860f0d1c0398c5b069e46f402a82f109361abc25542f187de469a159c34703a648fc5f581ab249e0272151d07f068e10fc4ae8104853b114426a425d81da040a12ac2f507be0972127c37d18f90916838806d1a7d08ee1cf8bc7067502e605c83b4844b0fbc3408c6283bb3d3c3aa88ac829b023c0a64105872a0ec41d583dd19ed032e3748059814e0f841ff83a3020a016440a916701ea08942ef85770af6077c2d58133026a03ac89082550cb24304065414994a205644f440cb918a3ffc52b8acf01962b8a02ccd5d00b2177c2cb81d703ba052210bc2a30e822dea082c3e101d203d610b810522ce03d48a991650dd21ae42de8ecd014e35741a4834b0cf2071c11d824f09fe09146de81791409093e52c8a4d09ea27a211dc6e9047643b440d8fb708fa1fa2122c67902a239046f28d7709fe099c8a88dd4842f04148a986e90b7a357433c8b831c8106762bd8f75013606740994105820a029c08280f507c23eac35c915306923b3426d823b21da206c32c847d0a0215f46994105848a454c127838307ee085c082424f81ea1ae41f088b5048a1ab48a9824f05660d6c1db83a907760a7455b424f85660d6c12783b685670b84066841105663e12122d153048a04b4208424587c20d7445a80f506ea0d6c7c287df0f2a1ae462183ba847721748a7840c842f07f426d85011f1e141207ad15301ea085c1c1835d214609141e08405049e08ec26f4245a2a603d41ae82170ee607f45db864d106d085e8518216844b09147b1803f0269085e10b8abf0415085e07a838306ba454c1fb8105820a082e1ad82e1019904168da81c7020a10441d483c518f90416082812d85c20eda082c3c905c20d3419d8b9509c6122c3ef87590e8a02f4105814b053a0c1a07ac3e7116a029c07a80cd0dd20b841ad40f5814e03d437483c705c20cea07ac0a70dd2454c09680f5075219341ba822481eb454c07a903507ce0e8c1aa81eb116a0fcc15281151f1203243ef877505c2136c1a68197189631a437383bb1f5e06042c78599067a196427384c30abe10ac0828e6d05e234d20b4c39f05c20f52096c0a70dd203d481a83a522de03ac1f383a30bde454c20983390b7210441aa81751f121f647a7821681eb029c1f388b522a640d41d1835306aa0af43e580f501761ba4096816909b614041b9850585c210421b9c3731b8235a411d81510199140617084de825b31a4625893f025903d637480f489ff19b43358aac89eb032452d40f587ce22d427a915307ce40d41d18353057a1f2c2708679081e0d5427f876d0cb211f407a44ff8f96138420784ff1d9e09fc73044ff89fe09ec00144ff832e0df40e344f587520d6c701834c89b70ea41e0835b1a2e0eda154c2a902aa28a2266c1c31bd1031e06280c70199007e224801e894f19b41d444a198221cea224c187249e112426a445185c20eba224d24f05c20b3c1d74285a3d21f843be866b09c6465424587e30df207bc7a3850d0e1109e682082791dae1a4c7684279a08209e43468ece84f31a24820426d84da324c6af826b1aa909b613c8c9104da323a13cc28504f10ff633084c087bb0ec42258d0487630e541d58461089233e21d5c46508c623a21ccc63106a50e5660390d108ce114477f438d88e60ac21b4cd951c5606f46f943678b2243c2187c37b10fd0c3619682f5071d0c2e086842486030fac38742f99b2632cc0da8d7285ab30ec4ff42b99d763b0c2508d3085471d040bb8a9c80df0ec40378484852f139c82942598cb2096213ac593099909ce2a491ca84cb1694665919c84b31bac2738e38847b1b8c61142378dd23fba106c3d12296098c69f8d1f20e1081e27d82eb05c20f0a0d7c0470269061e16a82cf075105860b0808b030e017416a8ad4830f058416c805c82c313d492782e2823700542df85a71b9605844098f5681d320541c6408ba2ce1ba4045899b23f624e46ab408b8dd2459c8f181e880bb022c025805d23fe19e48b381af01d2071c0098dc30236081c0c38b50840f138c7964187a14615b429f8f368237459c10a8a2504b22bec0a982068117459c02e91ff009606bc07481c70a36046c0c3808b1661061e8b3805d23fe012c0d780e9038e046c2cd80eb002616d4281851b030e05cc0f4867d07f609940f78a1a83d305cc85890a2830f2cbc045c17321460fec858405d8dd2012e0c3808b01d207a40259167169609cc5a88417137e15ac83881750b7e0fc46018581046e289c2d3865d0de20ae2025c08b030e07a4074916723f6)) (q (ReplayFast.packedGroup 6 0xa5c218c5010781101601b8132856b1a5c15a43f58742429a1f6c14717f90b5e00382d687b30e740bb839e83cf079c40b85210a3a36b21e7cde91bd6111c65343bd88b632a21cdc65903290e5e32c8104870b008442143799c36117c6fd435b85da0b9c1778aa886831dbc21742fd8f1a1172174c00b084907766ff81dd1c4d09661588e6b026508be37d822f05b22be2117d24f14d20f6487183791559086e6f98cb5037236520eccd0d1e46111c78741d382a604ba0abc811191a200a055d12503fe22247d240098b6e0f640f883bf21be04bc0b385030aae1f643f181571c9e3d3c11786f90e7e086c32d80ab0012127438541a78c7e10ea0b6c3cb079203320afcbf922c2413a0a6c577034d038e0a680e30dd2077c2ef80e2829b05340af81df03b20e546b88e27072a143c71a923d1bfd056691d8e2c829b074c838809b02b2053407181df0b7a4674072816c82bf038c0e981df0cb2026c23a83672256210c11990a91c5a0d046cb415982be056407181df183a16942ec85bd01c5057e0af81590cb1057e0af815903be0ac40ca415f82b2038c0e981df02bd06560ca8e0d1c4e10c46ff423b8476114c22d8e18847737f42028dfa83bb0fb470d4195832a112c22d8df8832b382c2208dfc82b3026c0ee8843029a038c0ef85bd02b206548ce823b04b20a16175892484b30f641ae8666847746740f8895912b6207c3ec848b0dc5056607181df0b7a46740a6815905de09620eec14d01c60d740ee823b02b30bbc0ac423b854208ec12ccf3904b105fe0bf87da84b30bb456b423b877a3da480541dd81c6026c15081dd0476249449089270b720a1211dc1dd0136038c150835d05d625644ad848b09c61d4c335864d248240120eec09b029a065647882eb11f1057e2dd8367181a09ca0acc2ed13fd053607182c503b2169c10783a30faa077c06883670299038e0e980e307020e0c0af809b032a040c0ac82e907e9056607183810706057c04d803303ba0e5c0ac8231108505661c08383013600cc1cb81df03b22e5c35c90e902b22df20eec15f0136074c0718381070606541748102832b040c1db839b20e20e7c0ee823a82bf038c1c1825881c7077c07180ed0206026c0af838521da1aa41ba84591e6227640ca41f59d26099c73641959cee099c75241639d22099c734415f81da040c04d825881c7038c1ae839b1ba60e72071c19501c60d6c08187130751038e1c283b703a6077c0ec81f5079e488c0af81631b12210c2d4854923c2038c17e80b1233d06561c281df0136025421f835b236a10841a686a9032a1164779443f870a0edc00c835d1ee1021e21f808688bb10fc25d4419887e1062217c43f085d10b621f842c80471174011445f88be008a22dc45b00451186274802288b315a4011445789fa008a22ac4590045114e22b802288a3118c011444f8aaa008a226c4530045112e2278022888f113401144458896008a221c4470045110622280228863110c011442b8882008a20bc4670045104e2328022880b118401143758c9e008a19ec33d06e90afe7e282be84ab0dfc12a42738aee09ca1ccc3eb073108d623b8fe282b706cc11a411b82b6046a0d3c3f3034d07460e88bac8097012c224416385fe058a1ffc1150589022e045844880bb0174224436f87ce2d5a1b2c36f06ca2b121fbc2b1241e03fa1f6c45500450f8617584fa823f32c470d811f1a9508ce119914687bb19942d1407f80fe008a0b6c67902da067c693430b8bc20c2a03bc64700ee16ec7d943c79b8e09f467043b18046192c71c43ad80ce2fbc3ee81a887570ee416143a7801e005c05143958c96008a1baced10d223b02171c32305c502de05b813086d7191c31d824286bf007400b811281ff03fc243802285530aa4175883686ab008c32c80fe869f13c4011433d8d321a3c76243398c9a0df476a43238d32279218fc4a317850c3e18183079c3a1a6471843038d2a1a5c70d42e38dae386a15fcfaf217e0afa154c1b30551045e08b842701b604d216ecbc9071d0ace159837d06f20dac4e742b3861e3082040c0810045041624281050045097e15c8d2d093e34ba121c483118a008a0cac417004505862b6819481fb15cc011c35504860dd407e83ad05660f340b0825f0b7e008c0e3919d0b0247ec1a7425f84be0ace1ba80fd0486008c15942978f2e071a12fc1610dd2097c0b083fb052e01640f4429782c216ec6ae867906be390212fc25f06ea03f412183a702960f340b08297060e0bd41bf8c4721450a5e1ba80fd00460a5c47389dd18ca474c394429786ea03f412183ac84bf090c011837501fa0eb44c4424386ea2ec407e40c5818a1dc20b0c02307da0e54191816108620eac183825f0e52090c7f6425f86ea03f47a98f8905b9008e12f91c9004640a212fc2970047008c37482dd02c20b9c081402387620c1c1ba80fd07961ba421882dd07b619b47c48bc10fb21f7c7a787450672126c011838523820b8c12f833c80470c1c1ba80fd03de0c7c18182f300450ec637483ab86ea03f416e8713064603d416782e286eb0dd416e82e106790e56176833c86eb45941aac35523b22c421afc66b0cda2c6a192c6690d0e30c2121c5b9064905b60d284d31221053e6d386991b4903f61aa8a3506be03f47c58a2a81fb03f4520814f0ab225ea0a7c35f078a) (ReplayFast.packedGroup 6 0x3b40818019020227647c0813280930f3419640198132040400c80b5009206ac1f6865902ea11f423a85c10a8a1ab40a882e107aa137c03383d682a302641cf83c1073a019e1ed81608093081c00c865908fa11ec23a8c6d020202d4879809907ca054429c873310fa151c45b84e50dce019c0244151813213840e381511d4639d46db826707b105462b681c68203081c076810301ea03260c3829c816b03b411081028033054400c8187075d00660a881a3035e03b408183ef03a60b0c16083a9020219b419d81cb0dd603d41ce80190c6e1a0c71f86af0775006604c839f073a0f6c1e4828f03e2194c7ed86150c2e07b41a68fe901921f641058715003202d488541ed81da19b408191b5097e490c10541d382a203b40d78649020619f4253833b03961db437590110c0e18541d481d3069a46d410584a11a263ac47bc8efa83a73fa42718c10839739040d7c6110422210411241a398da0544253820707ca068c1fc83cd1f5a3b620d1c0ed02060ea41f283f9079a0edc1b182cf073a03d41d7418f92d202320c6c99d026905460a88ca504ce328c30b901102bf32d43488cac82a309f41388dbf0c2e40446f086911bb104e666182711ca9046e02081ae822f19e42708e3c82170bf421640dd81b619ec41740d58c3631fa047c1fb03f20092019c35b015100867f78197006615dc06e80210dd60f7c085808f01ea0354831410b806615dc12e40dd87061baa010c0330aee1964010818f1f82139c0ec40cf88ae11846134033972e065c7e086b906ae0e0c13986ea80431b04354401b8042244406e894b050a256400d88fd020647240e383cb0066033c4a940dd81ba25641b880210406244206ec10301ba459447e40dd820603744a983c50daa1f7c3ca8c43046e04e206ec10305e60d8c8b28f7111f9008608b895323f604e4010894b0216071c081828512b2004c47e83770ac2037208bc0211296042c0e3836105e60a144ac801311fa05448c440218216071c081828512b2004c47e83cb006600844a9410b926a040c1f891f1070a23f48be895310860b944ac91c90396252a004c103001204e40858933022e237416280cd077e1b547fc87e5125e1d6c36087cf1261045e0858933001204e41df837b0daa1f943ad8e4704724844498892f03462412085c0090272042c4828103022e08dc498411782064594066816d019e23748e48409125d042e081801323f613140b6893111ba00861b684ed176500260048933004224bc08191652392033446e816d03a5002608183f3021624147a888dd058a0024066410b821624bc08b83bf0206083406681d311b9045e081917d09ae24c2085c0210206045c162855911b9008608588dd0042045e11880cc82170ddc2b0810322ca428c29680cc81bb14b485140c7818e2c7c0618a4481af140c227823c81ab0e8c1a840d1826a035c09981e31b9601c408b40b980e2090a033c557109901266d790110c221a5c6db403386e6040a00fc0b907b9006e8b281028023007c0088013003601248628032809300442d48049041e09348a580d50b590126008801b00ce16fc2d4801307420e9411383d11806100c02480dd080e1bdc7e9819b118e12c41c382bf04860acc7d68df480930f4400887c5074216fc201813f1d92089c1d2801b00ce16a400984bd23f60a841c382b30925006e06d81ed031a473c09a83a10cf600f45f640118022007c2df85a70092046c3ea820f01ae0344433801a803f03b400f81028023004404cc44904b90046106801306b6004c008829906ca042c04c8920821702f4009827d050e1272008c36500f60a6400980d71ec6007c2d386f7070e004406b86f7249e057c06885a70b7e071c1d0820902162a445ee84ff09690046008820e803f493c00f43658532071c266924f06ca007e275801e86cb3d8c06b924f0026169c37b84c7070e329c0af8365110d133608180670cf2485c6594299899a0a640e380130cf2485c1c8815b1be11336009835a853311243ea85a70b7e3d5c07d914b07420a645f644c79612089c26389fd041d130e1c88454897b12fc25e849113b62e8c491824280cf130c03385e517fe1f52261c5bf098e100c03283a11801007e009801e85930bac16444b7896e22f2016c02d04fa021a220c4c308823c342158f1e8883114c2208f0089873bdc76f84451dd112ee2f4865688871a2c70f422f995a110c70441f5845e2c4a0b1c163085607d20bbca9702ee2dc2255c57b245a120208bc481020a185408b44a3a2ca12ac2518b1689570b9454a44a3a2ca259202ec2d900b912761c89044861b0c341c8449b9952114c6584455893a126c22a845319c5127675b8ce108be3b02249cca7092637aa24dccdd08263ae2249c4551bcd122e22a8dfe890f36c422a8daa890b169c32e44839ad61334705446795b627fc55b8ac688cb305460480230779118e6d08ca104d6368a22cc6590875112e78f84551a1110fe229845f1a01094e2dd8fa104a644aa05cc0b90b450c7e6e39207007233aa15cc8851a36039a12fc2b9063e097a097c12f17190de64d481d3162d05561bc8cac82a7054c0aa89ee877b32c41de8cae84030804089423ba242307409a41dd8476077221dc43b087e37fc2158e0c887f114c2228df8887b124c417407580ea137421e443b9c1237ec2208e1a852f)))) (q (q (q (ReplayFast.packedGroup 6 0x6561c88875071d03f653d8b44816307c489040a78cb2029c07e80fe814f065405880a71aca3c4c89b8252814f03fc05881f50256099405341f59ace114c6b140a7814e07d2058c659032a02c412c825d0cb2065431f822f06a225a45fa40b18cb202c411a42538d1e3c5a11ac0eb026508be075813301fb0edc07e816080470ef4011845f082e37f20f2c395190107862c484c283bb38c470e84451c1d07360ea85a30a6e051c0ccc39f10260b1a07cc62701f200f40c8c3e9033212b2079cc9d1936114c65040a7814e02d40c880f3039a232c22c41cd9c1208bc6568dfb089a08d470d40b797ba02dc8ab40a78cb20644053843a83230ebc05a8e89032201ac32c8154832325a47e3415d8d223be2079c65902ba03cc74480a501fd0576744819505e60fda079ce8912d2196432b81948047008c1de40e38b3a45540f040b188720652011ce27004637fa053c11b0845020e7f1841f183a10842f480830209024e11080a680a70a3404980f3039a0e540ee823d0c9211fc304825d04161654179820f01c63afc76385430d523e9c0f282ff02ba188414f8dc700a600e44b5823f0e6a1d9420c819101621b7418841dd847a097413a82f303fe077432680c9861613dc06441cd81e60a3411e80e3039a0bcc07182530d263aea129c23d05e61b143498ef0839b3adc3628ee483231294362825e81e70a340c881cd1bfd014e11e80e303ca03cc0298be8839b43a411e825d06ce0a342a290a91dc1064611e825d051a0d9c157819108ea15148548e128323073411e847f01c6094c0f28543032218843984253847a073488c80e31f1907360e681970d7209ca0e6c2f3047a11fc12e827503fe083c1b380e303ba094c0e6854304d23c7c760896b1d3236c4199866b15a109a619a832104d209dc7298da1093e0ccc00d84ef16f10cd636d827884d30c8413482770db61a2475543218616127c718430b803613bc57341cd847a0d9c12982f304ba082c0718549039a0c2c190850f1ae10c867658e731d423ccc7978269066a2342185cf130a1e35ea157c23d04ea0a3417981ff04ba07741cd90e9016a386a049c28d047a01ac049839a853f0c84354428d851a097411e81dd0536038c6f4428d904e097411e81dd05363834362825d047a077414d8351051a3c2214dc04100d611bc05041f58d321a5c79740b381be039405981fe82cb059431c91070d8219640b284330c7241f432c816508ea11b414d825d047a0d4417981f48537059431c825d047a0d441798fdb09fe38f20fac84502720abc13e8267053e333424f81f4827304e413e826719a9062e300829b03e9059611e825d06ce151454f823d02ca062c63c80e3034312041aa418b84ba08f41b38545041e062c17981a10cb232dc2404165847a09740b283670a8e073418584810cb10c2e30a830a82ff07c40fd8f7c818b03143bc87811e9e1c940bf43c18782006c2778b7e878313dc271895a877f08f41b242f385e607c433c43bb9eea02bc09943b7830e07721d7c9690cad00662518018875b121400c425384a600621d4c4ab003105360a68018815702ac00c43a59e7a00621d1cf7b003101de03b801885430a8400c439f875a00620ffc1ff00310e762eb8018870f1e5c00c437790120062065c0cb003106760ce801880b3016400c427384e600621b9cf6d00310996132801886170c2c00c436786ce00621b8d04b003109d613a801886db461c00c41e983d20062131c26300310d967db8018843b087400c436387fe00621b0cfe100310d468ce8018821b043400c4015802a00621a7d0a300310d368ff8018867745b400c432d9b8600620e2c1c500310c1e403801885fb474400c42f3a3960062178c74d00310b168a68018857f411c00c42b58faa006214ed0e100310a668368018851f178400c4227844e0062143d039003105ce0b98018850b3e9400c425d8b760062126c5d3003108f62bb8018847315d400c42378af60062112c5bf003108863748018841f177c00c420d8bba0062105c5d90031081e2ea80188407169c00c41f18b4a00620eec01903ba467404d8c1d073507768748019233a026c11d81dc83c7079407181e283db0e340e9c1c90265072e6c686991b2106be70686991c11068e15a8c131e4d061e2de801882eb0bc400c4169803219042d28bb907fa0222016cc850ec200b20b0c29702410496264862b0215036600c85bb026a03640998243061612e425885e90bd613e409284b682a3422c161412d803204d423e847b04c9045e00c80431a3e04fc1d6810d0b4e3fc2081c0190b761914323854e8203463400c40ed80d6367a064c4e3124d02d622b834f0035026689c801880cf459400cc0c901da040c10380f50032082c05a873b0fb23d3c08082e10676081c06480ed020603d400c820b016a1cec3ec8f4f02020b8403380990b723fb41ce4099813205a2080c06701320f547e18fed07ad006610380ed020646d433c8019016b02d4076810309c204048da84f2820319b4033809907aa3f0c10580c901da040c05a83c301ea1ffc1eb401980320c1a05ac3f307c1019e103806701da040c8da81c720be03b40338103236a1aa408b40678862081c82f820b040e03b408180c901ea019c1eb84090821019e0968207019203b408180f500ce0b841ce406785e60d8c7b8820a8033) (ReplayFast.packedGroup 6 0x64a012c095076e04cc036819d01060eec04983890312009408d83a8812b036411b8095047a029c1178154812b075404a409b997e118c2908d0f1d5a09ac73e4095847a08dc1588459047a08dc15880950196077c0ed882720d204ec0eb82b1104e024c42181dd222e0cac04d80550db609e419280cf1c3d026e2938e12812b0edc0ef809b0cb20252065c0cb041e08dc05a81f5055a196414f42ad871a083a14fc20f046e10ea065c23d00a60db42148b58816b07c40c3820c8127024c05a8383077e07a205ac38701960d9411b80b505030e5471082db1c3509fe08d881284ef07c41d242698bda320a0cec19d0105098e23e83508497419409941a39d0a09c466f4181a35619da05fc181046e02fa0c0c18104721c0c0d141819116060423b8580834708e412541818346011c2c081810836098c68f813284c7098c07391f51fb1068e02381f7044a04cc057806d10260eb40a3909701cd0606408842703460934202818103f2051c84b424b8b0214f4121824b2241032610180db021a0322128c1c511460262120c8371b0a1a646bf422395763f4443240159eea08dc1db83bb002a088c10cc11b23f106c665f81b1082e118a0f7c0e5008604be1dd80e68193229485f4013816a04bc120812f09c60864009812f09c613dc48980c900ce0f02064d1e90d0a1f92009c01307820bac064401383de071c09784e30026086627b821883df04bc0f780b48483071c0f7c23706ca07ba097c0b504820f0400d84ef00ce0884522820f079604ba120c2ef003504be11c823704a204ba0f7c4f703de0f0211ac377070907be00d84e305d6249a0aac15504d2126a0f2c4550372126c656419187d2064420141d98a12425a0ebcd8b1b2211146c641d187c606aa0d8cc9f1936116c6504107849a081c0c28239046e336c0838bfa834f25a43294127990a3e5c12040d7829632b2004c009030e0fac06b853d2176069c37340d784ee4324053c3951c3638342238cb0801309dc86480d70a7a029c06b853d047a079413b90c90012419c09381b104ee432488b82c503ae07441954127840e0bc43644009840e035c11e81e5051a09dc864905d03ee14dc0ec805f024e19b400441d9895e3a220ebc6a903b106c615983ce81af079414682772192445c20a829f04fe122411a8f592226419c30f82b50b0206c40eb812710860ab462d8281124e23c40f780d6855b3e9c3d642358b0209dc864823503b10a9e3728d3e853f09dc0f882070842107c0d885ed0bd2180a13fc27704fe419c0d881f7044a1eea13fc27703ca432413f85ed0c3640ac2608421030e102c0d8427f884a003c00581b103ee08942d1910903b30e540ec41e584ee011c890880b084a17b481581e504fd0a3613b90c9026a02fe02384250bda40ac890813300da02fc13fc187212d092e258825d026601b425b41639992092c0b18453088a399213bc05b087503ce079848708be104c6d44273872a3442134c1550826122a0a6c6170299029e13980a704d2111c68842739e4e3c142268d0284d311140534265826604c403582ac83170e440ad818a84bf2b5c5748f5114b1096656c8a5b1ea22bb2125c27f02c508ee39b860a84132b6c0bc8a548317082421584531d79053625f818a812b076c04a823b222e419c8cd814c847708dc11e82590875086e08d842484133ae42228eb4829b0cac05840d9846e1962058c141041202c434b805e81630504104824b09f204cc89b82430282445c12584f90412036411e8135026608ec05e80b101b641940a6884505e2119a06cc24b09f205041048581026608ec89b80d88413086c10481410496110486684f88497050432c421b904e13e40a08209219a0772104c6970282196410d41418282060c23e86a90d2a1a5c7914183846e05041048697030508260a08697026604d40a084430412086e34a8e1a841341947de8845070e13fa0dfc133026a001c06d91d704960a9c1694183872216246f5414b9ada06fc6f54085822a11c404241419c82097c11b884f000e052c09a88570282050c10480db04063064126822103060e2c1f5801e830708dc12f8007029604d406d81331832093442788570286080c2d1889b030a08e402181831c3a1a4410d425f830a097c0a58237072212d212fc14b047208dc110808b05f201642024185846e05820a5c47d0d523caa042ce0f030a063404284990296017c0b08253846e0e8a0a5c7011f46017c12984771c0232146e6408580ae00ac0a5805f010e099404241859c1e015c015814b00be06140e3825f010e099617c84b504e241fc6ef425f80be071c129823902961bfc088813502660be425a8e1d20fe1a446ef8e3b04e218a444d9081054a0cc401b8225043e2a4410182b884a7052c605418580be08dc7ba84810c2a011c1b8405f80be32cc2238e1c80bf383c32c805f087e112a02fc25f072a094c7e0826504d2017c88b872e80bf3f047548c1904e608d402d859f1b7638fc19b805f0e721cf47e69057045e146c12e8533030a425c88b8d831a7a39ec2f380290c0e17a411f8fc705fe213a139cf2f08a23c7a134c2651f96002c8a04265872a196477b425f9c0210840058fc70bd2107a129c39519e24254684422f886e08bc21a4235847a0c1c21b822f8bd20ba20fac4791839029e788841319f5020e05383a30105)) (q (ReplayFast.packedGroup 6 0x10633490930081017e001805f08ee01064ce84be806300840018030807f168403c81fe8047000c0108023006312fc121899d108a1a5c09c402380b6002c1c783e700060084121861100ed005e126840c8017018401880030042002c020801704b600fc87f808d004501060018021007e010473790ff0047103c13e90d8802f0f9c5fb8bf903d60b0430b86370529002e03080310006016c010849900d2002c5fb8bf90c2e194c2f9801705ea0e6200bcbf911562fdc2c48fbd0246068c02b81250045002e01880030042016c04c90830c223f7400b800b0136185416480b10341026e17a8c79228a0f440b5409980d2000c0108243013204d41644099897213e2034c00300422b8402083b3030e08e43e3901102d2005c121813d03b10186001806100d201048328133006501a6034869111560aec87f888080d309ec144826f198a342c87f8cd680c3000c67080610d22339a030cce10d32338c737869719c901065fb912717f100c602d82b3000600cc01880030042016c57080411cde404423b8141243e184c30b83b3064e31e45cd8bf919b60af462e40418006008401fc243224a413a018c023007e00c419e403f8d2222aa018d0ff0d220f1a011cce7051609f41388ed11cc643fc746400383e2016c0018023014a027401f8bf3021a0e7c2c140238006089401f805b004207c414380230472025c018801d18922184838804105e20e3a020c1f1050e08e404b8031028a089407c847908fa04240208b09044e321c3f64041909612fa018c1991125008e1d386590012224c020843a80070e8c000803f03e20bc4164400180b601a40308479014200fc0108499022a00045f480b50db602ac58484f91112000c0118cc8800302d41c38000804700c464287630f1e026c22e400180b600fc034806108f202ac06e80a1000202640ff400180b60184048885f049a000401f81f11fe62224259821104c2168c0118108815710f4142406181460182050c65908fa0e8a034c1f104ba082c85b80688137354c13384d11ab6133c74a406980d208e401f8021087604ec80a83b309f101a612e835080c3020c052403f80c20e1c01f804100b6022404d8005014201a48928108814301041d38083000a214c08c83b91eb2036c1fa8c41222e0c3204dc03f08f20e8a030c03f0082016c05290eb21aa106c34082c2807f07c41788033070e00fc010805b011211fc11c924f00c20bac159838f035605840a78a8b02ed018602d803f249e025c010808908fe08e407a8061109607fc90f809989120bac1708a67162e05b40b3406180b602247ff803f0042016c044847f030a07c403090cb030e083436d809a80c300fc010805b011211fc04880a104722c2400180db01762f6417d80f507ce000404b81f1093205d415b83b5030e1a0404c83d305fe02ac25981cd022a072c02a87ef035e0184317810b0996351417081268157189418b92348143016c04480a102ea0af409840a182c2432c04d86db0671026e1be833c807f008402d8089014a0e9c041828d0146097401f8cd900d2217c85c84bf050a16742a78103219618645f28cc70656058407a818a807f016c0528083014609740108089051a0e9c0f88163007e0eac055859d0a9e1b6c1064089904e0224340809b0586276431d83e70525026e58482850b32098c32c40898c2214e425f80890cb2184429c847d073a02441108032811300ec131800480ef061c43e405b802a024c1ad88da80631a640ae4023871e051c0a182830619008602d8023004201dc018802100b6008c044807788e60d4403b8ffe81130d4403b8c5880b7008431c865308e211b4308853906a100c611c8faf18b1008e011802108d60e8a011c0230bd2016c018907281030c041c7405ba25e12fa029c34503a20e3a011c0210062014c01181f10112187429c820b08e608e47d990bf0c3a12fc2f19075063204cc0808c8c806307c4018405383e218e42368617011200c62488f4511120a12011c02304ea02aa011c02108e608e47d78bf6804300840f880d10749008601080310cb202847e08023002a020c14680a304ba14cc0bf8bf703c20e3c8fd8154806301ac01f80048047008432c80a11f8239440188023012a167c02d835705661152011c0a10cb200847288022806300c48bd90b3014605d406540318042394432c80a10062025401140318042394432c80a10062016c011403180420e441898309071e394432c80a100a6119401880ca80a70e44184838f1f82167c11440218cb202847e084290136033c04a859f00b603640b28053101a0e3c0ca802107d2043c13680f106ea02044158cc082cb14cc02d809504ba3f04084838f072247ec0bf815584ca04be19780710401036606780d18b3e0d3a067c0a10cb2026c2148083019e014e02980a4819f02841aa402180420f9c0ca40cb81060b2204dcfc1056245ec8a480a30106026c42140a3812a160204dc1b1197e026c290845b082e33ca050d095222e3f0462c806b019100160518015014100060fc800510be0002064c29b08de010400a80a2814f001c012c8371ae9005604a82bf03e202540418f75076e04cc00a810501fe2804064812e802b025400a81e3076e020c0688f75074607ba00ac095033a024c00a819702ca0e2200ac095033a00941c082fd01063dd415f81f1002a) (ReplayFast.packedGroup 6 0x7dc00a906f065a0e841c785a32356141a014c005021a0054014824520e234fc15381ad01f6204c44c834b0d662f642f586a518c204d2014c005021a0a1c927822503ee00541229071246e40ac23481ac804f001408680b703ee038c91b400d8342001410e811b025100060138d8d000200b400680291bd5009e006802d0002009c01c802b1bd500e60028097002a00e414e8ff0807304fc0028097012200545fe904304ba0dcc35c8180805738640e18d6c805306f470c400d800a0004006892908fe0dc41d1861b0c46371c3f784ff1c39003600680011c310036013805b002a00346e38617211a40441108069071d00360148e09001a018c002802700b60054133801f06620162014c561005900366ec8005004e016c1348091005a00040068029002a432c4ec82a3067e18ec7ee854b03ce0234044806906de0c540158e19036e203c6d9402b901e35f200fc633068100060068cad002a016c000801f04420e3c6f5401f80b600540324001800a016c126804308fa025c00f8239032200041ae802b22a603d4852814104220982015cd8d1c360a241bd82088003001411c801f00b6010c04b824d032200040158d8d041211f470d832305ca1b6c1098ab0805700146f5847d0fde371c2008e208003001402d8097049a064400a915301ea05047d880010056001c8da86788003001423e8cc904c217d4000896880570cec8a98043002a017c16b401f803e37ac00a8005003e00e411c805b049a03e4021802b00a604ac15a805700cb0884159405780d6454c02b4053802a001400f80390472016c12680f9008611f4048802b00a601940ad83ad00d70dec16a4065a2a60f7c45a86a90481014e1598495035500e6021830501ad00ae00f800d000a00ac6e38cc708fa2272015c01f000a00340158039012e386c144884b0d2a3b0a01cc2bb19c100ae0028239002a11f4455807321de3f749278810803f00140068e09003e11f483f802b031a2112015c00508fa063400a80050472014c23e907f199e11dc6758dc7063e04d40c281331a3e325c015873921020cc41c7822100d500ae3078fcd01ed007e0028e09003e06146e38239002a014c013805b012e11e40cc813f005606ac19883471992017c1c88dfb1bb2386c17f80390476420202fc37f0676015e41b86a91afd00ae126803104420b72013c00d1959007e0028239001a00a400a8053004e04d402d8091012e11e40cc824d040e07cc42584bf028e0504189801e805300140fd81f917b22e7a013c31b1c410036704807b00be009c09a800d00520194121402980f604d4002823920fe267403d813502663764319822d00da02f40758057000a005408a9207108a021c01587010dfe0cc40889001035a18a4217842d026e16d4377848f052202b43c582ab09b100360068d8c804f00346c6805f00f604140d080271c1200b4014801500b308841c74029854601ec198834b00ee01649038029221a26746454077854644944224027804e083a02cc11500563a5c36c8e9c804f017c0068e0900b201dc03d81350266363410f8dd900d60cc40188027008a2114015406b802a03a41c7405980d6017c0068e090e2201dc02c8015071e0cc474f807904e200ae02b8005022a00aa03cc99d240d0166002823900f636340998059002a00da03bc00d00be01ac83f8d9a80d7001411c805f001a382402b807b002a0454121806b1b363c9c0d5806505160cc41a38d391d3e00a4015406b86c20d340998135023603ec0734065800a222c05f818280bf00540b0800d1b1a01ec09981351a3e052a006c00d005a06e46f5402ba25a4202006c07b001a09f46e39133000a00ac11c800d04fa371c03d8043036a017a015c00d04fa371c03d818d0209003603d800d004e481c015806521de0412032c07b000a08e402fc005002a35b418c81be80870614002400d801a00b600a8160801b06ec70c807b001a04d2010d001022218cc02f400d836a38246b680bd000a08e402b8115010e1c047e68015008600340a0800702de19a4445817d003204dc6078dfb1b8e1494291802d04561bbc246910e801b001417f831d0632371c305823f0c1e3c8c23b8eea8013186c1b840058cb200840028133048644dc0b98064800b020c0049071002a01dc132806b06b244dc0028175001901de010843a80cb0084041800901e600540b081e50146090c09a8133015e07841c791fb025d008632c80650236466c01040658976086a028c05112d101862a190a080b7016c107405f80be095a02dc05b08fa0b4202fc17b085d016e32c83b080830b346cd403f81260a5a019c0650171008e12e82390739008618181dc802f1a7414c400b857a1eba001c003002e0084019810503421854011805b030e2b84329800b0be60202019c003002e00841cb402384ee005e0018021002e090c1c38023006500c611281908047005c0019125026a04cc25c8c5920ca13e200bc0410006016c849865904720e1c0058391071e00fc02f875f00c2008c0188611211a01dc43a83e9002e07c409a8133041a034c259811306be041a03bd02b00ee0894202407783e2168c5ee813480d3061c84e406180b619641c3800b00be0e3c849800306920dac1a1808d0a72092c373405f870e00ca020c04100be185c32986370cb243fc8498003111204d41a780230591))) (q (q (ReplayFast.packedGroup 6 0x7c404a82be800700fc001800c802b00040148e248027003400080270d16003400080370b72016c92583930f161cb4027400d800a00540068019002605e400e8001006e08546c6806d1a8d00760148000802700540338120801b0004101810d003d00260318cac80030004004800d0126019c4be400d800200340b6824f140500360338009805600bc58a4005805e0332000c0010126011c61d89ac800300ac029800104a60142000c00103fa001403980131a41001602980010542012c02e800103fa0854036802b007200344eb400180a607f410a803500b201140f883a3054201740388001083a11e423b846b09720024002808f00d2007403a86a10a12084c02186931c7900060fe803500a608541508059008a015401d80010062007403a88410a11014e32c839500d6386a005c00b1876071a028c053003500e651c80391629000e4d4800300a100160c3800480eb061c0bf4001800202ca013c0c5004d004e000801280e7031c01340718002055a037c35b004d01b6000884680d7115c0134069823e009a032c07f004d018e000809e80c30694013405f8002038202ec0011085016e38d802680b3000464640578002027202ac11d004d014e79c802680a31ea4013404f8fb6009a025cd15004d011e3898026808b000481b4043830e1a7a01cc0c3004d00de0778026806b0004072403380fa009a018c00101bd00be1738026805b0bb4013402b85de009a014c4ef004f009c11083e5102a000401380670442024c0604027800202a2010c0010149007e2308280801f146c007401b8126002a00ac0010469003e0008d9b042e05ec48081791e7227c2006c1791a31002e000801b06c628dc3898b12801300045ce4005800216842ce909723c2011c25440038cda26a2000c00105c6001400480010006002c3088151025604b40d34009800200840af4001801e007c0008009001639bc70682d10442003417582e1002a352c2658b14802b00340058e6f001200846588003057a44747ff400d801e007c000800b000a39bc1688221001200846588e0d000600540b082a5001a00bc26584e31a96097c15e812b07463774692813b0c5237fc39c80351f4610643038f908013002434c80008013003c004801f81da074a004c003001e3ebc161820502e9000e00580050012007c308908d00aa00540b0847d01223f7423a8c530006003c00680270c4e00dc0d581a9090604c416f82fb11120d4c1d083df17aa040407e82a90a3a35ba013c01500160014004801f02c211d4000847d18a6000c3488368803f00a400540098042002c0998135195a007c3488cb51b8a222c019400380060884010805b1971000e01383670006003c0058005002a0e3c1988009003e00ac0768dc51fae11fc0c380508057002c3348003004e00541c8838f066200241d6802b026202f40168069218e0b7a016cbc113f500ae006800f0006009c00a838f06620024015802f005a367c7da8068805b003400a800f006e083c00082330db600b43488e10805b1324016402f84b2267a016cd950a3e38aa015cac105b22b6a00fc00d02661e8c09a40098042002c002804f012204cc657800900de01c464c8ca51956147c00f40278006003c010800b001a00140c2802704b200ac0998135015e222c089803300e239bc92d402b800a002c23e802998a60b8a001c00b005600a488e8005005211f40058fff00060982014c021001600340998135015e22243d780288057003c0058005030e0e8c1058003031e088a014cc171949000e2fa800312d1003e005800f000900860058c6d00f604d40058021111603fa010c07b0266003409a80af0016222c0198113000a08e412181ed1f6a05d2004c0050012003e1508678801304cc006806d000a0054408800923f1002e007800b00521a5c714400f805600b400781bb00521a5c6c9400f801e0084014402b801e00b400581350266347c60586970053003c09a813300163864656802d037607046c68d1f1ad9003e0058275000a0054048800f026200a40008e19019207fc0e3802b1bd600bc6c681b71ada45fc710402f800a000423a8e1b001a005403081708057001400a81bd0386363408b8d6c805300540b0800b0d2e15b4714400f861e002c0958005041e11ec23a8001001e4044110814c8017002c1874027800a00042398cac801700142388001001e001423e84710002002c010c6971965002e002847d026604d4057800d001611c40008697000a11f409a813308ee11c40c281151c02377c7078085005e09c40318d73010e347c37f80211b25003e34886971c750036006834d000a0a84008801504420174025816d059e0de4066400d811619e4007800d040e016c09a8027006201148388005002a05040148c6106960942014c00d000a009c007820700b604cc018811b047243dc85f824321520712013c00f001a081c02d813520e2001411c801500220ae2006d071004e005492780051a7e03ec006809705660e3c30280750ca211fc21380d5076609e2006cd3f07e2493c006813500ea150c68f819b18e609fc1d991310d4a0562013c005105200c48fd80970431003e1438005001e009c0a0400f8052003c00e80110056039c09a402b8052003c018801d000a043401584970cc2225a015c00f050e004411281f7039a003c01882f7044a) (ReplayFast.packedGroup 4 0x2435491fb07be301419680070676000c0d98347001e000c0268247229e17a47d98242801f1b4c053400b86fa002a006c6a91be9002e3548005000e0cec0124009a2a60012000c00522a600240008005000e0cec01689e880130004004856d000e000c6b78c9500ca00cc11c8a5104622972004c001000a001c19d8152800f001411080090366001c033800480130014033800900160174002837f0366336c0e7832d001e0e1c002400b836600141e68c250012336c821916904aa07a2004c00900ca000c32c8272801300141e681b319b600240058c2507f63eea005c1b319b600141e6837f1aae3eea004c2390596000e002834f000a000c005800d0676004485b8009044200046c38f430c9a0522004c00d0012002c00283cd06520a6445b86a310c609240244009801208e4008c365000900360d98057001a0012005c0050366015c005800d807a019c0b5400b8002000c0d9800d001208e42b6800b000a0cec86182210046017c0cf80611a750036002800b002e0f7c39186a880170d3c002400983660082002c02b0002000c0168a548007004461d8004800300040148003036600dc10a800b001a00040148003036600dc10a80650012351a006c2a11a8e01740368f9480170054110800d00063d9c009800a800700ac00980030036)) (q (ReplayFast.packedGroup 2 0xc00880530472001400383e300020024103834f116e1b82001c005000e00440298239092a000c0058243039205ca005c005000e0cb400081b30022014c11c8d1b00120a3c45b834e80130bc400240078022001c11c8052800f00040038003000a06cc0d5822100810006004800100160032000c0050002) (ReplayFast.packedGroup 0 0x6f007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26860 : (runProg 6 (evenMask 217) (s26860,get4 s26860 0) p26860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h42 h56 h60 h62 h64 h80 h84 h86 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u62 (R u60 (R u42 Z2958 42) 60) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s26860 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4032,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z693 u16 16) u46 46),(R Z5079 u84 84),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6294 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z161,(R Z4336 u86 86),Z161,Z161⟩,⟨Z1003,Z5237,Z1003,Z1003⟩,⟨(R Z1866 u104 104),(R Z6662 u58 58),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u127 Z2828 127),(R Z7558 u58 58),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z332,Z4762,Z332,Z332⟩,⟨Z1321,(R Z5434 u86 86),Z1321,Z1321⟩,⟨Z2052,(R Z6858 u104 104),Z2052,Z2052⟩,⟨Z3352,(R Z7771 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z531,(R Z4921 u84 84),Z531,Z531⟩,⟨Z1442,Z5719,Z1442,Z1442⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7277 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4123,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z771 u80 80),Z5105,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1760 u106 106),Z6350,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2557 113),(R (R (R (R Z7465 u16 16) u58 58) u80 80) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4481 u103 103),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u24 Z1111 24),Z5298,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1937,Z6773,Z1937,Z1937⟩,⟨(R u113 Z2933 113),Z7612,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4788 u84 84),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1352,(R Z5475 u86 86),Z1352,Z1352⟩,⟨Z2199,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2199,Z2199⟩,⟨Z3455,(R Z7804 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z556,(R Z4947 u84 84),Z556,Z556⟩,⟨(R u93 Z1484 93),Z6006,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z7314,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4167,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,Z5151,Z908,Z908⟩,⟨Z1819,Z6434,Z1819,Z1819⟩,⟨(R u113 Z2614 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z256,Z4572,Z256,Z256⟩,⟨(R Z1196 u88 88),(R Z5334 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1974 u104 104),Z6800,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u60 Z3061 60),(R Z7706 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4817,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,Z5533,Z1389,Z1389⟩,⟨Z2230,(R (R Z7068 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3506,(R Z7840 u58 58),Z3506,Z3506⟩⟩,⟨⟨Z580,Z4979,Z580,Z580⟩,⟨(R u29 Z1505 29),(R Z6090 u58 58),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7400 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4258 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z985 u84 84),(R Z5208 u86 86),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1835,Z6578,Z1835,Z1835⟩,⟨(R u113 Z2719 113),Z7517,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z295,Z4738,Z295,Z295⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z5374 u84 84) u103 103),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2032,(R Z6831 u104 104),Z2032,Z2032⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7738 u58 58),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z496,(R Z4860 u103 103),Z496,Z496⟩,⟨Z1416,Z5603,Z1416,Z1416⟩,⟨(R u60 Z2252 60),Z7103,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3633⟩,⟨⟨(R Z612 u80 80),(R Z5021 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1581 93),Z6178,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7419 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4062 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z714,(R Z5088 u86 86),Z714,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6310 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z165,Z4382,Z165,Z165⟩,⟨(R u24 Z1007 24),Z5242,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1871,(R (R Z6716 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u56 Z2843 56),Z7582,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z347,Z4771,Z347,Z347⟩,⟨Z1335,(R Z5443 u86 86),Z1335,Z1335⟩,⟨(R Z2133 u106 106),Z6869,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3370,(R Z7779 u58 58),Z3370,Z3370⟩⟩,⟨⟨Z541,Z4927,Z541,Z541⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5763 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2303 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4131 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z776,Z5116,Z776,Z776⟩,⟨Z1765,Z6366,Z1765,Z1765⟩,⟨(R u49 Z2579 49),(R (R Z7469 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4521 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1154 24),(R (R Z5316 u84 84) u86 86),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1946 u46 46),(R (R Z6783 u16 16) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7618,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4793 u84 84),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1356,Z5509,Z1356,Z1356⟩,⟨Z2210,(R (R Z6944 u16 16) u80 80),Z2210,Z2210⟩,⟨Z3462,(R Z7808 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z560,(R Z4955 u86 86),Z560,Z560⟩,⟨(R u93 Z1489 93),Z6038,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),(R Z7354 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4195 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z932 u84 84) u86 86),(R Z5166 u103 103),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1823,Z6498,Z1823,Z1823⟩,⟨Z2628,(R (R (R Z7486 u16 16) u58 58) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z267,Z4599,Z267,Z267⟩,⟨(R u24 Z1202 24),(R Z5346 u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1983,(R Z6805 u64 64),Z1983,Z1983⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),(R Z7710 u104 104),(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩,⟨⟨Z455,Z4828,Z455,Z455⟩,⟨Z1395,Z5542,Z1395,Z1395⟩,⟨Z2238,(R (R Z7075 u16 16) u80 80),Z2238,Z2238⟩,Z3572⟩,⟨⟨(R Z590 u16 16),(R Z4983 u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6114,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z7404 u16 16) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4276 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z991,(R Z5213 u86 86),Z991,Z991⟩,⟨Z1839,(R Z6590 u58 58),Z1839,Z1839⟩,⟨Z2734,Z7525,Z2734,Z2734⟩⟩,⟨⟨(R Z299 u86 86),Z4742,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u24 Z1218 24),(R Z5384 u84 84),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u56 Z2036 56),(R Z6838 u64 64),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u127 Z3300 127),(R Z7743 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z506,(R Z4877 u103 103),Z506,Z506⟩,⟨Z1421,Z5619,Z1421,Z1421⟩,⟨(R u60 (R u42 Z2256 42) 60),(R (R Z7191 u16 16) u80 80),(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,Z3642⟩,⟨⟨(R Z616 u80 80),(R Z5057 u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1591 93),(R Z6202 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4084,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z721 u80 80),(R Z5092 u86 86),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z174,Z4399,Z174,Z174⟩,⟨(R u29 Z1056 29),Z5253,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1905 109),Z6735,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7591,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R Z351 u103 103),Z4775,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1343,(R Z5454 u86 86),Z1343,Z1343⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z6873 u64 64),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨Z3382,(R Z7786 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z545,Z4932,Z545,Z545⟩,⟨(R (R Z1465 u84 84) u124 124),Z5954,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4143,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5129,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1799,Z6394,Z1799,Z1799⟩,⟨(R u49 Z2590 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4536,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1165,(R (R Z5321 u84 84) u86 86),Z1165,Z1165⟩,⟨Z1957,(R (R Z6787 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u127 Z3037 127),(R Z7624 u58 58),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4801 u86 86),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1360,(R Z5513 u103 103),Z1360,Z1360⟩,⟨Z2214,Z6987,Z2214,Z2214⟩,⟨Z3489,(R Z7820 u58 58),Z3489,Z3489⟩⟩,⟨⟨Z564,(R Z4961 u86 86),Z564,Z564⟩,⟨(R u93 Z1494 93),Z6058,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2384 45),(R Z7371 u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4211,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z941,(R Z5195 u84 84),Z941,Z941⟩,⟨Z1827,Z6534,Z1827,Z1827⟩,⟨(R (R Z2675 u120 120) u124 124),Z7494,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z275,(R Z4628 u103 103),Z275,Z275⟩,⟨(R u24 Z1206 24),(R Z5354 u84 84),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1996,Z6811,Z1996,Z1996⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z7719,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z471,Z4833,Z471,Z471⟩,⟨Z1407,Z5553,Z1407,Z1407⟩,⟨Z2242,Z7082,Z2242,Z2242⟩,Z3595⟩,⟨⟨Z595,Z4993,Z595,Z595⟩,⟨(R u93 Z1532 93),Z6134,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z7408 u16 16) u58 58) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4314 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z995 24),Z5222,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1852,(R Z6609 u104 104),Z1852,Z1852⟩,⟨(R u62 Z2754 62),Z7537,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z310,(R Z4752 u84 84),Z310,Z310⟩,⟨(R u24 Z1222 24),(R Z5403 u84 84),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨(R u56 Z2042 56),Z6843,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3320,Z7749,Z3320,Z3320⟩⟩,⟨⟨(R Z510 u106 106),(R Z4906 u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u60 Z1426 60),Z5657,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2261 60),(R (R Z7196 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3651⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5061,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z6234 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2510 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4091 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z747 u16 16),(R Z5097 u86 86),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1735,(R (R Z6330 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z182,Z4447,Z182,Z182⟩,⟨(R Z1091 u86 86),Z5272,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1924,(R (R Z6764 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z7606 u104 104),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4784 u84 84) u86 86),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1347,(R Z5459 u86 86),Z1347,Z1347⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R Z6917 u16 16) u80 80),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨Z3434,(R (R Z7800 u58 58) u104 104),Z3434,Z3434⟩⟩,⟨⟨Z550,(R Z4940 u84 84),Z550,Z550⟩,⟨(R u29 Z1473 29),Z5986,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4155,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5140 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1814 u103 103),(R Z6418 u104 104),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4559 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1190,(R Z5329 u84 84),Z1190,Z1190⟩,⟨Z1969,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1969,Z1969⟩,⟨(R u127 Z3044 127),Z7691,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4807 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1383,Z5523,Z1383,Z1383⟩,⟨Z2222,(R (R Z7015 u64 64) u104 104),Z2222,Z2222⟩,⟨Z3500,(R Z7830 u58 58),Z3500,Z3500⟩⟩,⟨⟨Z573,Z4969,Z573,Z573⟩,⟨(R u29 Z1501 29),Z6074,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2397 45),(R Z7382 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4231,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z979,(R Z5199 u84 84),Z979,Z979⟩,⟨Z1831,Z6554,Z1831,Z1831⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7498 u58 58),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z286,Z4734,Z286,Z286⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z5365 u84 84) u103 103),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2001,(R Z6815 u58 58),Z2001,Z2001⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R Z7724 u58 58),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨(R u42 Z478 42),Z4850,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1411,Z5587,Z1411,Z1411⟩,⟨(R u42 Z2246 42),Z7091,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3618⟩,⟨⟨Z605,Z5006,Z605,Z605⟩,⟨(R u29 Z1556 29),Z6150,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R Z7415 u16 16) u80 80) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3873⟩⟩,⟨⟨⟨Z139,(R Z4326 u86 86),Z139,Z139⟩,⟨Z999,(R Z5227 u103 103),Z999,Z999⟩,⟨Z1859,(R Z6622 u104 104),Z1859,Z1859⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(R Z7551 u64 64),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z323,Z4757,Z323,Z323⟩,⟨(R u93 Z1287 93),(R Z5422 u86 86),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2047 56),Z6850,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3337,Z7755,Z3337,Z3337⟩⟩,⟨⟨Z519,Z4910,Z519,Z519⟩,⟨(R u60 Z1431 60),(R Z5672 u103 103),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2277,Z7206,Z2277,Z2277⟩,Z3671⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5073 u84 84) u86 86),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6258,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z4019 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4051,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z694 u16 16) u46 46),(R (R Z5080 u84 84) u103 103),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6298 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),(R (R (R Z7450 u16 16) u58 58) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z162,(R (R Z4340 u86 86) u103 103),Z162,Z162⟩,⟨Z1004,Z5238,Z1004,Z1004⟩,⟨(R Z1867 u104 104),Z6666,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u127 Z2831 127),(R (R Z7565 u58 58) u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z334,(R Z4768 u84 84),Z334,Z334⟩,⟨(R Z1329 u58 58),(R (R Z5435 u86 86) u103 103),(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z6862 u64 64) u104 104),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z3355,(R Z7774 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z534,(R Z4922 u86 86),Z534,Z534⟩,⟨Z1445,Z5738,Z1445,Z1445⟩,⟨(R Z2293 u124 124),Z7278,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4126 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z772 u80 80),Z5106,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1761,Z6358,Z1761,Z1761⟩,⟨(R u113 Z2558 113),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4515,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1114,(R (R Z5313 u84 84) u86 86),Z1114,Z1114⟩,⟨Z1940,(R (R Z6779 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u113 Z2934 113),Z7613,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4789 u84 84),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1353,(R Z5476 u86 86),Z1353,Z1353⟩,⟨Z2204,(R (R Z6939 u16 16) u80 80),Z2204,Z2204⟩,⟨Z3456,(R (R Z7805 u58 58) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z557,(R Z4952 u86 86),Z557,Z557⟩,⟨(R u93 Z1485 93),Z6014,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7326,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4171,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z929,Z5152,Z929,Z929⟩,⟨Z1820,(R Z6438 u58 58),Z1820,Z1820⟩,⟨(R u113 Z2615 113),(R (R (R Z7483 u16 16) u58 58) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z261,(R Z4590 u103 103),Z261,Z261⟩,⟨(R Z1197 u88 88),(R Z5335 u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1975,Z6801,Z1975,Z1975⟩,⟨(R u60 Z3062 60),(R Z7707 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4818 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1391,(R Z5534 u103 103),Z1391,Z1391⟩,⟨Z2235,(R (R Z7069 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3546,(R (R Z7841 u58 58) u64 64),Z3546,Z3546⟩⟩,⟨⟨Z581,Z4980,Z581,Z581⟩,⟨(R u29 Z1506 29),Z6102,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4262 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z986 u84 84),(R Z5209 u86 86),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1836,Z6582,Z1836,Z1836⟩,⟨(R u113 Z2720 113),Z7518,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z296 u86 86),Z4739,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u24 Z1215 24),(R Z5376 u84 84),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u56 Z2033 56),Z6833,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7740 u64 64),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z497,Z4863,Z497,Z497⟩,⟨(R u60 Z1417 60),Z5608,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u42 Z2253 42),Z7130,(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3635⟩,⟨⟨(R Z613 u80 80),Z5023,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1582 93),Z6182,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4067,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z718 u80 80),(R Z5089 u86 86),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6313 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z166,Z4386,Z166,Z166⟩,⟨(R u24 Z1008 24),Z5247,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u45 Z1873 45),(R Z6723 u104 104),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7583,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R Z348 u103 103),Z4772,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1336,(R Z5444 u86 86),Z1336,Z1336⟩,⟨(R u42 Z2138 42),Z6870,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3372,(R Z7781 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z542,Z4928,Z542,Z542⟩,⟨(R Z1462 u124 124),Z5774,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2306 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4132 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5117,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,Z6378,Z1770,Z1770⟩,⟨(R u49 Z2587 49),(R (R Z7470 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4523 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1155 24),(R (R Z5317 u84 84) u86 86),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1948 u46 46),(R (R Z6784 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7619,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z380,(R Z4794 u84 84),Z380,Z380⟩,⟨Z1357,Z5510,Z1357,Z1357⟩,⟨Z2211,Z6950,Z2211,Z2211⟩,⟨Z3463,(R (R Z7809 u58 58) u104 104),Z3463,Z3463⟩⟩,⟨⟨Z561,(R Z4957 u86 86),Z561,Z561⟩,⟨(R u93 Z1490 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2381 u106 106) u126 126),Z7356,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4196 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z933 u84 84),Z5178,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1824,(R Z6502 u104 104),Z1824,Z1824⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R (R (R Z7487 u16 16) u58 58) u64 64) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z269,Z4603,Z269,Z269⟩,⟨(R u24 Z1203 24),(R Z5347 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1984,Z6807,Z1984,Z1984⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),Z7712,(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨Z459,Z4829,Z459,Z459⟩,⟨Z1396,Z5545,Z1396,Z1396⟩,⟨Z2239,(R (R Z7076 u16 16) u80 80),Z2239,Z2239⟩,Z3579⟩,⟨⟨(R Z591 u16 16),Z4985,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6118,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7405 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4280 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,(R (R Z5214 u86 86) u103 103),Z992,Z992⟩,⟨Z1846,Z6594,Z1846,Z1846⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7532,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z300,(R Z4743 u103 103),Z300,Z300⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5385 u84 84),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u56 Z2038 56),(R Z6840 u104 104),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R Z7745 u58 58) u104 104),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R Z507 u106 106),Z4889,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u60 Z1422 60),(R Z5627 u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u42 Z2257 42),(R (R Z7193 u16 16) u80 80),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3644⟩,⟨⟨(R Z617 u80 80),(R Z5058 u86 86),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6206,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2507 113),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4087,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z722,(R Z5093 u86 86),Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6321 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R (R (R Z7458 u16 16) u58 58) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z176,Z4427,Z176,Z176⟩,⟨(R u93 Z1082 93),Z5259,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),Z6742,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2852 56),Z7599,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4776 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1344,(R Z5455 u86 86),Z1344,Z1344⟩,⟨(R (R u42 Z2158 42) u46 46),(R Z6875 u58 58),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨Z3385,(R Z7797 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z546,(R (R Z4937 u84 84) u86 86),Z546,Z546⟩,⟨(R u29 Z1468 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4147,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5130 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1800,Z6406,Z1800,Z1800⟩,⟨(R u49 Z2591 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4553,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R (R Z5322 u84 84) u86 86),Z1167,Z1167⟩,⟨Z1960,(R (R Z6788 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u127 Z3038 127),(R (R Z7631 u58 58) u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4802 u86 86),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1368,Z5515,Z1368,Z1368⟩,⟨Z2217,Z6994,Z2217,Z2217⟩,⟨Z3491,Z7821,Z3491,Z3491⟩⟩,⟨⟨Z565,Z4966,Z565,Z565⟩,⟨(R u93 Z1496 93),Z6062,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),(R Z7372 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4219,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z957,(R Z5196 u84 84),Z957,Z957⟩,⟨Z1828,(R Z6538 u104 104),Z1828,Z1828⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7495,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z277,(R Z4631 u103 103),Z277,Z277⟩,⟨(R u24 Z1207 24),(R Z5358 u84 84),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1998,Z6812,Z1998,Z1998⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z7720 u58 58),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u42 Z472 42),Z4840,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1408,Z5554,Z1408,Z1408⟩,⟨(R u42 Z2243 42),Z7086,(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3613⟩,⟨⟨Z599,Z4997,Z599,Z599⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z6138 u104 104),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨Z2467,(R (R Z7409 u16 16) u80 80),Z2467,Z2467⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4316 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z996 24),Z5223,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1853,(R Z6610 u104 104),Z1853,Z1853⟩,⟨(R (R Z2781 u120 120) u126 126),Z7546,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z314,(R Z4753 u86 86),Z314,Z314⟩,⟨(R u29 Z1255 29),(R Z5418 u86 86),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2044 56),Z6846,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3331,(R Z7751 u58 58),Z3331,Z3331⟩⟩,⟨⟨(R Z511 u106 106),Z4907,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1427,Z5658,Z1427,Z1427⟩,⟨(R u60 Z2262 60),(R (R Z7197 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3652⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5063,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1606,Z6238,Z1606,Z1606⟩,⟨(R u113 Z2511 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4092 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z748 u16 16),Z5102,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1750,(R (R Z6334 u16 16) u80 80),Z1750,Z1750⟩,⟨(R u113 Z2554 113),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z185,Z4451,Z185,Z185⟩,⟨Z1101,(R Z5277 u103 103),Z1101,Z1101⟩,⟨Z1930,Z6769,Z1930,Z1930⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7608 u104 104),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z357,(R Z4785 u84 84),Z357,Z357⟩,⟨Z1348,(R Z5464 u86 86),Z1348,Z1348⟩,⟨Z2189,(R (R Z6932 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3451,(R Z7801 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z551,(R Z4941 u84 84),Z551,Z551⟩,⟨(R u29 Z1475 29),Z5990,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4156,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z894,Z5143,Z894,Z894⟩,⟨Z1815,Z6422,Z1815,Z1815⟩,⟨(R u113 Z2605 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z244,(R Z4560 u103 103),Z244,Z244⟩,⟨Z1192,(R Z5330 u84 84),Z1192,Z1192⟩,⟨(R Z1971 u104 104),Z6793,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3045,Z7692,Z3045,Z3045⟩⟩,⟨⟨(R u1 Z414 1),(R Z4808 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1384,(R Z5524 u103 103),Z1384,Z1384⟩,⟨Z2223,Z7017,Z2223,Z2223⟩,⟨Z3501,Z7833,Z3501,Z3501⟩⟩,⟨⟨Z574,Z4970,Z574,Z574⟩,⟨(R u29 Z1502 29),Z6078,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),Z7383,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4235,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,(R (R Z5200 u84 84) u103 103),Z980,Z980⟩,⟨Z1832,(R Z6558 u58 58),Z1832,Z1832⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7500 u64 64),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z288,(R Z4735 u84 84),Z288,Z288⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z5367 u84 84),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2002,(R Z6817 u64 64),Z2002,Z2002⟩,⟨(R u127 Z3242 127),(R Z7730 u58 58),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z486,(R Z4851 u103 103),Z486,Z486⟩,⟨Z1412,Z5589,Z1412,Z1412⟩,⟨(R u60 Z2248 60),Z7098,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3619⟩,⟨⟨Z606,Z5007,Z606,Z606⟩,⟨(R u29 Z1565 29),Z6154,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2484 u80 80),(R (R Z7416 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3874⟩⟩,⟨⟨⟨Z141,(R Z4327 u86 86),Z141,Z141⟩,⟨(R u24 Z1000 24),Z5229,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1860,Z6630,Z1860,Z1860⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),Z7552,(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z328,Z4758,Z328,Z328⟩,⟨(R u93 Z1292 93),(R (R Z5423 u86 86) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2048,(R Z6855 u64 64),Z2048,Z2048⟩,⟨Z3339,(R Z7760 u58 58),Z3339,Z3339⟩⟩,⟨⟨Z522,Z4911,Z522,Z522⟩,⟨(R u60 Z1432 60),Z5674,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2286,(R Z7266 u104 104),Z2286,Z2286⟩,Z3674⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5074 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1654 u88 88),(R Z6262 u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2515 113),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z4020 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4055,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z695 u16 16) u46 46),(R Z5082 u84 84),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6306 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z163,(R Z4348 u86 86),Z163,Z163⟩,⟨Z1005,(R Z5239 u103 103),Z1005,Z1005⟩,⟨(R Z1869 u104 104),Z6674,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7579,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z340,(R Z4769 u86 86),Z340,Z340⟩,⟨(R Z1330 u58 58),(R Z5437 u86 86),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u109 Z2122 109),Z6863,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3357,(R (R Z7775 u64 64) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z536,Z4923,Z536,Z536⟩,⟨Z1451,(R Z5753 u103 103),Z1451,Z1451⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7280 u58 58),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4127 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z773 u80 80),(R Z5107 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1762 u106 106),Z6362,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2574,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z2574,Z2574⟩⟩,⟨⟨(R Z192 u84 84),Z4519,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1148,(R (R Z5314 u84 84) u86 86),Z1148,Z1148⟩,⟨Z1943,(R (R Z6780 u16 16) u80 80),Z1943,Z1943⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7615 u58 58),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z366,(R Z4790 u84 84),Z366,Z366⟩,⟨Z1354,(R (R Z5482 u86 86) u103 103),Z1354,Z1354⟩,⟨Z2207,(R (R Z6940 u16 16) u80 80),Z2207,Z2207⟩,⟨Z3458,(R Z7806 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z558,(R Z4953 u86 86),Z558,Z558⟩,⟨(R u93 Z1486 93),Z6030,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R Z7345 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4172,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z930 u84 84) u86 86),(R Z5157 u103 103),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1821,Z6442,Z1821,Z1821⟩,⟨(R u113 Z2616 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z262,(R Z4591 u103 103),Z262,Z262⟩,⟨(R Z1198 u88 88),(R Z5340 u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1976 u104 104),Z6802,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u60 Z3072 60),(R Z7708 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4821,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,Z5536,Z1392,Z1392⟩,⟨Z2236,(R (R Z7072 u16 16) u80 80),Z2236,Z2236⟩,Z3566⟩,⟨⟨Z585,Z4981,Z585,Z585⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6106,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7402 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4265 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,(R Z5210 u86 86),Z988,Z988⟩,⟨Z1837,Z6586,Z1837,Z1837⟩,⟨(R u113 Z2726 113),Z7522,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z297 u86 86),Z4740,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5377 u84 84),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2034,Z6834,Z2034,Z2034⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7741 u104 104),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z499,(R Z4868 u103 103),Z499,Z499⟩,⟨Z1419,Z5612,Z1419,Z1419⟩,⟨(R u60 (R u42 Z2254 42) 60),(R Z7145 u104 104),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,Z3639⟩,⟨⟨(R Z614 u80 80),(R Z5030 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6190,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2494 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4075,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z719 u80 80),(R Z5090 u86 86),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6314 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z167,(R Z4390 u103 103),Z167,Z167⟩,⟨Z1009,Z5249,Z1009,Z1009⟩,⟨(R u45 Z1880 45),(R (R Z6733 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 Z2846 56),Z7584,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z349 u103 103),Z4773,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1337,(R Z5445 u86 86),Z1337,Z1337⟩,⟨(R u42 Z2145 42),(R Z6871 u58 58),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3373,Z7782,Z3373,Z3373⟩⟩,⟨⟨Z543,(R Z4929 u103 103),Z543,Z543⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5790 u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R Z7299 u16 16) u80 80) u104 104),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4134,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5119 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1788,Z6382,Z1788,Z1788⟩,⟨(R u49 Z2588 49),(R (R (R Z7471 u16 16) u58 58) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z218,Z4531,Z218,Z218⟩,⟨(R u24 Z1158 24),(R (R Z5318 u84 84) u86 86),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1949 u46 46),(R (R (R Z6785 u16 16) u80 80) u104 104),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2999,Z7621,Z2999,Z2999⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4799 u86 86),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1358,Z5511,Z1358,Z1358⟩,⟨Z2212,Z6982,Z2212,Z2212⟩,⟨Z3467,(R (R Z7811 u64 64) u104 104),Z3467,Z3467⟩⟩,⟨⟨Z562,(R (R Z4958 u86 86) u103 103),Z562,Z562⟩,⟨(R u93 Z1491 93),Z6046,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,(R Z7362 u104 104),Z2382,Z2382⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4203,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z934 u86 86),(R (R Z5193 u84 84) u86 86),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1825,Z6510,Z1825,Z1825⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7490,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z270,Z4604,Z270,Z270⟩,⟨(R u24 Z1204 24),(R Z5352 u84 84),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1986,Z6808,Z1986,Z1986⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7715 u58 58),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z460,(R Z4830 u103 103),Z460,Z460⟩,⟨Z1402,Z5546,Z1402,Z1402⟩,⟨Z2240,(R (R Z7078 u16 16) u80 80),Z2240,Z2240⟩,Z3589⟩,⟨⟨Z593,Z4986,Z593,Z593⟩,⟨(R u93 Z1527 93),Z6126,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z7406 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4284 u84 84) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z993,(R Z5216 u86 86),Z993,Z993⟩,⟨Z1847,(R Z6602 u104 104),Z1847,Z1847⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7533,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z308,Z4745,Z308,Z308⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R Z5391 u84 84) u103 103),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2039,Z6841,Z2039,Z2039⟩,⟨Z3317,(R (R Z7747 u64 64) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z508 u106 106),Z4904,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u60 Z1423 60),Z5653,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 (R u42 Z2258 42) 60),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,Z3645⟩,⟨⟨Z618,Z5059,Z618,Z618⟩,⟨(R u93 Z1593 93),Z6210,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3988 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4088,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z724,(R (R Z5094 u86 86) u103 103),Z724,Z724⟩,⟨Z1712,(R (R Z6322 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2551 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z178,(R Z4437 u103 103),Z178,Z178⟩,⟨(R u93 Z1083 93),(R Z5260 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),(R (R Z6749 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7601,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z353,Z4778,Z353,Z353⟩,⟨Z1345,(R (R Z5456 u86 86) u103 103),Z1345,Z1345⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R Z6886 u16 16) u80 80),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨Z3427,(R Z7798 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z547,(R Z4938 u84 84),Z547,Z547⟩,⟨(R u29 Z1469 29),Z5974,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4151,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5138,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1812 u103 103),Z6410,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2602 113),(R (R (R Z7476 u16 16) u58 58) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4556,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1186,(R Z5327 u84 84),Z1186,Z1186⟩,⟨Z1967,(R (R Z6789 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u127 Z3042 127),Z7688,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4804 u86 86),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1369,Z5521,Z1369,Z1369⟩,⟨Z2218,Z7003,Z2218,Z2218⟩,⟨Z3495,(R Z7824 u58 58),Z3495,Z3495⟩⟩,⟨⟨Z567,Z4967,Z567,Z567⟩,⟨(R (R u93 Z1499 93) u125 125),Z6066,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2393 45),(R Z7375 u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4223 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z959,(R Z5197 u84 84),Z959,Z959⟩,⟨Z1829,Z6546,Z1829,Z1829⟩,⟨(R (R Z2677 u84 84) u120 120),Z7496,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z282,Z4675,Z282,Z282⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5363 u84 84),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1999,Z6813,Z1999,Z1999⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R Z7722 u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4841 u103 103),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1409,(R Z5560 u103 103),Z1409,Z1409⟩,⟨(R u42 Z2244 42),Z7089,(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3614⟩,⟨⟨Z600,Z5003,Z600,Z600⟩,⟨(R u29 Z1554 29),Z6142,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2473,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2473,Z2473⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4319 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z997,Z5224,Z997,Z997⟩,⟨Z1854,(R Z6614 u104 104),Z1854,Z1854⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),Z7547,(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z320,Z4754,Z320,Z320⟩,⟨(R u93 Z1281 93),(R Z5419 u86 86),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2045,(R Z6848 u104 104),Z2045,Z2045⟩,⟨Z3333,(R Z7753 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z512,Z4908,Z512,Z512⟩,⟨(R u60 Z1428 60),Z5663,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2273,(R (R (R Z7199 u16 16) u58 58) u80 80),Z2273,Z2273⟩,Z3654⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5064,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6242,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),(R (R (R Z7441 u16 16) u58 58) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4103,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z750,Z5103,Z750,Z750⟩,⟨Z1751,(R (R (R Z6338 u16 16) u58 58) u80 80),Z1751,Z1751⟩,⟨(R u113 Z2555 113),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4452,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u24 Z1107 24),Z5279,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1931,(R Z6771 u104 104),Z1931,Z1931⟩,⟨(R u113 Z2921 113),(R Z7610 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4786 u84 84),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1349,(R Z5468 u86 86),Z1349,Z1349⟩,⟨Z2197,(R (R Z6935 u16 16) u80 80),Z2197,Z2197⟩,⟨Z3452,(R (R Z7802 u64 64) u104 104),Z3452,Z3452⟩⟩,⟨⟨Z554,(R Z4942 u84 84),Z554,Z554⟩,⟨(R u29 Z1478 29),Z5994,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2322 109),Z7307,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4159 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,Z5148,Z906,Z906⟩,⟨(R Z1817 u103 103),Z6426,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),(R (R (R Z7480 u16 16) u58 58) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z247,Z4567,Z247,Z247⟩,⟨Z1193,(R Z5331 u84 84),Z1193,Z1193⟩,⟨(R Z1972 u104 104),Z6795,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z3049 u124 124),Z7699,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4813,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1385,Z5527,Z1385,Z1385⟩,⟨Z2224,Z7022,Z2224,Z2224⟩,⟨Z3503,(R Z7834 u58 58),Z3503,Z3503⟩⟩,⟨⟨Z575,(R Z4971 u103 103),Z575,Z575⟩,⟨(R u29 Z1503 29),Z6082,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7391 u64 64),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4254 u84 84) u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z983 u84 84),(R Z5202 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1833,(R Z6570 u104 104),Z1833,Z1833⟩,⟨(R u113 Z2708 113),Z7513,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z291,(R Z4736 u86 86),Z291,Z291⟩,⟨(R u24 Z1212 24),(R Z5368 u84 84),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2003,Z6829,Z2003,Z2003⟩,⟨(R u127 Z3244 127),(R Z7733 u104 104),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z488,Z4853,Z488,Z488⟩,⟨Z1413,Z5593,Z1413,Z1413⟩,⟨Z2249,(R Z7099 u104 104),Z2249,Z2249⟩,Z3620⟩,⟨⟨Z607,(R Z5013 u103 103),Z607,Z607⟩,⟨(R u29 Z1567 29),(R Z6158 u58 58),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7417 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3875⟩⟩,⟨⟨⟨Z158,(R Z4334 u86 86),Z158,Z158⟩,⟨(R u24 Z1001 24),Z5230,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1864,Z6638,Z1864,Z1864⟩,⟨Z2787,Z7555,Z2787,Z2787⟩⟩,⟨⟨Z329,Z4759,Z329,Z329⟩,⟨Z1304,(R Z5426 u86 86),Z1304,Z1304⟩,⟨(R u56 Z2049 56),(R Z6856 u104 104),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3341,(R Z7769 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z524,(R Z4913 u103 103),Z524,Z524⟩,⟨(R u60 Z1433 60),Z5693,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7267 u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3675⟩,⟨⟨Z671,(R Z5075 u84 84),Z671,Z671⟩,⟨(R Z1655 u80 80),Z6270,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2516 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4060 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z696 u46 46),(R Z5083 u84 84),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6309 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z164,(R Z4351 u86 86),Z164,Z164⟩,⟨(R u24 Z1006 24),Z5241,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1870 u104 104),(R Z6690 u58 58),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u56 Z2841 56),(R Z7580 u104 104),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z343,Z4770,Z343,Z343⟩,⟨(R Z1333 u58 58),(R Z5438 u86 86),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u109 Z2128 109),(R Z6868 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3359,Z7776,Z3359,Z3359⟩⟩,⟨⟨Z539,Z4924,Z539,Z539⟩,⟨(R Z1460 u84 84),(R Z5762 u103 103),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2302 45),(R (R Z7291 u58 58) u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3683⟩⟩,⟨⟨⟨Z35,(R Z4128 u84 84),Z35,Z35⟩,⟨(R Z774 u80 80),Z5109,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1763 u106 106),Z6365,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2578 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z193 u84 84),Z4520,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u24 Z1153 24),(R (R Z5315 u84 84) u86 86),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R Z1945 u46 46),(R (R Z6782 u16 16) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7617 u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4791 u84 84) u103 103),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1355,(R (R Z5483 u86 86) u103 103),Z1355,Z1355⟩,⟨Z2209,(R (R Z6941 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3460,(R (R Z7807 u64 64) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z559,(R Z4954 u86 86),Z559,Z559⟩,⟨(R u93 Z1487 93),Z6034,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),Z7347,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4194 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z931 u84 84) u86 86),Z5159,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1822,Z6494,Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z263,(R Z4592 u103 103),Z263,Z263⟩,⟨(R Z1199 u88 88),(R Z5341 u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1981,(R Z6803 u58 58),Z1981,Z1981⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R Z7709 u58 58) u104 104),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4827,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z5537,Z1394,Z1394⟩,⟨Z2237,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2237,Z2237⟩,Z3570⟩,⟨⟨(R Z588 u16 16),Z4982,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,(R (R (R Z7403 u16 16) u80 80) u104 104),Z2435,Z2435⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4270 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z990 24),(R Z5211 u86 86),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1838,(R Z6589 u58 58),Z1838,Z1838⟩,⟨(R Z2731 u125 125),Z7524,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z298 u86 86),Z4741,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R (R Z5382 u84 84) u103 103),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2035,Z6835,Z2035,Z2035⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7742 u104 104),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z502,Z4871,Z502,Z502⟩,⟨(R u60 Z1420 60),(R Z5617 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u42 Z2255 42),Z7152,(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3641⟩,⟨⟨Z615,Z5042,Z615,Z615⟩,⟨(R u93 Z1590 93),Z6198,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2497 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4079,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z720 u80 80),(R Z5091 u86 86),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z172,(R Z4391 u103 103),Z172,Z172⟩,⟨Z1042,(R Z5250 u103 103),Z1042,Z1042⟩,⟨(R u45 Z1886 45),Z6734,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z7587 u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R Z350 u103 103),Z4774,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1341,(R Z5449 u86 86),Z1341,Z1341⟩,⟨(R u42 Z2151 42),Z6872,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3375,(R Z7784 u58 58),Z3375,Z3375⟩⟩,⟨⟨Z544,Z4931,Z544,Z544⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5791 u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2313 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4139,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5128,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1789,Z6386,Z1789,Z1789⟩,⟨(R u49 Z2589 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4535,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1160,(R (R (R Z5319 u84 84) u86 86) u103 103),Z1160,Z1160⟩,⟨Z1956,(R (R Z6786 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u60 Z3009 60),(R Z7622 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4800 u86 86),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1359,Z5512,Z1359,Z1359⟩,⟨Z2213,(R Z6984 u104 104),Z2213,Z2213⟩,⟨Z3488,Z7818,Z3488,Z3488⟩⟩,⟨⟨Z563,(R Z4960 u86 86),Z563,Z563⟩,⟨(R u93 Z1493 93),Z6050,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),(R Z7370 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3739⟩⟩,⟨⟨⟨Z88,Z4207,Z88,Z88⟩,⟨Z936,(R Z5194 u84 84),Z936,Z936⟩,⟨Z1826,Z6518,Z1826,Z1826⟩,⟨(R u60 Z2648 60),Z7492,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z273,(R Z4627 u103 103),Z273,Z273⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5353 u84 84),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1987,(R Z6810 u104 104),Z1987,Z1987⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),Z7718,(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u42 Z466 42),Z4832,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1406,(R Z5551 u103 103),Z1406,Z1406⟩,⟨Z2241,(R (R Z7080 u16 16) u80 80),Z2241,Z2241⟩,Z3591⟩,⟨⟨Z594,Z4991,Z594,Z594⟩,⟨(R u93 Z1529 93),Z6130,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7407 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4296 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z994 24),(R Z5217 u86 86),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1848,(R Z6606 u104 104),Z1848,Z1848⟩,⟨(R u56 Z2750 56),Z7535,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z309,Z4751,Z309,Z309⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z5392 u84 84) u103 103),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u56 Z2040 56),Z6842,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z3319,Z7748,Z3319,Z3319⟩⟩,⟨⟨(R Z509 u106 106),(R Z4905 u84 84),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1425,Z5654,Z1425,Z1425⟩,⟨(R u60 Z2259 60),(R (R Z7195 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3649⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5060,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6218,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2509 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3991 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4089 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z746 u16 16),(R Z5096 u86 86),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u42 Z1723 42),(R (R Z6326 u16 16) u80 80),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2552 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z180,(R Z4439 u103 103),Z180,Z180⟩,⟨(R u93 Z1088 93),Z5262,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1920 u103 103),(R Z6756 u104 104),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z7605 u104 104),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z354,Z4779,Z354,Z354⟩,⟨Z1346,(R Z5458 u86 86),Z1346,Z1346⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R Z6909 u104 104),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨Z3433,(R Z7799 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z548,(R Z4939 u84 84),Z548,Z548⟩,⟨(R u29 Z1471 29),Z5978,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2318 109),(R (R (R Z7304 u16 16) u58 58) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4152,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5139,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1813 u103 103),Z6414,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4558 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1187,(R Z5328 u84 84),Z1187,Z1187⟩,⟨Z1968,(R (R Z6791 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u127 Z3043 127),(R Z7689 u104 104),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z406,(R (R Z4805 u86 86) u103 103),Z406,Z406⟩,⟨Z1380,Z5522,Z1380,Z1380⟩,⟨Z2219,(R Z7009 u104 104),Z2219,Z2219⟩,⟨Z3498,(R Z7826 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z569,Z4968,Z569,Z569⟩,⟨Z1500,(R Z6070 u104 104),Z1500,Z1500⟩,⟨(R u45 Z2395 45),Z7378,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4224 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z960,(R Z5198 u84 84),Z960,Z960⟩,⟨Z1830,Z6550,Z1830,Z1830⟩,⟨(R (R Z2678 u84 84) u124 124),Z7497,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z284,Z4733,Z284,Z284⟩,⟨(R u24 Z1209 24),(R Z5364 u84 84),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2000,Z6814,Z2000,Z2000⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7723,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u42 Z477 42),Z4844,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1410,(R Z5561 u103 103),Z1410,Z1410⟩,⟨(R u60 (R u42 Z2245 42) 60),Z7090,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,Z3615⟩,⟨⟨Z601,(R Z5004 u103 103),Z601,Z601⟩,⟨(R u29 Z1555 29),Z6146,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2482 u104 104),(R (R Z7412 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4322 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z998,Z5226,Z998,Z998⟩,⟨Z1858,(R (R Z6618 u58 58) u104 104),Z1858,Z1858⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z7549 u58 58),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z321,Z4755,Z321,Z321⟩,⟨(R u93 Z1286 93),(R Z5420 u86 86),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2046 56),Z6849,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3335,Z7754,Z3335,Z3335⟩⟩,⟨⟨Z518,Z4909,Z518,Z518⟩,⟨(R u60 Z1429 60),Z5667,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2275,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2275,Z2275⟩,Z3656⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5065 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1645,Z6250,Z1645,Z1645⟩,⟨(R u113 Z2513 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4104,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z767,Z5104,Z767,Z767⟩,⟨(R Z1759 u106 106),(R (R Z6342 u16 16) u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2556 113),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z189,Z4471,Z189,Z189⟩,⟨(R u24 Z1108 24),(R Z5286 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1936,Z6772,Z1936,Z1936⟩,⟨(R u113 Z2927 113),(R (R Z7611 u64 64) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z360,(R Z4787 u84 84),Z360,Z360⟩,⟨Z1350,(R (R Z5473 u86 86) u103 103),Z1350,Z1350⟩,⟨Z2198,(R (R Z6936 u16 16) u80 80),Z2198,Z2198⟩,⟨Z3454,(R Z7803 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z555,(R (R Z4944 u84 84) u103 103),Z555,Z555⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5998 u104 104),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2324 109),Z7311,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4160 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,(R Z5149 u103 103),Z907,Z907⟩,⟨Z1818,Z6430,Z1818,Z1818⟩,⟨(R u113 Z2613 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z255,Z4568,Z255,Z255⟩,⟨(R Z1195 u88 88),(R (R Z5332 u84 84) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1973 u104 104),Z6799,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u60 Z3060 60),(R Z7705 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4815,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z5532,Z1388,Z1388⟩,⟨Z2225,Z7054,Z2225,Z2225⟩,⟨Z3505,(R Z7836 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z579,Z4973,Z579,Z579⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6086,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2412 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4256 u84 84) u86 86),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z984 u84 84),(R Z5203 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1834,Z6574,Z1834,Z1834⟩,⟨(R u113 Z2713 113),Z7516,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4737,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u24 Z1213 24),(R Z5373 u84 84),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2031,Z6830,Z2031,Z2031⟩,⟨(R u127 Z3245 127),Z7736,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z491,Z4854,Z491,Z491⟩,⟨Z1414,(R Z5600 u103 103),Z1414,Z1414⟩,⟨(R u60 Z2250 60),Z7101,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3632⟩,⟨⟨Z611,Z5016,Z611,Z611⟩,⟨(R u93 Z1580 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7418 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3876⟩⟩,⟨⟨⟨Z159,(R Z4335 u86 86),Z159,Z159⟩,⟨(R u24 Z1002 24),Z5236,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1865 u104 104),Z6658,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u56 Z2797 56),(R Z7556 u64 64),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z331,(R Z4760 u103 103),Z331,Z331⟩,⟨Z1307,(R Z5432 u86 86),Z1307,Z1307⟩,⟨(R u56 Z2050 56),(R Z6857 u104 104),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3351,(R Z7770 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z525,Z4915,Z525,Z525⟩,⟨Z1440,(R Z5717 u103 103),Z1440,Z1440⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7269 u58 58) u104 104),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3677⟩,⟨⟨Z688,(R Z5077 u84 84),Z688,Z688⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6282 u58 58),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z4031⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26860 ok26860)
