import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2460513 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (lf 837765199746654370) (lf 58829979607107) (lf 6644359207)) (node (node (lf 117110136348821) (lf 3473779) (lf 117110136348821) (lf 117110136348821)) (lf 1080961229026328744) (lf 62127843434569) (lf 139104396091565)) (node (lf 12684861595) (lf 1548349) (lf 52233044189259) (lf 208915598770236)) (node (lf 10773348923201055662114) (lf 6644392003) (lf 6510338079) (lf 3244315))) (node (node (node (lf 368669) (lf 3375445) (lf 368669) (lf 368669)) (lf 11879686315) (lf 1053962173398221003) (lf 59930565173323)) (node (node (lf 10330428896601853558792) (lf 3408255) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339638464533) (lf 132505178579145) (lf 909419)) (node (lf 6375596059) (lf 139100906021045) (lf 122060556427418) (lf 210014103650366)) (node (lf 2751782947) (lf 55531042086981) (lf 1585320401457348640) (lf 3424553))) (node (node (node (lf 1543675923) (lf 3473761) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 14027432133) (lf 1941613)) (node (node (lf 32437673631771) (lf 128658162139236) (lf 32437673631771) (lf 32437673631771)) (lf 1396149973103820822) (lf 1531274456545771588) (lf 13577312605488510795824)) (node (lf 53328528793629) (lf 516127) (lf 53332555767837) (lf 3449251)) (node (lf 10920724715757726105608) (lf 1026937276964839618) (lf 8302034753247350751392) (lf 3473717))) (node (node (node (lf 46732801122323) (lf 3391851) (lf 46732801122323) (lf 46732801122323)) (lf 1450033) (lf 7449731143) (lf 68726792429613)) (node (lf 837756402579759250) (lf 34638710399003) (lf 1826967) (lf 141303419314385)) (node (lf 2886000675) (lf 17248526513) (lf 139103322218709) (lf 3244303)) (node (lf 58827026554915) (lf 1477224663142154248) (lf 59930162520101) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3293515) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 113813212455107) (lf 196819963920422)) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 62128917192781) (lf 9298240007368016167084)) (node (lf 14832378013) (lf 68723570860077) (lf 52232909905995) (lf 141304224522429)) (node (lf 99517413499043) (lf 13624729795) (lf 15101321435) (lf 3244321))) (node (node (node (lf 1679517) (lf 3490133) (lf 1679517) (lf 1679517)) (lf 11879686309) (lf 6241755211) (lf 58830516477995)) (node (node (lf 84122774184073) (lf 3539327) (lf 84122774184073) (lf 84122774184073)) (lf 11363464594523139899412) (lf 1080978823360118984) (lf 7449960495)) (node (lf 10805829787) (lf 12685058205) (lf 1810525) (lf 17248952545)) (node (lf 335911) (lf 112713432342723) (lf 123710025212113) (lf 3162411))) (node (node (node (lf 1812127763) (lf 3391845) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 15906480325) (lf 62129722712109)) (node (node (lf 50031738707987) (lf 1966192) (lf 50031738707987) (lf 50031738707987)) (lf 3825639465) (lf 1531274456545656852) (lf 141303419363565)) (node (lf 1297089471455674396) (lf 12819341497) (lf 68725718556701) (lf 3383707)) (node (lf 128104447402149) (lf 5302198343) (lf 9445746396616225063072) (lf 3408183))) (node (node (node (lf 46732801187861) (lf 3309933) (lf 46732801187861) (lf 46732801187861)) (lf 1369155862660497452) (lf 14027448519) (lf 139104396091627)) (node (lf 2214830107) (lf 11584834534455804051482) (lf 14564368585) (lf 9445818464107210014896)) (node (lf 11476967587) (lf 1153025970829459616) (lf 139103053717709) (lf 3178773)) (node (lf 10994736874783114616866) (lf 128107668906181) (lf 1603336999258325028) (lf 3178821)))) (node (node (node (node (lf 40134926082057) (lf 3211601) (lf 40134926082057) (lf 40134926082057)) (lf 7315234859) (lf 129206375243971) (lf 128108474212521)) (node (node (lf 10268893331) (lf 3391869) (lf 10268893331) (lf 10268893331)) (lf 3959840803) (lf 12396716473473078771788) (lf 1957999)) (node (lf 8117414157133615939732) (lf 11658617006051033448476) (lf 12765570287955624935450) (lf 140754468700348)) (node (lf 125905692598437) (lf 46734143692867) (lf 15101321375) (lf 3424547))) (node (node (node (lf 647199) (lf 3440987) (lf 647199) (lf 647199)) (lf 15906218149) (lf 7315529805) (lf 13355938164155175485482)) (node (node (lf 119307817394325) (lf 1376296) (lf 119307817394325) (lf 119307817394325)) (lf 103915996881045) (lf 5704933443) (lf 132507192090799)) (node (lf 10671579287) (lf 139100905971885) (lf 53332555816989) (lf 3195139)) (node (lf 96218610196643) (lf 125907840311491) (lf 123709890961617) (lf 3326251))) (node (node (node (lf 10134659219) (lf 3539301) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 5436465227) (lf 68726792478797)) (node (lf 120407194837147) (lf 1405154423310975000) (lf 120960776315076) (lf 132507192074449)) (node (lf 15100813469) (lf 12819308705) (lf 139103322218715) (lf 3178765)) (node (lf 6789194545579406164104) (lf 13893181639) (lf 6778806307) (lf 3522871))) (node (node (node (lf 99516071190675) (lf 3408241) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849709) (lf 14966972619) (lf 130307900350669)) (node (lf 2214830101) (lf 105016045559963) (lf 14564270233) (lf 9445818463007429755056)) (node (lf 29139809902627) (lf 1597507) (lf 9298167940976811344028) (lf 3227927)) (node (lf 129204361732267) (lf 7969930299079227113608) (lf 130307766132901) (lf 3211591)))) (node (node (node (node (lf 110512261243017) (lf 3195219) (lf 110512261243017) (lf 110512261243017)) (lf 4094009381) (lf 129207314800843) (lf 128108407095464)) (node (node (lf 1253401) (lf 3506557) (lf 1253401) (lf 1253401)) (lf 33538661834773) (lf 123709085573321) (lf 7584211023)) (node (lf 4228128799) (lf 12685107357) (lf 122610379350171) (lf 25636487262)) (node (lf 1026915284316102818) (lf 55531042021443) (lf 1843297) (lf 3227941))) (node (node (node (lf 1695903) (lf 3318163) (lf 1695903) (lf 1695903)) (lf 3288719403) (lf 14027432139) (lf 130857723322538)) (node (node (lf 7969822186296669536392) (lf 1638472) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366241058964) (lf 12470404363979179180050) (lf 131407344681134)) (node (lf 14966579351) (lf 516155) (lf 68725718605901) (lf 3293443)) (node (lf 11678310562) (lf 125908377215173) (lf 123709890896033) (lf 3309873))) (node (node (node (lf 1220629) (lf 3457383) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 5302214727) (lf 62129722662957)) (node (lf 102815008776339) (lf 12416524441) (lf 990910679573102740) (lf 141303419347177)) (node (lf 2617548835) (lf 17248542881) (lf 121510733455517) (lf 3293453)) (node (lf 8560118009301034123400) (lf 44535120453701) (lf 7181459523) (lf 3440955))) (node (node (node (lf 117110136283283) (lf 3506545) (lf 117110136283283) (lf 117110136283283)) (lf 11879686313) (lf 16040845519) (lf 139104396091621)) (node (lf 6241361941) (lf 104466222637210) (lf 123709622395033) (lf 203416228479026)) (node (lf 55528357437477) (lf 6644342851) (lf 1826911) (lf 3490073)) (node (lf 102816082649251) (lf 8560262142083443753096) (lf 129757943210148) (lf 3408201))))) (node (node (node (node (node (lf 548883) (lf 3195211) (lf 548883) (lf 548883)) (lf 1053937981860438178) (lf 12175256455500821782594) (lf 196819964149830)) (node (node (lf 810733705035423890) (lf 3506547) (lf 810733705035423890) (lf 810733705035423890)) (lf 434227) (lf 62128917192783) (lf 139104127590605)) (node (lf 14832345243) (lf 33539064504365) (lf 52233044189211) (lf 208915598639164)) (node (lf 95119098552483) (lf 97322144410151951708749891) (lf 6376087631) (lf 3277083))) (node (node (node (lf 630813) (lf 3391829) (lf 630813) (lf 630813)) (lf 11611234469) (lf 1679437) (lf 59930565173291)) (node (node (lf 10330428900450345598984) (lf 3441023) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464596172608782372) (lf 132506252353741) (lf 7449960527)) (node (lf 4228112407) (lf 139100906021037) (lf 999920078253801626) (lf 141304224686305)) (node (lf 2751782947) (lf 11953868503918762827842) (lf 12986944728738600452128) (lf 3457321))) (node (node (node (lf 1812111379) (lf 3490145) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 14832771277) (lf 62129722712165)) (node (node (lf 50031738724379) (lf 1867876) (lf 50031738724379) (lf 50031738724379)) (lf 1396146674166186006) (lf 1531274456545771540) (lf 1657386792661942320)) (node (lf 53328528793625) (lf 12819325103) (lf 68725987057741) (lf 3482023)) (node (lf 10920724719606218145800) (lf 1026937276964864197) (lf 9445746397716005191840) (lf 3506485))) (node (node (node (lf 29139004497941) (lf 3441003) (lf 29139004497941) (lf 29139004497941)) (lf 62125695688745) (lf 7449862223) (lf 110016382146554406048989228)) (node (lf 981871590655615122) (lf 33539064487963) (lf 1630359) (lf 141303419314353)) (node (lf 6644129827) (lf 17248526497) (lf 123709890928797) (lf 3260687)) (node (lf 58827831894059) (lf 1477224663142137864) (lf 59930162274341) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (lf 3288703019) (lf 120410416455883) (lf 1612349146315407398)) (node (node (lf 1677910035) (lf 3187075) (lf 1677910035) (lf 1677910035)) (lf 483379) (lf 62128917192777) (lf 8855504637150434525356)) (node (lf 12684861589) (lf 68723570860061) (lf 50033349713947) (lf 139104127525053)) (node (lf 125905692565667) (lf 111063963566275) (lf 123710025195727) (lf 3277089))) (node (node (node (lf 1679533) (lf 3539285) (lf 1679533) (lf 1679533)) (lf 12685025453) (lf 7315497035) (lf 13355938164705535475786)) (node (node (lf 101715094462613) (lf 1245208) (lf 101715094462613) (lf 101715094462613)) (lf 11363464596172608667668) (lf 1080987069898670284) (lf 909391)) (node (lf 10805829783) (lf 16980091061) (lf 53332555817045) (lf 141304157569248)) (node (lf 3154436131) (lf 117111478853827) (lf 141302345490653) (lf 3195179))) (node (node (node (lf 5570224147) (lf 3424613) (lf 5570224147) (lf 5570224147)) (lf 7449600047) (lf 15906611405) (lf 68726792478821)) (node (node (lf 10404224882845128286226) (lf 2064508) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825639449) (lf 121510599237829) (lf 132507192107217)) (node (lf 10805829785) (lf 12819341473) (lf 105180088500219139439820828) (lf 3178761)) (node (lf 128105521160359) (lf 1468216364308684866) (lf 827491) (lf 3424567))) (node (node (node (lf 10182836931263069331474) (lf 3342701) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1369155862660481064) (lf 14966989007) (lf 132507057873101)) (node (lf 1946378261) (lf 11584834534455803985946) (lf 14564368537) (lf 8892402629997261095088)) (node (lf 11476983971) (lf 1153025970829394080) (lf 139103053717661) (lf 3227925)) (node (lf 10994736881380318609451) (lf 128106595131529) (lf 13134568224772871192612) (lf 3227973)))) (node (node (node (node (lf 145138219417609) (lf 3244369) (lf 145138219417609) (lf 145138219417609)) (lf 3288703013) (lf 129207314784459) (lf 132506789159081)) (node (node (lf 10671562903) (lf 3416479) (lf 10671562903) (lf 10671562903)) (lf 3959840787) (lf 114912858317001) (lf 7584211051)) (node (lf 1302559) (lf 11658900734477227884572) (lf 12765561280206010400794) (lf 139104060407996)) (node (lf 125906229469349) (lf 55530236715075) (lf 14967070927) (lf 3457315))) (node (node (node (lf 647215) (lf 3490139) (lf 647215) (lf 647215)) (lf 15906349229) (lf 6241755205) (lf 130307900137643)) (node (node (lf 119309428007061) (lf 102266661453876) (lf 119309428007061) (lf 119309428007061)) (lf 103366442524836) (lf 5704933395) (lf 131957436268750)) (node (lf 12819095707) (lf 139100905971869) (lf 51133398294605) (lf 3219847)) (node (lf 95668787273890) (lf 125908377182403) (lf 141302345474265) (lf 3522861))) (node (node (node (lf 10403094675) (lf 3359079) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 5436465223) (lf 68726792478765)) (node (lf 102814874558611) (lf 12416622761) (lf 120960776315028) (lf 132507192074417)) (node (lf 15100813465) (lf 17248542905) (lf 123709890977949) (lf 3195149)) (node (lf 8560118009301034123428) (lf 13893165251) (lf 876643) (lf 3211577))) (node (node (node (lf 117108257235091) (lf 3441009) (lf 117108257235091) (lf 117108257235091)) (lf 11879702697) (lf 16040714443) (lf 130307900350637)) (node (lf 4093911069) (lf 103916399583387) (lf 123709622493385) (lf 811091)) (node (lf 55528088969251) (lf 4765294659) (lf 9298167940976811278492) (lf 3408153)) (node (lf 102815948431523) (lf 8560226109437932765320) (lf 128108474179749) (lf 3227975)))) (node (node (node (node (lf 11275534473) (lf 3227987) (lf 11275534473) (lf 11275534473)) (lf 7315234853) (lf 129207314768067) (lf 131957033337000)) (node (node (lf 13745439023113) (lf 3539325) (lf 13745439023113) (lf 13745439023113)) (lf 29140480991253) (lf 132505178595529) (lf 7584210991)) (node (lf 6375612447) (lf 16980091067) (lf 121510733373595) (lf 25636487230)) (node (lf 1026919682362613922) (lf 46734412161093) (lf 53332690051153) (lf 3309861))) (node (node (node (lf 1695919) (lf 3375457) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 13758980293) (lf 1071986469458493610)) (node (node (lf 7969822190145161576584) (lf 1736788) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163456660) (lf 1744981) (lf 1974385)) (node (lf 14966841503) (lf 4228341807) (lf 68725718605853) (lf 3326211)) (node (lf 1384489) (lf 125908377247941) (lf 141302345441489) (lf 3375413))) (node (node (node (lf 29138736029715) (lf 3506535) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 6375989323) (lf 68727060930637)) (node (lf 120407194820755) (lf 101716906541208) (lf 1827033) (lf 132507057856721)) (node (lf 2885984291) (lf 12685090993) (lf 139103053766861) (lf 3326221)) (node (lf 8560118009301034107016) (lf 1477224663142154308) (lf 7181459491) (lf 3506491))) (node (node (node (lf 99516339658901) (lf 3359091) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833321) (lf 8781650092566125297862) (lf 132507057823949)) (node (lf 6241624093) (lf 855787295844155546) (lf 1008925627771322520) (lf 2072701)) (node (lf 55528894308389) (lf 5033746499) (lf 6510338139) (lf 3522841)) (node (lf 129204361715875) (lf 1663051) (lf 127558718357668) (lf 3424585))))) (node (node (node (node (node (lf 548899) (lf 3244363) (lf 548899) (lf 548899)) (lf 1053944578930204834) (lf 12175328513094859710530) (lf 196819964149798)) (node (node (lf 954848893111279762) (lf 3539315) (lf 954848893111279762) (lf 954848893111279762)) (lf 3959857203) (lf 53331750395977) (lf 139104127590573)) (node (lf 10805813397) (lf 33539064504349) (lf 51133398278219) (lf 1711436585126035516)) (node (lf 99517145063587) (lf 13356277955) (lf 6376087583) (lf 3178785))) (node (node (node (lf 147339658756124) (lf 3424597) (lf 147339658756124) (lf 147339658756124)) (lf 12684992683) (lf 5436448843) (lf 59930564976683)) (node (node (lf 10330428900450345582600) (lf 3473791) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11363464596172608782356) (lf 132506252353737) (lf 7449960495)) (node (lf 6375596055) (lf 139100906021021) (lf 120960977551514) (lf 17249050865)) (node (lf 3154452519) (lf 11953940561512800755778) (lf 1585320401457250336) (lf 3506473))) (node (node (node (lf 3422724115) (lf 3514795) (lf 3422724115) (lf 3422724115)) (lf 7449468971) (lf 15906513101) (lf 68727060930667)) (node (node (lf 32437673615379) (lf 131957099724906) (lf 32437673615379) (lf 32437673615379)) (lf 1396149972701069334) (lf 1531270608053633044) (lf 1657386792527724592)) (node (lf 53328528777241) (lf 12819325087) (lf 68725987057693) (lf 3514795)) (node (lf 10920724719606218129416) (lf 1630279) (lf 9445746397716005126304) (lf 3522869))) (node (node (node (lf 46731190542357) (lf 3457387) (lf 46731190542357) (lf 46731190542357)) (lf 62125695672361) (lf 100949364644900102929465414) (lf 110016824868412175078228012)) (node (lf 981886983952629915) (lf 34638576115755) (lf 122060287819926) (lf 132506789224625)) (node (lf 87650737709102135901454371) (lf 855787295642878112) (lf 139103322218701) (lf 3293455)) (node (lf 58827831861283) (lf 128106595147973) (lf 1603340847750594628) (lf 3359043)))) (node (node (node (node (lf 1597603) (lf 3359055) (lf 1597603) (lf 1597603)) (lf 3020251173) (lf 129206509478091) (lf 132506789388489)) (node (node (lf 2080579607) (lf 3219847) (lf 2080579607) (lf 2080579607)) (lf 417827) (lf 12396644407632502292552) (lf 9298240007368015970476)) (node (lf 14832345237) (lf 68723570810925) (lf 12765570287955625001034) (lf 140754468831452)) (node (lf 125906229436579) (lf 1613893) (lf 123710025195679) (lf 3359011))) (node (node (node (lf 13691617436) (lf 3359067) (lf 13691617436) (lf 13691617436)) (lf 15906250925) (lf 5436448837) (lf 13355938164705535475754)) (node (node (lf 119307817394327) (lf 123156577386536) (lf 119307817394327) (lf 119307817394327)) (lf 103916265447573) (lf 1080987069898653896) (lf 909359)) (node (lf 12819112095) (lf 16980091053) (lf 53332555817037) (lf 3162371)) (node (lf 319523) (lf 125907571876035) (lf 123710025113761) (lf 3244331))) (node (node (node (lf 3422773267) (lf 3457381) (lf 3422773267) (lf 3422773267)) (lf 11879702699) (lf 8707854109071898132676) (lf 59930565189709)) (node (lf 10404368998033204142098) (lf 3825541145) (lf 121510599237781) (lf 132507192107185)) (node (lf 15100813471) (lf 17248542909) (lf 123709890978005) (lf 3211529)) (node (lf 128104984289445) (lf 113812943986883) (lf 7181475939) (lf 3473719))) (node (node (node (lf 10182981046451145187346) (lf 3285391) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 97318524526761) (lf 16040730831) (lf 132507057873069)) (node (lf 4093878299) (lf 11584825526706189451290) (lf 15101272265) (lf 9445818464107209818288)) (node (lf 93469629776035) (lf 1153025970560958624) (lf 9298167940976811344076) (lf 3277077)) (node (lf 96218878664867) (lf 128107668971721) (lf 1603340847750348836) (lf 3342661)))) (node (node (node (node (lf 145140366901257) (lf 3342673) (lf 145140366901257) (lf 145140366901257)) (lf 4094042157) (lf 120410416439491) (lf 131957033566408)) (node (node (lf 10671546515) (lf 3441021) (lf 10671546515) (lf 10671546515)) (lf 1482805) (lf 123709085573325) (lf 7584211051)) (node (lf 2214846491) (lf 12685107381) (lf 12765570287405265141786) (lf 1153060608667254972)) (node (lf 125906229502117) (lf 46734412128323) (lf 14967070879) (lf 3522851))) (node (node (node (lf 148439304618014) (lf 3277149) (lf 148439304618014) (lf 148439304618014)) (lf 8707709976289488486564) (lf 7315497029) (lf 131407411765419)) (node (node (lf 6789122479188201341064) (lf 1474612) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366442524820) (lf 6107586627) (lf 131957436268718)) (node (lf 14966579355) (lf 9298010295745849426076) (lf 68725718605909) (lf 3227907)) (node (lf 11275657378) (lf 117111747322053) (lf 123709890961569) (lf 3178801))) (node (node (node (lf 10403111059) (lf 3408231) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 6376005711) (lf 68727060930661)) (node (lf 120407060603027) (lf 12416622745) (lf 118761551593620) (lf 141303419363537)) (node (lf 1008894837821505688) (lf 12819243169) (lf 121510733455565) (lf 3244301)) (node (lf 8560081976655523119240) (lf 113263121064130) (lf 811075) (lf 3359035))) (node (node (node (lf 99516339626131) (lf 3457393) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849705) (lf 14966972615) (lf 139104127639757)) (node (lf 6241394717) (lf 105015911211163) (lf 123709622493337) (lf 811059)) (node (lf 55528894275619) (lf 5033730115) (lf 9298154428528259072156) (lf 3424537)) (node (lf 129204227498147) (lf 8560262138234951729288) (lf 130307497435301) (lf 3342663)))) (node (node (node (node (lf 13423018121) (lf 3277139) (lf 13423018121) (lf 13423018121)) (lf 7315365933) (lf 981897982156300482) (lf 1925227)) (node (node (lf 31338296188951) (lf 3359103) (lf 31338296188951) (lf 31338296188951)) (lf 33538930286629) (lf 132506252353743) (lf 7584211023)) (node (lf 2080595991) (lf 103916399665325) (lf 122610245001371) (lf 25636356158)) (node (lf 1026919682631049378) (lf 55530505183301) (lf 53332690051105) (lf 3375401))) (node (node (node (lf 13825851550) (lf 3408225) (lf 13825851550) (lf 13825851550)) (lf 4228259887) (lf 14832738507) (lf 129758144315562)) (node (node (lf 7969822190145161560200) (lf 1785946) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228325415) (lf 51132995624981) (lf 1657386792662171728)) (node (lf 8191210140627843104918) (lf 4228341791) (lf 53332555767885) (lf 3350935)) (node (lf 26940786663461) (lf 954875284611965122) (lf 123709622460577) (lf 3391797))) (node (node (node (lf 46730922074131) (lf 3539303) (lf 46730922074131) (lf 46730922074131)) (lf 16040583343) (lf 7449731147) (lf 68727060930605)) (node (lf 120409073901723) (lf 1531963) (lf 1777815) (lf 132507057856689)) (node (lf 3422855203) (lf 17248526521) (lf 139103053766813) (lf 3162383)) (node (lf 1400875) (lf 12101424440460528091144) (lf 1876069) (lf 3522875))) (node (node (node (lf 117108525703317) (lf 3391859) (lf 117108525703317) (lf 117108525703317)) (lf 16174686381) (lf 1712209) (lf 132507057823917)) (node (lf 10805813403) (lf 103366643761306) (lf 1794139) (lf 68726792364093)) (node (lf 55528894341157) (lf 5570617411) (lf 53332690034719) (lf 3162395)) (node (lf 129205167055019) (lf 58829979623499) (lf 129757741613220) (lf 3457353))))) (node (node (node (node (node (lf 141841429446674) (lf 3260747) (lf 141841429446674) (lf 141841429446674)) (lf 1053944579064422562) (lf 12175328519692063703115) (lf 196819158614054)) (node (node (lf 954862087519248530) (lf 3252619) (lf 954862087519248530) (lf 954862087519248530)) (lf 3557187619) (lf 62127843418185) (lf 9298240007368016167116)) (node (lf 12684894365) (lf 68723570860085) (lf 51133398278171) (lf 141304224653533)) (node (lf 125905424130211) (lf 13624713411) (lf 12913153249393756454942) (lf 3211553))) (node (node (node (lf 1417373) (lf 3473749) (lf 1417373) (lf 1417373)) (lf 15906218155) (lf 5167996997) (lf 61030076801067)) (node (node (lf 88520954929301) (lf 3506559) (lf 88520954929301) (lf 88520954929301)) (lf 11363446580124630417428) (lf 1008921229322191048) (lf 7449960527)) (node (lf 6375858207) (lf 12685058221) (lf 122060489179290) (lf 17249050849)) (node (lf 3154452519) (lf 11953940565911115702338) (lf 1585320401323032608) (lf 3522857))) (node (node (node (lf 5570207763) (lf 3375461) (lf 5570207763) (lf 5570207763)) (lf 4228243495) (lf 14832738501) (lf 62129722712141)) (node (node (lf 50031738740763) (lf 1917034) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 12544200348022960848916) (lf 132507192107241)) (node (lf 1297054836638056472) (lf 105015844126878) (lf 68725718556749) (lf 3547567)) (node (lf 97318121824421) (lf 4899528771) (lf 9445746397715736690848) (lf 3359031))) (node (node (node (lf 46732801155093) (lf 3539307) (lf 46732801155093) (lf 46732801155093)) (lf 1369121227842879528) (lf 14027448523) (lf 132507057873125)) (node (lf 1286173) (lf 11584834534455804051498) (lf 15101272277) (lf 9445818464107210014928)) (node (lf 11208532131) (lf 1153025970829459632) (lf 139103322218653) (lf 3326223)) (node (lf 10994520702001000833058) (lf 128107132035269) (lf 1603340847750594596) (lf 3391811)))) (node (node (node (node (lf 13020446866) (lf 3178833) (lf 13020446866) (lf 13020446866)) (lf 4094009387) (lf 120410282221763) (lf 132506789388457)) (node (node (lf 1252017190694215698) (lf 3375485) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 417811) (lf 12396716465226540220488) (lf 9298226494919463764140)) (node (lf 14832607389) (lf 68723570810909) (lf 12765570287955625000986) (lf 140754468831420)) (node (lf 99517413531813) (lf 42336097181763) (lf 15101321423) (lf 3391779))) (node (node (node (lf 385055) (lf 3391835) (lf 385055) (lf 385055)) (lf 12684992677) (lf 6241787981) (lf 13355938164705535279146)) (node (node (lf 101715631349909) (lf 131952670539816) (lf 101715631349909) (lf 101715631349909)) (lf 101716973625493) (lf 6107603027) (lf 132507192090831)) (node (lf 14966595743) (lf 16980091037) (lf 68725987057755) (lf 3187075)) (node (lf 385063) (lf 117111747289283) (lf 141302345490593) (lf 3309867))) (node (node (node (lf 5570256915) (lf 3506533) (lf 5570256915) (lf 5570256915)) (lf 12819243183) (lf 1695823) (lf 59930565189677)) (node (lf 102815008792731) (lf 31339638497305) (lf 121510330671253) (lf 141303419363561)) (node (lf 10805813401) (lf 12819308721) (lf 123709890977997) (lf 3227913)) (node (lf 128105521225897) (lf 13490512067) (lf 6778806339) (lf 3506487))) (node (node (node (lf 86321931657363) (lf 3375473) (lf 86321931657363) (lf 86321931657363)) (lf 11879702701) (lf 13893198023) (lf 139104127639781)) (node (lf 6241361947) (lf 11584834533905444192282) (lf 15101272217) (lf 9445818464106941382832)) (node (lf 1351717) (lf 1153024871049330848) (lf 8265136760400524181660) (lf 3211543)) (node (lf 102816082665643) (lf 8560262142083443769540) (lf 130307766132933) (lf 3162439)))) (node (node (node (node (lf 145140367032329) (lf 3162451) (lf 145140367032329) (lf 145140367032329)) (lf 7315267629) (lf 129206509461699) (lf 131957033566376)) (node (node (lf 86871620378770) (lf 3473789) (lf 86871620378770) (lf 86871620378770)) (lf 33538661834789) (lf 132505178595533) (lf 925807)) (node (lf 2214846487) (lf 12685107373) (lf 122610379350219) (lf 7449862207)) (node (lf 810742502202319010) (lf 55530505150531) (lf 1008928926708908190) (lf 3178789))) (node (node (node (lf 1433759) (lf 3277151) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 7315628109) (lf 130857723322570)) (node (node (lf 7969822190145161576596) (lf 1523770) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101167217803412) (lf 6107586579) (lf 131957436039342)) (node (lf 12819095703) (lf 1564735) (lf 51133398294557) (lf 3260675)) (node (lf 11678318759) (lf 125907840344261) (lf 141302345474257) (lf 3211569))) (node (node (node (lf 84672462880915) (lf 3424615) (lf 84672462880915) (lf 84672462880915)) (lf 16040452267) (lf 7449747535) (lf 62129722662989)) (node (lf 120409073885339) (lf 101716973658265) (lf 120960574849172) (lf 132507191877809)) (node (lf 1335331) (lf 17248542897) (lf 139103053766869) (lf 3260685)) (node (lf 8560118005452542083208) (lf 1646665) (lf 811043) (lf 3391803))) (node (node (node (lf 117108525670547) (lf 3482023) (lf 117108525670547) (lf 117108525670547)) (lf 16174686383) (lf 16040714439) (lf 139104127639725)) (node (lf 4093878293) (lf 104466222637226) (lf 119311307448473) (lf 679987)) (node (lf 29140078370853) (lf 5570601027) (lf 9298167940976408625308) (lf 3473689)) (node (lf 129205167038635) (lf 8560262142083443769480) (lf 129757943210180) (lf 3375433)))) (node (node (node (node (lf 13423149193) (lf 3342675) (lf 13423149193) (lf 13423149193)) (lf 90673421238059478307651620) (lf 1053955576194228418) (lf 61030211084331)) (node (node (lf 18143619751945) (lf 3383707) (lf 18143619751945) (lf 18143619751945)) (lf 33538930286613) (lf 123709085556937) (lf 7584210991)) (node (lf 4228112411) (lf 103916399665309) (lf 122060556427466) (lf 210014103650366)) (node (lf 1368103) (lf 55531042054213) (lf 1585320401457348688) (lf 3408169))) (node (node (node (lf 1204243) (lf 3440993) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 15906480331) (lf 130857655943338)) (node (node (lf 1269787) (lf 1835104) (lf 1269787) (lf 1269787)) (lf 1396149973103820838) (lf 46734814781461) (lf 1657386792662171696)) (node (lf 1318945) (lf 516143) (lf 68725987057749) (lf 3416479)) (node (lf 10920724719606218145828) (lf 1026932878649893058) (lf 9445746397716005191888) (lf 3424565))) (node (node (node (lf 29139004465171) (lf 3359083) (lf 29139004465171) (lf 29139004465171)) (lf 8781505959783715651750) (lf 6375989319) (lf 68726792429645)) (node (lf 120409073868947) (lf 34638710399019) (lf 14966907031) (lf 141303419347153)) (node (lf 6644080675) (lf 12685025441) (lf 123709890928845) (lf 3211535)) (node (lf 58827831877675) (lf 1477220814650114056) (lf 59930162520133) (lf 3277117))) (node (node (node (lf 117110136316053) (lf 3424627) (lf 117110136316053) (lf 117110136316053)) (lf 16174686377) (lf 53331750412361) (lf 139104396091597)) (node (lf 10537361557) (lf 104466155389082) (lf 52233044189267) (lf 208915598770268)) (node (lf 10773132750418941878306) (lf 5570650179) (lf 6510338127) (lf 3195163)) (node (lf 129205167022243) (lf 58829979639883) (lf 1062977070777794724) (lf 3490121))))))
set_option maxRecDepth 524288 in
private def p2460513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe1c20f49a38c06268c2f24a97850a0a8a54ac4c1109a17a2549c16f12352096444882490972224425477591121dd242cc859114929fe32a8a7e952322543fdc8890ff52a3e07985a0951b174c3508a408fa31f8c3e84a8b8e4a1bb2544c6910c712a1e16c8364950b0cdc38d4a838b961a5c495c6f90e3224ac43f4a7d94fa228a540c3c512fd29fe37f889514fb222442b897e94f71a5452f8a2694f32294361887590ee21d253bc60d13151f0e41487c3054929d63218a1e94e7183437847618ec200d242cc87710b2180a538c0350ec621b43c5814694df1a443764a6d92ea1682535c33905161c7451c82c0908721144214a698c8a1bfa4f5c00b01be27aa486c90d0c59299e1d5861494cb0c1c381474990a61d2444786fe94c7247c4474a6189161a5c38c8a5f8d7a227644e8a5d913e21ba52dc9a70e05296637f8a57934e1c624b0c961111d2956448883c94a71a4c2e986028e8721d43a188410b3d28a61e28a28949f01645274a5180f20ae2527c38d09a929360bd891a8e83215c3a088a30e31292e51f89611075292635b8636948f19042f24a4582de290e03382a6948306a43024a3f8916167a51ec283128b06a437c8605128a21f251dc2bf1473228c3e5c8890f9528de3028a35914628ce4448856946305ec1518939123927de4fb82bf10fa224c3e4487b8e9221ec37c4a2f86021c0a498c17b126128b61cf84c094571a443754a298d22180a513c6950e3128962ab851e944717343218695143a1c62510c6a10e31287e2e685e693d7107c293493d93d60e7c49e4a1d913a1d2450dc8470bcd28663508602942f225450ac7411096179a509c9810e09284614588f6941f233c4fc4a0d837a1afa467c8cf1095282e24586bc8d8b122c3624a098d421812503c39d0bc92816325870494071c8c3864a018a7e1bfa4ffc7230e2927f60d4860693f712c425988e093f3192c38049f785161be24fac5cd11df190c2f24731911a1cc23d8c8ef00691cf63d884030e7a202a4f9c6310c5a10ac20149f180c60a923a8c751004927be2bc872093db019c26149eb873e1792473c93d0bc91cbe39788e693d30c041b549e78c961bfa4f2c0670549278e1cf89e18bca2346468884a93bf0e7c2f2884d098127760ef81e50a1e143406180c913b710041fe88e09003222c40049d9870e10ec1e049478e4a276449f867f128d2766388870f13af15ac4c249d58e06274e4478749113a10524c3c4a3130d24fe197893e939b27344e8c5650d061c324e6c94b1399273e0a885670b852736386870f0ace24fa4e5c44b005a159c34749c9888e0ef24e3c4470781270e4df86830d0a270a4e2c9bf0d0219fc4e1c8f5005a27061978710937f1c34387832d11e926f61678011014926ee2bd88bc825704ac09b836a91eb157447a49b988e6119c377485f8e0a223c3a4885f10f618ac28486f8936f0b640a980ba936b13e42e349a586560ad23dec9a50f7926ce2c785be92db0424225896c936306c40eb47fd90ee1ff24d7c6410bed26b61dc84d8935708bc01649a98dfe269e49a888e934b224c3cf49a3923e211a4d0c1930c1e17e24cfc6670bf1115e22a8456933b0b4c4ae494385a6250a4cdc31505652666169827f06c91d9e01a873d0ecd265e18382e8932b0e141ea49938cf600b23d3c32b0e211d1e3a387a68f4322243d04991926a211a4c7c6ab0e3126364c187028f8f1f1c3a4879d0381262e1dc85f6931319fc37849878cf61bc24c2c67f12d9260e46787be9303233c412497f8d2e25f62e5860292f7172c30349798b961a5c30249778e3225d649a883a92e725bc3b9497184b200f222bc4570e3125be44987bc9093224c424496d8d0200b23bcc8450ef125ae495871a92d31a843054967876a13423bec88b0ef9259634b871a92c700d4066875f0eff22343bf49618e9222744afc6970e31257613f836c92b70c8417c4959856217f24abc89d0e9221bc35f4955832618442fc4953877600b23d1c7430f45254637c87bb113e21ea4a7c5930832149a4a6c3af09a1252e342802c929314fc26449478ad21c32448c89311211cfe3de873f0f3e07024a2c73f10a9250e13f836e9283153429047c58e8e1f1249fc32d00591d163a28828927b1314426c84d10ee209a49dc8290f8721143e148239126208a49cc8f90f8124de355871a926b227c44e49338792180a498c5cb0bd124be17387d58e921f523ffc7450ffd24b6337870e9257222445147f3910e1fca494c5d30df1249e1e28602924b0cac3874923850a0c1c15149218f76247e44f8852923b0e7c2f4491b8b96179a48cc4af0df1242621e8908922f08e40f349158bf617e4224867d0059244e0ff863e92231734321862c921f1734325862a921b223c485c89f10bd242621f870c920f0afc30289058f9a240e43b88589203016426148ff85f204ec29048fd81be148247dc5e511f31d0c42648f783520afa46fc00702fa237a47ac55b005923ce31c863f046623c621f802c91df1d7c476c0250e671ccc3a948eb8d261812474c72f00c2239e396800691cb106c31e48e380d2238600388df804a1cb4445875091bb227c3e348db8cee19d401648d9862a0be220ac3390e350f361e684150715235e0d681af11ab001c01a8731111a1d7a469c75f0069234637f88cf8e822252466c3870c6d) (ReplayFast.packedGroup 6 0xe56258839509812cf61608af5167a023a5d9c4c1071a17f25d8c4570b3d2ebe03084c4975b0a1454d4bab873e17b25d4c39f09912e9e35f86bd04c628225d2c4b10bb21f9a5d1c1f50c712e86142830500d20a92484cb671212232a5cfc12f06d52e7615280eb05d12e6e02180cc973319cc2fe4b9780220f8a484c90911752e5632b84890d792e360bd85ec9213155c388870d05ba2abc197893f121211242928b8d09ad2e4e1228962955f1c443868aaf0a412e462388a98971f2e141744b8d80a622125c5c5d50bae23525c4c5d310f52e1e34a8414970b1f744544b3382f62cca5c1c5410a7a23b25aec28516b92e0615384bf8de612fc2f44b7f8d2e10521bcc37907491dde3fe8776927324e41534b7d896212cc3974b7b8a7a12125bcc4af125528b6257852b14592dde350871a96eb12dc39a4a7b8c86122c53d4b7382f6293e424896f0bd2293c1534b7180b213525b3c8bf13762d9a5b7c5d916db12d440d4b6b834e068c46a4b6989d613425b3ca3911692d962968484947328e44584485890a167a5b1c5fb0bee08c40cb4b6189a21c545afc3bb127d2d76181817705452d6e25b84b5018e23525acc8010ea12d5e033852b098528e643f8339059206a451c8b2a96ab0ce447b4b5386720b02495c5d30d4224aa5a8c8a10e3123062e988c0969f0cf419d87b0969b2d144634b4b8c8229325a4c0c911c12d1e3b58754968b2d042b5856911b624fc3874b43850a206a5a0c70d0e222cfe19788da967b1dc43b04b3b90fe2ce640d88a0966f051c39d878a966b001c3fa4b33850a208c4b7881b054e2a5c2e785d100d20184181872f0ea214f41d084c09663172c4a24b2f8f0a051a596c80308092cae14582be965307c431d4b27917e14bc45e447588d611d41fb4b1983fe264a552c1431413122424187b0939b020419482b4913f04bc0aa48938d1200b41dd85fc911b07fc583863891172c1c31b463f807611c431f882f040122262e98a08910f1a4c3154885826a0382441c5cb0c961792440c5cd0bc921fe19c871c90ef1b3c36c863690db135408684d0908b0a0411682210c7120e64c18700905b05a4416483382f6248a417c637044e18fa416c223032d207e0bc891a903b1c9458c47e18e4e2732012c7e10049001e3f08006806b20e401a473990721ce2404c83910111d5e43687568e7721b439d473790da1cda403c86d100d1e4644387908e6b221c39a4799910e1e623b8c8870ee11dae443876a8e9f221c3a747b3911a1eca401c88d10051eae44687aa8f2b222c3ca47a991161ea23f3c8890fcd1d9644487649037224c552438391260e0a3c6c8930f192066449882e8faf224c3eb4465913e11923c7c89f0f1d1d6e44f875a8fc7227c416421f8fc6087a3b1c7e30ec51f763f187dc8ef71f8c3bd4817908a20ca0b2c87702c91be644286f8901b220c37c47e790fe1be23f2c8810df112e640e84b88f67206425c4795902e12e23c9c81f09711e4640d84b888cb203423243838fce0e0a3c7c7e50705087e3d9821e82cb1e4c0b2478d8f1e05923b2c79102c91d8e3ca81648eb71e340b240358eca00d23abc763006900963ad80248eab1d54012473b8eae0092003c73b000d1ce639c80068e6f1cdc00347358e6a001a592c5cd11f5268e2e589a2938b1c944e249698ba625a24e7c727139d2b5e1118ad6958f0b4c56349178416245a54cc43b15311cb62e585d50bae001c0c0872d11161e5a591c01901752c8620c851e963f106431e492989260fc243ec89310fa24a258ec58f0b8d2c6e334870e96330c6c4b6836e962f053c1b74b1588f211ac3774b138dd211b43784b1187b21af2587c41908f5219643b886495ef006405e48618c6614923dfc8890f7d1d7e44988608ea72bec35380350ebe22343a98af70ca619440124b0d875a0e2a585c13505f12c2625185c492db1c3c4b68710960f19ac336802c960b236c3874b0383ee0bda3aec75d00692c06206863695ff089c1014afd888e17f21d3c3e107c60dcc1d34afb8a8a2be6187870295ef1c0437f830f061a150c0124af58496092415f4af386822bc62c0871c95df018c18782a495db0cfc3d84aeb81f20a923acc02510721d62574c6f30bc92b9e08685c095cb19143804ae38dd211143774ab995721af2570ca27134e29a256fc15106d51cc639880068e67099c01287330f6d1fae44387ea95bb08f411d82be95b70c6c3874ad980a603fc0434ad782d2067256ac16b05ed2b4e29786fe95a3269c3804acf835a175c3024acd8af62882565c1ff05ed2b262bc8718958f064c4cd4a5d878a2972562c12901fa0552561c52914d1297623e83f090a729744294ac1882e0e2a55fc6110bed2af639484a50ddd2aee35f8ab98e022ade4488870956b0edc2fb499385fe0bdc08088f28d1319f44c946878d0e00ac34447ef91161fba559c28b06720ba2558c029004e1a2a557c51f04662a3e08089090059297e44a883f0a8a2a3c381496b94be105242bc96b10ad2ab62b5856900592aae2b2856700592aa624586930c8a1af2553c2b70566042c04249df8b96277a552c87d0df12a8e1ec859e954306a4483c5d3120d24660c385f8905320a448c884511052a7e1cf8a9491f70e7c47d8918953b0c6c3884a9b82f62a6c526475d91161d7247dc8fb11012a6e49c82a29533)) (q (ReplayFast.packedGroup 6 0x30ac3f34c2d8aa216242e14c2b98562ed449588c68607145428680c9018614cc470421f860605dc13281df0c92087a615c5cb118523a61428b5d17420a9c474875097fb0e8432b8b8c976b24b419787e096f30a1405182cf17fa1c74451884b0f7e30a445d806713ca0a9c180817b11862ed449688bd16f2231a5fec2cf050a1a5c38c88a31142212c3df881916ba27c461488bb00ce2794153830105c20b7c0bd88c3176a24b445e88c7095e2ff4287842907fe2d3a614c561185230245a688c3071a27d2612cc25014530a6276856117ad309e361830104c20d92612c727119529e634f826314f1308e60e8c210ea2150c32d86fe9843151460fc30b0e0530761848a0d8cba1c02124c9790caa283448d423f847e09240e14c1b8386070410982689833194c3804a7994f21c6a60bc5d703461812051c0a3116930562688c13870e10ec1df4a5594aa168a607c74f0ea92bf657e8c0e9823122421a86bc981f17f42fc86cf0c1a23341de4c0d895e1302605c3b9181313a42684c0789d6134a600c55709a52ff63af88190a2a1bcc3184bf982c62f6a5f9c8d30d2a2fca5f6c98314c9279616789e4898f260c15243798fce0de426348598d560f2442c898e977b0ee426a4b9d84ca197435f4b938cb61af25c1c48b0d852cbe3f1883a93770b3c4f88b5d11d9258e3f783ca915b11bc20f477f9802147a051c8ad11620b2405142458cce17da051c8bf11620c1c14280a312c622ec3bf89ba814722fc4588307050a028c45e8b270af62e4c532833d0676225444788990f7e1f8c49a884312460a945ae8171173a2cba051c339048a12ec19c80a2915b22fc45882c9115928e62fe882d0c7922b65f688ad116222ec4518a390afe16043df8ba116ba1f2c412828506720afc0d081a511a62e0c5e28bbc915b2fb445187fb0f7e0a1445682dd147215e42bd88b1119622f419c855717fa14843928099059e2ffc4648bf909ae13a41c688b909162e5a601c5311805301624386470d79300e061850e980304d42924bff81fe014c0414bfd8af622f42bc88ab059213ac5a58bf897f71af4361821704cd2fe62ab84d109a6148428f805901fe014c070838708760a9401c8301083e2bae46d8712906f0a1457545878eae20dc2c34bf78a5622f25fac66f0e252bae1828aea97e71eac0f44bf1871211bc1ea4bed915a232c5f6841497df19bc2fe49f1850a0c144f84bed8e4a2cf25f5c3090e0208441734be98d562b3a5f3c33d0676234a5a9c28b16a522b645688b497cb1c7419d833d0e061bfc2cf8bb1061210c43d84be389ee2f5a5f0c439094d2f260bc866112352f0623b86b692130ce45c948ad917e22b44848339172622f2597cbb10b421d740788b2e973b2f8402d857b1762167c46988ed0e62109425a850c972714bc2bd8a65134e1c724ddc53f14ca223c49a89bb0e39258e5e088ba925f047402480cc915b2f2427e8909172622b419c82c9050a0c1c41a8895111e1efc3ea8935054a0ba438d871d126e03ac02186ad0242258a41ac285060e29943808437125e152c07780f905d20a943df87d88f7b0a141838a650e0210dc3de854b01ea03e457789730149152e2a5873b10691ef60bb8b5d042e1ef40e24b939792242419c88b10592028c122c285060e2e72051c4fd050a0c1c0518895111e1efc3ea8935054a0ba438e80430b0203343c0876b172601b2051c4fd050a0c1c53287010a8624bc122871d1146228445387750f7e1f5c4218a97054a0ba417388ed0ea21cec0b8804317a220443d4876d005e00c408e811500da07a432285a5014600442474b9d95f6225444787bf0faa2e725f0cafb13062bba5c9c57f0b020a141838245112a223c3df87d5126a0a9417482e70e36016c5c942458afe1604142830714ca1c042a1892f11da1d644698869048a1c6c45188a10f7e1f5c5e882e8848b0a1418386a9048a1a7c17386630fb21efc419492f850a24ba5a3cb4700d912162a1848497bb23b45ee88d297bf1a844634bdd8afe2ec422b8543166e16925edc62303d12f661dc85fe97af0ee42684bd582e223825e9c3b309a12f461428b5d054a1cec0218bcf8f0603325e6c001000a12e25e4c90906722f2445f4bc7850a0c1c5e58937114622843df88910fae2e845ae8a6505d2151c5e3877d0ea12f2e14283070eae1d743c18bcb14ca1c042a385490ea224be5ae8211125e1eea5e5c285112a223c3df87d5178e0ba25e4c285060e1dfe29f8a65111e1f5449a82e905ce1c6c38e82450afe160445884fd0efd2f1e1428ba1054a0184066477f8a7e299444a87bf104a0a1418388d30efe2f1406680690552130c0b88b32978b12cc03084c29787240c3f24bc18a7e299444c8843111e24d444a87bf104a0cec19e8285060e2a5c5d08b5d054a05c40308bbd176315fc5d84bbd8eba2ef44694909921222d25dfc7110e1e1a1447a4bbd8ea20e543984bb98ba2173c3984909917e24244654b67970627b4599c4b109661cc2484c90916662d9a5dbc01503812d2e3dd88dd11ed286e43d8a1a966722c416488b106722cca59ec69711912cce5db8bb90e3a1c6c2bf8581176a2ccc3e088f9169626fa599c285054e01840338b330f922cf25ddc23f049206fa599cbb5109212fc5994bb9976a0a1445188a110961efc5c08b32976f05ec5dac9c31185) (ReplayFast.packedGroup 6 0x40c17e4c57844e0bf262ac2f9044a0bfa629c24102c2079a628c2f905fa095457f4c4f832617e2626c84910e12d862e68b6113e9312e42587bf0bce1bd41514c49884e0e8a623cb610bc931160c98c438ce619c415982b71623042c01648df82ea237a53fc30d10a71984380448d8ba20a1c40d42498caa172c34b82490e361c640938853091a180c4d18a7f10aa28cc2198849112221cc48d87010d7a03ec10c875108ae1d72246c69704921c6c42987190b961954246887310e2212c448891b0bca1bfc380843301f60864620448d8d2e092438c845f16221c6c42981270b96195435e875d0ece203c3fa8c430bca23e444b86ff085e166c2464c4388be30f61b983ca84931a5c2e5865511462284452884b1466224443a891b0bca25e412486ff0e021afc10c8433047603ec3994b118d2e172c32a8c3d0e32228c452884b10ea2c442f24c3d987a1a5c2e5865510e621c4437884b112224d448d85e50dfe1c0438d8219073a03ec4298c4191da2fca61fc4e709a130f634b85cb0caa1af435f848707b2179442388f9126a225c38d86ff0e02214c5f980fb042a23b2429c6970caa091c11e897910a61afa61dc8dd10f60b0415f85d50116023446b4c39860e14d449dc2a51276130a61ac2d51335025e098809697e7117c5e8c12711a52f2e160824705852f1e02d828905492e3e26984d5021e254a475c5d311d52d762f885f308992a461da8c0894f3160c4c749b3893a26ca4ddc6790e19260e25185c892e709f41b54835895e143a3dec27d0dd91e2e39187108f0b0524458477782b608340f44503841a06021c7ca23112d057e0af8180843f08ac1404149843e028c53c88c916ba0524548838e8293052418382850f7a140a1c7c149060e0a143bb8895111e1efc3ea89351796248c15282e9129624dc45d817102420e3c469477782920c1c1428599106a2f2c3dd878a82931ddc54881488eef0cec19e85990b062f9c3ae878509da13bc27388b9115622ec3bb898318690526183828502921ef644a87bf09ce22ec3c5c9e51375052619e8307050a16645328701183a196c3de85490e761e2c27684ef029222e4455806713ca25cc4de47bd8b3222ec27984f5117222ac00887bc96bb0b2419c88c9060e0a145c785830b0a140c44a888f0f7e1f5449a892316ba0b9c4a5871b02e22fca281c5850b060c1c1428a65183a140c29c853b05d223b43ee88d31152252a5c7c8c9060e0a1445e8b8f112a223c3df8bcb054a22ec02c8a74971f232418382850b32299438088350cb615245e587bb171e048409282e90fb21f2c1604b8f860e0a145e38bd1171e252a5e5c307050a1f5449a82e9129624dc0908bca97b7195435e4a91859e26ee27788aa871f1d8418384f309ea22e4455805b13761cd432d8487071e1c045488b9694f3087c18382850146166446483390e3a228c45087a10f7e22443eb8a650e02307417382e90cb6191416480ef050a0c1c49182a502e223b43a8873b10221ea43b681e9005e00cc1318a7904822f4424681c30a6a00445ed4c3783d208dc35b4c3594ca30742a48547169d30a64488a650a6a22ea612c88f0fc614325fec7dd11352f6e06480c300d92ed62628b8d8e8a20325bcc1530b852d061f28385077d29d62a684d28eef019c1678ba113760524243839b137a1ddc5cb4a318ace1c4250dc5c30b9211ac25449f582f629d210fc21f1161273e5a0856718691e1e4fa83039322289a10fca1b184a2324465828501460c0c2bc88b905921e1c45d821f118605ec4e788c70d2a173448e8a31108e242c49a891105be1c6a4e7c8b9073e0a142bc89cf117a161425786970b062de43e087bb11f21f5449a887b17fa2e344a5871b0ba219644698b4f0f560c140618bdb05d92de60bd8285054e2de403388d317ce22ac53c815309de11f42e34b7982f60a145ae8ba1054e23b40308bfd17722d8647c87e4939f15445a0421f85920a145da89c3118e22f434a85830b0a12bc5c388a31142229445487bf174a1f9c3eb8875043e2e842ed8c05169e23b43aa873511a603240f182ee8f0f15842738787139e170c2df8b7909a2054c041844100160efa511c8750d79252e19d88e98d3e1c6a3c3c4e716c2273c3bac683129518a61cf89f48607028c45c8303118605ec51180a3059222e418188c302f62d3445d895f1146212c3df8bfd11d22472181c599176a231c51386951146229445487750f7e21d410f8c05060613bc27388ab11760b3c4f8801100ce26ec4de80a10f0e045c0a44303976a231c34a8a27114a21d460289c3117a0a144508b6f10321f5c4518c37187222ec25787e70bb630a41818751169e18a439780c905dd30e62b08b7916c2190434186850d7a00b423e81050b9130de4e188bd176a231c24083ff0d7a19045b088bb095e0c0c2ed87e696c315845b04c29850a0c1406182ed0c521452474c5cf0ba223a25bcc56109a5286e612828501462de42bc88c9119613b44e78c37118605ec55788bd185222ec2578c35118e17343218a1a985313b42b08b4d185216fc34a8643109211f443886bc986f13b44e787e0986b2d045828c33865a2aaa557c551155d30c62b08710985f1a5438d41c5838a070411d8268985712bc43e4b79984a2324465828501462de4455815309f2257c451884b185222ec61688bd095e))) (q (q (ReplayFast.packedGroup 6 0x370e17e813301c537061a1803c9b7f0c6418b802c9b7b0c94191802c9b771c4438683250ee936e61fe87b099bf1c8c66f4db78b9a27e4325890c9b6b22843eb8ab29b6707cc17b4db18d5e36be358803c97ef2fdc45f4dad843a0c426d5c4b10966235a6d4c5590aaa00b26d3c75501821d8268ac5cd1a290676117819c99db08c415c4c4f8326313c2fd844919d9369603d82d50569368e29f89e69b43236c31c4cbf8d9232fa585c13b1615367e26984d709e60efa6cec55f0ac600b238fc71f1b3728d465842018c7a18dc12b82009b3331845824cdd99ba1c3255ac679156a26aa6cbc3b917ae17dc2fd886d089608c4016446f88de0e2420e4d95801a105c1014d93882600b42a98d9181a214826b9c1311ae5363e2e186df0b81363606b82fc99ef184c67b4d8b82a6171a6c4c6130de1361e0cf8cb09b0b09f41b74d83827617125f0c46717c1360645084149aff0ce414582c48b5b16b40a88b070dd9013602680ca9afb07743164d7b873e268a6bcc3391aef206c450872094af295c4f348b3851622ca635cc6b0dfd35d601385769ae701540704d718122021c05e4d6f896205d44714d6d88ce10e42554d6b93b2149c28f8103088e15da5e1cbc314a535a61fa83f708820f0267ec01903b533de00c81d8943f096c01e41498376052235ac64f143d1ace07f802c8ae31acc01d86b48adb15b4014857093c7172c4f14785852a1e1257ec66715f910262048cfc98730a1461c4c498b9a33da31fc4790c7d28662e98a1886eb0dd46244bf984222fe2665c1691995025e02a809688d30fd423483f89acf1dec4154d6586722caa681cd03114d358e2bd8719114e210c6af4c8f8656323a6b0cc21169d357e2bd852f0b3d357600480828e7f004439f8a429ab713c41fc4d59860e20e26abc06705960a926aac3070e01354e0c98d5185a60aca682c5cb1a09353e0b481989a9b0c843894927924e0fc26a5c1ff0c712ba6411884915d13526004808695d32ba42604d4785060b0a2e8c5d102b2179a6a2c31b0e25350e2bf898e9a831ab469fc71b048e32c2429c30910a51f1e3e382c29a7b296c38d4d3b8c9617344fc85e7060205bc1594d398cb21d4269bc1db03b2059c0ce4d3580120382699c5490e0534c62a3839b0981177e28686ff07f6190431b43a58bbe0e92697c69f1a5b0cfc38d42158cba1c0410a86be9a57063415c4d298d5a1c6a693c38d0bed26be45188a1104a224426086ff071a26ba692c9811939348e0b781c088ab115423186bc9a43106c28f4d1f83ba34762e9862c954f0adc0288aa69a37050c2d04d198e1a0d361a687129a2f037c17e4d158c96179a689c65f0dfd3446408848e93c319544f04d0f8a6a1bfa686c53f14d1342e06f85249a132aa429f8871112229a2683c48b073e1af462685e49a0b14fc4f14d03908628fa56ac285059e2a6a0d9cad50365340603f84d299ff17a437a82a699fb19c41d8863708ee0e2a67dc27f0dd133e619082f699ef190c3154cf580160212679c1ff0c7933b615b82b3021633b2678c2b3063f0c7418f802c99df0adc15985f90bf6042c2248ced846600b2675c1fd05ee097431c48e9847a23a2674c6ff0e06196c185875099cf0be417f810f044a00b2672c817114d338e225810f00592dd625a8b7499bf337c2b38aab130a3386191870e99bf1c4438683251309337646d83330e21336e25284f30b7d281e32f8a0688ff12142cf85a108fe03cc3d84cd98e4a09fc37848678fba219a66bc54d18cd335625287290b91334e012886b0cc531a6634852099a30fa44e44ccf88920efa666c10101c1081e10382349407158450144cd821a15bc26784cd07e1332e111820092cb0cdc4b24cc984620aca663c6810e1d3316084815497a311545e84cc3895e15ec49548df87420e6446f4c93848e324a40fc91b103e330a5ddc1a7177618124e7c727139d05e60bc8cc382e623825f6c175050e0a9a491cbed124533060088b97194e0f7a65fc6cb0b8932ce0088cb2997b161438e4cbb861e018c1554cb986d20d94371872a996f0e4c2e785e8996b0f441f94cb3878e0f7a658c5cb0c0932be28f8cad88f218da08dc11902361c72655c28f0966206a654c5cb0bc9329e2298490994b169c22a848e99470e444704ca186420ae264fc5350e05327625785350985326e27584d49933137c1f84c9788be180a5eac17717a9325638e89370b0d324e3988bf299231a9c3ae4c8f8e4a1c3a092c3410582049438e4a0d861a2832046c341011a0b02646c57b0e3a143c19b80bf05f1322e2a386fe86930adc1a482b899130dd42014c39895e30e2188c73b0fbe0c4261cc0671871321e18d82f6990b0c5417b4c838d26174c4a24c8184a20a02578c33d15e12b7656e86c298ff13bc2e04c7d8e4e1c4263dc1fd0c71177e44886ff1046206c2ef84c098f30a9c2f184c898ef04ec09a82fa98eb2df43cb817e94df172c0d48b2b0f921f3442487a30ffa240c2f281c307c61814320826108fa29ba639c5cf0ba21cba638c8750d7d1f0e3e184c898df1a5c55d483990720a92636c3a107322382635c87b111d31a6238852498cf139c2694a1f82fa287a632c6730ce200b2631c07f056931861988333005926ae387870d0bf2043c4d54b57895e2d5a62fc0d70a49317644a870098b7225442585e498b3) (ReplayFast.packedGroup 6 0xd34712800b1c453a96751870311953a8e44789350e353a76086810f05713896477834d1d3a132c2ac83b91c5a0f5471243498c1e0d247264ea1918e232c45f88b9119237e474fcab71551383e6ec8e0e9d3b0d344e48cd107ca3a742ae8e249d3b3a742a98e249d3b111c2bb810309ca04dc293834700762a6274dc16d001d3a661458c82963f07d458f803c94231f2c45b8a11116123be477834d1d3204ec28b8e85068d3a66477834d088e2d0474c83e909ca04dc72283469d33111c1e18c130ab2132c74b4e5f9bb20ad2477c34d11de155c72f4df384ba37ca712ce9709ca2a6409b8e249d2f13946b985269c470e1c71c49e19182278270ac03902662a6429349e19186232c4f088c891df0d34223838d13b239644e3800b1c2a397c293813b0af223d4711803d08f223bc747c27d1515388e47a85791182093c12a8337127e08d40b78e230e39394e19b8e289c73149c70ac103026603821a6ce15069a3a3c71c8e451d2e0ecc7298e931cd6003a74bc34d1c7239147478e151d3204ec7358e97075a003a74bce9902760d347228e811d2d3a2e18f82b89c7338e47298e8f1d323a2c735834d1c2a3a6c1d5800e9d37304c29282f50c793a66747834d1c2a3484749c8fd001d38e6747834d1c2a276471c8d0b0a3e3a4c74bc6371d2b11e401e4e9384ba2334007463f8c7e3a4609d803c96432c8401e4e879d023a1c1de4e8f9d16394c1a34e8d8a3e14846098e351c653a2e722834c9cb7230c72d88ca9d0f00ac1004e8584ba18da73dce0b1cf3037c0074e6f937e346651a8b76869b38541a685f31a3239ec73c8e7311fa39bc28f4e7b807609541278a991a16149400782f101ae0ec473d4e6b807a11c46854d199a320d3474383bb076617cc70a83371d0a003c5288e6b0af21c7445088911bf322dc46388cb119237e445a4e85869a3a1c1dd83b30be63854307800f1cd63a14528cdd914a139ae73c8e6b068d3a261428dfa9d0f39e41a3803b15320d342f9851f0a4a38d41a48e870b1239343088d099176231c68488ca9d0f183c742c5891c993a0e256847a9d0310ec1c383bc9cff376415c4e7d916e22d414282e89cf708d40164d09917222fc68488c89cf300e454c8e389cef174c59c8b769ceb0d0c739c593007939c635087209cdf0e1c0074e6d9c6a382a735c03b1532147a734c3e70882129a733c19b04693996450871c937f06a447548ef866e23ba1a6ce5f069a26fa731cccd0e2523be460871d1146212c46188c711de2322730c1011ae538d60298e34932f265c3ee86f89cbf0cdc1c68e289cbb015404b8e350179396e12488c89cb30f9c22083c29c6f11043764e159c6e38547298dc09c87062411a4e379c2a394c01e8e370be6390a72bc6a112d5394e09d81330a41389e0b78e269c6f391401b8e37001a002470580e11c6a00a471983be9c6f38540068e371ca617cc72b803d01ba04ec2918a99082607fc1de86390c1a1ada72bc2591cab07e40b64e539c6e38544ec851f0276370271ecb771c7728d45464e379c2a38f41f283e91c6e17cc71d8a991c8a00f409d8e519c8a00f4727c13709c9393605188b69c8b097412a86389c7738ec722813b1c85392e4588e49916e052445a4e478fae265a722c52301a2390e01e897104aa05b271bc00d0782276471c80291c6d3906393870c9c7f1ca43764e3d801a0ef4014843b1c7738dc71cc13b0266148a71bc00901c2149271ac0ff01c138ce1f484d29c630a144cb4e2f8ba6181270ace151c5b00e4712c03b068d386649f87129c2b00ec70a8c6905ea38942f9860f1c31389663482f10e260cdc1c68e2508e233cc7144e2b86a60d3c3764c6385aa318a712ce1518d20bd4006851f081610641df8613071a3892714c8c71186232c5bb899111053896460803b066e06dc0b6816f1c49389e4608e2597be1c6c711c8a3109617a44614e21857230d40424e1f83521d0270ec741118923062e588c09c3306dc0b64e159c2a17cc70c8c6907720eec17a82f101ae00b470dc23504f2186a70cc5931c2a17cc01d800d0a3e148420582f5077a05b430881b69c2b385463482f101ae0bd430a83b5005a185c0c18e1784f208d270ac9d90b26147a16bc2b305720b5c0424c3b8a9a1ca466d4b8b987621ec19f8b8a9c27165401e4d8d863e3632708c02900560cd26c5c7291b15383e0c98a3185a60aea3f0c72714621f82706c1a70d4a18124c1c72913052f0e2e98bc29adf24745e284c91ade1302663c331198d382e6348a990a4938261d483f308720e2a6eec02d1bb23772703c0dd0a4138162238dd8936b12944da4e03852621ea700c4eb1a0137fe0c782ba9bfb01fc64d4b4981862d226fdc3071aaa2ff41744df9860e2b926fbc27303a137d620d86369be7093c3764df18f321d526f7c41b040137b66be82f6994f0f7c65383e29bd700b41dd84d09bd300a408284a90b81379e4488ad29bcb08a41404de389ea36742694de187a213926c9c58d1b25377e16c8153016d25de4bb85a299231aa46484ddd80f60ad26edc5350a251b8e37186d90469376619483270059375e290851f01ae104c0164dd586462c0a6e9c2ef05d60a44149830b061223823a0c6a10e8222226e8c563160d373e0c282b29b9b1c44386867f18c1372e3208a0a9b9307ec01e4dc78eea1c4a6e2c6e10b85)) (q (ReplayFast.packedGroup 6 0x1dfc31a8eb901b63a6a657c8c51d52224a4e3c58d0a42393c09486cf0da21712459c09500aa18347408e870c6e18f4357877f1b91015645980950576015430d8eb307763aec4e3872b039e32b429084db09a60414016889f04f20b641b34cad9c6a301c56241cf9972073c1b549c79d76271c2c48520938f38d466b44e180fa134a02ac055025f10646574055857602542f988b30c22398439583b7025e01542708cad007a3abc28e805703e200b44e3806f020a0b6c65c41f183e221161378234825f00e401b8d030d6e21141b5812f0a4139862c48eb500ab02541db8ebb07ca0fa42f9852109ca0154656c00f1b92399a5c2c419195908ae11583349167025475b8eb3077639845c285791bb222cc180861d116e22e446588bf1192122c34b833910fe25ac75188a31142229432e8c2314661f5c43a87a9159e0b9c361823903d12e166ec83010a4202fc0808335044a18e434888b715662e1420a4e619d6a0f542c484e71cc13ace74083bd1d0e18dc31e8eaf0052002475980390d6d3ade75b80949cc3148473084e49d7700e46818eb98b2a148275bc611076e37647254eb58832162c28f4e678c72287c74d4c0185ce047c06642178d86085c35e4a3785da0ba412181e8938f01d473f48c581aa003a1e0c36706d60b64562417f9be205fa04ace67118a025401c877f15320d262098e18812b0d2473388c5012a18541e083b51c310146028800e878323144ec89c70a3d0d2673388c50692025415d861507d230041e089d9005200ac29280e1001208142b888c10af2164c01e870d0e260d8412f819f05e228dc38c4eb381c2372423c85229d5f18dc12b863c938f271c1e089d9005200ac7574eb1836205b2733c0951cb538560c1816c9a0700dc35b8e4e9653063c159434d9422228a04acd03057638542238cd1138e133c6d4834d1682399c13e8e4d1bb22ca404a86cf06d604ac09784e4812b393c5d1800f012a015a594c4471bb2271c6d4827d069a340c15d8b290d9e0dac1b382d519892ca622389c71b52133c59484191d1b3aa431c4b29965218ec6658e7e9c2b340c746877f082627646098e6707d2385436986351d66393475884d29d67053466a4eb1810201e46ec802d1c86003a70acd031d1a1dfc60983e90826399c4ec8e4f0a42134c2c68e4d010201e470a4e8d9a063a347338613005200ac21d8b1f1d5f1494442800904013ab618382ec9d1b340c6d88d030c320fa474683b50c723aae2698e1b08323a9c7138ea983e200f2753cdc90c713a364ec86369c9f034406d8e159c2a00b2713c02d00ef01dc0074e1b8a3e04d42924e159746003a459c2831165340e4e28a669803382c6008135826a38d24c8c8b71186231c465864b10fe26444404a67871a299a1a4c51f0692276258fcc13077e111c28f4a67916e0ce471448c58aae271a1abc2770dd90d362a689c68693147c746803915310bc634b86a111890aee15d834d163e0e1c7548e1514ce17cc17888f506462efc70d803d06ae08d417a85930a4d0bc658f8a6707660eb42f982bb070e0d3422383491a06154c178802c9c370954127823485e3162429382f505e2386a681c529066e15dc06b85270af2340a1a4ca670be60aec58f8ea91c2a0e141c3834d088e389c2a9802d0692149c17a82f1046a1b947534e2794ce0d3422382bb163e0e1c7548e15076615dc06b8e750a4d299e15d8b1f1d52389c5338e4e9d530e1c31e8e45119a0bd42938e9582763a52727ce591c4e2c7c1c28387057638542b88343007a164c23d4e27963e0e1c15d834d1c9e36a47298b1f1c9e0eac1a68da9070e0aec1c68e150c3209ec6d4831706860cdc739852705ea389c11a4e5383ee18f2727c9c5069a111c1e18b1f070e0e1472c83e91c9e35ac72985269d4f1b8c11a8df30da639be23d803c9ca7362c7344e4f963e0e3409d8e531c8a2334357803c963f0aec1a684470a520cdc72785571b522c7c7338e511196231c46486a11d4629a2733c60f0c260efa58fcb1f1c9e399c7374e1582763852737cb1f0c2d399e1dc861a963f0d347278da905760cdc58f85f3062e09f411a81f71c7b231c71e88b0963f0d3472785571b52133c66882bb088e0cdc1c68b4106860d1418b827d1cde38a40fb8b1f1ccd39be6d483171d16318c11182fd0a3239a604b84e49c9f0d3466882bb138e27241f286110c1a393a728ce4503ee18e431e84190d6d393e31f8e451c4a394420c863d05ea149a477c137007918fe19b85ab918e22c473788c885770d3415d8e4511de003431f85aa91df0aec72288ef02760d1a712c5170c6e11e435b4cd189963342477c2bb11de39141a68e250772132c7168347026e38e61ea84e49c4b272466883e51c9e0d1a711c8b714ca22d22d5c00b083638e21a4c58b0b5616a46f9803c857723bc1a483ad1c4604ec1a685790be614a419b85930b1200f47348255049e0aec47a82350e1237cc681c8b9119222fc681871c8577388c2c488ef06920eb415d8e4d0c1e3a8215dc34d11de0d241d984471c4616242bb810f021a04ec2c9803d04ba39a41d685f305760b4c715861a9c1f154c0164349869a38942a68557099e23bc1dc85f3088e0d2430d8e0f1d413896711813b069a23bc2f98447139218443068e2511ea0d1c4e1893f06ae095411a4e259c96162474e85769c47) (ReplayFast.packedGroup 6 0xb406b8ce68b6f02ac102812f057616dc1f283e71c3a15c437086e392ea11ea370c2bb025e16dc70e8205088e27ac1d68dc48b6f132c0978447004e15dc055820505763a041de861b1ca615c462a80dd070a009c2238dbf110a09e401e847b0b6e02ce2dc836a815717cc2658205025e111c3068e81077a002c1c285270206037401680ab1cc60c8c5df86e10d9e38dc37140ab8be63a2c6788085016602ac2724e63899604bc223860d1d02081429381030aee00b430782bb1b671ca413e8dbf13c30dac1b3815305b5211674582231089132e09785570a520aec1c684cb1b6618541d5805513c238746d44db3825e36a415d83b300aa36cc73c8c549c3b394c4bac51b18a9132e097854d1b5215642658205088e0aec4ba8b411c3a0e1c1d585271d2e186406e827b1b7e0f0417b86e10d9e38de0f78e6e9c3b04bc2238da90576015467380df1b8b003c0f98ccd9b7e0bda4bac12f1b52081422382bb0be60ecc02a89750a4e037c00781f3115d25d628d8ce6915f09f471b4519915e06a470e42059cc604bc1028dc50a3215442bc8529071a25d42bc830292eb0eb445f88c9117228fc4ba8eb68a332714102cccd1cc637140978529071a162410289e1075a3422102c12f088e33342c48577021e398c28c82bb071a39cc17c82049ce7398c3078e1f8af2231c70f88b0999b333409785571b8a0ecc7318a669cd7233c68a4a0f916a232c45b8307141d333615d812f0a3236a42238ccd03de399e6df82fa9cc704bc28b8eaf1999371609782bb00aa111c28c8ce6999b164c709499185ee09341b348858be60ec4179cdbf05e600b23bfc1ef005907e613b836a825f07e41c3812f0a3d066e6e285c0825f07e41c3800b033604bc292877f1cc506d602c8e7e825f0e3415d81f903360e1c09781b5040b15e44c841cb84ee00f20dac00d00160e1c2928885004e081407e877f199a0eb40da85710c36164c01e827306ca072c12f41b5801a002c1c38525110a009c10280fd0efe33342c9803d0c1e09dc1b586cf036a097a181c8c71186232432183028337066c18d87130335211618f82f68607231c46188c90606220228ec31705e707bc422419b8336396c0fc8387025e066c2b8852501ae1dfc15d83ad0762186c2c9802d04e300f41368dbf0391066e0fc8387025e1dfc292819b01ae09c428e8dbf07520bca28ec3b11b7d09c615d82f703ba09c4460838d1196231c46188830c961a84423890b0c590bce1d787291176232c46388b9117e230c3258d04839307bc0e4823484e317cc1d88593005a00f40f786e2833707e41c385250efe04bc17980d70576066c13883a9005a0c7c17b81ef044211ac01e427185760e3430c8593007a09d428e8eb305ed066e0fc83870a4a1dfc17980d71cce0f9c1d48613005a36fc006819b1cd600f40f78271046939ae23c87bc9ccf16240fc83870a4a1dfc09782f3071a3acc17986190576164c01e8275078111ae23584790dd938de6df82348a3b07bc12b8e3700590bce06b85f3076200b42c9803d03de09c418b8234825f1dfc0978eaf007907e673381f900aa0aec5658e7300aa0aec754413985e6147473082ff03ee07f4016810b001e04e47354e7b9cf62922754cea91cf7147417c4e679ce607e402a82bb05e610ec73382f38a4a0bcc31e4e678a3a0bfc0fb8e66827304e402b4e7380aa07e46eb81f705760bdc0fc8055062e375a736c1b104bd07e673680551ce62e443bf8e7b057607e475a838d1d670c045074e7380aa39ec15d8eb283f30bdc0fc8e729d6f0bc438c4a0f918e232c50788c29d6b17cc73d805505763acc5c8877f0af2164c6da819f0e82231a759cdb31d57147c290843b01ae00b273dce7b00a93aa6685800e9d43289c34a89569d3707cc0b6490d8c8a243457241c98392097a743c75f0c5939b66a280549ccf0c640164db3862e36ca730c1ff05fd395618a8c62855b061401e81f9036209d417b82ad03a138e626d851e9c4b0ae405982b2941f283c4414e21946622226dace550079334618a8e2096bf2b1c30d4a498c6e3abc35b489f9c36134a0e7c3391476105206dc0391c690256757812f1491015604a85f300aa334406d855713920f94308860d1c96232434b88b1116e23d419888b303520ce4145841503e2228c71287cb058a04ae04484e481b7015422380950be6036c306860f1392133c2a688b71cfe028a06dc05519a2111c04a82bb025627242ac8da90a9a1cac30d88c90d2e232c45b852904f2036c18089d48257232434b88b70be618447258dd9067210544518a11058e0aca06dc1cf06ce0b640aa889f007204ac71c40559cc2025402a871301b62d7c4638e81138a22dc18088c90a4a147c05f85791b6a289a730c09500aa1c4c06d8e610c1e2d7c7594e618e26036c4e2861a81b70edc49f4055812a036c30780551c9f22dc66bc8c711621a84657ca8d195b28d420a40db81b6015404a82bb195e393c66b8ea119ae1cac1dd8dd90c36073c6568e0a99af39b466b4e4f995e3a046848dc98b12147a6a8c6450d7d340e6ec8d5099730c0402c82b8995f1844459c8b7067216aa31ac7ff10f1036e02a803915321dfa02ac0950be6015445983bb025e036c6d786391d4e32bc290812f1b5e18e426d8eaa81b7025445983bb00aa183c2f980db1c9e3ae206dc037036e)))) (q (q (q (ReplayFast.packedGroup 6 0x1466178871a810709b409c80830c2218fc15d868d087e112c28f85790a323adc4518a3306ef231c4df88b085770c5c11382f6810709b4576826d0272020c346843f0896147a041c26d0c3604e42f78641004e0c5c11682271a2e232446588c7117222d414182bb010614a42a68a691d3e22fa15dc8c70ba6232434988cb1176342415d852905ee0cdc5bb8dc911420fec3af862a8577174c3498a6914b231ac44a8897111e12c42598a3310ea24d444484550e360d0446b408389ae134404182d909ea02c4395836e84db04e42f886670c1e183433e867b0d121b6436e80d71b7e0aec13688d9161639d2136cdbf01ae0ddc09d834304da36a428bcc69007909b62c4826c8577035c15d8e9d0a410aee06b81b30a421b3c15d437786ce0dac0a782da84db15e41bb41b39b52148209cc13900aa17f44d4813900aa17f413685170c36351447a818b036526a60c888f51a8906ce4168197045e345c1e681b30e7b0d146e04517938a04e2136cd4d032a23d20d9c197045e20b417b413980aa06cc136873d0a2e2e1409c873f9c8a3a4239eccf303fe1cf420984190c72062c01686b701ae39147304517921a1cfc0074139970a292420d8517082604e473d473f81be25d447e85271ca239142098419005a1cfc01e490d88360e2c31b847714911cf667981ff02da106431c825b0d6d10964d4871a84db24340d982f105ba015427e85fd032609b42bc8eb7114622844528a330ebe21d445888c91196231c0978c170c8a174c750862b0c5a1af448b8451084a0dec39e426d921a01542fe818d032a06cc46488cb118e19144658b41001e2bf45a0800f0a5209b428d86ff0716225460cc3c5177f28cc0974b7b9b52135a5a0c0df04da23f2531c3cf0715243648686110366298c576c5791d6e229443a88b91192232c4638aa90b1222fa531c90d0c2206cc02a8a630bfa061c57688fd001e2bf6290851f01ae103c0164aed9b521b3c6844a63921a01540c885fc93d714a41fd851e92eb037c47e8c5505f2149c6d486cf021e10f42bb490d836618fc3c881b312ea065c0ab882d05e20b7417b83011162232446588c715ca19142e98895111e2aec4868a33126a099413181e7025e3adc38d87ab17e50fb636783ec92eb20b4117863f05ed0f361e6800e8f2301542fe43ed8b8a0fb42e141b383661b8c2d88e130f21221616a8ddc8f2306cc37185b10c1e015401e80dd0f2217f40ca818d0a42149c6c98da90826106c6738577001e1cfe09b873e8f2316c4371803d0bfa03744168791032e0d147304791845e0bf239fc10d00ad1b8e3588c7a8d9f153c70745b789de362a2d9c33705f516c620c86af0c6d07e61a181f88997153426844ad861a30620d9c60f1c3e06ca23dc30d0e050dde45d88b11172232c46388b5117e14fc35087410e32068c45188a1114e2094519889110862f140978a0115f62dec1e3865311c10816356875c836706cc02a8377095a11ec290851f040a135a256c00901be23f403c826d0aaa0654745447b9b520f9e0ca85fc86ef18340d983e70976183c27e88b11172231c45a88bf0ba60b2414181a9151a1d0442a885b10ba15fc2c0881b0ffe1f446a382bf00960cfc3b087710f22023c1bb8cb284d31d743da826887cf06cc02a83c38a9a30fa102c5fd032a063410286b2836706cc30783c3062a0a5416e84fd117622c446588c7117e14fc2e986a103522a343a08855120615fc2c0882311221d7c4528a010e062ddc3288337067e36b417b88d301ee077440184c9191218c21e1c1b30c1e0aee45d88b11196231c45a88bf05920a0c0d48a8d0e82215442e857f0b0222443e88afb14020afc328865315d909c60158d7484db149c21e831f040f0be417e8255040506ce0d988fd0c1a183c02a8dc90a42035c13682070bfa05bc45d88b1117222d445582c9050606a439f426d89de054c0cd42078bfa06540c6802d040b103c00741c981be23620d9c60f00aa153c6df8553005a17f40c58195105a36cc17e834301be146c007838b07a60382097ca19118d038601e80dd0a4d0156265805513b204bc223820501c215741e183e916823a5c265805513b204bc223820501c2149c47a8e5916820aec1918e5301ba06cc30b857108f600f413681c88367132c02a89d9025e111c10280e10a4e037447a83231cb22d0415d870f0d9e38dc17b40e1825e111c2658055040a35ac2a989d907860fa45a08e97025e111c265805513b208146b58553005a394c29380dd07860fa472c8b410576139407086170ae211ec13840e18a4e362c04b40ab94c638ba02ac0ab00aa002c09781b30aba0e1c102852701c200dc01c88f5075a00342f98447138a24fc30d8a4904f2081a0d9c0ab00aa0e1c1028527001604bc08180e10072132c1d68385057606cc30d8a49088e040c2bb80e1025200b46b9852909ca16cc178827906d60c047528339116d06ce0558055070e0814293800b025e040c07081290996111c01683850be60aec0d98afd119a2394369822506d506ce293810301c200dc01c86b9088e040c2bb802d1ae613942d985b10f7902ae05585f3099608140978447057616dc47a855d0aa20c8c17984ad07ca0f9c70e85710dc627ac30883ad0be6003c0d98e9a895b3a041de84ad1ca60e142b8852708f61b8606e803c8b6f04bc22382bb0b6e) (ReplayFast.packedGroup 6 0x22c446189c302661aec3368b070cd6046c6d4863e8237020c30c88c31162232c61d80e70c82172c1eb88bb18aa22fc500853f11fa239444a888f113223b4519893510862044622898f0235046608c85a298ab1b3c31f4c3b81ae039c32085cb0af206cc45d8b0f117e15fc2c08a0111fa239444a88ed146631144694b0f8d9e375a099c9c500aa22c404188c30c32232c09989e906ad2bb661d80a293d3231c604852913ce22545198a8c938713f439f8579118e1a84136881f90aa2a3239fc8c70d42270c38c8a35025d0d5e45d80831186232c45888c70c96172c54688551092224465588831586279c1cc8549103d0c9658c8df5001d04ce099808300aa186419280a3116e1cfc1ab8d4f001e126e06f8975129e0bfc2ca81fd0079046e469848f0236168a192c0830c321ca4252858909da0c9424d85c70d62215e0a6803c86af33cc56584131b7d04ce04180550c3204cc6998dd909d2353c60484d51b5201e413e8d6b001d04ce46580831186172c458861911760d5c58788b70266172c1eb86bb10ae1aac4c78877914628cc5204857917e23942e588fd0a7e21dc45088a71122210c6108025102a215a43bc5cb117e23f429f87190e3a1ab46b088951132212c4218d0a90af22fc247859e8267020c46188b1119622ec30c85cb06ae22fc4728b0f116e23f429f83d70af215fc2c0849b06720bac2098527026618dc43b8daf0d221b4c4ea812913d104ce742813300790bae2e582eb0d5a215c62242eb91a61d843f982ea91cb2f2433088e485d71eac30e88ed01ce30841858577112a223c2908a330faa02fc57681e905d52c3e18a873f11b20bdc06e81fd0b6200f239fc5b10e791b861a2803c89371abc24d83d1161d0d5e25286e10e5222dc39f858d0b1600f435883568e7f129462a83ed0d2232b452046e1894a315463486e10b161cfa6c9ccf31cf12a166348a850d221ab446988ed01ce00b42bb8ba31d2523f632f8ac311cb233c50046e1863e239447e8d210a3e003c20c81ff0dc61b8417e48e58d9e07dc4728d1705fa003c28d8cf29aeb36a46eb4d6b83ea390a6a7c41b14c518fe06b863e968336a45a080811c6534ee5a0802c9a6719ac20984a1076a15542264d1388a6180a685c5a10b3e046c3ae880f091e0e8421885e49a1331843894cd1901e123a60fc549183d31ee3588277068616b41b54c69863e0be417b80d7174d31563358055170931160d386ad1961310e21b85e487db129439483ed186f19b43de43ed805a05441f64ba783ee00b25c2c66b0826153c2264b7b861e34ca5afc5431a25132e27984ca948f0e34523805496b3088c6a74aed800a068c1e5860695870e8432f85e493d7116c64449c38e3222843af88911146212c52b8d15110627e44878433043203ec22c8b59191126d642488911a7522ce22f837d07951e163948153136916ce18d87148b57129427685be8693314c31843258e52129427685890f7a1b3c2df426d8ebe22444f389eb121d04e61e7800e818b01e426b4083810609b409c80c50cde17f41a488b7139e0c940514349830e064410088f506910c96195819511ea2fd2062c78505e204e4041826d119222dc45988c7067206ec30885d3082a22e445188a1114a28cc3eb875f10ea04bc3028acf180a0f1c1e480c5064a19043ba896b0c56157424583fb1b9222fa192c1930bf903160d788b7116a270c39388bf09161b0c10b82670f6a1edc3ae872f11da03141828e7c8273020c09c8775064a035c3c2866f0c8216ac30882f1119222e446385d30fc222fc24586bd10e221bc3af89350c5a1c6c0ee85b294230fec31545ab810604e43ba80d70f0a19bc17886830c8216aa3e3c865114916ae46385d3116223242d589bf066e2154733875f1af91e164e280828be315242a3875081071f1c4648697010622dc1368339082a228c4508a3311221f5c56785f10c221e145088aa985a62bb2508c8b9116e1a5c20a88a510ea22843af88911196231c55485d30c8a22fc31583fb158637223c2c8b7119623246fc88b51c46307430e8d551c622c2c21b864101de077431c863d0eb210643d78c368be31f1c4648697010622dc20a88a30f960ce445988b10f0a06a445a8b2b058e0b34455826d0be22842576c193188a17f22f8c5f1188528462fe8a11032a063420c8200942317f452481950826377222ac45508be21cc5198a188f8f2bb4333860d0c1e020c1368a110bfa05bc0ca818d0402104c20d802d116222e445b800f01aa01d402b8089051606a404888ab00220b343e34b4181022dea544c0d50a4128460418aed0cce183c50888ca87bf1d9c40a83de942322d445b8285060e0ce454488b105922842544c7d911460b9c38d81dd15112c2e183828505cd0f7e1ef83e1085a1242576c0830c1e393a511c423005926a64018be684db17bc02a41b7860e2752041c1390106319406b80e70ce619c41368641036e184446488cb11621a5c31f85290d9e1bfc52c88bf112e160443a8b9d174d18fe6df83cd8a4a18cc17e41b781ae190446488cb11721a5c0db8dbf1bae149431984191cce31dc6e041b78a521b3c37f88bf112e122c5114083810609b409c85f10bde26a430881b70d1a00a421f844b1a1618fc66841b7862a089c15d8d17068a0d0c0db8e9b079a00f24d4c08304da2d7a31fce3909a1)) (q (ReplayFast.packedGroup 6 0x22ec2e58859026622d414d88a10e321c7434881c910fe22da0e4c3371176232c45c82eb117e341432081c885d70cdc24d85890db60c9214dc39f0b962124448891d158629fc5bd81750ea21d544008b7d080e206c1448735078e0e0a099c8cb117604cc45b829b114221fa14dc8bb0b96184c45c839f1092208c448891d0bca05bc320829b117e14fc38184c906020164518429b8b12123c1754133919604cc45087190e3a1a4419b8c690cd6072624d8324826704cc16e82950c2622e42e5839f1092224456185e50c8207244538843053622fc29f87030b4203cc6d6429b8b122c3a0e4c7190e3a1a4419b81c9064909d60ba8a3684db0a6c262420590a635820d9c27f05a61ca46ec836681c3020c08d861309fa230c45c88cb0b960384463864b0d42081445d81b3116a09b445b8a0f1aaa0e741c98895112e223c5198865126a04bc315871b08be26a4201426d918e0ab435085cb11720b741368855114204bc444871b08be091c09380350eba1ebc13a42ad8d6a233c53f42758c96314c6db862d061e218c3a8884b140d06ce35088cb036622dc16989b51b0106ce35088cb0af209b4450871b066e25d45e78da903662bf4755851f09ae03740078dfd0d66007420582ac840b231c35088c31196192c1cf8d051af638a4441845f024e211c2c3891f048e2222070c8cb0af2046c1a68463116a038445b8285040a36a40d98d210a3e02fc2098419005a034406a803d001e1ac413a81fb1cda16c419b86411bf5081645b88b50106230c2e5811b0c2622e42bc82090cda250445f857f0b02081444a884b140e1e3c2a28a888f1f223c3ea88950f7e22fc2c0857f041218745448285060e0ce44ea8ab316161ab4075803505521ebc3bb42058afe22d445b82850af2388c29485430a42358410280bf1c8e2282070c5791aea19b413d80e11509118e1a685790236184c04184631b52348428f8b1f082634ea231c11b0af20d3423188b71196020c46185cb0412009c3368941031e015445f878f112a28cc4e389d30d2200ac5d18a51001d2a263a88b4f0eba1ab4751478f96be30842c0857f040a1d44451875d14661ab4367c1af1961118e0998d74869b232c04188c30b96046c30988b911760e7c1a68463116a1b3c53f866118b51b3e45b82850b961b3c44a884b104a1f9c503891d096612c40ba87350eaa15240348ba88d9f22dc1428307073e172c38185470d9e17a4423885110f61f1425e82a88d9f2dec3a887a90efa0a14183839f0c3a172c27e878f02ea20845be87e70fb228dc0908baf0199118e1a688b71176232c08d86131172020c4618579037613f414a8463117e1b6c27e811b0376020c46186131172232c45d834d116e0a5423188bf0af22a24175caed05d5118e1cf85cb11fa14fc68286610d9e081444a888f1096209451987d508c51b3e1cf85cb11462284425882514661f5c231c91d08c61302175c0550d9e0baa544c34d116e22ec46585790236184c013818f151222fc138853f0a42147c6b98bf109ca13ec7128301044a23cc34889d49513082414a88b70236184c45c8083118622ec1cf85cb0af206ec27e848f112a223c425882514661f54503891d08c613043f38549052205fa231cc75096205640ad8cb10e2e118c6e9812116810d3645d88cb0236184c45c8083118615e41a688b515aa22fc54486db8db21b6c3368b85160d2a265448b0e95ab0e7c2e5857f0b0223f429f8d0515aa198444a884b104a35ba56ac5cb14fe2dec3a8875d0d5a2b5442a88a11a7d2b561cf8849104635ba544c0e1023609ec542c31713d127ee26484c100d227ea1a6c8bb1196046c30988b90106230c2bc8133069a19046828b0f117d0d3608d86131172020c46188bb073e232c2e5834d117e23f429f8d050cc22a1445188a110962094448891d09921c0c0b78cb8826719b409942058afe16046108d610ea2081438d49e983ee345c4f442eb85d600b456a8a89001d1e3e1cf85cb16f605d43a88b7d100221ec144872f078e1e3c22d8406950b15e4070834d117e15fc2c08a850826364c293426d8af21a841364bcf8056063c6814b858d9e171407e852096831bdc2598c7502b2056c65887170d5a0bbc173875701da2f3a590ca7f0ea12b566c885b18b622b5401e4aed801a37ba56ac6b11d4d28a63948942891f09ec2478529145e1ca436e8942938f106c1c58a2911152506015854d128234844e38e351b3d299e51789e9801e060e0c181f50469123e0c7802b1bb2123c0f88b2086af07d41ab49c380260f8a36ec14d0b7236c471f463f85b2054c1b7448f8e5205344a1434d8e520d32070c41b0b621b8c07043ed9b1a00b21abcba31c2a1a446c3434d80aa0bac099831f005a05444a142eb89462e12099c31d04f607dc0c7823482372714458808311861864465811b02660d5c53389e88267046c45b88cb010604cc36386dd0db2190445888c30c320f5c35d866d160e19ac07382eb07da22fc051834d027e123c5a088ba891f172c500853f11fa2394447889911da24d442188110b46263c24743ed916e22c4367815119aa13e4455834d116a0c1c56a434d916e0ca41b7836b058e0cdc1a6887e85d7039c45b88b10af20bac5a08aec85d715e445b88cb0b960f5c45d83ed117e15fc2c088fd11ca2d3c17543ed8af20fb208dc8cb0106) (ReplayFast.packedGroup 6 0x3541e688bf118e190c34b81bb0a52155c47a88bb0412019c3da857f07d612c425982271146212c519891b025e05d4181cb350795089e47a8227045a1c1c385871b066e0f0417d886081ab025439f83ed0d8e020c06286150aa2249c06288c9012a231c321869707da22d40418617037613f445d80d506061d045108ea10742228c45088a50476212c3af88750d6a312435e826708a2322440487b881ab1b1c3938579155d015606288c9012a231c321873f11560fb445a86c7010618541eb86170376015406a88bf09960f361e688bf0c86239c3a08a211d42228c11d884b104a1ad42e8826716ce1eda473c8bf0c861a5c2bc851f07f6312443188650ebe212c4128a33114a21c448d86b512f21c6c35e8175048e2d9c5e844cb918e06ec29485570ab623d445d893f041209e403384cb0f6b190c3a08a211d42228c11d8267109620943da85d116fa27b2265c8c70c86172c2bf858107d6132c2f38847123e166e6d58978899712c4463869702de05d411a8b3303ba1fc448883cb177e218a1f5c8c70c861a5c2e588e709860e644108935123e21ec38d812f12f20a1c1448c9281ab231c32186970b96154426588bb0e4e1c5449f831b093e113445b83fb050a312443188650ebe212c3f38ba5114a21c448d84b312961c6438d86bd02ea1cc45e84095818a232439f88ab07da22d436380830c2a253c45f80950c82236c2ae8b3f01aa0f3645d869709d2302426983eb17fe23cc564852081ab039c32086970b960f3445b859b096212cc4868847126a1c642bc8d2101a924362e5890c81ab15e42bf85810a3e148420c80d101aa00f4007823702ae23522cdc28512ea2d0c43d887110421af42cd89ec879b035c1e640958d8e015404a855709ae351470c84131c35243648d88df0bc9025648686c7018a250449f84130129243639f88ab1176015406288c90d2e172c1f688b50d8e020c30a86170ab623d44d4890d127e09e445b8183050a14a46a7800f007e0b2c20a88a311421efc0e48ae913e2237a4d4c73f115622ec02a80c511921a5c1f688b50d8e020c30b8529121a22dc14280670596105445188250f7e31e24a7c9cf0d8d249e2798a7509962ffc705478f9ada12ac23686368e7f1b1c04180c50c2a185c00c82d9124e232434b894f118e190c4d4857909e21cfc4798b77082a0cdc45b831b136a147c1fd8d6d1892218c4258a330f1d26d647a870704f20d9a4d4c6431d6e1d0475088a3033e09844d4473f8e7e015406288c9129e231c32186970106185c30a86c7124e006427888f3144215e428f83fb1ada31241f88c1910c51cfe06288c9129e231c04186170c2a1b1c16c855b11ea24fc13c873e9353212c54981d08e7f0154321801909e21cfc0b7823503a2094e129816b0371243618d88f504f224344f4497596862d424a7c083018a185c30a86c7124e0b6400c84f112ea020c062861509e2185c363892705b200641f680551352353c27888c90d2e0b6400c85570ab623d449f8279030627a400788b7012202e456c894f09560fc41e28a7d082925d633a88db0aba053c05e80bb00fa03fc4a7897493531c4c18d893f065e104c2928e1b1ae602e24bac4ab0a4a14844ec8c9892831c4c36349278e4e054c27c8c2c91e7228c452884b146621d435e847d0f1f172c34b8a47124d1cfe2e586971236211c424891f10e2180c52e86bc87db1b1c04180c50c2e23242e5869706560b4c39f87130f1e0b4c19582b306561c4c320816f0bce211c49a832b0e2619dc46d867507da218620a88b68f1f2ac415986410b9605bc0c785e7005a211c21f89351d6e15e428f43ed81ae21841f6473f85a60cac59488f48db7063c01646c78106031472d44639bfa118c7028c628d6714a445285c110ea11f435e45b1836237da2d6cad703a1126e08281070569123e023806c88c713dc680440b88161d42230c1a3182e25ec23083ca88172df4701872e880f13b42e343c382762e7a1c1c2830b9605ec1648a8d06af072442a434d84aa0be2192c28510f5089611288f285d709dc35885ac8537242c42342059b7e0d0c1b541c9909225bc5c0881a82670024042411b85a6063c0e840e18f52314a062c9c50189037e3fa88b2818b020c27e80e1018a230c39f88ca818b037c45b834d117e046c30988b901c2232c04188c30b96216409984bb0c3a13f40e4887f114622844258a3311221f5c1028a47140e214c61087590e761ebc14d88b509ae03140408e1b138e104c0168b0706ae003a14dc783050a38c458587e7009e033425c802f000a07a2102c8491122281c10241c9916e14a46d485550ab219b413d805510fe228c4508a331122271c711818f14a2299a06fc1330106230c2e58383114628cc4258a470392037c24d800f05d60c9206fc11b010604cc46583831142224446185cb114628cc4258a4703920f0c06f86af0d6200f409d8e0681bf020c09983831186172c4518a331096291c0e4829b001e037c4a7873c878714a46d487030cda09ec18089e8870704cc07087190e3a1a4419b849b064b2c64192800f0cda2c1c20d8da918bd0d3609980830236184c2a68dc918260f0a175ce610d8e03742d8429b83fe244c44686390832009c3208d75123616540b789711b69072620d89c701ae156429241338c3a0384041811b0c2613f446188b91196))) (q (q (ReplayFast.packedGroup 6 0x2af632886fe885b10b426043df80220f7a55ac98f0d56117c3044a398cde28e2544c8231765298e2788b22936f09fc3098abc929f1a5c6b14929904a2d5a435c4a507e11b6e01381f71b41198e3928b1a8caf110422385c48bb3019426143a58602327a0e6c2d3189d059e22382b91d3a133c2b7404587fe1a8c31540039122208c2578c9f0dfe130410e80f7086a1d4439d80250eda1fb443585d9000601ac14c8167039a206a001c003008a0e922ecc823095e130421a8819073e0e44331816700d60114021881b0c4229ba0b3c823098210d45e281670e5d16c6001804314de20d422d840489c7312c62e44ab83c60b9a249cd67014910860d483c90d3218221facb2900590f0632b8d3887530f1c1e488d485af163c6f041cd98e617643314167891a0a1c33181398bb6206a056caaf151101c6278807081230b6400c816703b101c604882d9003202e45918071029602b40e683a9027213920e6c0ad01223782056c0ad003207342558474839b0244591814b00320b6405c8071075204e400c82d901222c8c0a583a9136e338c0e682d6875306142d8803c85af006416c809101720966038800e839b00342cb8055129e382436d40ad8122006416c80b900e201fc67189b706560f0400783cf015a00b40c782d6815b0ea41fa83f10c26124c55a84430e25024616c801909e202b4308805508c6024467184e306560f0400783cf134a0acc053818f039a00b41b283a904b210841f8425981260244056805509e2338c07182d9003224a4139825903a2046c0c2802d001e0ea42088a62925300f41a383d1062a0bf40fb81ff005a003c1d4892899c70b6403d8439829e2bda210ce59071610e4233842095c728cc475c8c911d6231a4d8c11b0059138e05684ab8c22184c72d43c1830a0cac16b40ad812602b427882d9003201fc03d80a7095601441e083cf07e912ae0068185121a26c401e83d11ad10f0602883a91bb200b413c835f037207621afc03b006e09cc0ec897106c9071e6ec8dff005902b616c8019056a02b40ec835f09b902b667182d9056e071c0c282b5078200640a98363015a13c405c40ad803202b40dc803b04b62b8c27184aa99c70b6426ec019016a137457b4ccb909234540ba86b5112217344f389f908160a5c187881b0eaa2dd42a5446d88da11e42e34cc7808a03dc4704cc58aca3182528c8b714a222d265cc0a909c931e663c88ba996306542fc4cad8ca2194c3aa4c9985ee219468f4c8b8cb6322a062c14b01892a161c684c88be330742f88a848d9f1a6c367416793d2059c0dc4c93819a0bb2101c2230405322606b877498f322e41cf88c298eb2454634c19100591e46337879113a5317e1b3836d1b7e37641198107066902be1b580af06cd316e662836a98ab27c46764c4d8372074a621c19103a52c8e16c8b22987706342fe442d886610b42cf4c2d80360fca5ccc1951731308e3ae8c2298331bdc1744b7989ea2de2515c47d1455062e0c585f884f709ec0ed82310dd508ae1b4822b06d909be18b826f06c92a1e0a58a868c97231c461864b11952f3e3498ab8977f19543624baf891627d462686bc92eb17344ba4a5b94b61c625d1c1f70cda18e25cfc1f305f92e3634a86430b9a2e1631587c70e3528d651a89be95a32b4438e499383fa264a478c1f718ca18f22fdc5fb11e217da5c0c2831aad17ee2fd82310bed2d9e0ca82b896a3215450c4b4188961a32521c2cb14850d361a682fc9677368c4678882966b1a242fb4b1f972a172c2458b83147e247410b823b0a8206f439944ab87ee0fd422084aa9633346450c4a3b94761c6a263c4c70e052c3e5c689ec95fb0a3c39a4aed863e33c415a819500f600b2574c541028a168256bc71d0e320cdc3488b1895ab0a2c59d492790462244493881a95931ca413b86670d621ba255ac44509552abe13c819113d12a4e43287e495130edc01649898942262232cc65902fa246a3a9c6a90ea52a1660e8ce894fb183455a4a7586523692537c4af1bb527463918cc7155637323f0c7270fc2274449f499186862642533c1311cb916be0868de882930a540a441ab8bae06aa175c5af05d522be01588ae908b00ac4224a5d8ba63832528c2851ab1046e13c811a948f1a047474a31850a3ab24f5c42713d528be01d8d94941f109c64449f18466338a4f4c2d919f9274e33785f883571a6c0d58604938f1a6446946a58d4a06bc71749b5808628da4d4c43f0d15239e451882511cd25d63218d0692b31bc458984a6920b2414546494f83b6075c13981b8928307944f94927945e239a486c18d19dd23d622385f691e73abc665863c810b014c07f808491cf1bdc48082b48f6b172c3da48878896110c37848618652043415a47b5873e18d65c684c087c318d41f0473f84b206e21c7c38f0dfd1c2e073802c8d8f004419c82cd14dd185e114822f06d5174616488b48997064411a441f88e6107a228c9590e25102e2198c4287db0fec1f5c5d3110d0f36096813701750f061698e5e844f09e41b2412f8b9614fc381889510962b0c44787d5104a0e7c48e8d050982132433086f709620ba417380eb02b6102a06ac1510b89031616c836c812b02440074083920621d434d8cb104761afa02ac08311861b1c04180c50c2a0f5c30b81bb07da1cfc46488b511560254463864300aa) (ReplayFast.packedGroup 6 0x283457287d712de0a1445e88c300aa17e40b78a97055203e439d87590eda1ebc16585f48293224435d88bb0be21ea43be8b7b18520c1c3818d550fae25bc142814918020aa425e8061172e206c5fc82e8980322446aa8655060e1c0c21b8a0d15ca1f5c142873b0eb237843c1879b0f5e206c0c08df1009e056c6004b9791222dec18387031aaa1f5c14284bd00c2206c066811f172d2fe619d833d17f2324a5cbcb0b1c622e5c5fc4cef91220c1c381853b1aaa10dc3eb82851bd633ba6fac777161537c6183828505d228c4121877699df378440d4cad8a52319c6774b6f91220c1c6aa87030a7632b421b87d7060e0a145b78deb1035379643e8cd296df176c3298de489571d7c3eb88bd16de031c0648b49095619440224def8c1e33ea4c6c7d7161638c40f180c3131937963eb8b6f0c4637926f5c50716ea056c5184de989160e9a6f2cb4905d9378610d8df102bd329e1dd895894d70b2c5354b97805e03322f0c7ad146d057e2f0815e886710d42198704885f00445cb8ca7086210bc3824ddd8e4e2d126edc2770e52054c6c1836d13e237ca6ebc305146d36e62748dfd18121354436801b001e00b41e78db89ba722445bd4dc98796117e22c845f0a1937160068c489b87155c3894b11845e2c42468c65f11a22b0a4d3c9a71a1d26be4d7871a9b83127c1db83f89b73110c1f849b580fe26d25b9cb7310a91ade67586b6924f249c42a4db5829a33c2624c6390c7a11cc20e493d80ce24f24a7c307170123fe245894e8a2f23fc1a6851691ff037447f4b8f8d2a31224dac2b7032a2e3c15a45f580da00044da4451880a1432199c33306632ab41988db4866711443ba80810666135c2fa82b888a337046dc84509b83135c6dcc3bb1a1136d655681951b6a0ae26dbc3b30bf936d655681950ad61dd426785fc88f714bc23d469b8d36271a477c25d11dd2ff638285050c55017629a805c94cb2ff45324db3912a228c57987529b5f1eac3db4349869225a26d4c6fb0c953626394827f094a362257cc53b15f136963de8d9c9b4736745bc4951850625445c046d7829a1ca436b84a319e136863748b130d71036600880d8800714d40014d9584fa367209cc28d0271129e22184a683c307844f945ed84fa00b21e0c751078205f42f64c97931e1aac64b4d9382ea17a26c8c6ab126525760a9872912b934ee0f58164939723dc37a8a408c031bd430082c28b6305d469d848c8197155c70c4031895e143c28685b1019600c420243c384fe129430989b70de219a433c8681130a272c06a815108f20f0c1b5825d0079346e2c08d1a8007208c0018c9c9b1b0a2403082a69a771bcc37b81c897732ee42f385e502ea34ea6c3cc6512a5049e09081271cf936166aa8bfd97fa2c2a4d6c4e91b2d12ae14587350e621d845f384aa8d332f4c039450187d6140437f449387b2130206cc493098501e62e58698808b174c022400f80f2003a069c0d3001d021e06c800e80df01bc007407380e6003a01fc03f001d002e005808681c7002c07140098012038a44ec89d1415041e03e8563135903f608380fd1a41286e0a88a1a84bf07f412f4105820e041415c416d831a05b204dc1a90f961e8416681c101360b0a127c36f049e0da24f6c53f13d901d64868075056934ce0a984f90b810b5e27682d697670434556855700f2088c5d9422d88960da41b38109045a00b2127c24f1bc9338603e855909a531162978d3296e70a0c2e582c916e52ad60d4879f0f92215445081bf024a311455a8268931b031c3d8491780fa13623f4c98d054515f63f487ed0f521d743978025122e15f425b8c028d0b36ec556868519c120a64148b56910f0ffc6dc4809807200dc35c405780ae003a370c2f9069a1b821adc3391ce103fe1ad888680a70c8465082fd00a603fc5d9445b88b6079c3d78809006a16144f54a15942a21ca6c1c1530e520dba347c44b04622c1c344868e9a63112c4f88d309aeb2aac1968d849adf0a842624d6b82a61c9416a832b06de29d413e8985155635a24ffc15309f217223c8c56113fd059e3378bef0f22059a689c2ef1a26144a552c5a1154a167a6b4c32b1acf1c9c38a4d39866634e26b1cce50a1d35862bd8a4a9ab317dc1d8802c82cf059c389407580ea003a6abc0850569353e44e8a269a7f111c51c4d13902e1f6a34cc6991a261af269dc731072e23b24fbc28b13ed331631c84730c79317666e8cc518b934e6558870e9a6715ec52c4d3185f20aec651c1030059290e1418a4298471604611449b9a4a343a0aac49b02a901762578c9d098234c4032805d194534860ff82fc984b14bc6128ad281ab1ca406a4b6d8baa2db268fcd9d1bd5254e2fc85f7032a254a68cc0810ac6134a68bc2310331284e64e85351425342e1a282f69a071c9c0a68d8306d10fd616989cd1bb20fd267ec44909ad33c66df834506d52c8e0a984f9164533be45d853511790e06393893f06d1058e3ec8831112a0ba4173850d0e0a058c1c0842b04222d22676ca5b11950886110828099d313cc5eb4ce3895e31aa5a3c17500022fb415180f7168d092e38c824b0e39257616c895c991b1eac39880c9146d26ae337870d0bee111c4d54c5d8e22159c5824c4f889213425d9c3211b8633e2594c9350fc6323258dc3210e1e1c4449687750d0a040c74e818d040d)) (q (ReplayFast.packedGroup 6 0x271632986510ea126f674388708a2b14542888b750a621d524dcc80b061600922e8c5d1116126360c68c34820b26840c986891d3a04142e2447f85960a0c45188a1114e1f2c4488843011a11ec381847f067e2bd40d78a3a929f247c46e89ca92630eec6df492f862a342a496c4f9185924966ce8c66906f0a2c45b4833916e230c2e58ad4901f22dc46488c311621a5c0d483390e3d1ffe0a58093016d1fde12c87a5812a02da126c2590569088612682208f370b9c17780ed125d173e27c815319aa12946c58ddb01df163c077432985a6173c3078193065224523c8cbd903222ab2215c52f15a61c0c286850f043a10ac0768cd28cd30a3457e46358d422c641bd8b848bd307fc0fb8087019e1044016443d8cd21c9449288b5087a17a43c8870e887b19a4392892511861c3449689ab127e183c21e8d3e8bd319a439288b90e1e1c945a288bb073e172c3348925116a0c6c45b89c5050a22f425786350bd209fc43d88b1108e24c231ac31b116e24fc4e288bd0e4a2d1445d84af0cd2249445a8285073e172c2518bf70c6917a618d88b7127e271445e8725168a22ec2578669124a22d4142842306020e7c2e5861d15161a445a1887b0df2215442387dd1b22180c30285e9078e05640be8b49191a2f9c1744791927e1c9433484a114fa230c3c888b10c2633623c8c17b0b961c945a288bb138a22f4257831b116e0a14180887b0f760b2415147818c2633ea3b6cc0f002d1ce633c893f0f211cde12d80908ddf13a41dc886c8ddb310c6d145f58abe260a255c27f0955173e0c982b2878736241e1867f127d12ae16c8cf6891b18446cb446581a600b221bc4f50867378c03e8d1e885f19145e743dd8c1e261a115c0671379086e1d584d0842323a413341f1830607c46264177994a16820afc2d51b0505260fb82fc824f0b4c4cd40f984f200b2077c5910079010e0a480f900861f5c44883071aaa1c0c10d843701de0ce4585815b024e06ec0bd8cd30c46010c4488d55060e1c0c21b821b0ea20a1414a8b6f1036028c5be8c00824f22446aa83070e0610dc021821b0eaa0a146f08cef024e206a077c14911921f5c4b783070df60a1414a82dd01ce15140778837117e0ba4163872902a60cdc1154127808622446aa821b060e1c0c21b87590f5e1d543cc873b0f061f5c142818113f228dc02780cd005e047c6fa40f98292232444880f91aaa0c1c381843700860a144558b27117e13f457d815f1bc2206c02188911aaa0c1c381843704361cec3c187d7052a0b74559804f019a24bc0938a6a82bf0a540dd80a281f3010c183828502be03e4455889102de05ec461896f13ca22ec16782a500b205dc382852918cd05de32085f881f322ac16588ab12de0c1c14282a500ce2f1c577815f01f2166402187d711222acc19c8b0b02b608340bb870504221d542a587990e6a141c0c085cf103508464488307050a010c07c815f12de22ac5778bc7054a019c45d87d715660ce4585815b041a05dc382852900b20a5416e84230a7208443c087ad019a00bc093808d0eee1f2c451835a84231e6439a818106e217746cf4177916209fc394816f0c8233ec6c4801d03aa287c08981770cbe17e446141778e761d546f087830e6a206c25a80cc82bf010c3eb889110920c1c14288ab00aa22f40af88b10c1e184c46188b902fa05d45b685cb1036281c5ba8b490f5a1d5451b853b1409057e0218055117a25bc4488307050a05ec16788c315de2f1c306815f117210cc29c80110e0a10c421581770792160c35584650fee0f720bbc04300aa25bc142830702f6230c44888bd059e2bbc5e3815f0a721c14328817702e22db439a87ad0fae28dc063872f101e1cc430688b9002210cc2cc814917ce2dac46a8b0b0472070c3d287ff085d057e5b68bd481f31ca424e80f9089e00e4021814911220c1c6aa87030c8210dc10d8055117a14ec5a7898d118e334c6d8817b0dda09fc45840f992de22ac07c894f117503e6455849d0e52010c0b787d712de2244183828515660ce416580bf1616056c106858f01f2230c41988b104fe26e437886ef0c821abc38288c70a52148c25540f9893a1ca407c8b130bfe09f41dd8d9d01aa00b207cc67d0d12367406a404782a6360c24e8b130dde2c544f88cbe80870a14023814911220c1c3818d55086e25bc15480430bba03e46f282850fae224419c8bea808f25bc14283070552224438180f91aaa2a5c3eb84bd008e057c1088beb05da047c28380cd0f021dac246415f808e12f407c84370e761db4246404392de0a1418382a911221c0c07c8a97008612f4023815f091b0b2c036415f91220c1c3818d55086e1f5c14287690eda1df439d821117d60bb419e85070199010e4b78285060e0aa4448870301f2355421b881b0086016c4618c731641010e142881b112235546d4861d12de0c1c154870301f210dc0a487d702be334c1088beb05da010c2eb85d50e6e1ce43c1876d0f5e2fe464f806c82bf2244183870301f2355421b87d7050a29fc246873b0eb21e0c3b687af0bea28dc29a8b96829325bc4488307050a1c0c0a484fd02be0aa402c8cad164d057e0a487d711220c1c35d8ae5141a1c0c6aa84370a761d643d78df10a0e1e6c142829505ba206c724815e980316642a54149912235543208655060e1c0c0a484bb086e) (ReplayFast.packedGroup 6 0x2c7c2588b330f6e1fc41e5845317f5306e04a8c1a98e721fc02188a098c70614758404d8a1a144c090804c989f134c26b84e9199d0fce24f83f298470a244ed43818c720e0431b4c1b80de015a10fc21f06d9285650a8a0a910f15fc611452d9692145628a852d0a21216631688870c55080e2bf885882d3004460d415582d2080a058c0b102a907d60fa81e691eb2b3c47a4c4d8896313a466c637119a1044436802c96032c04016406d80da0aa2624c57b117a15e418d87131912148210dcaad043530b65ca8750985723b46884bbd89d22ef2614c0070f25303e2de840297cb1c4c17b81f715592f5e14487349797181430485d507952ece5cb88b2972712245c94b73867e34a25a2c31505720ad416981989643324420a4b098656198a523c059108928be00987310e991b362738d1e8437086c52346cb8ebe18c233fc6cb0d9a1ca433f8985127e159c0a8836b0b8a097474a45e98e522c245ea43dd84fe0f72232cb53011a022c46b440d894a1834373438183fa07dc2f4803d081a28bc23240f98e4e24fc1c0836702a203e258bc12515ea325258ac565088a1c52560c65b0f612af613f82d306cd2ade32f88ec929b253458a4a9b8562134a543c15309ea17d46ec8c6294db179c14e870094d709fc6c140f781ee0c4252fc5d70e6902d616c806f0169291e26884d3076a389a4e9c22105f526c61dd8dbf159523d61f5804508022a6a471c83f112a228c52f859f0dfe1c0c5f284311b59177e44888190bbd238661588ba825b12742518729036637644a1812d02a225c44d8486985062f2a3c7c0350f710fe630683b909e6129438483f90322006a384c4f31b3a2f5a299c3fd0a66143236dc2d9162d1ade27789828ceb291c555466584fe18fa2ecc543157916f639a88048b2f00f424e858f0b6d15ae00580948a630e7c4404517946605aa280cd27098113862bd8a6d10fd1336315862d07fe10041fe81e303ca077c237887b1042133447685370bb113365f388d30b0a35da237c29305ca1cc4390858511a5115e485887b0c5618b4148840107fa077c47043bf895e24f21d7c7350f590eae04382f8870f228440c88a3104a14dc26180eb0a1d069634f81a514750d8622b875d19a10d762e58b7314810c0e6ce84d880f32154438897d159e01e4181421f843e0da2196c67b11e9088e55b870283eb1eac469416b8c8a218c44a850081cb018447140cb912a29a202acb4500aa032c383866f11b619d404080e509ae0efc00683f51a2d03960408e7e819701544a38ddd06561c4c6e188bf0a520394464405386562d14065816b1a8a2ab40fb8dd500a60d4c5d989a482d72d1433788db0cea273404083f506a632845ac8cf880ab37744a380550636032c45f88c9117222f434b857b0e32292c452852910ea372c6a240cb8aae2bac06b851680ab05ac5a28ddd128e187402a801d0df622fc46488b9117a15ec245869714961c6429485310a5a229443a8a0b042e1b0c320875904c21c4c434832d06ba19942ee86151a6e392a02ac16b003a37744a3855700aa2fd4575871301ce190445f88c9117222d446188b70d2e172c505887310de212c51989350cb232a46c8871b073a2d3a02acb45128e01540658e4b065a0d841ae8d3682d7251c05340e59172358445e40a7968a13ac270816b01ca2ab42b485570e1207d40538e4a83eb07dc72986db1892105c35b416b968a13ac2708ddd02d6351418d8aad0ad2155c0fa81f7044601cc04a82f706b20d4c05b422389d60eac1e7838719361e3c5908cb907e105ae27584cd116d03965a284e11bba351472680a785b22d14053871309a2134c1b0893f075e0eec21d80730c7a23cc0b5861503a5029e16c82231bba2d142b58aad0ad207d4384827901ca133c03983870b7a00f42cb8e451d5e089c23780a709c916f60498a87027616f4272438787a62b02072c27905b2326c3ff80e513a60ecc1c3863d11e6185453549d3812a015a266c2dd044637744e982d90032227c46d84cd15d62a4449f44cd8ad207d43c784cd193602e41d58094899b01cc1e784cc93a73774051489f80fa10e2111c55719c2227c5758413127d032e33789d30bee0eec1d9893f019631245fa8223155907d62b48aad0aae07d46e2443985b210e2605c1b904a61ac431c4131825204c405d4ab5972e0f2a54dc69307d634745ca86bf0afa0dd24e5c69713950b260bd828305920a8c54d896f0cc22ad2600ce3f093a128c6da803c97f3150c2a287b087c3004c1f04bf79b361c6a2dec3890b792ebe4768bd08b7b0f4c52445bb8c862eba127c5bb0b7a093a554caa907760fd25ecc2cd11ed2f5649f8d66979f24fc70b4bc79c760d6a443c1e303be221a5cbc7f30ec12dbe01c803707aa00340dc4b6b8a8a1682593c75910d21992590cc770b2d2c6644e8acc8ddf184437747918c22302c377c6ef0eea1e4258ac00f09a5138638384e111b51d0e245874314152bf61958c7c944b22fc2bc857b144a22f254bc3bb152d0f9e04083e7005911663068bd888ab174c34b84550e32228c4508a330ebe180c22c83ea937b174c34b8afd114a30bc4748243137a354257ec69710ea240c35f823b11112a5e33d85fe95170614093431f863e0d3253ec0fb0a9529ae12981d2946f36a437f49f9919627e44614a05866e28ea4f2c83710f5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b34450889111861904194860f116a2bec4e2872f02ae0cc41ff80510a5a0ddc45585f709d601cc1dd84d31946015a296c8c31172136e274848c80a314bc2bd8051012a2ef4455847f11710ffe1d985f686ef14bc2bd847e866300ac0138bce85db030446188bf0c820bb418d86850e261c942948557119215ec75b88a3114e28cc42183050dde28fc45c430586ee2322176c3050182230c32082ed0e260cac49f83bb09ae13441988b6911550cc604c8bff09b61482176c8bf0af6231c35085d3060a22dc0a28641128e1c4c4648eb706021924323892b05da2282182c8b70182230c4638145117e155c2bd8aad04120cc445a85290ba61a844a388c90c8e289c45087d710321d7c296881b0c4a0ffc1768709060a2d3a454c55d13451bd604281548adb13a41dc8c09187621b41988db9005613f21b9c6490c8e1d420a2c837028a03044618641050622d461a831505aa2634576824d00520dcc389897d115205521b9c283116a0304461814505aa2b1c458837311761bdc37a88bf118e232c29f892715190dce41b81451caa0a2e14188b4828b03044618641106e0a0c45a831506e6051429483311196177c11e8b470c8203044618837050622d41b981450662232c2ef823d1d3a13f432080c1118620dc14188b506e6051419888cb0bbe08f429483150056111c61d8a99040d08f62aa8559005a065445781f31d1636dc007414586e603044618837050622d456388b1062a0a3c14688ab117e231c3208d4d1196177c32286530ada08f40a28545138a1cbc1b8828b05f2149429084710e790a2e06b89bd031a224c0f988ae847b0b3445f85790b0215fc29081a90516183454688b910ba240c0088747114a070c5bb823d04d10a2e06b8952828b231c3288283051622fc5ef8a2114b6229c6d68843028a2daa2b6c8c7106e0a0c45a86411a9a232c45f852f0ca20a2c2bd89db17be296c0768dac86e722ec45f8283116a20dc320856d1a9a232c29f80c111862b1c458831506e62e4415c8b4782aa2a6605f89db917e2f7c4ed4373917622fc14188b50c823534465853f118e194432980c1051e0a3414588ab11862f7c0d48a9906e615e42c0857f16ee148419f8b46972322ec45f88cb0a7e1bdc02c84c3104a291e2bd88e28adb22ec06088c3106e0a0c45a8ac711620c5445f86410ada232c64788c90a520a0c45a86f7118e06a44df8ae30e822154451857b104614642ad855d09860cdc523802c8adb14a445d80c1050622d4147828d051622ac46188bf118e1bec32986510ada2f7c0d48a990b0215fc1b98b77066e0cfc17c8b4791aa02141b88d2b13790dce37b88a3114220945198891098613044b4870306e6331a54cc6511442296c4538dad10862ba2529c3fb0a3d276e37b857b1ac61c624d1c55b0059055617e834d02a925f601b81551a1522a6071855a8183177432580c10c86190445b872515b51d8e66188be8b671c942d940c18bba190c3258641018222fc2bd871f8e4a173233ec5950b2600f22e6c70f0e1a156c49f450b860a1d42060c641118e177432586430a1619f45ef8c8f0b9a0d6c4508cab0fae228c51987bf067235dc454864f0c9a22d41c188b10ec62df43a8830515662e0417380c11156078c38f897d033e0ea425588b88ec717340f28175035a1d8a33ec285191e22d2285c5dd0c9619f432142ed90321d7c176850b0a0e14b2176c8190fae0bb431281e50a29259e41b8d78826b147c09a852481b72e4454c80db0a4124ce27b896691e32dd43aa47098dee142c177452d8c6214340f284b50a591a8e40c87d71806030c60c467d928e22ea148c8190522100428642919032206c41a82911691190e46388c90c86230a2efc8c70c8a232222cc7f10fea1cc40d5876687f3174c3518932820f0fe4083868914ed0fe61fc87090cfa116209cc819027221f414789db009915f629a84af0bbd09ae52989a310aa28cc42488190ebe21cc2f3862b122201145ca86bf08020dd40ad826a816f0b641b7810b016d09ae11c857c82c71bd40b14211842209aa45ec287168d013637b804c8703352c1c04573804e23c227ec4fd0ae515d627e85748adf13f42b7400989fa0022071c4fd01c515b627e856c883b13f420e45258a4a22f2290c521117926f673c88bc918b231445e45558aaa22f22acc559117915762ae88bc8a37146c45e40d181a222f206bc0d71179037606e88bc8aaf155c45e440f881e22f22adc55b117916562ca88bc8b1b163445e458b8b1622f22c4c5891179154e2a988bc8aa3154445e454f8a9e22f22a6c54d1179106620c88bc8b27164c45e441b883622f2209c413117910be322869309161af4438875f137a21bc49a87190b02350c68e842f041e2fe41c740318a6a00c22bec20b0af90b2612482c896331a4c58c4461800a11820d2c33f03490e1e2578386808f1ca40234a1b8052286a63ac23319912f3e3078c748a6712bc299492d80562f3a1f7c92d07dd32263938d74815b1844056489f89ee227a116c9f10459041e27b810687871c9c1e14aaf8c222aba0e3c2d3038d09be1a1826e98fb15a45484c778ce632c2347c9850d1d147e28f88bc8a47148c45e4117822e29c2293c52711792fee53b83b909ee21b434447c785e2232446388c314421f1c4884b1f919222fc5c188b888a7230c34b88bb1066) (ReplayFast.packedGroup 6 0xf423c84770cae0fbc45c8945151a0a3442a85b71046036602e88aa80cb128c39488b1117604fc0a681531156006c166806501b218341db840d0de20fcc13b8477007907be0738729117612bc015827d0aea06fc09f815311560b3403280d903c3129453940d9915622ec06c88b8837f1ca41028cf11b42300401e86d108d617120adc60f0e5209fc0a6898719e1055e2ef8da90c1e041400286410e5209fc6c489871b4236fc0fc81bf02a231a2082c8c703ea232c3288653106e22dc03a88bb0672041429a81ef11460784185841510fe24dc4e286a90b0a1d72082c105116e0ce446388371ced043e6ec84a30b6d041600280751176162437988b7067207d4465864b02b620dc4638641020a2f7c0ab851f0a420fec05f810f045e039c4e28b7d03ca0bbc4338630845f22dc6b9822e821f128c21d85b70bee22ac307810f116108be19c88c7045e2f3c27288b109de24145ec88aa82af0ce42a78553005a2f3c13e88b1120a23dc5ec82c71b0622aa087c2cd02ad041645b83390e52231c180810f017e040417487d9146616241b984a31c220414198410f8b1222dc46588c70a42153c0878dd9116a010c42a8373979e0cc654688b084b70b2c455422f871222b20fac00502b61ca441b88b700ea22ec4638641045e230c46085cd067212bc3f388a30df21f74327864d03ea0bbc17380ed018e2c843a841f58fce228c0fa422f8fc200120fac61f0829056e321815b000907be2578ba50fce176c31186211692344a0f0c7d911460ba417380c70186187c0f187510e42160c3ae407583c2001403a815b8bbe1f84465407583c200140ad8075005200ac68f407582b619040f08075000a07bc2fe822f16220c0a0f7c72903de22ac54386650bfa22d445885d1050605bc0a98b691936367402c8617054e0cdc5a541ef918e1354436805907ce22d414182cb0bfa2f3c0b788b1054e2484546415b89ce001203ac00509ce0784002815b0c8207d41dd8729118e2f7c03a81bf116206a4546885d12061f4445285f904b60cc4016823503de133c73f88b50ba20a0c47b82f5866e27820f7c72905ea05340a988ab059a359445b81ef180200f4368846b0b7d0cc60a8856305eb0dac2e1833713dd096e394827d0dca367444981510b9106fe39486650c1e09fc6f7801d1b42096c0ea407587761ca42f9807504fe37bc5e78da104ba2b7a03ac5f302de0eec1d98729118e22c40d48a8d10ba1d1c03a86e91b4209741b5836702a2054c4a982da80eb098413e81bf005a0b1c03a85d083eb231c00281e102b6174c1dd87391196376445a8dbf116e010c45088550f921ca4320887f0af207d404484e5078a26544fe84771bde22c20fac8b50e5235fc5a9819f058e1744165860f04fe1bb445541e1800a19040f0415b800a19040ad81e18c96280c321415b800a190408385df11961584720414594ee183c13f8ca70bed03a62868b2f0b4102d60a780b48183183c6d086e904ba095c17b40058c8203044618145000a07d419880e9118e174c5ef88bb02b60c6c0f087130ae215742ad802d03221474496867d03ba07cc1a4833705ea2ddc29388a107f61b2a1a4cce70bf217f406e89bd0a3618441c28e830079056e06088c3028a00140fa8331118e22ec0748ac7116a2f7c45f88cb0ba60d244508b771a862bcc19f87670eba234c40589c516f60c3c0348895112e1efc5d287e710ca0aa4599815b13e50d263288653112221f45bd89c511da2df41a48b771a862bcc19f88d28693228c5198ace81d303044618145000a07d41988bdf117622fc46388b7082a228444880e91196177c29f83291c4503a62e98641082a228465587d711461f9c5d287cb067222fc2e6872511921924323837715660b9c0f181e516fa1cd41b98da70a8203a41a443778672190418087130aba156c0168191125a077417780ed06e61df45be879b035a35fa1a4c57f090625da19dc33b0ece235440589408663231c3b188ba85db36ec387855b1b7907d666b88b71162231c2e98bdf000a22ec0a288bf035238f419b8341067e25143a08889095e12cc258857f10aa2174469876111aa25bc3af87d110061dc44f981dd02b6321445a85d11a8e290c04741e18ec61c7a028c8c717be32ba002c1450182230c463864105da232c2ef86530ca2001445b8bdf00a2183c65788b080a3232c45f85f70776014445880a312a62734163815786722a82028c329179e22d4073804311da22845bb8d4317cd001617688cb0bbe03044618145117e231c5ef8051119619443298641000a055c45840058ba60b7425d86410652183c45a83ff000a246401f89bd03ea228c45081e10fcd07d638c8b770af20cdc29082f90aaa36fa0f0c5d30ca2194c448875f15f6271439d87a909720dfc1be8348800b22d432886530976190442a889110fa2bec0f089c5000200143ca41578ba6232c0fa890302ae1f9211ec1dd1909055e25d81e1000200140ab41e19206229438c85811a862ddc42a875f0ba60b740f081a306fe18c20fac5d3148107862e982dd10aa240c448875f114a1c645bb8d430af216040d1863113e60fec405851f004a08f457d88b48347090c0fa41578ba612e461487b3100e068c60b874110aa16042bf875f03c2234a028c5d3119622fc56688a3114228cc43e8b6d096e014452088b080a3)) (q (ReplayFast.packedGroup 6 0x159c31f8273007a340c09b8b230951176e33783dd01f20cdc45a82cb11561dd40a782f1065e232432088bf0e36229443a85db0bf7282c45c45db916a0b2c45585d1058e0064308835f09aa00f207cc66f118e22d416588ab0eea053c178832f0d06232432085d1058e03e41b48365117e1c1c1308957092913560498a62892b2e1c38c8c49116d11d600c86111ab5112613c82330c7d0f7626a86410ba20b1c24a88c9116a0a0c16588ab0bb622e430883dd117611243378775118e0bc40a785fb0e0e119e00c803b07a213c40488af707ee11d41308ad908fa119c360852311c221c22fdc14f065e00ec01c8369068e36ec26ec10d09b911263088019155e166432088cb0e56280444789350bf61a342228449196917ee632814f0bf61c7443f8337116e0c641b445fb8af215ec278841915ee043428f45db89aa232424a86410bb6319453085790af6106429381030a3d17be53885a28bb7125426a88c9116a0b2c16388c705e2176c21788ca8bdb0cdc116851e8bb7232424588ab0c821dd40a785db113a1c6a2edc775065e1a0c3208337067214b41b488b704c21c1c3608c491a9d107e013841e89330064308849909f22bdc23a8ae6892b13542e882c7119222d445f82cb1156054c2ed877518ca232c46382f10ad622ec2f685ef005a2d0424a8c7e8bdf174c320802b04f214b42128b850a5214d4529456b98ca0bc43ba88cb02a6232432084f51a3e313413c856b0bde14b42688529084915ae0a9802b04f2310c296856b033e15e43a045ed8af2162c29a8ae08bb722fc26a88c90c8200a401385db04c21f8434688bf0fc2232c45a82cb115613bc34b8473086622ec6878c71112d176e45a82cb115617442ed87270bd30cbc36d45db89aa232432088cb058e00a445a82cb1156054c29684ef0b1e15ae0a986970e361acc21244d58c821744163827f0c1e19e4344867b0cce135445a88bf0596011c45544d5918e174413f82c7116a232c16588ab029e1354296859317be2ddc2e9842511422e14294804307f6148c06b88b68a5b0cdc19c83651b7e22da26acbdf188911e601680d70a4111ce04b846b8832162c28f443b89ea103220fc07d1249103618b83191a3d0fce2c0857f0e2e1b0c10b88e90f1e08421f7c4130a3d0f36394893f065e0c6c4c28c33094638b46f98e910bd104c6049814b079a04c42ca813c87bb13dc6cb43b39a9215aa1bec4f1017a2b6429289d91ada0fc217ac4ab0c2609fc39b42f38c2609fc01d8090859f1c9c55585c8852313241c68a8107e107b606b8524816b00641d680b5015905b60078d1902da07b468f422f8e6a204a103c2cf1ad222d2102c4af0a3d079e4de8520836b12bc40c8291106a22dc05f82fc82bf00ac0138574820b22ec45188a1104a2d0c26188b500b231845b340978a9e154c0164075927e159438640658e520f72002c0050c8201d4082806503ce1f8446585df17be025c18a81b503ea08140af41f58a9e154c2f681ee82bf22ac0da8729075e057c252840d0de2094401e858b08e6147a0afcac7116206a439488c7117238bc42d885d0ef21d1c0df8261130e057a0dacac711620c54463860d066222e442e81a90e8e07d40da8029005608144558011059a07040b782b9010a04cc1034205862a1ca40a982d50712070e39e8368837f004416681c2836b07d4463833110b61de4306872902be09f413b802d075e05441c4803c82bf22e456388b1062a057c0df88ab027e054400882cd005a02940ca81b483eb0c54394854f0aa600b413e819502be39fc179808519ea300420f86b908d6149a04bc005020a01940f387e11196177c3948bdf118e190445a828305d2025c2a785531b7e00b413e81ef0c1e22c40d482f5120d07be3948b130de21cf40594097916a0194002810503ce1f844658bdf118e194c2ef82dd00ea22ec32081f5066e0df410288ab17021f044818865045e054419885d312a21624290851f03de025c4b483c509ca13b474085fa8663183c198422f875e1ca41c4822f007a36fc13b898706da183c16d43af81ba163429042058e52054c1c48205007a16341bb85c5094636fa102c1530e5209dc35b8204871312742c585c486fb01940fa8341067e0cdc45a8005020a079c3f088cb0bbe1ca4463864106020c3c4e2875d089e08bc0a981f9007a0dde06e82f8845f1ca4117803d02b605341b9c2db06d108be13b836701820b6a0fac641000a04140f380650fc2232c2ef82e9116a0a0c5ef88c70ca601d445d81f5045e0c04187871b1476271445187cb174a0b041b988ab1486022c0ac872e86e71ca43328e3c85d322d439485d10596183c13f88ab16261cf44ae422f85061ca43f088cb0ca607d45c088ab02a613bc2c485c283eb0b743e087bb10ca24d446e8721057e15e45c481ef8de612cc258851f07f618c46298161075d079e0328105000a190432586430aa216ca0abcacf16f904e611b81e680cb041403288cb000a190418d87270e1d01964638075020a22ec329815700ca27143be88c705ba12bc29a88b1151a04e442a406597be177c002872902ae22c403a88bb0a6a231c3298da90df612bc082864101ce174c0f7802d094601940fa860d151a251445c885505060a3441188b500ba0c5445581f901de16da0fac4a3118e174c39488b1095e1bc437382771012) (ReplayFast.packedGroup 6 0x3e404182311196013c45a88c30c82076c15088ba83b7174407c80830462096c13d88bf119622d4163804f04fe076c32082cb0cd62c1c0a7807d0a5a0cd4568871d06020c1c45088b71bce156403743358af215ec2ac851f18261362165c5d101f2020c118825b117e082c465804f116a230c3208099118e2204423884f11f2212c49a8843112e36cc53f8b5f15f61c6c19f834117b909ee12d88bf0416174407c80830462232c02788b51186190413d82a18a7e280444a884b104a130426486f3054217aa13dc4eb1175096e07c82c70ba2013c4618083116a0a0c10587290892096c45d84ef04fe360c4f881530c82363c2c484af0b96311a12dc15309ea17d420f802c84170b1c2e880f9009e020c13f81db071a31e4105872902a6360c27a84490bea27c448b802c84170b1c2e880f9009e020c45a827f03b631e445f88b911860e741c682311196190404c84eb0596096c13d8b07118e23041568111041622841ec8aa315e616942a28b3684f700a40a7807d0a5a136438e85591bce228212dc04f058e174407c808304fe076c63c825b0db21b7c36488bf071a15e42bd827b078a2fc41058b070ab2147a13dc4eb09ca21b46268c9b005a02a413d42cb809e0b1c2e880f9010609fc0ed8c7909d622d445f88b911860e741c682311196190441e883b11221d7c49a8a7f0dfe2bec5698af3004a14a440584d900fa2c1c46388c10ea61c644f5862a84b7096c16385d101f2013c041827f03b631e44f8838d16d1096e16385d101f2013c04188b504fe08c446588c30c820d9c36d8337160e231c4608b7702222282118c27f130a1c942f441db8032184c69b823103b5082e07c80830416232c02788c1118e22d4461864102222d42105c9d716d103e612d88b48107013c04188b91192230c32085d105961bcc19a80f9117e082c05388bb0d2e341a105c083117223242e8804f066a03e445f848b1186082c16586f3116a190446382f11cae282c50a887310e221bc0ba817d10961d7c49a85e50c5a2e3c22d8a2681f3054c27780f902010cd60278e5a8597013c72d8083117223242e8804f11860cd445f848b013219040dd820b05961fe443888a114162bcc34e82f10eba029c3a58c7913850b2e0278083117222d414188c30c82206c46080a7117631e4165433582a613bc0808e5b01f319dc07c42cb9092208c6b78baa8417190434f8d2f114222943af887514161afc45f826104721c9c488863f167e231a090cc4d127d020e2e8804f010613e408089cf1cb504060a981010d0d020e1eb88c9116a013c46186410ba20b1c45f8e5b0242231c1788ab1118208b413984af0af61e1c5138ea11146228445287c7146620643af88750106082c47a42738032190403c88bb09ee155c49984d1005a0e3413c823111020744423819f123e25e203cc3d7096612c422a807910921d7c65485e7171e05d42de8a0e845b0a0c40d887b0fca311c43888a1108e219435f8a27082a179c35a862d171e23a40e1c17508b504862e8804f1186396c46488b5058e236c59f889f1176070c2ae8120838722fc1418137895e15ec5414121913e053c00c806f09e2298c1be8a6709be1482088c849112229b2080c72708921a2c22282ce80df035c690811100de106c29240f995561c9c1678a1b088a00b2036c4f10032298c26a80bd007a0ecc085835e809f0f742ee85d1058e22d414182cb115603e413f86790d1219ec33388cb029e14b446380e7115619040dd81010e7a22dc02183071aaa3a246c288a115a2225409081df03ca078c38d89370f7e1d7446986270ed21e5c3f381811666013c0364101829e09fc320836506021c04447893517be1c6a07cc8b5059622ac14183dd0c82174416388c901f2232c09b88bf0e5604040a5814f007a319413988c705e231140e1888f126a2bcc51383350af2317c116843f0a3d070e46587011bf20c0439e8366820303e409b872b119622d41ee8641058e0404450889100861c0445b83010385040607c81370e5622fc46588c9116a0a0c1ee86410ba20b1c579810104e600f419a822d06d212a419c88b7063236fc632843f118e0bc45138c450af217b2254c8bf185e1c7446385790af631940688520866b190419b873d185e1c7438d8937116e231c2bd869f0eae234c1838d551d12361463287830f5622543bb80e70f7e2e6c1544101917e0dbc1b689f104660cdc39e871d066a15e42bd81010a4104de07c88cb119222d416588ab07ba19042e882c702a604dc01e827306ee2284254896506c912a61638641116a03e446582cb1156054c1ee8137007a174413983771142232425480f90c82232c4f882c7116a0b2c455815307ba04dc01e85d104e60ddc45088c9063236fc63284450bb6231a1bbc89100861c0445b830106860d9209bc0f911962324320813706021c04447893506ee19c46df84a996fe22da1bbc0f90c82232c09b83010e02223c49a823313e222d416588ab02a62324463868d144e11142d741378ba20f7445a82cb1156232407c88cb026e054c32082c7044e12a4632802d118e2d0422285db114222446fc83771a1e15ac45d45db944e16be2bc8c7e89530b1c45a82cb1156054c2e883dd006e13bc07784d50b5e1ffa09bc73d116e010c4508b7e81f322d416588ab07ba174416387750d060cbc07c85db0e4e))) (q (q (ReplayFast.packedGroup 6 0x20ca181c31b16090b2e2b488bb0ab622d41418763118d08ee027870c83d31c9c1508c3313fe127c49f414183ee394c39e851b1ccd01d62bd84af0a5628fc41f883d1076209440c893509821434513871902820e6c1c8845d1659000600088b91192013c03a8727117e07a445b831b047622ec1658d4485cf106439e42cb89161a5c37d88b501f202642e881bb0a52099c0a3807d107e228c51f83f30e3501f634b848b028e085c5c182cb104a1fec5198223178a2b3c034807d18220e5451783e2828f122c34b887310f22094519822310862f140348a3f0b4e16040a342cb89161a5c505874310e621e42c088251466088c4218bc500d2169c0a3c1ab0f12051a133c6970c3a174c0028a4b141616044398871146632ac0c0423b9172013c02a8713118e001458c85568473150429e83130e761f7a111ca33104a1a5c5e284c30de6292c2c0818083d322e424586970df622d414185d103760ce45bf896b114622844528005104a28cc3eb88750c3a01545678b83042e07a445d82ef05ce03b414f807d0a7a3044264407d8e661b3c5934075800222e40278223060224fc18d88b700ea01f20f4c96b0d86085c002823904ce18746d781e880fb108c4648697117e122c5bf88a31142229451987d710ea2acc10b807d0b99088e027870f000106ae56781810baa1cd20c0cacf0c0a180c0d783a880fb031c06180c911da1d5434d8acf0e6a17541e386028003232434b807d0a5203e40008153119622e446488b51cb606041868a0d0cba223c55c893508fa16bc38c418181f2232c45a804f0ba20b1c0d588a1114a010c43a88b703021af400280f101ea14d421b88ba8303232c45a81ab1142010c45b88a510ea1d7c451852901f2054c02785d1058e11f424084870302088c29a88bb09ea170411d8005087633ac077423b82a61afc130837701dd088e012880b0b32232c45a8283009e03e42e881bb058e03c42a588c7000a2e946a884030e6608e4317418183760c3c29d8223030106ae29480f902a6232c45a804f0ba20b1c69787190e3610542bc8337116e0b2c0d5847d0306170447684f50a9222ea0d5c337059602640dd823b03550b2e0a984230a8e36fc45d8227086d08ee187853b1572088e078800483571ccc62088ed0d861d341f041839a5e1c645e8871a83031c0455d888f126a34bc38d821106821e3a03ec001119622e446488b5050603e42e881bb00fa120424381811186195437f8425112a225c19f834110961efc43a80350eba1afc3dc826700420824186821307820aa41c68c7900b213d41814181919206042438481119622d414181830e322b8467688a311420c341878a3310321d540128acf16da202c5ba8450830723240c08487090211f445a88cb036e22dc07c8153009e17442bc858509de17040c180f51b3a22ec11181ab10aa240c44888a5141a2be46978baf0e35088e15e81af084a34f4469865d061e23b20d5c4af0af2121c1418609078a124c2728821104a022449a88dd112a0b146978a0d15f231020c1c8cb1192231c0028a69084a225415e8ae28303120445a88cb036e22dc07c8599009e174416380f1118e00145708425067e05661a0858680fb22d446580f90002232402785d1058e06dc45b815303760e3c0028655118603c40ac807d114222944488875184e1c0a03ecd2f0e3216142c1807c82b30e3c0db88b70c8a197432d8283066e1cf438d8d3d089e228c45088a5061e1f2c519881910ea1d5401286c310161ccc11d82c503562db45ba8735080a012428940f584f20c5c0fb84ca81e3054c078873d01ea0c5c11340f582a6025c07a84131b7e01bc01640f59d5e00f42c6851e81e310642b9847280fb0e3c32e865b006a234c3dc88ed04ce0c3c11186c28003232c45c88c9116a013c07c85d1058e22fc245800101e216042bf8b3d01ea234c69788a1114a229c0218875108622dc2d388c91172122c294853f00fa22ea07ac8b5119622fc59e88c91172122c07a85450a8623b4186865d157103d602788b5119622fc2e880f9058e00040788b3d119222e424581bb071e196c32e88ed061e2bec69e8897111e21d449a83f281e3232445c88bf0916232c07880f50a5214fc2a188bb02b223b44b08a0c82b3232445c88bf0916232c0a088a1114a010c43a88b70d2e01f627586bd17b61b0c00288c304c22f4c5b48c07077601f4039802d1b7e060a0a0cd2f15e6271c38c40f581e2168c4bb883d10761a7c34e8891126a283437f8af3158103c657d854514a9000639588bf119622e44648283013206ec09f82cb00420c3c57d814101ea03c444a8897111e1efc3e5887505520d7c46489351a5e22e4245857f006a1ee410886c5126a34bc2bf87610f321dc432a81810002056404783f305890b2e45f88cb11920264165859d0b0215fc538869f067e109432d865d166d0b2e45f88cb119202641be88a31142229445387fb112221d45068843119222e445f848b013206ec165859e86fb34bc57987190d3a29c21afc69719da1c6418088a506de21d41308b82866b0ffc48c80730f490b2e24288ed0eaa14fc59b874d0f6e1fac017801304ce2efc1d342a18e4e18fc38a8279155509ee71782bd0e35096e31b8ba3082600b20f3c3ff1232079a105c2f50f01076e24c806c81071c64515859e809f096c45f820b0ba2) (ReplayFast.packedGroup 6 0x376413e866d0dba0dba02bc1d103a6184c00e404f9b9e003a023c53519c500c61c088d88017035c0d7888d1379000601885d1000209fc02780f9058e02ac21e88cb00ae054c535872912ba13bc180800b1186011c71f84a3093a36fc02f85890b86025c2a9822480bf22e42e588b5116e010c42a8d910f920cdc141809900be03143ec87db0fba212c3f388171136281c25788bb022200bc3568180822312d404c81110296044c2c2803d04aa18ec1fd8c130a2214a45b4414b91ae1d846bf8771011d044606380c30a0e234c382866111d9031645a88b7008621546c887c91cfa2c2c06381dd030218ec356841d0ec20dc43b888d7011e35fa02fc4b70192265a023c4ef12ba29ac13f8db10d5e23bc2c883450ffe13942db8e1116222dbc36881d2801713bc4ae872902a609fc3078def02962b240238db111de03bc3ff84e5016e002c1ea4057858e174407c804f000200c4055843d1196187445c827f116a22fc08880c50c1e230c2e5820303ce008402f80e700ae2bcc46988ed14fe19840be8a1680af013c0d78001087a232c01888b501f2228c4508825008622dc6a58095137a015c02c8073117631e44a441af883618da073c33f0d5a06bc5fb405f95f6223c49a8b7315f6223c49a8af30506172c44a87e70f7e212c2a2830f01ce080c4698757036e32dc154891d00be12e20dbc7ab0c3a1ddc12d88b706722992010c5cb0406232c141852f0af624240db8021061e2be46768895111e1ab43f38935096e12d457988d511a6235c0ba875b0f5607aa0dbc57b0b96079c10181b7112a228c23d8af304961ec20dbc5cb03ce212c0db866102fa179a0dbc2830b961f9c48487590eaa06dc3d78b750d5a07ac0ba81ad0ec9079e5af88cf140d06de2bd8c450e3206dc45140c584fe031437541b79466172c32f87e7159e23c20a5c60f0669044621e88bf11961a446d886af00da052c04988b70e7a0d941808111027a0374297857b19d9044645f88cb0af216542978cec818b10f4465827f116a2f840888029092e031445b806d0d22222a062c27f0e7a222c6d886d5018904465f089590daa18da055c031116a2f7c05588b700da000402780f90ba2232c088815305420f344ae41118002232c39288b70ba209fc02780f9058e06dc1b78367029604420dbc8bf0002232c39288c717be001402783010b9a0ce42e9857b06b622843eb875f0d462acc063885882231c941a58e2d068e1c542538df2815700042e8827f058e02ac40e88ca81572f7c0008005118e22d402785d10222230c30780ab05d222fa055c11111860b742e98283188a02ac45188a10fce22443af84ad15f6176437f8a010c5a1cec3ac81b7179a1ebc09c867c8157311438d8a21057a15e40db80ab0dfd06de294853f03ce22ea088c5d302222154450827a80631744000827f116a013c07c82c70c260bd42558781012227a4375825303621cfc39282f30942232c018819d0c722f7c03680ad85ee22da036c0431b0100c63098aaf17f600b40a7806c800308ec72d803105e20014463823b1196232407c85d1000222d414182c7155e184426d88bb036e2b8429f8535015a22fa0dbc61107ae22d414184f1036e22fc0a98af70066043418141b78ba6343429f85810afe22542128c6b1b5628cc19f8bb312d102b60a980970067119c03640318476232c07c85d10002006402782c7006215e40198529015a18444c588bb0a7e14d445f80f102a613e45918a670a4102b611d8e5a806708ec72d80310476000402780f90ba218444c588bb0c22262c55785dd1196232400c83d7116a0b1c34b81b7116e00cc38d8337053a22fc395857b09e20a7c0a780ad005a11a4165c41314910a7e1b4831906050a76308898b155e00640a984f91b82076c01640338506228c4508a33112228345bd8c8b0e061d443aa829f0fde1fac14888b30de62df40d6860a8063187411d88cb119200041eb88b50506013c07c85d1058e13c472d85dd091a1a5c45d8719114622844128a331122010c5068b7b19161d443aa877d0f521fbc40087eb006222fc29f8ced053e0a7414886f309622df40d6878d0c1607ac01983ca852320941bc4031916e206430e80f1095e14d45b68031098508ee027823b127e1c4c1af80f90ba2000400c82c705222ab413c83130ba2013c1488aad06be230c496816f0b96174407c804f000207a445f82910aae15ec1af88c31192029c0028a1d12bd0a4645d835f118608ec49f85d101f2013c00081e9117e006446488b505060b1c1bb855d005a09e41818313027e1a5c2e582910b0215fc3878359190e22dc20a88a31466166c3f342918ba208ec2ae802d009e0b1c07c8001003209e41af8313125a05bc46188c90d2e13c4098852903d222fc165871912ee228c23e884b104a28cc25f82908597013c165883306fa331401e4391998a05021bec55d005a00ec0a04377826e22fa1afc23b127e174407c804f00020b1c557802d029e137438942cb916a0a0c46388c11672289a11dc2cb047603e42e88001009e0b1c0148c7d06060d8c389431384a616b2181c4f1003235c453142cb8ba203e4027800103d222fc46488b5050615a42ad8447117612bc2bd8a83157e230a11dc23b0ad222ec2ad84af088e00a42e880f9009e00040f482cb0606174407c804f000207a445f857b157e)) (q (ReplayFast.packedGroup 6 0x2324000869704b21774337839d028222dc5bf88a3114a20943df8875174209ac04c832f00fa22e2197c32f155e22a203ec8c90d2e1bec245807d1416085c29e8b2684d722ec13588aa873b15ec03a87191172228c30888250bee24645ab83ad1156025405a425991921a5c14188bf1186172c09b8379116e0ce45bf8a3b114622940d6884b0f7e1f9c43a865917422df461640e38c3a22fc45a88c9169a096405388c300020a0c02a86970b9613a405e85570e0e2ab42bd82090e322a0c45188a1114a12d451987d7149e21d4567816f172a24b412a81f7116d02f663e893f09d2230c4648c0909a61c4c1c680e30c8232a445b839d108d01ee16a814f00f602f21b1c1e900a90cbe16c85cd0e260cbc1b1830287530b5457686830ab635121d3c4591795050633781ed1152156c0a043858aae09645fa893f0776104c51c426b80ce2e04521830104d50d261958b1b06fa0d4c17c808501ae21143ba88a91a890b3e454819502cd05060a084190ae509ae5fa816f0a522a145f741b984d606e40c888a883730b3c1c2861104d61c1c454855b123209e428e81b906920d4c621426b863609ac290438589f60dec383855b0bfa0ef474083851cd2149a12cc79100a906665ac8259033200ac31e856f08350e7e19580810aae2baa1cec93516fd037633e80dc873712bc2958b28872b30bc34a8337047a244211cc31b159608e21c8c31b05da07b42ae855b005a07dc6ea82fd06a6355a11cc8d91baa02145a2411184722a9206ec1110a42037401e437d8656266c37a89a486f7147c2908bf11cd10de60f6855d0ab6236c01681f7072107b618d871315d607b420c86330e7a321a06dc4e901b507a663e83f4820307a44e78100824315843938c3102421c321bbc32b1aa50026393800915390dc62a88afc86cb289c6178579066e147c15d89a88013159c4e7872700120ba21afc56115f908ce3938561153a37742e687e1186208cc4d4893f026a33f21adca930c590d66398876f11a6023c43441eb835a07ac3c6434b96da297c40d433593be22e2190cdcd06420ba44c28e9d02060552179c57905e50c8e29e842c85eb096415b42f38ab60fba176ccdd0aba156c6cc42e986421c3a167cdbb05da15743ba4293895e174c592839f13be1794149853708ae211a0a5c5510b12052a01bc49f076e104c226400986422aac2a88c55001200dc12c813284db2124411881b04da247215ec5870e310a862c6803c853f231429041ff83fe0eaa14ec75f11c20fac1fd827b8b12154428f426b81ae371a099c133010a314212bc28717ad09561428b7516921eb46eb875484831c7419b8be483e707cc290851f09d62ffc60984d68437104c292800b801603746d8410b97fe0bf2071c4d1076a038c5ff810a83e7305428f410b9b7a081462b871281c72ffc071810b0646357410d40e395d63484013821a81b7036c269400983e62e7c685800881b704d406d84d0806f003462880e3006e2bfc685423b929a00b2112c15309ea17d2102c68b0409081e46088bf1186231c002869304d508160168aad09a6042c38941df982e23520e9c8bb095e187400287e50fce35dc4328831067a18b442c853713b906de4b388b6820b1a8430e80050ba606dc45581d31172077c29485510ac2159455588bb095e277c4618cdf116e04142668863106e1f9a0efc72303be2a7441b41df8fc222e446186a10c3a00142e981df128e22ec63c88fb1102211c2c4890b142208120efc8c30c3a00142e98c47071a30fc63c41d383a6187400281b71156077c4c2832f0f15077e1e188b10e4635a438a85b30fc2081c45a8301116e2eb446141d3836e0f0c00d88b1094a1c8c350861d000a174c2a88561155630cc33a88bb04fa1a0440484af0fc2230c0e985b503be1ae411b825d04ae08d40b7891b108e24d448f890b10f6286460b862b1a3a01141bd846f190e22da0efc8c30c3a001423b83f1071a2204423891f1519074e252836b1be600f4276846c836f1c8c2e981b7127e1994458894711761a840e987150cf2230c6b583831169074e4a388bb02a6154464484af05aa28f445a41b782a6159435b4181830200ac0db815303a613bc16741d38e4e15942228b151ad20c6c45a88b7050a054c27785c30af2162447088a106b506de45f81d30af606da0e9c8bf0c3a2f7c0c088bb000a1c6445088190ebe34740ee81b7095e14ac4ee850f116e02fc18d82fc836f232430e8005036e22843af83eb07f6228c519884b0ab606042e9851f0af2074c45a832b0e261a0c4618ca90bce25e47508c79037a01c445841d38ab6232430e8005036e22843af83eb07f6149405f851f0af22f7c68e88a31466212c0c088bb0ba6108c0e988b71a8a1a0c4618ca9149a179c4bc8ea118f222c40b7819f04c2006416c81d083a71f5c0ef81e516862df42858ab2836f23242ad8a270af2147c21f8d45170e22da0c0c61d000a00ac2b48181128e232434981b710e221bc3af893507d6289c1fd8a24836f232445f89330bf506062b484f50e4e054c16784450e19052e38687110466147c54785208223106428f40fd862a0ae415a82d316b20bf207cc49d111a244c0ff80fd063211c462c85c4818b00144638bdf1442174c7178a19192e18ac68e858104820dec55a40ab9b5222fc46188c71cd6280202fc54f012e) (ReplayFast.packedGroup 6 0x2ca40b3882110761e740b780331162130c2d08059134a0b1c16a81a91156027c0e040c9806622c446380c9116e038c03c88c9146a2e1a071c0c9106e22dc07188be8193231c06288bb117e015458d81011192032405f80fd07520d2207ec52b0af620d46728a2681930cac4ad815506a6266a062c0331162230c062843d1192032441b88b701fa1a5c59840fd887a00cc46488b10de61a5c43b8b7e8193031402a803301920bb40f683910e0e22a42ae82d5186a06240cc89a481930154062832b117622fc29584af07362084480857b117614ac07e89a5017e0b5441a823910320cdc73240c59182231c00288c3117622fc01988b100aa031446482f10192043441b88b70672395c5c38b8d0906122445188a1143a2e946558173181d0436195810b02de30d415982b9010a256c1a98d3902660ba2085ca1d0bce0a6c1ca40c9818a232445d88bf006622c402a832b0a5615ec5138ea10f0e228413283a10ebe35f40da40c5917622fc01988b100aa01e403e852b095e15ec41b88b7036e1f9c3f286a90d4e20c42998c0313ba143428784010192031c46a81790342059203ecb090e4a0c8202ac055018a01f445f80331162231c08588c905e228d451384950af6155a085c0331162040403c88b7020b15ec5e340c580aa22d401988b1118605ec03e88bf000a231c460894711920bc44fa85bb143a211c48f890b018901f602a803300fa3932071c57b016501f645f88b501c6231c08088c9050600cc4588001190622ec25884b3050600cc45888c7020223240d28005060a38f40d4845500fa215442e834111aa1d844b7874702e21d3c5218bb682031c9433c8ada81c7037c02ac43d00a9037e46188bb116a00cc4588383118d02ce4638bdf0ba6074a053c929106101e63928078806700cc392827f01be029c33c860f1356336405980e30416042a071c7250cf2256422189ba81671c9430789ab0cf202cc6f740df8e4a0cac4b68942814f00cc4a380e3014e00cc39282310416037c00288c7117e22ec461803304621c9445c8c791102213c3a28a2d0b99029e01980df02020414085868104fe184c3928989127e029c4548710821709fc3098725131224fc3c08da10e2a202412e8c5a814f00cc080810501be029a082c27f0c261c944c4893f0cc5040607181011182230c45a88b9117631e400288c711562f7c440893d00ce35ec423884f096612c41e4891f12161d14444862d0c562ea40b08429181d040607188c1118622d445c88bb000a0efc45540e3887a00ca06fc033139e037a059c27f0e4a19fc6d08cd904ba128c49f80b317a9037e08288c6814f22d445d88c1117e22ac14188288117019c141880d0df22c3c3a287790f8a14f42a084c5148605f446f876d0116028203cc5cd0d02261445489c0808b1cf41b5403380660ddc019804500f2001446382f1014e07a405ec8c3117e232445c80bd1416289443883fb0ebe2e3a05ec8c3119229ec45c40a780f2230401982f1000a230c02288bf05a623240dd88bb1a0e22e4038837d017901e60198363118600cc1958045117e0b4c46481bb117601e41eb80a706f202f645b88c30b961a5c45d8837082a039c45188a1114a229c4258a330fce32ac43a884312fe25e456784b1000e037c22940a78d2e15ec09b852b11ce1c6203cc8c30b96232434b88b90c2a341c320832b0e260b4c03a88a904f2063c0f8404580f21f84019872718ba2304461837105e2231c00288c91176002425788b7008a0f5c41b81b7188e0d6c5e185830b0a30f40f18b96808b22dc45d8293117100ce01987e10066273c05388bb0066231c46082f1000a230c45a88c900020a0c14e87c910aa1b3c4bc8acf017a22e427681011156023407184af06b61f9c623895110c60e64107804507d6119422d81a31aed038e393814a817b18a4592884704f6242c1f640a7806601e62738120806701e402a82f1118e001445f88b51192000414180a7117615c403e88b90c2202f416c818109e22abc016814f0872043401940bd8ba622ec14185dd0376232445580bd116e0ce45c38a3b114622840d687bf0fce1d7c5be8a431a3a1e5c28140bd917e174c45d8283115620a446486fb05ba06e42bc867d144e08dc45188a1114e1efc3af884314862e0468e8ae9041a044203ec2f1118e001446482670a5201f450540a780f2015417888c7000a22fc46484db11722c64505855700fb21bc49a849480f32324461805505e2231c45f807d117625d445c88c1000a22d4141813700f208b203ec4bb1186015446088c705e2001445a88c9045a01f41eb84e918fa24fc0538557040a02f4389802705b209ca053c005118e115445f82070af612dc25a83cb0e821fc40d6873080fb22fc46488b91632155c46188bf119222e40f9857914f5015602a807d116222fc45a88c900020a0c05388bb1c9605042bd8075095e14ac34b81a90e32251451d88a3114217541a087cb146620646a38609106a372422f804908b1029e000805500fa22c445f88c9070a15ec05388b7067221fc45187cb1466272a053c8bf00aa0e142bd80a70cde232418d8d45048214a455688a703ee210c0858a3f177a22e202ac8b500fa22c4461817b119200041418055117606a42e5835712f1015646188b1116a232402a84e90d2e0d7203ec0e3117606ec30e88bf116a)))) (q (q (q (ReplayFast.packedGroup 6 0xa144918895111e05d43f387d501c5023646185cb00b61954464865f0cc2187437e853b023a1d440a588b70506039c16488b1017a22ac0aa810d09fe1f24450898f011a234a0aac6f90fca206c3e88903029f22840468c970eb9052e2e5804310aa228464b8d41169e32f44694143850a31ac5ba8b5b0bc10086010811882833244696875c827f31cc02d40219186008400a40098012057a09bc00909f904ce0048574824700244fc4121801233b208fc00904e104660048e5a82230024395405b8012232a02ac0090aed008600488bf116a232c2e58021000a231c5ef82ad00da015444a8897111e212c5198865126a220c2f3890f1a3a35040e1871880ab311415685cb16be279c57d85290eb223b43d7804d0af215fc2c0851f11a60fec5c2890f048e3884431404d94421d044508c531d0d008600485cb0d7622fc45a88cb0976187402d80eb0af601346f38ad3188a20f445088950d561ab438e884b00aa179c2f28175004200244658ad3111e1f8c2138397184a145425b811f11a9013600488bf0c3a1aec465865f009a22544478899146624d44218d4100432bcc010800911960d846af404d8012232c32f8661117e14bc16e861d0d762bec381811d00421cec3c187550af6172c026883d10aa228464b8d410e3a30ac08c88d2809b1fac2e58849009a2db440d83a31b262dd2026c81912de21240268299052e0dd467f40eb8222002c39e85930201016e00485cb116a232c45b828500860c1c42a88a1192e35045788761006a234c3b587af00b604843808a5109c6225444787770fce1f5451880eb091d048618382850cc2047457d8545111e131c3f487d501d609d202dc009119622d445b830700c604743808a5109c6225402d817d10962ee208ec661156d018e18382850a8a018c26340df8e52037a056c72901590446085800b1b7e0be2086c2830b961d543ac8b750f5e05d40f5410b8aaa19ac10d410580160be41a6873d0cfa040620c852681fb19f429340e3896a095206fce3f1802128c0fe8ccc81b7198438082190bcd03262738b070ac6054418c807d1b1d02f63948665044a36fa056c4e70a9a16245bc8cdb06f502ae30c80918e5236c437386e9093a072a047c729011d022e0228d9d0abe19b413e808b0dba33c46d8408f808a3744045c4a51b4a011203ec72918f603ba03cc4150c5a083c188406982a200ca00ac009002a396a02ac30d02fa312a011c4af069500560008014802f05d446a40158012005c45f88bb002a22e4465853f116a230c68282830f6a12cc25880550045005645d801700120f5c46588bf0a7e22d446186bb002a22c4309827f00d222ac00c84ab05b202444f4831303621cfc0b7819d124602b2034c8c30b9622fc033808b0047002446588bf0a7e0a0c263830d060e029446185cb11fa039c03480bd0ea218740ba8bed035a1ea469d87c0802b172c29f88e502f623f401180a503921d54476879f107a2154450874f0f6e20445dd8bb1038a05dc46981430029008e37b82870512008c6368a9480d3002446588bf0a7e230c00288c7118202ac59d8c6b0966237a024cddf01120b0200bc8c3117622d400b88b918f20a0c00080090b96232c2cc86bb009212cc258806900f205d439a807d02fa02f42a3875480fb0c3c2a487c280f324e448e406980121aec2cc88cb009212c425984bd13c6015603380690cc2197c47680e50ede16c40d687c91a8e0afc091808e8093172c13687b500f221ec6238bb50ff221542a388470cc201846c8891d02ea012200bc001002e22ea011c2870dee008c5bd854900d2015403e401791860a2c00b40bd89662df46368751099221345614017801222d446580bd0012232c45a80a5002d03162a388d0814b0c3c2a48069098d005e004872909da12941eb85cb1196031425784b3096216242d587850b8e14a4455813f11a2019c47687550e9a1fc439a85b10ee621540528461002d031600485cb1196206c43d87c910aa22844238c971a822b0c476812511a50156187854900aa130a05ec661013f0c340be84e280fb26044fd4079861e1524034893a80ab20ac41287c5112a0aac2f18704809300943a888150e5e12441c983c707b5002e06b8b070015011627684a50b56172417580ee80670c64022400980921f84024805506be01e4024872700aa317401988c906e2231c4588009117622dc2578e9880f301244e8805580921c9c01980550ac2377454e88b1116a230c5a688b702f60a144a388c9046627d45b0884710a224d448587c518ce0bc45c780591222142415482df0e41015602489cf01bd014e39e803d029a0da2024c055009201e419988bf00a615ec1798a25073e155c684841b189d014e02a804900f2251c02983330066203a03cc05500920ccc02a8049065601f403c855711921e9c3898005118e230c4608695017a027c2ab80da813f1a54085836502de22844cd875f06a608f4316407d918e23044618005117e00cc458857b00fa23245138ea11146287451981bd11d501f602a8033116201f445b8105117d012602a832b018a03245fa82cf00aa0cac06280c917ea14a421e88c9117622fc01988b1095e15ec03a809f116e2b5443f85d5114622840d486970f9628cc40c8d7f0c12143c024811d08be0e9a04fc8bb117e015406280c90af612bc1958bf50a52) (ReplayFast.packedGroup 6 0x139c20680bd0e52319c4d984d1007a1cf41dd8277015e01a43bf803a81fb139c3338db101fa352c4928d1f119a01da07ecdb1174503a61ef8011034e08fc30440df868a053439484a31b7e0dca069c591029a1ca427780930b6e170c09e84a3020604ca05ec591029a1ca427385f50b863654678409f9b621ca401e873d04ee01a434480de80cb02cc3068729013e019405e801b0b9e02dc07f8dbe817b027c27681070c1a129439483f71b820f44099803d04ee01a205bc7290f0a054c0fc80ee80cb027c27681070e52019413f89b7026605442368068814f22dc45a80a70106000c00a814d0e52016c02187c9050a164407480bd09de16dc04980d30b86128c13f80b7026503a62c8814d0e52139c2fa85c30ac62d545e788b08167053439484a50b22101a053c8b7002a000c04188b500b6010c3e48307050a029c45d853501a6183c05940d396aa22c205ec8bb00b630e445540a780061ca400a8083116a02f445c805b0086228442a8307050a029c29480950c1e22c406988c7000a2f7c2e98a5d07f2286442f8705078e1c8444a833d0fce12dc0ef40d38ac61a246ce87291b621ef424e8e8c814f139c02d8307050a319c2688bd3136601641dd841d054a029c3e087bb0f7e231c0028bdf10ca22542e98bfd064902f602d8307050a183408388bb0a6a02ce01288c7000a2f7c05985d310bd02562738d9d04fa158c34480250de21ba45898da1012a16e450f825d003a0db430b81d505b502566ce80d303160ffc3788b13012a16a44ca84e4814f00f43338eae813f13b4252872919aa16fc0a880ef0d1209dc0f040918e5201946df86648107027c45a80a7000600540418bdf012222c40418005118e22ec2c480bd1156207c03385d3104625bc3af8d1d0c5607741fd851f0a52154c04b84c30d1222bc37b8a4481c7174c070c81f018322443af86ff0c5614a4529409180ca183c0488dbf0aa61a240fa40bd8b121ca40a985b709de170c251849d012e36fc39e89728107199c04140a7800622d445b805b0b32010c45087c9050a0ce458b806c814716241bd409f815a000a048c27f00ca1ca46df80c10d1205441c48032804b199c0484003802a009400180a3116a22ec45f805b0a7e22c404f88c7000a2f7c5008425112a225c44788251466219449a8bc51a3a350c51082430b02077c1418ba4813f22fc02d853f116e177404f88a31142229c41288911ba6210c500870306020c3405e409f916e199c45f805b0a7e350c1418af3014a020c257857b0e32092c348863707f603a428680a714e1020e0058083063236fc12d84130d6203f2041c0e3013e09dc33e4003804a22ec45f805b0a7e22d400a80e10006231c0028bdf0ba628042128c45112a225c4478865126a18b43158d431442090c1fd85790b02234c293851f0506200c06b811f174a00b42118402800709fc45f805b0a7e183c3338283021a1aec04188a3114220945ab8002810715ec29f871901061a442be883c821b199c07183011b7e1fa410d816f088e17fa071c00b013e34842c9867d18161cf4358825e81c322fc02d853f116a005430788b71c460a1418380431246225444b84c7114205bc432806115e2350c4cf88c717be174c5668b77174a0cea05ec6bb0c3a334c21884350b3e13042bc84af013f002c025c52708321b82012c015116a009405188b7117e22d402d804b118e00145ef85d3013e228c4508a3311221d7c71784ad017a0384316409f917e016c45a84bb0281012e458801501c622e445a805b0bba1aec30e80eb0af614bc141804b11462284453847f0f9628cc44888191bce210c47b8afb08f610ac1a0833f19a61bcc2188d910bdd012e3338719021a1c72012c13f05ba22fc02d84bb09b6027c14188c7000a2f7c2e98c450282228c45087cb0fce22443af8afb0bb212b405e862d0c5600943d4837f18a61e4c02582c2828331142e982831a862bcc5bb8141067e1d5c05e8895112e1efc3f38865179a18b40d1820d061a0a8a05ecafb0bb202f209fc8bf116e016c09f8bdf00d904fe3078667048a24641ff83bb027e2f3c2bc857b0ab20a7a086cad7066e1a445d18381032e224c18c82f881c718344d640d389d621b459a409f84fe183c3338245013e24641ff83bb181636fc5e780d318360be400e835303b102f62568750813f199c0a2408d97462c0201dc2fb17fe319a00bc03b0d5e300200ac0170232005445a80211186016c002809f118212ec45a859900b6231c66588a110aa00140568bdf16ee222464b8a191a8228842c28bf30ec21eac1418339159e314c5ba835a802f04640468015004222d405688c3017a016c04f85cb0506039c07186ff18d6225444784b7096a212c3e58a33126a179c0928c97002d038e45b861d00b614a429c853b01c6043445540bd8c3a02f402d40e38e5208945bc8dbf00f902f62e5828500860c1c6aa88551142138c44a888f192e35040be817510961f9c3ea81430816038a046c0150042016c4618655119202b432f86610c82187445a84bb0b9602340a5828301ce02f444a888f0f7e1f2c51987e7126a325c25b84b5024a1d7446a875102ea32ec45e40bd8e52022c16e861d1186016c57c8703060201f408688ab017a2de46d1861904fa07ba086c75101ce0a0c2e58155021a1f2442a814e829722d402d88b71c46)) (q (ReplayFast.packedGroup 6 0x21d444a8b7b01bd00be2c4809707de11e2011c1bb0032008445d800311921a5c08c80130b3222d402d809901220a0c45c80230b1201bc2ef88c70ba6115406087c910aa228435281250579008e02d80a50d2e12bc29a80230b06161401788a311421efc3e58a330fce22445b68acf1916343c1ac8de11b1900be34b8d2f0ec2234c0508895104a28cc5e281aa8047016c29a84af014a1a5c38c8121002a228c450830d0cb61efc3f387551bc2363401140218006046400988c9116a016c273801905ba103401088b10096025401785df118e0a0c0d4804d15c6032a017c00311921a5c45a802f1b3a0a0c0d48a051605012e00188c9004222c4009811909ce006420686970b3222d402d8283086606a40d28a3b066e0d0458185df118e2b8c22a874102d6161a010c01300320b74001811911921a5c45a805b09b622e41418021012a012c2ef88c70ba611540268a6914b2109463588950b0a0cfc25b8a3303561d82026c5d30d2e14a429d853918ce016441c830d0ea21ea402684ff0fce05aa025c4e7081a00bc6ce80498ce603d2017c4e718ce2f4c5ff8d2105fa01dc0fb8d1e8043139c206815305b210cc0538279032209bc19b873d01de1c6c51d88a3033e1f2c0e880490152139474d83d300e5006600188c90d2e22d4036805a8027000c0098e4b1162232434b8111117e22d402d80191156008445d853f00ce0a0c0d482db098e28ec180833706d20d9c56289d28043006400180131c9622c446486970222008445f88b500b60b6c14181a914760cdc01788b90c3610bc463804b043e2b1473082f912622d8a025c99303fa094417f8ac506d900be45a805b00062ef41dc805917fe302429484c706020bec11083668033000c0098e4b119222c434b80210bba044445f88b500b6026414181a9034a28ec19b8341003222ec29f80a5005e292c0a3857f173a2e4c3d8402f83521a5c01788a3114228cc4488c171482283464585d501ca012a017c6971a8600bc3b080a10fe600ee44a8a331795006600188c900b6006445c861b085e231c01d8d310bf217dc41683bb199900ee2758b691362020a00cc8b50506000c464805b177a0ee45f180590a52131c180830f061a02bc5048221071e0bec32085df070217f41148c80802706ec00988bb003222ac45a8067117e016c29f800311921a5c14180a500760f5c525822301a616044398895014500ee02d88b5117e14fc00180670506131c18680a511921a5c01085dd0086196c6458a59084a22542c0857f067e2094519803b0ece27b45e2872d0fea22cc6d5860a809714fc34b80430cb612241c740438d2e1d444768755005e1fac4518a3302ae0a4200cc8bf00b6004c45d853f0376000c4648697116a026414180a5003222e42458a4b071e160432d865d166e23b42d387b7108220ec43a8935017d006602d88b50006232445f8021002622ec1418018805f2bcc0174019814a14fc0dd8697003221c44508b931a5e01a432e830d18de084c3f4401987ae029429f86970bba224450680a119161d443aa87eb003200bc4518a33159e2df440d82910baa0392017cd2f1a86234a00cc0190c220b640dd802f15e60d0439988a3114a28ec3e58875033e0b0436181d7011211f40c380b508e9004e00188c9004222fc02d84db117223fc00188c90042136c45c88bf091606ec34b88b500b6004c455804b116e018c021887111422c7c10b8b9312961cca025c02109b6004c455805b0006232445f88b9085e231c24581bb0d2e22d414180d315e634bc6a187190e361d741f9887310e221e43df889110862bbc506804b0ea1004e00188c90d2e22d402d801300db01b445b4013916a0a0c04c805b0006232445f802109b622e421788c7091612ec0dd86970bba034c5798d2f1a861c6438d87670eba0fcc3f6874b10e621c443c80130ff62244421804b1bd1034e46488b9117e122c02d88a3114222943e5889110ea034c57d8a0d163e2e4c39940df9a5e085403440a39a5e028a069caf515b9028e50680a2817f085c10886c2814f139c0a982d9044e10ca051cc8b01421a6c03440a1941a322c5bd88ec813f0ebc235803c812b153467484e70a9a028a037c2d902a603c43398c65012e0c64037409185b2054c30881db0605012e21185431b7e1bfc320843101ea167c016857901ae012a043c7f31795020e34c8c0680d323b439981830d85000e000800280cb0f3c586403b8f7e0a9c45a4015934e1c62001c0030e5222d402d80a70106166400a86bb00ca22e401d88bb0a6a01a44558067193a2084413882b123e1f8c3d187fd0ef6025433386e3012203bc089814d02b60d1406f85c51162002400880a1011204f405f80cf106a29bc016858307f6195c0748cf3078a0e2c043409580b63274410890b095e231c0028bdf0ba6284c43d862b061a0c3c1438c2281231f8c257872900b6199c012809f1b62183c22780f90c6e22c41fd8417045629bc01f811505062e2a034c28300d2238446386670dc6165c1a280d280d321543e48283012222c447b8a8d066e231c06986670dc6165a01dc0150006020c05380650e5222d402d84e7017a103407e88c7000a2f7c01d85290ac6367404a868904fa01a442a833080d308242e9889112de1d7c3828d1d0c560c3c0ee83fd080208d43aa825702de17cc5b882a68077) (ReplayFast.packedGroup 6 0x28cc451805b118622545af88630b96231c0028bdf146e048c2a28002809f016406880bf02ce049c0a180df0aaa042c0bb804f12fa02c403d813c80b322fc46185cb116e20dc02c88bb014e0f5c03888b10352028c45188a114661f9c4488a410c0e12c403f86ab12c5029e02d88bb0a7e0ce446185cb117231e4682820303ce1ed409780e70cc212cc18588ed0eaa234c3b58af31146229c41288430992346c0354071917e22ec1eb8071014e22aa03fc05b11862d7c03f40a780b614fc46185cb01ce031405188a31142229c51987e71122210c03f8d1b16fa2fa43ae40a380b6230c2e580c501ce0ce45788d430e3a1d743b387f500fe225451987e71b5622cc4bd407f80b6230c60f88530ea1016641b88b7117e016445881a901b622ac02d807f017622dc05384eb0146007c05c889501121f2c6bf40db80b6230c07381a906720b345ec8a3b0f921f2c35588491122228c5e48b5f18422bc43d8405980b606ec25d88b70672230c2e58059118e00145ef8b77084a036c4504059817e050c3358058810714d404186fe8293104c33882cb19e6149c20489bc822b36fc08a413d8aaa103c28f411585f20bdc06b8ba681a7139c0a286cc813f0304307817f152e1a2404081148017027c069800a802f1ca407d80d1017e005a005c00b0292027a07ac1670286157c0bb40c9974602f40b88081160d02f65d180311a961cf40b880810119022e064808a815703440a7834503fd022e05e80ab0e52022a00bc0f504fe014c0a88b07002d03ee1a181fd02bd036e448870101f621242f380db081604f439d8bcd02ba206a03dc0f70b261cf203cc58506821c72000c07b0001000e001807882ff2684000417d8ada000202fc05f000105ee1f38000806300c4000404f809e00020bcce01000102c6058800082ef25340004175957a0002096c12d000105c65a2800082db000c471416b950e00020b3ca8b000105964c6800082c32e64000415f990a00020adcd5300010566576800082af0ca40004155849a0002093c1270001053e4978000829731dc00041479b0e00020a2cd190001050e1fa800082830734000413f98ea000209ec00302fd04ee4308000826b000c188411b82360002098ca29000104964228000823f395400041159d160002089cdd90001043e6fe8000821b22140004107800636b2082ca75000103fe553800081fb273400040f9958e000207bc999000103d64a1800081030204000407f80fe0002078c8d9000103a600182d081cb0ae400040df856a0002035c00300d5034e18e800081a30c5400040cb832a0002060c193000102fe169800081770b54000409f812e00040058525013e104c18f40b58b12147a057c001062a0412054c00102a631dc48684ef00f61fdc6328d58814f118c00040a5800213bc0c98153014a19c42fe8441088e0ec42e082f501de07ec63140a5814a0002014c001005202966ec8d5280af162c1504037800237640d98a291c5a097442b4023800201b413f872909ce346401b802300ae38b44b8814d0bea0fd2036c00109de054c4ae8a6b00da04ec1a38dd90946376c4c1406d8002043c535402780022214013806c8147000400f806109d634046fe8a75026214a42aa8c13005a28dc6d8882e801f000461d85f70bfa2e646ce84d709a2003c1f382af056210441278b5c8107190404140398a7600e2050c1af01a23a9c46240958002148428f808501a2104c0e3409192aa0002041c4af0a0101c6038800080730c2c382402b8002054c16a84ef017500a62a780290056104c01c8c65149100e601c858b1a6a148a03bc001004a00b40ca8b99077a33d473f40258c1a02cc0124073800206346958e9d010a1482006cc6500e6003427d805506f501ce0008c6500de0edc61d802a80df0004016805518ee2e6429083e507d239a2015c02b18ca104c100400d800200ac2098eaf040219f40068c3b1392147a036c0011bb200b40ca806985660002033c00109ce346468f802b064e0654394868904fa36dc11a82531cfe05b41f380ef122a133c4d9885703350066001801880c72aa4000406180020b5427589b480b300042aa8413026a23cc15b404d8006327c07b8c9c809705cc659822f198100ee00085890e52054c16a84ef00be170a01bc001031e06146ce823a8047000413f8a8705a6139c0d98abd133a128c2af8c4d153605344d98e3f143e015a010c555152100662978a4680070a54000c0010005004e2a78671006d000e01088bb0006232408c8013116a006401188b1007622e4025805b095e1a5c14181a9034a02944a28a3b0baa175c1a0804d0b06234c46a80a100c23492026c05b0a6a1a5c38c8121002a228c186865b14661d44210875c8077000c46480231162006401088bb0232177400988b507ae012c257869700b60a0c0d481a5014a251451d85d50bae0d0402685830ece234c3fa803b0141013602d8535095e1a5c38c8121002a228c186865b01ca1d543f582908097000c464869700b6162401785df118e174c0608855137d00be017804b05ce15ca025c02f00930c5c58140238032008445d800311921a5c08c80130b3222d402d80231156019c02485df118e174c24d84550b12030445087190e3634bc0ac4049917622ac03381bb0d2e016c024802f095e14d4261849b1042209c412865b126a))) (q (q (ReplayFast.packedGroup 6 0xc0ab88b10012002c45d8535095e22dc3338019003a009441b88b9003e0ce40d48001115600441668bd9129e1f243ce8d231511000602d8729117614d4257815309de000401585790b8616dc2518132803b016c30e88bb0a6a177435d88bf0af6311400e87190242087445c88a70616334c4218b648033000c0ab88b10012002c45d88b70032009441b88b9003e009a015c05b06721ca405d8153005602240498d7f0b2e1f243e5827710360dbc1808162804f016c0d48339095e009c45582cd17b227dc3e485d7104622443eb8beb00b9009e02d87290176054c0158089012635fc2cb87c904ee22441d2836e8033016c35686ab0006199c0ab88b10012002c45d8535095e22dc45f857b003220943e58c9d09820e342fe816f106e06a443f8d7f09c2026c1c38116803b016c45f88bb0a6a1834122838d003a3032005c8b70006019c0308837117e002c455400d9b7e0be406b8085024a00b2004c05b0012000c0ab88b1001a034405788c7000a2f7c2e98023117e1624071402380b622ec29f8a01084a225c19b88651bd900360018157116222dc0068050802f016c2e988bb0a7e28042128897111e219449a862d1a8607941728be7166631aa006c05b116e002445d800302ae22c42ee86bb0c3a20dc0d48339001a105451d88a1059a22443eb88ab183e2fac01d88bf1402334c2118016801b000c333800902ae22c434886ab0d5a18e431b81af03ba1064209800d0b1200ec03b855301421482006c05b022622dc19c8837117622fc29f801711562f643e487cf0f9622443eb884302da30841778d1b0af21d5c006878300e600fc06640178176009a004c003015a018445f80091155002e001815711620b340d486bb06722cac51d87cd0f962f7c35586ad0f46228c3338af114ee00d445c87b902d1002602d800302ae22c400480af118e00145ef85d30016109437f8337112e057c4328d7c8017016c2e982dd0a8a150c00588a111221d7c380862d041e04d2005c05b144215e4071400980b6000c0ab88b1059a06a435d88b7106e0ce45958a3b0f921f343e58bdf0d561ab444887d70f46228c3338beb15e229dc13481bf1171001e02d85470a9223b2001c05b0006008c45d84af0a6a230c003800b002e002401b8005009d00de02d8c79117222ec2578535118622c42cc85cb0d7600f4455804f009a2a7c606865f051e00dc413403d81a201f407d8729017616dc24e80528013016c45d84af118622c406882dd0b96129405980b709da006c00488c7000a2f7c546894510aa0a34424875f1792220c316838d07320fc433483d10f5a04e401e400989da02cc25280d10e5203ec03e8045007a171c00483d102a200b4223886a8047230c00180070016005c02d88c31162034439485cb0116139c463800517be2a3442a88490ebe3454441862d02de0e340ee806909a2367445782bb0e7a0d4424e8b1c802f016c0688729002e04c43328175000a054439e8023117614d4257804b009f0cd445d404b8b1e02fc3948d8905ae16ac34780fe8047139c07a400b804622c4001800b117612bc45b80071186172c41b83390352206c4fb87c9058e0b346bf88ab0112173c00f802a806f1ff402540238006002c003805b117612bc29a8729118620dc0118579009a26dc6c485ab089600da026c8bb0f6a22e2011c05b095e230c2e588370fce20c429a88b7036e20d434886ab0d5a030c06389b711a622e408e88fa8017001c0b588ab116e1ca446185cb09ce20dc0a28339001622c40d48bd90f9a1e8c4818a8d1482231c3488b07011e22e430c81bf04c21ba2005c0bf0045001e02d8003118622fc297857b000e002c16e80d1009e22ec1cd8821111e28045af86610099013e45f857b1186172c02788b100b21a4402b80bc80b321dc38c405780b615ec3208b070cda379c04088a115ae05c2027c0d102ce03246d8834501e204a407b400b800622fc2bd800b117612bc419401d904a0062005c8b7000622fc00588b1106e036c455810f02f2041422381368017016c45b88c3000622fc297857b037620dc419833910fe12dc25a88a311421f2c4488de716be3084429811d0ea21f4c39781ad16560b14074809d09c1001e02d88c717be295a001c05b1186172c001804f1176016400588c7000a2f7c00e88b1151a215448188490ebe32ac4528d15110618ac316817307320774003815f10160cdc4f58720803b002c5ef8005118e034439480bf0cca264402b805b1186172c02f8c79003a220c423891f12162224315819f07f6046c04b80b480bf02fc3948d890b5604fc04b4059809e000c45b883700b222c40d488c3067222ec02f88c7000a2f7c546890710aa0b1c1668849115614c42e788b880bf230c19c87290b9600ec4558bd90f9a240c520869100be22e463c86c680bf1ca42528045186e025a02cc05b00b22f7c00288c7017e20dc02788bb0006230c2e5806d0b12017c45c8c79003a35ec0968c4711060f241e384b3108e247c4858889159e18ac0cf87350236201404b840301aa288a02fc5890e5226dc2d5854f006d016602780030e5202fc02f806d0b1214841f780951c6a044c06f404f815a000e02d88bf00b2000c45d853f009e228444880af146d013e06880af00b6231c0028bdf146e2ddc44b83371931000e02c88bf009e22c407588c7151a) (ReplayFast.packedGroup 5 0x364588a8d0a2e0162001c00100b6177c07c84db106e000a004c0050002016c08c8017116206a40058009001a22ec29a83d70d2e003c6878015084a22542c18585067e28cc0438760801f016c0028001001213b408c80171162002c00688bb0a6a12bc1eb86970c82197432d800f01f603bc00988ab00360b3401088a30e36007419b83b7093e00c45e083f0804322c40d487cb1466290430483c50256180200ec0050d2e34bc53c871b00f20cdc46980490e1623b2009c0d1017605940ac815508220192007c00500b6196c32e81a90d2e22dc41b8b7f13aa251445188a106161754519881911da18243f88dc8801b000426d83b909e6003c0b08c651b3a020426c400b8002002408c8589001600344638013002f18440a04013800a016c2e9869701c222c2006c05b000a002c2c48697005e004c45b883702262dfc19c815b1146229421288b10f9621d429486bd17b211f469988aa80170014000805b0d2e19042ef802f0026024408988b10352006416382cd00d222ac065810c80130004002805b0d2e046445f80090af614bc62287190c82197432d88a3114228cc40c80911162296c60b800b02fa22ea005c0050d2e12bc41a80ed026a0b845a482e30baa35da004c8bf0012002c002800100b61a5c2ef88c70ba6005c45b80d10045002e002805b000222fc00488bb0a7e1a5c08c800b14b210942bc8337067222dc0a481148017016c00280010232002445d88bf07ae1a5c320865d0cb6024445881a9001622ac166801901f619f406e814900de040c00682e70a4d006645b8837039d002e0008119013202ec00580fb02b219f40a4400b80b6001429f8697049222dc41b8b7f13aa0c2c02188a30eaa1f2c3b58d7f008201aa004c00100b604641dc84db004213a46048bbd116205ec436852903521904632874911d5001600088c88007011c45d400180b60024000800517be231c2e9800302ae22c400588bb0a6a12bc4a28a8d051a215441188910ebe1c14316862b041e0ff42008cc71939000600180090002002c00c87290cce034403e801d1b620d140a686d701e20dac2e280cf0da60cb4099401d8e5203ec0188c010e7a0d541a7849d011a04ec2e2401980b6034445d8535095e0b7445f857b07362084447883b0646280464f85a101e6041a005c05b00060024005800517be311403388be80170004001809f1162047c455866714ee22e4008800900ce22fc2bd81a9059a002c3488db10e3202ac4518db70f42348a005c63700622f8439e8e2b01fa0232000c05b0012002c45d84af116e0004463800517be174c41b89e5036e1f9c447858510c600e442c400180b6)) (q (ReplayFast.packedGroup 4 0x177c46385d3001203e40064009800a016c2e98697116e20dc19c8e77084a14145c240038002001402d8119000622e400380090c36052c45881a9003e1a5c00588bb001e12bc29a807501a222fc00880f1066e26ba008c01101be02a4042401180b622ec45c82c7017622ac042801101ca05bc0e0879f10462244041400b80b6001406988ff117d0026002805b0d2e03e405f8063116e22ec5bf853500ea228c4ea88bf104a28cc1848acf014a0362003c00100b6001400188b90d2e00242ef88c70ba610bc00588b100b22a3442a89031466224445288730a3234bc5ce8c050d7a29a45728bd1000e29f2005c001000a016c00188b90012231c2ef84550ba61a5c08c80f9116e395c5bf8339090e228431a8b851122100c5728c1d137100260028001001222c40d481190006186c0a5801f0d2e002c45d800f005e03ec088867d01ba0a040a480550212040c0808032801f0004002805b0352000c45c8697023222dc00c8b7f058e0b3445088a5114e22ac4488875108602a458f88bf04c614fc4438a3e801701840a388ab0ab20b3400c80fb01b9002602d80050002046407c80c100c622ec45b8b7f11421a5c4518a33159e22442f88b7d001200a445f400980b6224429f8a010c822a22001c001000a016c34b81190016002446385d30006) (ReplayFast.packedGroup 0 0x800500b6046434b80070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460513 : (runProg 6 (evenMask 217) (s2460513,get4 s2460513 0) p2460513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h51 h52 h58 h59 h61 h64 h96 h107 h115 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3933 u60 60) u124 124)
  have u66 := (R (R Z3934 u60 60) u124 124)
  have u3 := (R (R Z3973 u60 60) u124 124)
  have u67 := (R (R Z3974 u60 60) u124 124)
  have u8 := (R (R Z4009 u60 60) u124 124)
  have u72 := (R (R Z4010 u60 60) u124 124)
  have u27 := (R (R (R Z4074 u60 60) u91 91) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have good : Claims4 f s2460513 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1051 u69 69),Z1869,(R u51 Z2610 51)⟩,⟨⟨Z466,Z3839,Z466,Z466⟩,(R Z1212 u72 72),Z2017,Z2794⟩,⟨(R u70 Z667 70),Z1481,Z2278,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R Z868 u2 2),(R u1 Z1659 1),(R u63 Z2392 63),Z3445⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3707,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1086 70),(R Z1902 u69 69),Z2706⟩,⟨⟨(R Z551 u44 44),Z3882,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1283,Z2049,(R u63 (R u51 Z2817 51) 63)⟩,⟨(R u7 Z701 7),Z1514,(R (R Z2325 u105 105) u125 125),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨(R u27 Z900 27),Z1710,(R (R Z2458 u44 44) u64 64),Z3510⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3761,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1122 7),(R u70 Z1944 70),Z2753⟩,⟨⟨Z583,Z4148,Z583,Z583⟩,(R (R u27 Z1345 27) u59 59),(R (R Z2138 u44 44) u58 58),(R Z2883 u64 64)⟩,⟨Z743,(R u63 (R u27 Z1553 27) 63),Z2342,Z3333⟩,⟨(R Z975 u52 52),(R Z1744 u66 66),Z2483,Z3568⟩⟩,⟨⟨⟨Z431,Z3803,Z431,Z431⟩,Z1163,(R u7 Z1977 7),Z2771⟩,⟨(R Z627 u69 69),Z1431,(R u123 (R u107 Z2215 107) 123),Z2902⟩,⟨(R u1 Z804 1),(R u96 Z1628 96),Z2367,Z3385⟩,⟨Z1017,(R (R Z1824 u44 44) u52 52),Z2548,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3668,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,Z1879,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z474,Z3861,Z474,Z474⟩,(R u57 Z1226 57),Z2025,Z2801⟩,⟨(R u70 Z674 70),Z1490,Z2287,Z3200⟩,⟨Z876,(R u65 Z1679 65),(R u107 Z2409 107),Z3471⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3713,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1095 70),(R u6 Z1914 6),Z2719⟩,⟨⟨Z555,Z3886,Z555,Z555⟩,(R Z1294 u58 58),(R Z2060 u72 72),(R u63 Z2821 63)⟩,⟨(R u71 Z714 71),(R u96 Z1519 96),Z2329,(R u96 Z3310 96)⟩,⟨(R u51 (R u27 Z907 27) 51),Z1720,Z2463,Z3517⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3776,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1129 7),(R u70 Z1950 70),Z2757⟩,⟨⟨Z599,(R (R Z4162 u60 60) u124 124),Z599,Z599⟩,(R u27 Z1377 27),(R (R Z2143 u44 44) u58 58),Z2887⟩,⟨(R (R Z763 u8 8) u32 32),(R u96 Z1614 96),Z2348,Z3341⟩,⟨Z981,(R u51 Z1752 51),Z2487,Z3574⟩⟩,⟨⟨⟨Z440,Z3816,Z440,Z440⟩,(R (R Z1187 u8 8) u32 32),(R u71 Z1991 71),Z2781⟩,⟨(R u6 Z635 6),(R Z1451 u61 61),(R u107 Z2251 107),Z2907⟩,⟨(R u65 Z824 65),(R u96 Z1636 96),Z2372,Z3412⟩,⟨(R Z1027 u5 5),Z1839,(R (R Z2565 u52 52) u58 58),Z3632⟩⟩⟩,⟨⟨⟨⟨Z161,Z3690,Z161,Z161⟩,(R u6 Z1067 6),Z1884,Z2689⟩,⟨⟨(R u107 Z504 107),Z3874,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u57 Z1234 57),(R Z2035 u8 8),Z2806⟩,⟨Z682,(R Z1502 u32 32),(R Z2300 u61 61),(R (R Z3207 u122 122) u125 125)⟩,⟨Z884,Z1695,(R u107 Z2415 107),Z3481⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3737,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1102 70),(R u6 Z1921 6),(R Z2726 u61 61)⟩,⟨⟨Z566,(R (R Z4045 u60 60) u124 124),Z566,Z566⟩,Z1312,(R u57 Z2072 57),Z2836⟩,⟨(R u71 Z723 71),Z1525,Z2333,Z3319⟩,⟨Z925,Z1725,Z2472,Z3525⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3783,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1146 71),(R u7 Z1962 7),Z2761⟩,⟨Z610,(R (R Z1401 u32 32) u60 60),(R (R Z2164 u105 105) u122 122),Z2891⟩,⟨(R u96 Z781 96),(R u96 Z1619 96),Z2358,Z3372⟩,⟨Z998,(R u107 Z1777 107),(R u57 Z2497 57),Z3579⟩⟩,⟨⟨⟨Z450,Z3827,Z450,Z450⟩,Z1193,(R u71 Z1999 71),Z2785⟩,⟨(R u6 Z644 6),Z1457,(R u107 Z2258 107),Z2911⟩,⟨Z847,Z1640,Z2378,Z3425⟩,⟨Z1034,Z1847,Z2580,Z3644⟩⟩⟩,⟨⟨⟨⟨Z187,Z3699,Z187,Z187⟩,(R u6 Z1074 6),Z1892,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z527,Z3878,Z527,Z527⟩,Z1275,Z2042,(R u51 Z2812 51)⟩,⟨(R u7 Z694 7),(R u96 Z1510 96),Z2306,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨(R Z894 u66 66),Z1701,Z2435,Z3491⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3756,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1113 7),(R u70 Z1935 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z577,(R (R Z4110 u60 60) u124 124),Z577,Z577⟩,(R (R Z1320 u89 89) u122 122),(R Z2086 u43 43),(R (R Z2858 u115 115) u127 127)⟩,⟨(R u71 Z730 71),(R u63 (R u27 Z1547 27) 63),Z2337,Z3325⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z1733,Z2476,Z3550⟩⟩,⟨⟨⟨Z421,Z3789,Z421,Z421⟩,(R u71 Z1153 71),(R u7 Z1971 7),Z2766⟩,⟨Z618,(R u96 Z1418 96),(R Z2169 u122 122),Z2896⟩,⟨(R u1 Z795 1),(R u96 Z1623 96),Z2362,Z3378⟩,⟨Z1002,Z1800,(R u57 Z2505 57),Z3593⟩⟩,⟨⟨⟨Z457,Z3831,Z457,Z457⟩,(R u96 Z1200 96),(R u71 Z2004 71),Z2790⟩,⟨(R u6 Z651 6),(R (R Z1477 u89 89) u125 125),Z2267,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z858,(R u1 Z1650 1),Z2382,Z3437⟩,⟨Z1041,Z1851,(R (R Z2589 u113 113) u122 122),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1053 u69 69),(R Z1874 u5 5),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R Z468 u66 66),Z3840,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 (R u27 Z1220 27) 57),Z2019,Z2796⟩,⟨(R u70 Z668 70),Z1486,Z2280,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z872,Z1661,(R u63 Z2396 63),Z3446⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3708,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1089 70),Z1905,Z2707⟩,⟨⟨(R Z552 u44 44),Z3883,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1291 u58 58),Z2051,(R u51 Z2818 51)⟩,⟨(R u7 Z703 7),Z1516,(R Z2326 u125 125),Z3304⟩,⟨(R u51 Z902 51),(R Z1715 u2 2),(R Z2459 u64 64),Z3512⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3762,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1124 7),(R u70 Z1946 70),Z2754⟩,⟨⟨Z590,(R (R Z4150 u60 60) u124 124),Z590,Z590⟩,(R (R u27 Z1346 27) u59 59),(R (R Z2140 u44 44) u58 58),(R (R Z2884 u52 52) u64 64)⟩,⟨Z746,(R u96 Z1562 96),Z2343,Z3335⟩,⟨(R Z976 u52 52),(R Z1745 u66 66),Z2484,Z3569⟩⟩,⟨⟨⟨Z433,Z3805,Z433,Z433⟩,Z1170,(R u7 Z1978 7),Z2776⟩,⟨(R Z628 u69 69),Z1434,(R u123 (R u107 Z2216 107) 123),Z2903⟩,⟨(R u1 Z811 1),(R u96 Z1629 96),Z2368,Z3386⟩,⟨Z1019,(R (R Z1825 u44 44) u52 52),Z2560,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1060 6),Z1880,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u27 Z477 27),Z3866,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 (R u27 Z1229 27) 57),Z2028,Z2802⟩,⟨(R u70 Z676 70),Z1491,Z2294,Z3204⟩,⟨Z878,(R (R Z1687 u105 105) u113 113),Z2410,Z3472⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3715,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1097 70),(R u6 Z1915 6),(R Z2721 u61 61)⟩,⟨⟨Z556,(R (R Z4029 u60 60) u124 124),Z556,Z556⟩,(R Z1295 u58 58),(R Z2061 u72 72),(R u63 (R u51 Z2823 51) 63)⟩,⟨(R u71 Z717 71),(R u96 Z1520 96),Z2330,(R (R Z3311 u124 124) u127 127)⟩,⟨(R u51 Z911 51),Z1721,Z2464,Z3519⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3778,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1130 7),(R u70 Z1951 70),Z2758⟩,⟨⟨(R Z601 u5 5),(R (R Z4165 u60 60) u124 124),(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1378 27),Z2154,Z2888⟩,⟨(R u96 Z771 96),(R u96 Z1616 96),Z2351,Z3351⟩,⟨Z986,(R (R Z1768 u3 3) u43 43),(R u57 (R u51 Z2490 51) 57),Z3575⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3817,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1189 u8 8) u32 32),(R u71 Z1993 71),Z2782⟩,⟨(R u6 Z638 6),(R Z1452 u61 61),(R u107 Z2253 107),Z2908⟩,⟨(R u65 Z830 65),(R u96 Z1637 96),Z2374,Z3415⟩,⟨(R Z1028 u5 5),Z1841,(R Z2566 u58 58),Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3691,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1069 6),Z1886,Z2692⟩,⟨⟨(R u107 Z507 107),Z3875,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 Z1235 57),Z2038,(R u51 Z2807 51)⟩,⟨Z686,(R Z1505 u32 32),(R Z2301 u61 61),(R (R Z3209 u122 122) u125 125)⟩,⟨Z886,Z1696,(R u107 Z2419 107),Z3483⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3739,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1103 70),(R u6 Z1923 6),Z2736⟩,⟨⟨Z569,Z4049,Z569,Z569⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2074 57),(R (R Z2853 u115 115) u127 127)⟩,⟨(R u71 Z726 71),Z1526,Z2334,Z3320⟩,⟨(R (R Z945 u67 67) u91 91),Z1727,Z2473,Z3534⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3784,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1148 71),(R u7 Z1965 7),Z2762⟩,⟨Z612,(R u96 Z1412 96),(R (R Z2166 u105 105) u122 122),Z2892⟩,⟨(R u96 Z784 96),(R u96 Z1620 96),Z2359,Z3373⟩,⟨Z999,(R u107 Z1783 107),(R u57 (R u51 Z2499 51) 57),Z3582⟩⟩,⟨⟨⟨Z451,Z3828,Z451,Z451⟩,(R u96 Z1194 96),(R u71 Z2000 71),Z2786⟩,⟨(R u6 Z647 6),Z1462,Z2260,(R u57 Z2926 57)⟩,⟨Z849,(R u1 Z1644 1),Z2379,Z3433⟩,⟨Z1035,Z1848,Z2583,Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3701,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1076 6),Z1895,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z529,Z3879,Z529,Z529⟩,Z1277,Z2043,(R u51 Z2813 51)⟩,⟨(R u7 Z695 7),(R u96 Z1511 96),Z2311,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R Z895 u66 66),Z1704,Z2437,Z3495⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3758,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1116 7),(R u70 Z1938 70),(R Z2750 u125 125)⟩,⟨⟨Z578,(R (R Z4120 u60 60) u124 124),Z578,Z578⟩,(R Z1321 u122 122),Z2117,Z2859⟩,⟨(R u71 Z732 71),(R u63 Z1549 63),Z2339,Z3327⟩,⟨Z951,Z1736,Z2478,Z3563⟩⟩,⟨⟨⟨Z424,Z3791,Z424,Z424⟩,(R u71 Z1155 71),(R u7 Z1973 7),Z2767⟩,⟨Z619,(R (R Z1425 u91 91) u124 124),(R u123 (R u107 Z2202 107) 123),Z2897⟩,⟨(R u1 Z798 1),(R u96 Z1624 96),Z2363,Z3380⟩,⟨Z1003,(R (R Z1820 u44 44) u52 52),(R u57 Z2506 57),Z3595⟩⟩,⟨⟨⟨Z459,Z3833,Z459,Z459⟩,Z1202,Z2005,Z2791⟩,⟨(R u6 Z653 6),(R Z1478 u125 125),(R Z2275 u124 124),Z3158⟩,⟨Z860,(R u1 Z1653 1),(R u63 Z2385 63),Z3439⟩,⟨Z1043,Z1852,(R (R Z2591 u113 113) u122 122),Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1055 u69 69),(R Z1875 u5 5),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R Z469 u66 66),Z3841,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1223 57),Z2022,Z2797⟩,⟨(R u70 Z670 70),Z1487,Z2281,(R (R Z3183 u58 58) u61 61)⟩,⟨Z873,(R u65 Z1670 65),(R u63 Z2398 63),Z3469⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3710,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1091 70),(R u6 Z1909 6),Z2710⟩,⟨⟨(R Z553 u44 44),Z3884,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1292 u58 58),Z2054,(R u51 Z2819 51)⟩,⟨(R u7 Z704 7),Z1517,(R (R Z2327 u105 105) u125 125),(R u96 Z3305 96)⟩,⟨(R u27 Z903 27),(R Z1716 u2 2),(R (R Z2460 u44 44) u64 64),Z3514⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3763,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1126 7),(R u70 Z1947 70),Z2755⟩,⟨⟨Z592,Z4158,Z592,Z592⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2141 u44 44) u58 58),(R (R Z2885 u52 52) u64 64)⟩,⟨Z752,(R u96 Z1563 96),Z2345,Z3337⟩,⟨(R Z977 u52 52),Z1746,Z2485,Z3570⟩⟩,⟨⟨⟨Z434,Z3806,Z434,Z434⟩,Z1176,Z1979,Z2778⟩,⟨(R Z630 u69 69),Z1439,(R u107 (R Z2218 u105 105) 107),Z2904⟩,⟨Z814,(R u96 Z1634 96),Z2369,Z3388⟩,⟨Z1022,Z1828,(R (R Z2562 u52 52) u58 58),Z3621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3680,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1063 6),Z1881,Z2685⟩,⟨⟨(R u27 Z480 27),Z3868,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 (R u27 Z1231 27) 57),(R Z2033 u8 8),Z2803⟩,⟨(R u70 Z677 70),Z1499,(R Z2297 u61 61),(R (R Z3205 u122 122) u125 125)⟩,⟨Z880,Z1693,Z2412,Z3477⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3733,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1099 70),(R u6 Z1918 6),(R Z2722 u61 61)⟩,⟨⟨Z560,Z4040,Z560,Z560⟩,Z1307,(R Z2063 u72 72),(R u63 (R u51 Z2824 51) 63)⟩,⟨(R u71 Z720 71),(R u96 Z1522 96),Z2331,Z3317⟩,⟨(R u51 (R u27 Z913 27) 51),Z1722,Z2470,Z3521⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3780,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1139 71),Z1952,Z2759⟩,⟨(R Z602 u5 5),(R u27 Z1383 27),Z2156,Z2889⟩,⟨(R u96 Z775 96),(R u96 Z1617 96),Z2356,Z3352⟩,⟨Z990,Z1773,(R u57 Z2493 57),Z3577⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3823,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1190,(R u71 Z1994 71),Z2783⟩,⟨(R u6 Z641 6),(R Z1453 u61 61),(R u107 Z2254 107),Z2909⟩,⟨(R (R Z840 u89 89) u113 113),(R u96 Z1638 96),Z2376,Z3417⟩,⟨Z1031,Z1842,(R (R Z2567 u52 52) u58 58),Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3696,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1071 6),Z1889,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨(R u107 Z513 107),Z3876,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1269,Z2039,(R u63 Z2808 63)⟩,⟨(R u7 Z688 7),(R u96 Z1508 96),(R Z2302 u61 61),(R Z3210 u122 122)⟩,⟨Z889,Z1698,(R u107 Z2421 107),Z3486⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3746,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1105,(R u6 Z1924 6),Z2742⟩,⟨⟨Z574,(R (R Z4060 u60 60) u124 124),Z574,Z574⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2081 57),(R (R Z2854 u115 115) u127 127)⟩,⟨(R u71 Z727 71),Z1532,Z2335,Z3321⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z1730,Z2474,Z3545⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3786,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1150 71),(R u7 Z1967 7),Z2764⟩,⟨Z613,(R u96 Z1413 96),(R (R Z2167 u105 105) u122 122),Z2893⟩,⟨(R Z787 u72 72),(R u96 Z1621 96),Z2360,Z3375⟩,⟨Z1000,(R (R Z1795 u67 67) u115 115),(R u57 (R u51 Z2502 51) 57),Z3589⟩⟩,⟨⟨⟨Z453,Z3829,Z453,Z453⟩,Z1196,(R u71 Z2002 71),Z2787⟩,⟨(R u6 Z648 6),Z1468,Z2262,(R u57 Z2927 57)⟩,⟨Z854,(R u1 Z1647 1),Z2380,Z3434⟩,⟨Z1037,Z1849,Z2586,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3703,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1077 6),(R Z1900 u69 69),Z2700⟩,⟨⟨Z533,Z3880,Z533,Z533⟩,Z1280,Z2045,(R u63 Z2814 63)⟩,⟨(R u7 Z697 7),Z1512,Z2317,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R Z896 u66 66),Z1705,Z2439,Z3508⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3759,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1118 7),(R u70 Z1940 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z579,(R (R Z4137 u60 60) u124 124),Z579,Z579⟩,(R u27 Z1327 27),Z2124,(R (R Z2880 u52 52) u64 64)⟩,⟨Z735,(R u63 Z1550 63),Z2340,Z3328⟩,⟨Z952,(R Z1741 u66 66),Z2479,Z3564⟩⟩,⟨⟨⟨Z425,Z3792,Z425,Z425⟩,(R u71 Z1156 71),(R u7 Z1974 7),Z2768⟩,⟨Z622,Z1428,(R u123 (R u107 Z2206 107) 123),Z2898⟩,⟨(R u1 Z800 1),(R u96 Z1626 96),Z2365,Z3382⟩,⟨Z1004,(R Z1822 u52 52),Z2541,Z3596⟩⟩,⟨⟨⟨Z460,Z3835,Z460,Z460⟩,(R u96 Z1204 96),Z2011,Z2792⟩,⟨(R u70 Z661 70),(R (R Z1479 u89 89) u125 125),Z2276,Z3178⟩,⟨Z863,(R u1 Z1655 1),Z2386,Z3441⟩,⟨Z1045,Z1860,(R (R Z2592 u113 113) u122 122),Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3666,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1056 u69 69),(R Z1876 u5 5),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R Z472 u66 66),Z3854,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1225 57),Z2023,Z2800⟩,⟨(R u70 Z673 70),Z1488,Z2283,Z3198⟩,⟨Z875,(R u65 Z1673 65),(R Z2404 u43 43),Z3470⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3712,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1093 70),(R u6 Z1912 6),Z2713⟩,⟨⟨Z554,Z3885,Z554,Z554⟩,(R Z1293 u58 58),(R Z2059 u72 72),(R u63 Z2820 63)⟩,⟨(R u7 Z706 7),(R u96 Z1518 96),(R (R Z2328 u105 105) u125 125),(R u96 Z3306 96)⟩,⟨(R u51 Z905 51),(R Z1718 u2 2),(R (R Z2461 u44 44) u64 64),Z3515⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3775,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1127 7),(R u70 Z1949 70),Z2756⟩,⟨⟨Z596,(R (R Z4159 u60 60) u124 124),Z596,Z596⟩,Z1375,(R Z2142 u58 58),Z2886⟩,⟨(R (R Z760 u8 8) u32 32),(R (R Z1586 u91 91) u127 127),Z2346,Z3339⟩,⟨Z978,(R u51 Z1749 51),Z2486,Z3572⟩⟩,⟨⟨⟨Z437,Z3809,Z437,Z437⟩,(R (R Z1184 u8 8) u32 32),(R u71 Z1988 71),Z2780⟩,⟨Z633,(R Z1450 u61 61),(R u107 Z2250 107),Z2906⟩,⟨(R u65 Z821 65),(R u96 Z1635 96),Z2371,Z3390⟩,⟨(R Z1025 u5 5),Z1837,(R (R Z2563 u52 52) u58 58),Z3623⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3689,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1065 6),Z1883,Z2686⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3873,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u57 (R u27 Z1232 27) 57),(R Z2034 u8 8),Z2804⟩,⟨(R u70 Z679 70),Z1500,(R Z2299 u61 61),(R (R Z3206 u122 122) u125 125)⟩,⟨Z882,Z1694,(R u107 Z2413 107),Z3479⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3735,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1100 70),(R u6 Z1920 6),(R Z2724 u61 61)⟩,⟨⟨Z565,Z4044,Z565,Z565⟩,Z1309,(R u57 Z2070 57),Z2835⟩,⟨(R u71 Z721 71),(R u96 Z1523 96),Z2332,Z3318⟩,⟨(R u51 (R u27 Z916 27) 51),Z1724,Z2471,Z3524⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3782,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1144 71),Z1958,Z2760⟩,⟨Z609,Z1389,Z2161,Z2890⟩,⟨(R u96 Z777 96),(R u96 Z1618 96),Z2357,Z3353⟩,⟨Z995,(R u107 Z1774 107),(R u57 Z2496 57),Z3578⟩⟩,⟨⟨⟨Z448,Z3826,Z448,Z448⟩,(R u96 Z1191 96),(R u71 Z1997 71),Z2784⟩,⟨(R u6 Z642 6),(R Z1454 u61 61),(R u107 Z2256 107),Z2910⟩,⟨Z845,(R u96 Z1639 96),Z2377,Z3424⟩,⟨Z1032,Z1846,Z2579,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3697,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1073 6),Z1890,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3877,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1274,Z2040,(R u63 (R u51 Z2811 51) 63)⟩,⟨(R u7 Z691 7),(R u96 Z1509 96),Z2304,(R u63 Z3231 63)⟩,⟨(R Z892 u66 66),Z1699,(R Z2432 u127 127),Z3488⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3754,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1110,(R u6 Z1925 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z576,(R (R Z4087 u60 60) u124 124),Z576,Z576⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2083 57),(R (R Z2857 u115 115) u127 127)⟩,⟨(R u71 Z729 71),Z1534,Z2336,Z3323⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z1731,Z2475,Z3546⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3787,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1152 71),(R u7 Z1968 7),Z2765⟩,⟨Z616,Z1415,(R (R Z2168 u105 105) u122 122),Z2895⟩,⟨Z792,(R u96 Z1622 96),Z2361,Z3376⟩,⟨Z1001,Z1799,(R u57 (R u51 Z2503 51) 57),Z3591⟩⟩,⟨⟨⟨Z454,Z3830,Z454,Z454⟩,(R u96 Z1198 96),(R u71 Z2003 71),Z2788⟩,⟨(R u6 Z650 6),(R (R Z1476 u89 89) u125 125),Z2264,(R u57 Z2928 57)⟩,⟨Z856,(R u1 Z1649 1),Z2381,Z3436⟩,⟨Z1039,Z1850,(R (R Z2588 u113 113) u122 122),Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3706,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1079,(R Z1901 u69 69),Z2704⟩,⟨⟨Z538,Z3881,Z538,Z538⟩,Z1281,Z2048,(R u63 Z2815 63)⟩,⟨(R u7 Z700 7),Z1513,(R (R Z2323 u105 105) u125 125),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z898,Z1707,(R (R Z2456 u44 44) u64 64),Z3509⟩⟩,⟨⟨⟨Z368,Z3760,Z368,Z368⟩,(R u7 Z1120 7),(R u70 Z1941 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z580,(R (R Z4144 u60 60) u124 124),Z580,Z580⟩,(R (R u27 Z1344 27) u59 59),Z2126,(R (R Z2881 u52 52) u64 64)⟩,⟨Z739,(R u63 (R u27 Z1552 27) 63),Z2341,Z3331⟩,⟨(R Z973 u52 52),(R Z1742 u66 66),Z2482,Z3566⟩⟩,⟨⟨⟨Z427,Z3801,Z427,Z427⟩,Z1158,(R u7 Z1976 7),Z2770⟩,⟨Z625,Z1430,(R u107 Z2214 107),Z2899⟩,⟨(R u1 Z802 1),(R u96 Z1627 96),Z2366,Z3384⟩,⟨Z1013,(R (R Z1823 u44 44) u52 52),Z2547,Z3602⟩⟩,⟨⟨⟨Z463,Z3837,Z463,Z463⟩,(R u96 Z1207 96),Z2016,Z2793⟩,⟨(R u70 Z664 70),(R (R Z1480 u89 89) u125 125),Z2277,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R Z866 u2 2),(R u1 Z1658 1),(R u63 Z2390 63),Z3443⟩,⟨Z1048,Z1866,(R Z2593 u122 122),Z3658⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460513 ok2460513)
