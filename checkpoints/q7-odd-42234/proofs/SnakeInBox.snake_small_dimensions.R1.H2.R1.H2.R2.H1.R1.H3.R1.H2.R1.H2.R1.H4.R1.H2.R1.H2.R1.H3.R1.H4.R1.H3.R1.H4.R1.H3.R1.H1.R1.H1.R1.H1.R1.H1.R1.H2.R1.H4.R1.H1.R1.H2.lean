import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2464817 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9445818464106941382832) (lf 155653) (lf 155653)) (node (lf 6644080675) (lf 3424627) (lf 6644080675) (lf 6644080675)) (lf 4094124085) (lf 1540282755446358086)) (node (node (lf 1679533) (lf 3416479) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 10200743943) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 9298167940976408625308)) (node (node (lf 117110136348821) (lf 3309867) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 109961363914776) (lf 7449468967) (lf 7449468967)) (lf 12101424440460528091144) (lf 128108474179749)) (node (node (lf 1286173) (lf 3162451) (lf 1286173) (lf 1286173)) (node (lf 31339772698647) (lf 138551887888456) (lf 31339772698647) (lf 31339772698647)) (lf 14027448523) (lf 110016824868412175078228012))) (node (node (node (lf 1597587) (lf 16712007864) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 3416479) (lf 55528357437477) (lf 55528357437477)) (lf 95509714816837451367415836) (lf 52232909905995)) (node (node (lf 1433735) (lf 3211535) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 14630469639) (lf 58827831894059) (lf 58827831894059)) (lf 46734412128323) (lf 123710025195727)) (node (node (lf 100615582834835) (lf 3408183) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288703017) (lf 119858042454056) (lf 3288703017) (lf 3288703017)) (lf 1044949476249731208) (lf 132506789388489)) (node (node (lf 10805813397) (lf 3440987) (lf 10805813397) (lf 10805813397)) (node (lf 104465886920854) (lf 123159932829786) (lf 104465886920854) (lf 104465886920854)) (lf 62127843418185) (lf 139104127590605))) (node (node (node (lf 581639) (lf 1711436585126035516) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 11274616837) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228341791) (lf 68725718605909)) (node (node (lf 1543675923) (lf 3424537) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 11274616849) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117111747322053) (lf 123710025212113)) (node (node (lf 18143619751945) (lf 3440961) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959873587) (lf 131953475846196) (lf 3959873587) (lf 3959873587)) (lf 1679437) (lf 61030211084363)) (node (node (lf 6375858207) (lf 3514795) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119913) (lf 136355146301546) (lf 66524279119913) (lf 66524279119913)) (lf 8855446076609906966672) (lf 7449960495))) (node (node (node (lf 630801) (lf 141304224686305) (lf 630801) (lf 630801)) (node (lf 819747502366670982) (lf 15033171973) (lf 819747502366670982) (lf 819747502366670982)) (lf 105015844126878) (lf 123709890977997)) (node (node (lf 46731190509587) (lf 3195173) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686309) (lf 15033171985) (lf 11879686309) (lf 11879686309)) (lf 5839052867) (lf 876643)) (node (node (lf 828750302635262088) (lf 3342663) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11363464596172608782356) (lf 117660227125306) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906513101) (lf 62129722712141)) (node (node (lf 6509830175) (lf 3441003) (lf 6509830175) (lf 6509830175)) (lf 136901614182553) (lf 51132995510293) (lf 1657386792662171728)))) (node (node (node (node (lf 548871) (lf 679987) (lf 548871) (lf 548871)) (node (lf 3422904355) (lf 3252619) (lf 3422904355) (lf 3422904355)) (lf 33539064504365) (lf 12617996332616565440534)) (node (node (lf 647185) (lf 3547567) (lf 647185) (lf 647185)) (node (lf 128105521160359) (lf 12080021511) (lf 128105521160359) (lf 128105521160359)) (lf 6644342851) (lf 6510338135)) (node (node (lf 1237015) (lf 3309873) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 123155503644696) (lf 12819243183) (lf 12819243183)) (lf 114912455614661) (lf 129757741613220)) (node (node (lf 6241361947) (lf 3424597) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579666835947558) (lf 125358553464916) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 13893198023) (lf 132507057873101))) (node (node (node (lf 73733) (lf 2072763) (lf 73733) (lf 73733)) (node (lf 88255274378863047984037892) (lf 3539325) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021037) (lf 12765570287955624935450)) (node (node (lf 1695919) (lf 3326223) (lf 1695919) (lf 1695919)) (node (lf 10994736881380318609451) (lf 15301640199) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55530505183301) (lf 122610245099727)) (node (node (lf 118209782161559) (lf 3522871) (lf 118209782161559) (lf 118209782161559)) (node (lf 91882494582086001678942224) (lf 131952670539816) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 58829979639883) (lf 128108474212521)) (node (node (lf 14832345237) (lf 3195229) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813337) (lf 136354072559706) (lf 31339772813337) (lf 31339772813337)) (lf 101553901283135817486237712) (lf 9298240007368015970476))) (node (node (node (lf 1630343) (lf 16980353213) (lf 1630343) (lf 1630343)) (node (lf 2751782947) (lf 12214255621) (lf 2751782947) (lf 2751782947)) (lf 516151) (lf 53332555767885)) (node (node (lf 1812127763) (lf 3162395) (lf 1812127763) (lf 1812127763)) (node (lf 4094009387) (lf 12214255633) (lf 4094009387) (lf 4094009387)) (lf 7822338331541218279556) (lf 141302345474257)) (node (node (lf 10330428896601853558792) (lf 3547567) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3959840787) (lf 109963377180726) (lf 3959840787) (lf 3959840787)) (lf 7315497035) (lf 59930564976683)) (node (node (lf 12819112095) (lf 3424613) (lf 12819112095) (lf 12819112095)) (node (lf 8120639513) (lf 138555109113976) (lf 8120639513) (lf 8120639513)) (lf 5704933443) (lf 909359))) (node (node (node (lf 368669) (lf 141304157569248) (lf 368669) (lf 368669)) (node (lf 26940786663461) (lf 15704342533) (lf 26940786663461) (lf 26940786663461)) (lf 4228358193) (lf 139103053766869)) (node (node (lf 46732801155093) (lf 3227943) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 15704342545) (lf 15906218149) (lf 15906218149)) (lf 118211393167559) (lf 7181459491)) (node (node (lf 50031738724379) (lf 3457353) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916265447589) (lf 128655343566906) (lf 103916265447589) (lf 103916265447589)) (lf 8707854109071898132676) (lf 59930565189677)) (node (node (lf 6509830169) (lf 3244397) (lf 6509830169) (lf 6509830169)) (lf 1116994424494424216) (lf 12544200348022960848916) (lf 141303419363561)))) (node (node (node (node (lf 9518817198302440767492) (lf 25233924152) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 3449251) (lf 11476967587) (lf 11476967587)) (lf 68723570860061) (lf 14430027926)) (node (node (lf 385055) (lf 3227913) (lf 385055) (lf 385055)) (node (lf 128105521225897) (lf 12482723847) (lf 128105521225897) (lf 128105521225897)) (lf 97322144410151951708749891) (lf 6376087639)) (node (node (lf 47830836387863) (lf 3309875) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 136349643374616) (lf 16040452267) (lf 16040452267)) (lf 128106595147913) (lf 6644359207)) (node (node (lf 4093878293) (lf 3359063) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579116744491030) (lf 138552693194836) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16040714439) (lf 130307900350637))) (node (node (node (lf 1122437) (lf 138554170359994) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 1089543) (lf 99517413499043) (lf 99517413499043)) (lf 851282596235411612) (lf 14967070923)) (node (node (lf 270353) (lf 3227925) (lf 270353) (lf 270353)) (node (lf 129204227498147) (lf 16107044871) (lf 129204227498147) (lf 129204227498147)) (lf 97926681079912863791333380) (lf 1004422578034032798)) (node (node (lf 118209782210711) (lf 3440955) (lf 118209782210711) (lf 118209782210711)) (node (lf 797232803100295312) (lf 102266661453876) (lf 797232803100295312) (lf 797232803100295312)) (lf 12175328519692063703115) (lf 136904835670185)) (node (node (lf 2214846487) (lf 3277151) (lf 2214846487) (lf 2214846487)) (node (lf 8120639543) (lf 131956428636256) (lf 8120639543) (lf 8120639543)) (lf 132505178595529) (lf 7584211051))) (node (node (node (lf 79791760533807327459983364) (lf 901214) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154436131) (lf 13422362629) (lf 3154436131) (lf 3154436131)) (lf 4228341807) (lf 68725987057693)) (node (node (lf 82814444134824463330082835) (lf 3522845) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315267629) (lf 13422362641) (lf 7315267629) (lf 7315267629)) (lf 8412670172896167501956) (lf 1153045214564941984)) (node (node (lf 101715094462613) (lf 3490115) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638579237) (lf 123157516910646) (lf 31339638579237) (lf 31339638579237)) (lf 6241755205) (lf 13355938164705535475754)) (node (node (lf 14966579355) (lf 3359079) (lf 14966579355) (lf 14966579355)) (lf 101717107974297) (lf 5839151123) (lf 131957436268718))) (node (node (node (lf 1286289) (lf 3195139) (lf 1286289) (lf 1286289)) (node (lf 26940786647049) (lf 16643981317) (lf 26940786647049) (lf 26940786647049)) (lf 4228259873) (lf 123709890928797)) (node (node (lf 86321931657363) (lf 3424553) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 16643981329) (lf 3288719403) (lf 3288719403)) (lf 963883583311200390) (lf 55531981545509)) (node (node (lf 10404368998033204142098) (lf 3195211) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846777897163456660) (lf 116561655005256) (lf 846777897163456660) (lf 846777897163456660)) (lf 6376005711) (lf 62129722662989)) (node (node (lf 123705863938201) (lf 3375473) (lf 123705863938201) (lf 123705863938201)) (lf 11584834534455804051498) (lf 120960574849172) (lf 141303419347153)))) (node (node (node (node (lf 1204359) (lf 141303956185273) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 3187075) (lf 29139809902627) (lf 29139809902627)) (lf 8389107757) (lf 52233044189267)) (node (node (lf 1302673) (lf 3260685) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 14227767303) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 111063963566275) (lf 6376054863)) (node (node (lf 84022336846697872777953286) (lf 3473717) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8781505959783715651750) (lf 102265856147496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 936859236700815496) (lf 196819158614054)) (node (node (lf 10805813403) (lf 3490135) (lf 10805813403) (lf 10805813403)) (node (lf 104465954168998) (lf 128657222615126) (lf 104465954168998) (lf 104465954168998)) (lf 53331750412361) (lf 132507057823949))) (node (node (node (lf 1105927) (lf 208915598770236) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 1089553) (lf 125905692598437) (lf 125905692598437)) (lf 1135011022027194524) (lf 53332555817045)) (node (node (lf 1319057) (lf 3227927) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 16912449543) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907571876035) (lf 1585320401457348688)) (node (node (lf 1253401) (lf 3277117) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 119858847760436) (lf 3691421747) (lf 3691421747)) (lf 981897982156300482) (lf 1117020815994978472)) (node (node (lf 4228112411) (lf 3408225) (lf 4228112411) (lf 4228112411)) (node (lf 3825639465) (lf 131956697071716) (lf 3825639465) (lf 3825639465)) (lf 132506252353741) (lf 7584211023))) (node (node (node (lf 7379382255801213173892) (lf 7382745150) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100616656707747) (lf 14362001413) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309487) (lf 105181121531399715726983196)) (node (node (lf 84672462880915) (lf 3277089) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686315) (lf 14362001425) (lf 11879686315) (lf 11879686315)) (lf 47834058006599) (lf 827491)) (node (node (lf 720660063086346376) (lf 3342661) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 29140480991253) (lf 136351656640566) (lf 29140480991253) (lf 29140480991253)) (lf 13758980293) (lf 1071986469458493610)) (node (node (lf 8191210140627843104918) (lf 3506535) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297241) (lf 1744981) (lf 62129856946257))) (node (node (node (lf 1417349) (lf 3260675) (lf 1417349) (lf 1417349)) (node (lf 10920724715757726105608) (lf 139271) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1441185969646010400) (lf 139103053717661)) (node (node (lf 117110136283283) (lf 3162411) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 92369177608216) (lf 3154468903) (lf 3154468903)) (lf 44535120453641) (lf 1603336999258325028)) (node (node (lf 120407194820755) (lf 3178833) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366241058964) (lf 125357748158536) (lf 103366241058964) (lf 103366241058964)) (lf 7449731147) (lf 68726792429645)) (node (node (lf 1335331) (lf 3482023) (lf 1335331) (lf 1335331)) (lf 11584834533905444192282) (lf 120960574849172) (lf 9445818464107210014928))))) (node (node (node (node (node (lf 548869) (lf 9445818463007429755056) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 3473779) (lf 2886000675) (lf 2886000675)) (lf 4094124077) (lf 1540282755446358038)) (node (node (lf 918828892453732484) (lf 3449251) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222823) (lf 10201653272) (lf 101716705222823) (lf 101716705222823)) (lf 4765294659) (lf 1826911)) (node (node (lf 6641530511650192507012) (lf 3326251) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 116558433779736) (lf 7449600047) (lf 7449600047)) (lf 1477220814650114056) (lf 129757943210180)) (node (node (lf 2214830107) (lf 3227987) (lf 2214830107) (lf 2214830107)) (node (lf 34638307680295) (lf 117661971955796) (lf 34638307680295) (lf 34638307680295)) (lf 14027448519) (lf 110016824881924623227781164))) (node (node (node (lf 1597603) (lf 140754200363192) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 3441021) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665325) (lf 52232909905947)) (node (node (lf 1695879) (lf 3244303) (lf 1695879) (lf 1695879)) (node (lf 58827831861283) (lf 14630838362) (lf 58827831861283) (lf 58827831861283)) (lf 55530505150531) (lf 123710025195679)) (node (node (lf 118207768879251) (lf 3424567) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695672361) (lf 123156577386536) (lf 62125695672361) (lf 62125695672361)) (lf 1663051) (lf 132506789388457)) (node (node (lf 12684894365) (lf 3490139) (lf 12684894365) (lf 12684894365)) (node (lf 1515577) (lf 125358956118106) (lf 1515577) (lf 1515577)) (lf 62128917192781) (lf 139104127590573))) (node (node (node (lf 1122439) (lf 17249050861) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 11275378728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 516155) (lf 51133398294557)) (node (node (lf 1812111379) (lf 3473689) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 11275477032) (lf 1417261) (lf 1417261)) (lf 125907840344261) (lf 141302345490653)) (node (node (lf 84626873552489231146975240) (lf 3473729) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3691405347) (lf 136351522422836) (lf 3691405347) (lf 3691405347)) (lf 5436448843) (lf 61030211084331)) (node (node (lf 86441664369572614550798358) (lf 3539297) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279119897) (lf 138554169589866) (lf 66524279119897) (lf 66524279119897)) (lf 8855446076609772716176) (lf 7449960527))) (node (node (node (lf 237573) (lf 141303956250849) (lf 237573) (lf 237573)) (node (lf 819750800968704134) (lf 15033475168) (lf 819750800968704134) (lf 819750800968704134)) (lf 105015575691422) (lf 139103322218715)) (node (node (lf 46732801122323) (lf 3227941) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 15033573472) (lf 12685025453) (lf 12685025453)) (lf 5839118407) (lf 811075)) (node (node (lf 1269787) (lf 3375433) (lf 1269787) (lf 1269787)) (node (lf 11363446580124630417428) (lf 119859250413626) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832738501) (lf 62129722712109)) (node (node (lf 2214830105) (lf 3457387) (lf 2214830105) (lf 2214830105)) (lf 833265998702641304) (lf 1531274456545771588) (lf 1657386792662171696)))) (node (node (node (node (lf 286739) (lf 203416228479026) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 3375481) (lf 6644129827) (lf 6644129827)) (lf 33539064504349) (lf 14899929286)) (node (node (lf 253959) (lf 3383707) (lf 253959) (lf 253959)) (node (lf 128104447402121) (lf 12080701492) (lf 128104447402121) (lf 128104447402121)) (lf 5033746499) (lf 53332690001951)) (node (node (lf 30238247673875) (lf 3195187) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040468655) (lf 125354526933016) (lf 16040468655) (lf 16040468655)) (lf 128106595147973) (lf 1062977070777794724)) (node (node (lf 2214830101) (lf 3473749) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579666835947542) (lf 128657088397396) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14966972619) (lf 132507057873069))) (node (node (node (lf 172037) (lf 1925339) (lf 172037) (lf 172037)) (node (lf 88255274414894044026257412) (lf 3383707) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100906021021) (lf 12765561280206010400794)) (node (node (lf 927837191354318982) (lf 3522835) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 96218878664867) (lf 15301927012) (lf 96218878664867) (lf 96218878664867)) (lf 55531042054213) (lf 122610245099679)) (node (node (lf 100615985488019) (lf 3178809) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849709) (lf 136350717116456) (lf 132503030849709) (lf 132503030849709)) (lf 58829979607107) (lf 136905372803273)) (node (node (lf 14832607389) (lf 3244381) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136309) (lf 138553095848026) (lf 66524279136309) (lf 66524279136309)) (lf 101553901350691461298487312) (lf 9298226494919463764140))) (node (node (node (lf 1122313) (lf 141304224522429) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 12214902838) (lf 30239724216359) (lf 30239724216359)) (lf 516143) (lf 68725987057749)) (node (node (lf 3422740499) (lf 3195163) (lf 3422740499) (lf 3422740499)) (node (lf 7315234859) (lf 12215001142) (lf 7315234859) (lf 7315234859)) (lf 8412634141899923931268) (lf 141302345474209)) (node (node (lf 10330428900450345598984) (lf 3359043) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 92484965266054652776169490) (lf 116560447045686) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 5436448837) (lf 61030076801067)) (node (node (lf 14966595743) (lf 3457381) (lf 14966595743) (lf 14966595743)) (lf 66524279021593) (lf 5704933395) (lf 132507192090831))) (node (node (node (lf 630813) (lf 141303889133792) (lf 630813) (lf 630813)) (node (lf 22542605918217) (lf 15704563818) (lf 22542605918217) (lf 22542605918217)) (lf 4228358177) (lf 121510733455517)) (node (node (lf 46732801187861) (lf 3309863) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 15704662122) (lf 15906349229) (lf 15906349229)) (lf 118211393151171) (lf 1876069)) (node (node (lf 50031738740763) (lf 3490121) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916265447573) (lf 131953878499386) (lf 103916265447573) (lf 103916265447573)) (lf 1695823) (lf 68726792478797)) (node (node (lf 87046200935750735069642768) (lf 3309933) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1531963) (lf 1531274456545656852) (lf 132507192074449)))) (node (node (node (node (lf 1204357) (lf 25233924152) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 3473785) (lf 11476983971) (lf 11476983971)) (lf 4094074925) (lf 122060220711062)) (node (node (lf 647199) (lf 3178765) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 12483354682) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 52232909938719)) (node (node (lf 47832447000599) (lf 3375413) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226791) (lf 138548666662936) (lf 12819226791) (lf 12819226791)) (lf 128107132035269) (lf 7449665575)) (node (node (lf 6241361941) (lf 3408215) (lf 6241361941) (lf 6241361941)) (node (lf 105015777091735) (lf 119861129461846) (lf 105015777091735) (lf 105015777091735)) (lf 16040845519) (lf 139104127639757))) (node (node (node (lf 1220741) (lf 2072701) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 1106053) (lf 125905692565667) (lf 125905692565667)) (lf 1135011022429913260) (lf 122610245001371)) (node (node (lf 401425) (lf 3277077) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 16107233392) (lf 102816082649251) (lf 102816082649251)) (lf 97926681115943859833552900) (lf 1843297)) (node (node (lf 6715326495144419672198) (lf 3506491) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1080961229026328720) (lf 109963242962996) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 12175328519692063694914) (lf 1117024664621449416)) (node (node (lf 4228128799) (lf 3318163) (lf 4228128799) (lf 4228128799)) (node (lf 31339772715033) (lf 136354475212896) (lf 31339772715033) (lf 31339772715033)) (lf 132506252353743) (lf 925807))) (node (node (node (lf 79791760605864921497911300) (lf 901182) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3691307043) (lf 13422862408) (lf 3691307043) (lf 3691307043)) (lf 4228341791) (lf 68725718556749)) (node (node (lf 10134659219) (lf 3522847) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 13422960712) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 9445746397716005126304)) (node (node (lf 101715631349911) (lf 3178821) (lf 101715631349911) (lf 101715631349911)) (node (lf 31339638579221) (lf 125356540198966) (lf 31339638579221) (lf 31339638579221)) (lf 7315497029) (lf 13355938164705535279146)) (node (node (lf 12819095703) (lf 3408231) (lf 12819095703) (lf 12819095703)) (lf 136901614297269) (lf 6107586627) (lf 131957436039342))) (node (node (node (lf 1417361) (lf 3219847) (lf 1417361) (lf 1417361)) (node (lf 89462576903014139050622984) (lf 16644087928) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4094042145) (lf 139103322218701)) (node (node (lf 99516071190675) (lf 3457321) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 16644186232) (lf 3288719399) (lf 3288719399)) (lf 1646665) (lf 59930162274341)) (node (node (lf 10404369013426366930962) (lf 3293515) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103366442524836) (lf 117661166649416) (lf 103366442524836) (lf 103366442524836)) (lf 7449747535) (lf 62129722662957)) (node (node (lf 725166411895472272) (lf 3408241) (lf 725166411895472272) (lf 725166411895472272)) (lf 11584834534455804051482) (lf 14765695124) (lf 141303419314385)))) (node (node (node (node (lf 1335431) (lf 17181909224) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 3219847) (lf 55528088969251) (lf 55528088969251)) (lf 8389107741) (lf 52233044189259)) (node (node (lf 1433745) (lf 3293453) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 14228185172) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1613893) (lf 6376054815)) (node (node (lf 84023517438318590189256710) (lf 3506485) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1450033) (lf 109962437656616) (lf 1450033) (lf 1450033)) (lf 8560226109437932765320) (lf 196819963920422)) (node (node (lf 10537361557) (lf 3539287) (lf 10537361557) (lf 10537361557)) (node (lf 104465954168982) (lf 131955757547606) (lf 104465954168982) (lf 104465954168982)) (lf 62127843434569) (lf 132507057823917))) (node (node (node (lf 73735) (lf 208915598639164) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 1187973) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 68725987057755)) (node (node (lf 1450129) (lf 3277079) (lf 1450129) (lf 1450129)) (node (lf 1053937981860438178) (lf 16912539772) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 1585320401457348640)) (node (node (lf 18143619768341) (lf 3350935) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959857203) (lf 123157382692916) (lf 3959857203) (lf 3959857203)) (lf 1053955576194228418) (lf 1117024664621220008)) (node (node (lf 6375596059) (lf 3440993) (lf 6375596059) (lf 6375596059)) (node (lf 3825639449) (lf 136354743648356) (lf 3825639449) (lf 3825639449)) (lf 132506252353737) (lf 7584210991))) (node (node (node (lf 7379454313395251101828) (lf 7382745150) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059377319) (lf 14362386518) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 105181121531399715726917660)) (node (node (lf 1220629) (lf 3326241) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 14362484822) (lf 11611234469) (lf 11611234469)) (lf 5302198343) (lf 7181475939)) (node (node (lf 828750302635278484) (lf 3162439) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 31339638464533) (lf 138550679928886) (lf 31339638464533) (lf 31339638464533)) (lf 14832738507) (lf 1941613)) (node (node (lf 1318945) (lf 3539303) (lf 1318945) (lf 1318945)) (lf 101716973658265) (lf 51132995625029) (lf 62129856946225))) (node (node (node (lf 1679493) (lf 3293443) (lf 1679493) (lf 1679493)) (node (lf 10920724719606218145800) (lf 1187847) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1441185969645944864) (lf 8265136760400524181660)) (node (node (lf 99516339658901) (lf 3195179) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 98966247473176) (lf 4228243499) (lf 4228243499)) (lf 44535120437257) (lf 1603340847750348836)) (node (node (lf 837756402579759250) (lf 3211601) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163456660) (lf 128656283091016) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989319) (lf 68726792429613)) (node (node (lf 2617548835) (lf 3539313) (lf 2617548835) (lf 2617548835)) (lf 12819341499) (lf 1761367) (lf 9445818464107210014896))))) (node (node (node (node (node (lf 155655) (lf 811091) (lf 155655) (lf 155655)) (node (lf 3422871587) (lf 3506547) (lf 3422871587) (lf 3422871587)) (lf 4094124061) (lf 1540278906820018198)) (node (node (lf 253969) (lf 3482023) (lf 253969) (lf 253969)) (node (lf 97318121824393) (lf 11274616839) (lf 97318121824393) (lf 97318121824393)) (lf 5033730115) (lf 53332690034775)) (node (node (lf 7822122132367603810436) (lf 3178801) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 117657945423896) (lf 11879702699) (lf 11879702699)) (lf 1477224663142154248) (lf 129757943210148)) (node (node (lf 1946378261) (lf 3375445) (lf 1946378261) (lf 1946378261)) (node (lf 30239992635415) (lf 119860995244116) (lf 30239992635415) (lf 30239992635415)) (lf 14966989007) (lf 132507057873125))) (node (node (node (lf 873787397950718084) (lf 2072811) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 3473789) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665309) (lf 12765570287955625001034)) (node (node (lf 1433759) (lf 3260687) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 15033171975) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 123710025162959)) (node (node (lf 100615985504407) (lf 3473719) (lf 100615985504407) (lf 100615985504407)) (node (lf 7583703085) (lf 125355600674856) (lf 7583703085) (lf 7583703085)) (lf 58829979623499) (lf 136904835899593)) (node (node (lf 14832378013) (lf 3539291) (lf 14832378013) (lf 14832378013)) (node (lf 3825655861) (lf 128657491050586) (lf 3825655861) (lf 3825655861)) (lf 62128917192777) (lf 9298240007368016167116))) (node (node (node (lf 1237127) (lf 17249050845) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 12080021509) (lf 1368103) (lf 1368103)) (lf 4228309039) (lf 68725718605901)) (node (node (lf 3422724115) (lf 3490073) (lf 3422724115) (lf 3422724115)) (node (lf 3288703019) (lf 12080021521) (lf 3288703019) (lf 3288703019)) (lf 125908377215173) (lf 141302345490641)) (node (node (lf 10330320810210796666888) (lf 3506497) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3691405331) (lf 138550545711156) (lf 3691405331) (lf 3691405331)) (lf 5167996997) (lf 59930565173323)) (node (node (lf 10805829787) (lf 3375461) (lf 10805829787) (lf 10805829787)) (node (lf 3825541145) (lf 136355548954736) (lf 3825541145) (lf 3825541145)) (lf 5839167571) (lf 7449960495))) (node (node (node (lf 368645) (lf 141304157634800) (lf 368645) (lf 368645)) (node (lf 819750800901554310) (lf 15301640197) (lf 819750800901554310) (lf 819750800901554310)) (lf 860289795624386718) (lf 123709890977949)) (node (node (lf 29139004497941) (lf 3309861) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 15301640209) (lf 15906250925) (lf 15906250925)) (lf 98530627489893313900199942) (lf 811043)) (node (node (lf 32437539397651) (lf 3408201) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363464594523139899412) (lf 123157785346106) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906480325) (lf 68726792478821)) (node (node (lf 53328528777241) (lf 3178861) (lf 53328528777241) (lf 53328528777241)) (lf 1116994424628740264) (lf 1531274456545771540) (lf 1657386792661942320)))) (node (node (node (node (lf 548883) (lf 2039929) (lf 548883) (lf 548883)) (node (lf 87650737709102135901454371) (lf 3408249) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860085) (lf 122060220711062)) (node (node (lf 385031) (lf 3178761) (lf 385031) (lf 385031)) (node (lf 97318121808009) (lf 12214255623) (lf 97318121808009) (lf 97318121808009)) (lf 5570617411) (lf 6510338127)) (node (node (lf 47830433718291) (lf 3227955) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 128653061865496) (lf 11745452199) (lf 11745452199)) (lf 128107132035271) (lf 7449894983)) (node (node (lf 4093911069) (lf 3490133) (lf 4093911069) (lf 4093911069)) (node (lf 11437233557518980268054) (lf 131955623329876) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16040714443) (lf 139104127639781))) (node (node (node (lf 303109) (lf 1925307) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 57349) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 12765570287405265141786)) (node (node (lf 1187857) (lf 3178773) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 15704342535) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 1008928926708908190)) (node (node (lf 118208171532435) (lf 3359035) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849705) (lf 138549740404776) (lf 132503030849705) (lf 132503030849705)) (lf 12175256455500821782594) (lf 136905372803241)) (node (node (lf 1302559) (lf 3277149) (lf 1302559) (lf 1302559)) (node (lf 3825655849) (lf 125359358771296) (lf 3825655849) (lf 3825655849)) (lf 114912858317001) (lf 1957999))) (node (node (node (lf 40134926082057) (lf 1153060608667254972) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154452519) (lf 12482723845) (lf 3154452519) (lf 3154452519)) (lf 516127) (lf 53332555767837)) (node (node (lf 5570224147) (lf 3244315) (lf 5570224147) (lf 5570224147)) (node (lf 3288703013) (lf 12482723857) (lf 3288703013) (lf 3288703013)) (lf 8412670170696942895236) (lf 1153045214564942032)) (node (node (lf 10330428900450345582600) (lf 3391811) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1482805) (lf 117659958689846) (lf 1482805) (lf 1482805)) (lf 6241787981) (lf 58830516477995)) (node (node (lf 10671579287) (lf 3506533) (lf 10671579287) (lf 10671579287)) (lf 94300641405253634983526424) (lf 6107619411) (lf 132507192090799))) (node (node (node (lf 630829) (lf 3162371) (lf 630829) (lf 630829)) (node (lf 31339370061863) (lf 16107044869) (lf 31339370061863) (lf 31339370061863)) (lf 4228325425) (lf 123709890928845)) (node (node (lf 83417800140907063963435012) (lf 3375401) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8707709976289488486564) (lf 16107044881) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 927851487757353094) (lf 59930162520133)) (node (node (lf 50031738707987) (lf 3539273) (lf 50031738707987) (lf 50031738707987)) (node (lf 101716973625493) (lf 136351925076026) (lf 101716973625493) (lf 101716973625493)) (lf 5436465227) (lf 68726792478765)) (node (node (lf 123705863954589) (lf 3342701) (lf 123705863954589) (lf 123705863954589)) (lf 34638710399027) (lf 121510330671253) (lf 141303419347177)))) (node (node (node (node (lf 1335429) (lf 25233924152) (lf 1335429) (lf 1335429)) (node (lf 93469629776035) (lf 3506553) (lf 93469629776035) (lf 93469629776035)) (lf 4094074909) (lf 122060220711062)) (node (node (lf 647215) (lf 3195149) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 13422362631) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 6376087631)) (node (node (lf 47832446984211) (lf 3391797) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452263) (lf 98967321215016) (lf 16040452263) (lf 16040452263)) (lf 128106595131529) (lf 196819964149830)) (node (node (lf 6241624093) (lf 3424599) (lf 6241624093) (lf 6241624093)) (node (lf 101717107859607) (lf 123159664394326) (lf 101717107859607) (lf 101717107859607)) (lf 8781650092566125297862) (lf 139104127639725))) (node (node (node (lf 1351813) (lf 68726792364093) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 139269) (lf 125906229436579) (lf 125906229436579)) (lf 1135011022429913244) (lf 999920078253801626)) (node (node (lf 663569) (lf 3162391) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 16643981319) (lf 129204361715875) (lf 129204361715875)) (lf 112713432342723) (lf 53332690051153)) (node (node (lf 7895918115861830975622) (lf 3522875) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080961229026295952) (lf 116560312827956) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 120410416455883) (lf 1117024664621449384)) (node (node (lf 6375612447) (lf 3342687) (lf 6375612447) (lf 6375612447)) (node (lf 66524279136297) (lf 138553498501216) (lf 66524279136297) (lf 66524279136297)) (lf 123709085556937) (lf 7584211023))) (node (node (node (lf 110512261243017) (lf 770110) (lf 110512261243017) (lf 110512261243017)) (node (lf 3691372583) (lf 14227767301) (lf 3691372583) (lf 3691372583)) (lf 4228309039) (lf 68725718556701)) (node (node (lf 10403094675) (lf 3178785) (lf 10403094675) (lf 10403094675)) (node (lf 7315234853) (lf 14227767313) (lf 7315234853) (lf 7315234853)) (lf 47833655337027) (lf 1153045214564843680)) (node (node (lf 101715631349909) (lf 3195205) (lf 101715631349909) (lf 101715631349909)) (node (lf 33538661834789) (lf 128655075131446) (lf 33538661834789) (lf 33538661834789)) (lf 7315628109) (lf 13355929156955920744490)) (node (node (lf 14966579351) (lf 3424615) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 6107586579) (lf 131407344681134))) (node (node (node (lf 1679505) (lf 3227907) (lf 1679505) (lf 1679505)) (node (lf 10920724719606218145828) (lf 16912449541) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 11806195463340117327904) (lf 139103322218653)) (node (node (lf 117108257235091) (lf 3506473) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 16912449553) (lf 4228259887) (lf 4228259887)) (lf 44535120453701) (lf 1603340847750594628)) (node (node (lf 102814874558611) (lf 3342667) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366442524820) (lf 119860189937736) (lf 103366442524820) (lf 103366442524820)) (lf 5302214727) (lf 68727060930637)) (node (node (lf 1008894837821505680) (lf 3441009) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 11584834534455803985946) (lf 14295793812) (lf 141303419314353)))) (node (node (node (node (lf 1597575) (lf 140754200363192) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 3375485) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810925) (lf 52233044189211)) (node (node (lf 1695889) (lf 3326221) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 14362001415) (lf 1400875) (lf 1400875)) (lf 46734143692867) (lf 105784551419033653416149022)) (node (node (lf 84023517546404981246148614) (lf 3522869) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3288719401) (lf 116559507521576) (lf 3288719401) (lf 3288719401)) (lf 1044945627757707400) (lf 1612349146315407398)) (node (node (lf 12684861595) (lf 3359067) (lf 12684861595) (lf 12684861595)) (node (lf 101167352037526) (lf 136353804124246) (lf 101167352037526) (lf 101167352037526)) (lf 62128917192783) (lf 139104396091597))) (node (node (node (lf 188423) (lf 1711436585126035516) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 10200743941) (lf 125906229502117) (lf 125906229502117)) (lf 4228341815) (lf 53332555816989)) (node (node (lf 1712273) (lf 3375385) (lf 1712273) (lf 1712273)) (node (lf 1053944579064430763) (lf 10200743953) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907840311491) (lf 1585320401457250336)) (node (node (lf 13745439023113) (lf 3375425) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187619) (lf 125356405981236) (lf 3557187619) (lf 3557187619)) (lf 1053962173398221003) (lf 1925227)) (node (node (lf 4228112407) (lf 3473761) (lf 4228112407) (lf 4228112407)) (node (lf 8120639541) (lf 138553766936676) (lf 8120639541) (lf 8120639541)) (lf 8265082710607389065360) (lf 909419))) (node (node (node (lf 237585) (lf 141304224751857) (lf 237585) (lf 237585)) (node (lf 100617059360931) (lf 14630469637) (lf 100617059360931) (lf 100617059360931)) (lf 105015844192430) (lf 105181121531399715324264476)) (node (node (lf 29138736029715) (lf 3457315) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 14630469649) (lf 12684992683) (lf 12684992683)) (lf 5839069255) (lf 6778806339)) (node (node (lf 828746454143238280) (lf 3211591) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33538661720085) (lf 109963645616186) (lf 33538661720085) (lf 33538661720085)) (lf 14027432133) (lf 62129722712165)) (node (node (lf 2214846489) (lf 3359083) (lf 2214846489) (lf 2214846489)) (lf 136901614280873) (lf 51132995624981) (lf 62129856716849))) (node (node (node (lf 1417373) (lf 3326211) (lf 1417373) (lf 1417373)) (node (lf 10920724719606218129416) (lf 1105937) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1441185969377509408) (lf 9298167940976811278492)) (node (node (lf 117108525703317) (lf 3244331) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 100065759117336) (lf 7449468971) (lf 7449468971)) (lf 1477224663142154308) (lf 130307766132933)) (node (node (lf 981871590655615122) (lf 3260753) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1499191) (lf 131954818023496) (lf 1499191) (lf 1499191)) (lf 7449731143) (lf 110016382146554406048989228)) (node (node (lf 2885984291) (lf 3359091) (lf 2885984291) (lf 2885984291)) (lf 855787295844155546) (lf 52232641470535) (lf 8892402629997261095088))))) (node (node (node (node (node (lf 286727) (lf 811059) (lf 286727) (lf 286727)) (node (lf 6644097059) (lf 3539315) (lf 6644097059) (lf 6644097059)) (lf 8389107771) (lf 1540282755446259734)) (node (node (lf 385041) (lf 3514795) (lf 385041) (lf 385041)) (node (lf 128104984289447) (lf 11275395112) (lf 128104984289447) (lf 128104984289447)) (lf 5570601027) (lf 6510338139)) (node (node (lf 7822230220957683957892) (lf 3211569) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 119856968712216) (lf 11879702695) (lf 11879702695)) (lf 1477224663142137864) (lf 127558718357668)) (node (node (lf 4093878299) (lf 3391829) (lf 4093878299) (lf 4093878299)) (node (lf 34638307581975) (lf 123159530176596) (lf 34638307581975) (lf 34638307581975)) (lf 16040730831) (lf 139104396091627))) (node (node (node (lf 1089541) (lf 2072795) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 3506557) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021045) (lf 12765570287955625000986)) (node (node (lf 1695903) (lf 3293455) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 15033491552) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412161093) (lf 123710025162911)) (node (node (lf 118208171548823) (lf 3506487) (lf 118208171548823) (lf 118208171548823)) (node (lf 7583703081) (lf 128654135607336) (lf 7583703081) (lf 7583703081)) (lf 50033081278531) (lf 136904835899561)) (node (node (lf 12684861589) (lf 3178845) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813353) (lf 131956025983066) (lf 31339772813353) (lf 31339772813353)) (lf 101553310987325458780586000) (lf 9298240007368016167084))) (node (node (node (lf 1368199) (lf 16980484317) (lf 1368199) (lf 1368199)) (node (lf 30239321546787) (lf 12080685108) (lf 30239321546787) (lf 30239321546787)) (lf 4228309023) (lf 68725718605853)) (node (node (lf 5570207763) (lf 3522841) (lf 5570207763) (lf 5570207763)) (node (lf 3020251173) (lf 12080783412) (lf 3020251173) (lf 3020251173)) (lf 125908377247941) (lf 141302345490593)) (node (node (lf 10330428900450345598996) (lf 3522881) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3959840803) (lf 102266795671606) (lf 3959840803) (lf 3959840803)) (lf 6241755211) (lf 59930565173291)) (node (node (lf 10805829783) (lf 3391845) (lf 10805829783) (lf 10805829783)) (node (lf 8120639529) (lf 138554572243056) (lf 8120639529) (lf 8120639529)) (lf 6107603027) (lf 909391))) (node (node (node (lf 630789) (lf 141304157634784) (lf 630789) (lf 630789)) (node (lf 1384489) (lf 15301910628) (lf 1384489) (lf 1384489)) (lf 4228358201) (lf 121510733455565)) (node (node (lf 46731190542357) (lf 3211559) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 15302008932) (lf 12684992677) (lf 12684992677)) (lf 118210990497987) (lf 7181459523)) (node (node (lf 50029725442067) (lf 3424585) (lf 50029725442067) (lf 50029725442067)) (node (lf 11363464596172608667668) (lf 125356808634426) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906611405) (lf 59930565189709)) (node (node (lf 6509830173) (lf 3195245) (lf 6509830173) (lf 6509830173)) (lf 1116994424628641944) (lf 1531270608053633044) (lf 1657386792527724592)))) (node (node (node (node (lf 548899) (lf 3080313) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 3424633) (lf 11208532131) (lf 11208532131)) (lf 68723570860077) (lf 14899929238)) (node (node (lf 647175) (lf 3211529) (lf 647175) (lf 647175)) (node (lf 128104447385737) (lf 12214919222) (lf 128104447385737) (lf 128104447385737)) (lf 6644359235) (lf 6510338079)) (node (node (lf 30238650343447) (lf 3277107) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226795) (lf 131951596797976) (lf 12819226795) (lf 12819226795)) (lf 114912455614601) (lf 7449894951)) (node (node (lf 6241394717) (lf 3539285) (lf 6241394717) (lf 6241394717)) (node (lf 11437260579666835849238) (lf 136353669906516) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14966972615) (lf 130307900350669))) (node (node (node (lf 565253) (lf 1794235) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 1105925) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 14967087323)) (node (node (lf 139273) (lf 3195157) (lf 139273) (lf 139273)) (node (lf 102815948431523) (lf 15704580202) (lf 102815948431523) (lf 102815948431523)) (lf 97926090784102505085681668) (lf 1008928926440472734)) (node (node (lf 118209782145171) (lf 3391803) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030833321) (lf 100067638165556) (lf 132503030833321) (lf 132503030833321)) (lf 12175328513094859710530) (lf 132506789159081)) (node (node (lf 2214846491) (lf 3342685) (lf 2214846491) (lf 2214846491)) (node (lf 3825655833) (lf 128657893703776) (lf 3825655833) (lf 3825655833)) (lf 123709085573321) (lf 7584211051))) (node (node (node (lf 79790579942186610048679940) (lf 7449862207) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3691323431) (lf 12483338298) (lf 3691323431) (lf 3691323431)) (lf 4228341815) (lf 68725987057741)) (node (node (lf 5570256915) (lf 3277083) (lf 5570256915) (lf 5570256915)) (node (lf 4094042157) (lf 12483436602) (lf 4094042157) (lf 4094042157)) (lf 8412670172895966150788) (lf 1013431976714698912)) (node (node (lf 88520954929301) (lf 3457347) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538930286643) (lf 119858981978166) (lf 33538930286643) (lf 33538930286643)) (lf 7315529805) (lf 13355938164705535475786)) (node (node (lf 12819095707) (lf 3539301) (lf 12819095707) (lf 12819095707)) (lf 101717107974313) (lf 5839151171) (lf 131957436268750))) (node (node (node (lf 9887797121271134814212) (lf 3187075) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 16107217008) (lf 26940786663433) (lf 26940786663433)) (lf 4228325409) (lf 139103322218709)) (node (node (lf 83418980732527781374738436) (lf 3408169) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 16107315312) (lf 1433647) (lf 1433647)) (lf 963880284776317062) (lf 59930162520101)) (node (node (lf 10404224882845128286226) (lf 3162443) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103915996881045) (lf 138550948364346) (lf 103915996881045) (lf 103915996881045)) (lf 5436465223) (lf 68727060930661)) (node (node (lf 123705863954585) (lf 3285391) (lf 123705863954585) (lf 123705863954585)) (lf 34638710399019) (lf 14765695172) (lf 132507057856721)))) (node (node (node (node (lf 1597573) (lf 25233924152) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 3539321) (lf 1351717) (lf 1351717)) (lf 8389107765) (lf 1794139)) (node (node (lf 9961593105864873607174) (lf 3244301) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 13422878792) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624729795) (lf 6376087583)) (node (node (lf 47832447049751) (lf 3424565) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040583343) (lf 100066832859176) (lf 16040583343) (lf 16040583343)) (lf 1044949476249747652) (lf 196819964149798)) (node (node (lf 85837127663781805736280084) (lf 3473751) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015642742935) (lf 125358687682646) (lf 105015642742935) (lf 105015642742935)) (lf 1712209) (lf 139104396091621))) (node (node (node (lf 1613957) (lf 208915598770268) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 1187845) (lf 99517413531813) (lf 99517413531813)) (lf 1135011022429847708) (lf 1810525)) (node (node (lf 1187977) (lf 3211543) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 16644104312) (lf 129205167022243) (lf 129205167022243)) (lf 117111478853827) (lf 53332690051105)) (node (node (lf 7896026205551422750854) (lf 3178813) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1080961228892078224) (lf 117659824472116) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 120410282221763) (lf 1080992018976014504)) (node (node (lf 2080595991) (lf 3375457) (lf 2080595991) (lf 2080595991)) (node (lf 66524279136281) (lf 128658162139236) (lf 66524279136281) (lf 66524279136281)) (lf 132505178579145) (lf 7584210991))) (node (node (node (lf 6198790635083801870468) (lf 7382745150) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88858040197222780681601030) (lf 14228168788) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4228309023) (lf 105180088500219139439820828)) (node (node (lf 10403111059) (lf 3211553) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 14228267092) (lf 7315365933) (lf 7315365933)) (lf 4899528771) (lf 1153045214430625952)) (node (node (lf 6789122479188201341064) (lf 3227973) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661834773) (lf 131953610063926) (lf 33538661834773) (lf 33538661834773)) (lf 100344827939109294114947140) (lf 13355938164155175485482)) (node (node (lf 14966841503) (lf 3457383) (lf 14966841503) (lf 14966841503)) (lf 136901614297257) (lf 102157552558725185994768402) (lf 1974385))) (node (node (node (lf 1286277) (lf 3252619) (lf 1286277) (lf 1286277)) (node (lf 10920688686960707141640) (lf 16912523388) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1441185969646010416) (lf 139103053717709)) (node (node (lf 117108525670547) (lf 3522857) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 16912621692) (lf 7449485359) (lf 7449485359)) (lf 40136939708425) (lf 1603340847750594596)) (node (node (lf 120407060603027) (lf 3457357) (lf 120407060603027) (lf 120407060603027)) (node (lf 101167217803412) (lf 123158724870216) (lf 101167217803412) (lf 101167217803412)) (lf 6375989323) (lf 68727060930605)) (node (node (lf 1008894837821472912) (lf 3457393) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 11584825526706189451290) (lf 120960574849172) (lf 132506789224625)))) (node (node (node (node (lf 1335443) (lf 17181909176) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 3391869) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810909) (lf 51133398278171)) (node (node (lf 1302663) (lf 3162383) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 14362402902) (lf 58827831877675) (lf 58827831877675)) (lf 55530236715075) (lf 123710025195735)) (node (node (lf 84023517546408279781031942) (lf 3359031) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7583703087) (lf 117659019165736) (lf 7583703087) (lf 7583703087)) (lf 1044949476249747592) (lf 136905372803301)) (node (node (lf 14832345243) (lf 3391835) (lf 14832345243) (lf 14832345243)) (node (lf 855785096552431766) (lf 138552827412566) (lf 855785096552431766) (lf 855785096552431766)) (lf 53331750395977) (lf 139104396091565))) (node (node (node (lf 319495) (lf 1711436585126035516) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 10201636888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341807) (lf 51133398294605)) (node (node (lf 1204243) (lf 3408153) (lf 1204243) (lf 1204243)) (node (lf 1053944578930204834) (lf 10201735192) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125908377182403) (lf 1585320401323032608)) (node (node (lf 31337759301653) (lf 3408193) (lf 31337759301653) (lf 31337759301653)) (node (lf 3557187603) (lf 128654940913716) (lf 3557187603) (lf 3557187603)) (lf 1053962173263995074) (lf 61030211084387)) (node (node (lf 6375596055) (lf 3490145) (lf 6375596055) (lf 6375596055)) (node (lf 31339638497305) (lf 131957099724906) (lf 31339638497305) (lf 31339638497305)) (lf 8855378520966094717072) (lf 7449960527))) (node (node (node (lf 368657) (lf 141304224751841) (lf 368657) (lf 368657)) (node (lf 783718705347707014) (lf 14630821978) (lf 783718705347707014) (lf 783718705347707014)) (lf 105015844192414) (lf 123709890978005)) (node (node (lf 46730922074131) (lf 3178789) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218155) (lf 14630920282) (lf 15906218155) (lf 15906218155)) (lf 5302181955) (lf 6778806307)) (node (node (lf 828750302635278472) (lf 3227975) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11363464596172608782372) (lf 116560715481146) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832771277) (lf 68727060930667)) (node (node (lf 53328528793625) (lf 3391851) (lf 53328528793625) (lf 53328528793625)) (lf 136901614280857) (lf 46734814781461) (lf 62129722499121))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 101716168335525) (lf 1187975) (lf 101716168335525) (lf 101716168335525)) (lf 1441184869865881632) (lf 9298154428528259072156)) (node (node (lf 117110136316053) (lf 3260715) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 102264782405656) (lf 4228243495) (lf 4228243495)) (lf 12101424440460528091144) (lf 130307766132901)) (node (node (lf 981886983818403986) (lf 3342673) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34638441930791) (lf 136352864600136) (lf 34638441930791) (lf 34638441930791)) (lf 7449862223) (lf 110016824881924623630434348)) (node (node (lf 3422855203) (lf 3391859) (lf 3422855203) (lf 3422855203)) (lf 1548349) (lf 52232641372183) (lf 9445818464107209818288))))))
set_option maxRecDepth 524288 in
private def p2464817 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b5c31b866f0bd629524e5c02d005611cc193836714da246438f888514ca272c6bd48f3805200ac0a688c3110a25a4524802f1ac23172139ca491a2a298442f886314ea29b44798273148a33e421d8c9684e700b40158029082e0d9c6808915087611c444088ef07360e841eb824504e523ce42f8a75005600a40a688c11186220c442894111e636946d18a449b4b105c6ac4d1583d200a4015814d1186221447988c1110625045248da3148a356420b8a7510ba34526d1c02d005233e462983d308760914410847907fe09e41b98281148136866bd8a649b3f0e8c40f4d539aa617aa6cec987144226e26cdc8090bcd365621d84490736292266acd95037a29640848a35000228b4224844b023e22e443b88a319a9366634186149b2f16942834d9594b2364e0848ccc9b230f4c4104d8f892613b26c6cd5f1af5362e3cc808291ef222447b4d898d06344266accd5012d361e50888f099ab33546c2c7c710a1360e0eb831308c136066ba883a9aff32bc6234d7d8d1a21626bdc02f005a31f26bcc4c50e0535de42988550f7a1a44534882b14b934e63ce8d389aeb2f7448b4d73949a20a453a4d6b874600bc01483bb078a29145208c53103a1cc4632ca511ad6137463289d89ae32f744c44d6f8f6635b636c87149ad70914398872714a2299426e8d698db21c626b3c855192e1a245304d659a0629526b1c6d90f661c5a6b0c02f005a00a440f881b07ae1cac3928a4114da299419386d904fa1be46afcd3b11dd35763e488529ab71a1c6884d59805a00ac014814d06ce355e6a188be9aab0c4c0554d5393121afc6a8c8831375353e49f84789a9b0f4c40f4d4b9a8624fa6a4c8c51a8f221c50a88129a8b1a3435e85738ae62142685c02d00521cc46854d43944224526a0c68310a134fe34f860e9a7b259469dca21138d34e63cf80829a6f204c0a68d35942a34ce4e088c49a631cac40d4d2f8f7a1c72696c4c10bdd34ae48f8a2b127934a64418a0e919328644644d27941e28444a04d258e62093c5204d23928234864418a0f1021347e3988ca09a3b025c0b888a11197286c4654d1b8876345a68cc76f1889345e34488549a2b29b4689c6891a231ecc4284d0f88762152686c7b910a109ce1398a409a1709e45204d09992e2982683c69110a93406016802b082e0d9c48a8d01122d34164798477110a250a681c02f005633ea680c881110624fc511885308ee1f6c41c4cff9426308438b4cfd898e020a67dc5c50bcd33e61e9839a99ef101c41d4cf5910a23ca679c80b122628ac4fe4cd3879e334a678c4bb0bdd33be3d1808299db192c2f54ceb8f8e33a6346885099cf205441d8ce5941a338e5108a1e99c31f2442d4c59805e00ac62c4cdf805a00ac19c8363071233765fb891299b71ecc4e3871719b322044e94cb594a2299436c8cb499af1a1c42a4cd58d06183a669ca41005a00a4668cc6704f131e663c88f2999f1aac30a4cc1946a28b442a88530afe3302666c60f19971a0c42a4cc988020fc2663c3d7073933164298cc3914233063e48096923b222448e4cbf930e220465eca0d102532ee40a8a0d144224541b14cb9879e0e7265bc887131932d6017802d00521be44e3888112ca140c659c4d30c2132c637c8caf8bce32b64e589f9131532ae1b18ca9931a329e4e0891a994b2594651ca21130d32861ee8820993f1b6464ec36319371be464ccc191231325e4318c8e992b1f1c4294c938dc232463de8714991f29b4646c7b310a5321636c8c84991708ec1b94c898e2a321e6248a0a990b00bc01686f918562052641ca0f142227d2640c63b107531fe26d871498fb1b6437c4c7b92d231e64fc8a1291d328244744c7787e224b6445892c98eb28dc517845b08b202aa639c88b18e3282c40a4c6f867631b6016802b06c5319e479888518cd31ae262852098d3140c63188f498cf284c40a4c658a06318e443896a98c3138c300857f0e29257e504895e98bf1b844054c5d94a213742814c5b89c6180262cc5c70bcd315e40a8c299852245262ac5c714a9314e1e9839c98a3218c40d4c4f919e23fe4f788fe989b0cec206835e98970ce41d3824f06c61c644898c4994562742623c4ab0df1311636c86f69887171c40542f185e20a92620c96f1432254a61fc7070e0a15943cd8082987b1c1c3828565099130ee36d875d0ea130e636d87650e9d30de36d876517d61d3c61aca1d186728ac4ee4c318db61d5a617c9d1185b28ac4764c2b938e30a65108a0c984f045c08a8be4984b2c240748b3a98472494610c9f913ad307e06d85e4983b085c3844c1b8dea306644289ca982f044c1c54c15849e0e22609cc0d13213046440891506c1303e44089870bc93036445898497fb00441128bfc98172284604c06f10e721cc44a4c078f5e1c5a602c86f01c6300e4368010980303ac5ffc01117fb01bc4368a1911252fee40a838917f3282c5fbca2b123d1e563ca889e97eb18045f9c99117e3222c505880e8f2b28644bc47938f2a1e4c0414bef889e214a5f6c76f17d7105c41c4be990222eca5f3c4ab16ed2f96129825517c7004404b8871143622825f0c8a1012d2f7e41b8bdd9106288a5edc80b102227f45158a0a97b3134c38c4bd7825218425eac0f90be92f4e116837697a303fc2fa4bcf8762204a5e6c3c7162d2f2e1d883bd165d) (ReplayFast.packedGroup 6 0x30ac37b4e658b8a2f6a731c7b11cc3110c4294e5f8d0e396272ecaef1cb71ec44284e598f7a214272bc6db0ded39565718e539052209c5678adf1ca3110c66b4ded817a02ec04e809b1bd9393e1e488149c9b37642558cae928f11e4444c889128d392e26784f10a35392626e8c909c8f1ec4722c68910a1390e21e8e418682305271fcbdd1c2138f619c8e3b88920e22606c5c71886179c60689fc97bb2f744e44e3987a60dca71bc5a50fc138d62d287e69c6702ec05b83d7053538c625486f49c5f127c26a85029c5b044c715c43d071538a65718e278c9620da712c8611099388e31b849b0bed38862698e1f849e1c6270ec5c90b962ffa70dc6db0ece12b437a4e1984e2053270bc14b123f247c51588bc9c2b036c1bb4e1389ba1812708c7651071383e127838c9c1b0d044054e0b8db638263ae86f49c0f078c072814690e3286c4384e0583d211fa701c1e71817302c04b49038226181243fc9030a5a21fc4ba4e0185a60b3423f4dff86720e2a6fec7570ea215242964dfb8f7a0f326fcc3dd053537de072836099f703a467d4bf197e227426fac7bd15d537ce3de87169be3100423c4def877a0cec200835e9bdb1f543ff4deb912601ba6f4c68310b5379e20b83bd19cd37961ff8de39b2a20ea6f0cce510252f7e5ef8a0e9bbf203c5794ddd8b8a376e07485e49bb312ac37a4c038786204a437c86f1805375e505888b1322375626e86009ba71d9441b4dd1901e03a46e6cdcd1429373e5138dcd996e17926e5c4171075372607483609b8f12ac6e2c6f51b872f7c4e44dc1906e36566ca8a1e9b7f12ac37a8cad0bc536f664c86f690af110c42b496f943225ba21ac4950ab2133a219c43500fa10ca3d5c567010619d43d54dbb8ac613226dcc563099d36de1df8db5809a05326d9c8270d0e2ea24eec83f143a222c4ee89fd0e9e18844054db1877a204a6d7cc2b101d365e1d58d969b4f369c52a4dad910226e435d4dab84b20e726d3cda71a0536a62f38da7930e36564408d6b941a203a6b2cd29101d25a64fc8968910b25a44428d019426203a66fc6a509d2184a65ac75b0e051b1e363815e98eb13142fc4c5d889e345a4b5ca690eca2992495c8131a06221e6518a0c879b1124429406387be2072000ca7100c600046cf4381848a0e7213bc88b13221802000c06314e200040d883b914821c9c398872d14ca29445368d7b138e2724440888313e6288c5f68a7510be29843d985a50fca11b464641b187462082000ca4500c629c400083a3104209cc51e8109146e28bc0168029004e06c45248cf918a609141c08a6d18ba2904193827711de22044c389c7196a016c0ae80ff1ac90e063968c7483630e041d68a410e4e347c5328a510db213746bd811d90ee1c62000ca5914e2018c1d18a45104209cc51e8109146e28bc0168029004e000451681b11492047467c8c53116a0914437892b079a099c63a8a6d064e09dc47788f51102221c4e3896b196a294402d815f19be2984363860e99bf35845364cb58e4a368263ac273147a042451b8a2f004e218c395805b02be05740d081c903e906c608483ad14821c9c68f8cb480c729c40318c75103d018e5388063148a04240d88c7519be298442f886314ea29b46ca8d009a4b288c41b4cdf922a292463a8063148a208466f885d14da04241cd843b1919337e3598da698eb018c5228273147a0f641f08a49148211241278cde922b1a246d141b194e2018c522810914b235ac017802d005600a430786111042134c2c781b114a2140c4b28881122a0d8c63a8339149106c60d882451a4a0e745244c7598de293463a839a9b4f00b40158a7510d2105c6bb8c9906cd35ae1398a3d02120f646b58a489b4b1a0c6d1c44910a9342e01680291a15265650889949b1b304c3004d6794562642031c06304e628f4647c3df103d018e0318109191e359a685c24f04f1325e016802911e1323e21d844919f22922478c32704f9018e52c8273147a0f7c40f88210212000451688f11492047467c8c53116a10ec122886f11aa018c42e8c8e91e304246b54877989227120d8c725192e342a031c27300c628d4016802910ee290413c88ef11e2220444189c7128235dc5368869064e1acc23e81b103d535de38f8da0992f363453248778e5a325c434427384e629c41e4887699a708ec3918704999b1b844e5c4dd0e2921de1398a71005a00ac4098a0d110224544e5887704e629c4522811314920424669843b1aed21de084827314e2296443b83c3005a00ac0148813141a28544408887122a23141b3814d08d633326cbc02d00560ce465d4d7384761c8c660c7850e0921de1398a71079229146b98a49021200ac0148001145a204c50a8887118a05340d8811f117221dc4518cc08ae715c42b94cc1998210ec669c3a1073609146694d73821229646b5c4491999358601780291b2d33b6017802b19d933562248c8c98cb26d4454c09710fe22a2139c10919aa044c524827318ca35aa684c40d07e531966328cf90876346c6844d15900e1c62632c3bb1489317601780291a3e3192479c9d11456258a139c10919aa044c13988f293970d9c20b84011ae523ce52488f303d229840ed8d4d148a00bc016802b0052207c40d8d6107ae294452089cb04fa23bc47a8881110e24544c3896b06ce141c20b859714ea)) (q (ReplayFast.packedGroup 6 0x3cc24b3ca1112cd3d4e72e880f15ee3d4631b8a0d1442287c33d8cf71e913d3e41587d49e8f2b2c33d8f47089e3d227a6c18d0d753d2e37087bd1d8d3d1e7a3867a9e9320bc5674f4790a63d163de8f309e87288c491838a925325244944f418fba11f279fc6d90ede376279eca21143e3cce7858f3190562baa74fc43b10a53976413867a908f16940f486be8cf7220c05e80b900e201d4423867b0cfe211436a4ded9842265a639c0bd016e29fc04e851f0a4212dc27849d598e62742462c9f71285211e4ea88c50cde2b8c56f8687104a211c5758ded1cb93a2e05e80bb0f5a1ffc3c38df493ab2114462c8c515ce2b7c44180bd017201c403a863715ee19f436a8e9f1d162bbc3b78837144628444ea8f3315e63cc456d860b1e77134c6b74f33918a2b9c03880750cfa220c05e80b90daa3a7c7458aef15ee18dc75bc76f1b813a2e4318af3077a3abc7454e9f910602f405c807100ea19f436a8adf15ee231457386371d6e2b6c7988e9f15e53cc64318aef1e5f1a446884eb7910602f405c807100ea19f436a8af7118a2b9c31b8eb715e6218c577860b0ede134c787c837144628444ea8d6e9e0f1ecc38a4eb7918a2b9c57b86371d3f20445068a21143e20dc67b87651e6531ae6f08cf6918b3c3c03880750cfa19fc57b8f31110618dc7978af3118a2b1c74f8f06918b18dc4418af3017a02e436a8af714fe0274305860f0212219475788c509da1c8463548c58926139c2fa8ad301b603fc55f8811141a285451089c1143e231441b81490eb6013478b87029d3f3a7c75b8aca9e5f02f405c86d510c6182c2698f2e9e731eb44294f3788760e62797caef1e6a2b3c79b8f0b1e5d3cde5778f2f1dbf1ecc5118a1113aa3b7a79ac44319193cc656f8adb110602f405c807100ea3c3c33e86d50d223cc457988631d813cce7978ace9e632b7c56d869110aa21442218acf1aca3c3c57b8adf15b6173434886371342288c31288370e823cbe4168aea9e531c946354f0f908a3ca456f88831e1e3cbc5774c6b817a02dc6354f0f817a02ec7874f2f817a02e436a8d5b15c527de4fc89f69e5b169427e4887901e221c2f14e8b9d162b1a794c09d1e52026c3e94f298f5a2b7c44180bd01723ca47938ae29e571c846bc4f2990c21b52793c68710a1329e269860a931b263465383609e4b13746b64f238eba395a790c113075e3a042248ea507153c7e1c3871a9e3b0e2c61383889147228c04b4c899912203a78dc3c9157d375e2e686851bae205278cc4dd13af18044cb89f913ae1c5278bc7231585283e5078a1113761a1c7474f158d76345c789c46f102d3c463d687fe941f283c4074f0f8f2e1ffa786c44f10a926fe4e089be9e171d7c41b4c35986a1d42784cce510813c1e6f08dca9e0b0ec46734f038c6e339a780c0b9016e0f7c6c44eff8212181a77ec75b0e093a76206883a9d170ec41e48e9d15962afc09080ff1d153bee50688819102287c6e54ef99ace26da445c9d11116287441b4ef78eb63bba616c881143e20da4fec80b04f230b44fe4883910636945654bdf90221dbc5ef4ef58db2387a779cc4914393bc604c8a7f02a2034c0994eed945224741af49f1945627c274fc0b9016e0e8c1d583b7158e2afc6c4c0ff02c1220e4418af3101e36245778e9f15ee1a0c31b80bd0176027404c8a0d1102287c42888370f5a1d6c77687fe9ddf2f7c4084883813a0264441881f1ddb1b0c77748839d3e2bdc3418637013a02641e983d7158e2b0c20b883b1446220c4e488510f5a1ecc5778eed10c63bbe31786ac9ddb02f405d881b0ffe1c7c3ad8ed515cd3bae35d883b1dd3338c4dc4ee790d2206a772c0b9016e3b8e09483d902bd3a7e74f809d013219a433786ac938f271c6224ee18f5e3b7e3708714996704246594edd86720d7a76bc0db1dad3abe05c80b707460ec41e48eaf15953b6e23586ba9db30f9407f83e69daf126c2fa4ed584463112769cecf0ffd3b463d688509d9f1d6c37a4ecd8bc631244c24ecb9aa2203a764c0e906c53b1e12787169d8b169435c4ec3849e202c38b8cd999b227fa760cd1115dd248e50889229d7f28444ea4ebd84460d7c64c8c469d770eac4084eb981d237366e688149d6f02e405b83a307863aba75ac7b315dd3a7e74f868310522b3c759c44310a93ac606d85e89d5f2afc756c12902bd3aae0388a3b025204bc0824e9f9d3e01d403886810d3e19fa754c40107e53a9e26e85a50c02264444589b70d713a964cc89c1124d3836706838913fe28844904ea3911627f44054dad932628844ff49879b5a261a609c5c509ba12ac3008c130bc5392e05e80b7013a29fc03a8a3b1c953a8628c84dd15a53a7e04e80990c5e1ac274ec0b9016e0e8c1e4815f157d3a6e1e481e910261aec6a8cd51141d3a661ff883a9b1b36347364e9784460d9a74ac22318f93a4e193827a9d23264444589b70d753a3e0f486ba9d1b0f2c40a4e8b817202dc04c8a7f026a04dc1e881609d13359c5054e87902a2bca742ccbf1cd93a0e06d80e906ea2b1a740c1130c05351e6a389989ceb39d41b04e7f864e1f8a73ec4ab0bc539ee2e285e29cf31a1435c4e7799ba0e2a73acd67122536be6d78c469ce72bac738c6891cb139be1ee881c9cdb17142f24e6b8ffa1eb4722489380de14b44b788929cd336bc37b4e67902e) (ReplayFast.packedGroup 6 0x25a44cc8a5012d01be44e806e912f225c037487d913201ba008c87d002121ee43d801090f321e4008487590ea0042805c6db183539ce36c8e72984f00f46134be5807e2f92436c02d10d93df636c8f7c9c0f0eec70350098f5e3332697c6e11a5d046e01e811a865302cc19441eb816207aa077c02b01dd08ae016822a844f00b41134229805a08a208fc03d023d046601e811884af00fc12b44e580821392258c02f096112be01784ae896700bc25945a7816a169a028c02900a1013e014804e8b5702d42d545a9816a16a2029c02900a503b601580eca00f1c944105005817640127bac0bd1ee9363e0248d8e9b7700dc6dd4db9806e36e2278c04909e113be02484ee89db012427644cd806e133202dc04300b5170e05e85c28b7b02f42de45c1817a17022dfc0bd0b7d040e0198102820b00cc08241078066041a198c0bb06610cd605d8334866f02ec19b41f3817207ca0fbc0b903ed015e021805680b3010c02c42f1858a0bc2099c045026504d6022813484c7011c1314137808a04da264c03709910cce05d833283eb02e40fa4261808e0982132c04704c9097e023825e899f00dc26744cb806e132a268c03709a1090e01a8242848300d4120423f806a08fa7dcc0331f713c3e2ac8f0e886b00dc21a486d8db21b8c3728011045221b450c88dea00b0b64199500383d20eec23c4c5f8d22216a4ffca2113fe317a2c3c7fb0b0e200a800c0550a3d3ffe1d48c1693c727e44f14ff79fee204a7fec05502c13fae1af89179422245a4efc6911709228651089de912b3fbc3e180971142286c44a8feb0eda1dac0374ffb897212627fcc4c30e153fde50f8a0c8f1717345c147898f121e2c041489f913e025a7fac7b30fc93e7e26e8f9e9fe733345c54ff18a0a141c24184b29fdf19447f6c41f10753fae41c8837083e1074327806e9fd30c0c18083889fcf115c7f2c68f10a93f8e072841f06c13f860c98360913701bc4d9889a9fbf1a442e686009fbb201437a4fdb83521b3a7ecc75b0e113f5e3af88389fab18ec5c24fd38672044c1d4838d1d4a181a7e8cce313253e667cc87e09f9f32d43f04fcd8c9e20da7e5c72710413f263d98b8c9f8f123438a4fc58db22e227e1c4d31f833eb4428487190e200426ccc4d31b3221427dfc10909a6184a439c06f10e6241a4abca0912ad3ef606d83609f7725ec4aaca1b12a93ee606a819b020d3e9e3b78fa69f6f18ec41b4fb5905a0aea50fca21143e20e27d9c2530dca1c5a7d8c5b50d9d1e563ca80969f5f139c3084fad8d06182a7d5c4d31f553e7e7cf87149f57165c28c4fa98e4e20727d3c3ff107127c63b78f9a93a327c44e84fa58e6220827d1c6e117153e862e68b849f3f20143024f9d905a2e2a7cdc7e31f3320e47cbcce313e5362e26187028f4f1e6c6c547a58f4a02043d3495b9432256a7cac82517153e4e1a0844f07e5117e0e981d70c1d117622f80a508b93e4626e8f8f901e3a243034f4d944626ec3288f4d10753e3622b8f8b8d3621527c4cb2317622d941938f87888611da7c2c6790cee020a339c6730cea020a7c1c07f010210c27c0c1d708c13dfe2d287af0ebe1f827bec811190e1c627bdc37706e6069c0824f79880e2da261ecc3d1eef00dc3834f758ac216f26dfc6d91b7d3dce1d68f71868210f41c44f6f8e5a39ba7b6c9ff10153dae11787049a7b34f42814d55808e35527b4c033006e17d27b3c5c71cf93d962558ca49ec71c7c3854f5585c610c26abcd5706c1310e19d8339168d306e2558c1b18853cce1118f331da93cf60e986149abf357c13c4cd989ba202c66c8714913f286444f4c1b9836280a799cc9906bd3c3e24a853a9ce71c5443b86f49b5b202c6d686009cd700cc01b85f69c93025c08c88a513de22ea4e3ca21138d32b619d835e994b178c65686f8870f19ec4138386932312ac27e888b994a178a1c3c99115de18dc33d8e95070e197c571888b0e3e02f405d8e6b0f0a39ca445c5fb13922b4c57b8ae70db220ac5758765111639224e4c72b18e5264633d899113913a8619387e693932bdc33d863713923cf44e949c99d2a3a8456984dd139219ea750c6371d2a2bdc1c38f2915ce1b643b78ea114fe126c6e24ea195ee1dbc36c863711161c5253fc0bd016e134c750438795ee220c05e80b900e201d456b8681070e1b524e4cf550e2926463d78f30870f3a542fd80bd016e29fc04e863710c62bbc1c38ad313222b9c36c876f1e1e20dc2698a230a32284424d89c90de9264639285210a3e12e4278438795de1ecc74a85c50cf618dc26e838714562874799438793222744302871b10a60424122838708760e845654f618ede12ac7afc8371ae2178a4c4ca1113113d1e50889c89d2b397474a48c19422230274ace951e8d3d6e2248eaa9ea71ef45f74eab8672372c1d28f429d2b2b6c7a98af30cf6220c31b8e950cbe2b5c3078ee51d562afc57b807300e23d6c56383d306ea3d7641784369eb7105c07483bb1b96288c508891706c20cec7a44e9595b63d4c579867b110601c403a86370d02183c305812f1d293d6638f88209d2b2bdc772809b013229fc04e8e95103e2084434872d0e5613b4011825f07323d5e41784609d2b01c451d8a7f013a0f4c1eb8ac702062b0c6e585f51446126c6c78a111e52272474a8ae69e1f1dbc7874f558dc2))) (q (q (ReplayFast.packedGroup 6 0x21ba860c8251559419e5968b210d0e419a2ebc5d7176a42fe85b90bd904a2eba85dc6832173042430750b7888641663de88528baf175c82c8b44a103175443a45d78bae420285ac77f00de27b2859c825176d42067598687205e2eaa648d0231021175e2eb8e5f1641175e840907b0676175c72c86830d0e2e8c5d486db0446182c40f84d3074642ac4e98c908baf0cec2ec85fb078239643438ba314ba2b7436d82231022283469d8d43129e1bdc37c835f06c6031c3b38769090e102c2eb8deaa163088c85550af809a07a40a550ab9a76350c37c8ed706c542068408eb321562a945da8a6115c22c8c5d08bb3167620941e086950d2e427e84f8baea15b04a430750ab9d661a0c840907b0d0e2c8459c8bab175220945d283c11026284c61090a98f7a429e37090a5994e1c5284fc811141a427c50950a38dce42862e9894ea13f308419d86e1129e17542e9909d0e2e1f04451887505460864106509d849a09245f1509b8b2e1ffa84cc2171bdd425e8388bb4a12b167c35c5093904a2c9a11fc7070e060ba411f50918f2e1fe2847c32708ed41f683e85f2a11b04a41cd44098812422e10f835ea103206c38f908121132eac5da8d5b178d286e1938a1aa103206c38f9081210a1a1c843cf351761421679a8ba6a1070c9c3f2508190361c7c830507f977e16945bd507d8bde036c37e836107fe2132830c8510f7a418283dd01d1d6509de13b8a0aa0f334445d3507781d218e42f25075976a41945cf50739a222f1a838c82520df39645d7506d864e0ee423b506b82e203bc834c8b11199419e4128e59164d41962218d16a0c720945bd50618f66417e4128bbea0bb1c7c382505b9676416659c88251cbe2cfa82bc82520ab1ef45cc5053929e35aa828c7bd1749413e3708bb6a09b1ef45db504b88a6114460550498782204281eca2b207a244a823c16d17fd41162d28504a08702d405886bca0830f6440f4adf95be007400c801b130540fe2009033864e2842008c4b100222562247c48f0bca178c07184f50a9640ca81ec6d91d4540ee4948388a0730cec4a75037a04a05ba81ac769141140ce25889530dca21ba818c8b9114540be4128ba4a05b0cec6518d43129e0d8c65686dd0dbe03ac071840910de37ac815c649205312b42f150278db2253a812c8cb17c1408e1e383bd16294086408901fa03e0ed41e08b2ea03f2c541d58b1694571004515501da0362e843488b94a0371a1c3448b929b6736cc5d9501986820e2280bc5f50926184280ac5850b1e147a2cec5a30b3a302a809c1130c0d40468088b1707962bf2808c3b7076a2be2807cb550eca2d4a806c3cb009a09f2802c7a70106131c3844f7786220c5410a4f6d809201143084df38b1e13c255dc6e11be52aae7598aaa956f2d5c72d8b5495671ebc3a74aaf8db21d9437a4aab9b462d1a553c6db0de92a3e5478bbf0eca2ee2551c0351eed1abe05286ae953f00d401983769537075409a4a978f5e2eba02dc0b700b52a4e5498b17075e2be2549c3c5075a2bf2547c75f0ede2eda545cb0702262d3a543c5f5035217ba541c12f073528ce00f8a3294fb35d441c4a7780fe05ea50cc2111431297e57d83d9165d28ee1118c4c946703e4517c37706ea0b9c1204a2b86760ee4111835e944310f41d68476943707a41e2847e94330b6c11f4a11868210f41d6824f071234ac23b4a0984423112012ca6f0049281652d8a049407295c5014a01949628024fcca7713f127be53189ee93cf29cc4f349c194d627024d9ca53136526a652389a8934728fc4d1499f94ce267a4ceca431339266652789989307297c4c140ab947602aa4c0ca391301010e0188042807328c401c493b804e24ea503c3052009016e018805a80af00c402b405980620162028c0af00a1013e057804e80a702bc029405180760142027c03b009d014e01d8052815728cc055401d803a02aa00dc01b0155006600c80aa804b2acc0124a05953e0092501ca9b00492806547802493f32aec01249ef954e00924f3cab700492706557802493672a5c01249a9951600924d1ca830049267e5558024933b2a1c0124999952600924c1caa30049260653e802481430284012409f813e0092024c0490049011e02380248087010c01240398072009249dca2f0049028e0518024808b0114012406f927601ba008c93b0021236e49d88da812f26cc04b487b936621ea4b9c9b312e522664f7889890fb27bc43e487993de21e24bec9ef12f9237650488dc914b28244524875941221d2471ca0911c522e650488b891632824458489194122242453ca1b114d25de50d89e692e3286c4d44951943625c247dca1b11f5238650d88e0915f286c45745d79432175a47cca1911f122d650c88b4921b2844486494f94423db2469ca2111a52536510899e925f288449748ab945622aa4a4ca2b1339070e4a481c2832f25240cb40d19292034249ac9491269231e4a488c691a32704468494b9382268a488c9c11331155e4fc8556892327e4248420d93f20832405ca071015243e502880a921b2804405490b9406202a2ebc9810bad23764c185d68aaf25dc2ab4491929e1242469c94d092123464a884909157252c248434b921e0d2a453c90b06952296486834a913b24441a5420d91ba08320e1c8d30385065e468819681a322ac0684097914e) (ReplayFast.packedGroup 6 0x32548c4c33b081a226444f88cf23123a7441c86530caa37ac63bc409059631dc48951898676288c50e8917125a46141f94be996460cec2068bb307822fa45068ce3125e20e41f888530e8620ac5d751878e960a9a8b0c64b1d3a287442a868d0d1e214c206833b125a0fc417e83f3144e26fc51189171312338c30b8ced230645845608a8511322f84467817101d60d942f281fd22ad45861dc9160a2ef03ac1b251619312460c42a868f0d06214c17e8d17122e185c19d8cad21f610241b09185043203a446688cf22ee458447f82a71b26183c8848129151a21d28a4d149203d461619d90fb06c2038c0b851838b96038c2f251819842242a8bfc6990c0545f636c8ebc98b71a6462d517b8afa18028bcc6991b09458654e8ad922c145de55e8a8122c1459e30a824509a61c6a8b0d0db22431a3489050db913e45845f045d78bae436c8b35175895a302a8b9cb3f0f622d028b8c0e7029945be3d98b40a2db07a457d516b89a613f28b4c89f17c243548ab8dcd0bc612b42528deb01c221c28b3c8271689459644f8be121aa458c8ab8dcca2c7039c06f91619bd61284438515f8dbe1b74438515d8d12440286dc5d721b6209c5da515b8f7a2eba4dac3b90802110c19d89131236350c4968cb7127e0fcc1f8885310aa11e423b81bb05fa15fc0c18321113e2f8445488d51bd6232c4da81eb02e21a7407485d11cda15442f35159a1aa376c8abc5c90b9621c28aac49b0e0d454e6468bc6a2a3084c15c514f9a86345c42a8b9f0d06183c6c9812916b5364e4908d930715453689b8deea29703ac0718deb112e21bc448824900a209e2882c401220945261e18af9228f1a0c34490ad163d451636c8c46a28712ac2f35141815e02cc13e513f8956178c4028c46a27b0bdc1808274a2770bf4605512f90262834651912ea26f204c42a868d0d1e214c5068d4321f624bc6518219005a0cec89b821f005a43546615137a25a44dc2e485e3227312244a7513790f221d446788a302e244d617e83f8a267204c5068ca31b9a17ac86184ad1bd544c644f8be11bd6435425685eaa25f227c4518be11bd643542508875225b172c0718dcc8943172425085e2a2570cec55a8af12256244c5fb892d071640c406483f2a2570cec87d836101c62ad4578903122562482818c38b1fd240c408d512b925e0fcc83583f0a253233c47f87bd054d449e6948813224b42b45ce512389361c22890c5730d71447e88482a6a23b2b2c55f8ee515b5446e19d8f32a23312ac37d511794ce1e343cb8a6b0f6229ba88acbb90f622eda889c91918323b52888c4ab0bd5443e392881aa21b091455d510b95760a9a884c5c9220f1b9c486510581d2400c881cd4b06c144062e28602a1ff044c57c50fd8b8a243287dc33b081643c60758360a1b7175c86d882721e143d600e8019008d43c687a8fc78d121a34347868321e23f1a87cc361030a0fca7e3cb9f165a2f241e08811141a350c8698a13184224bc30b8a7515ea2ae419d885317de11445ad8be1215a2c4c87c835f06c2086406e80e521e621c43738fc7129d43e657a8ab910a611445f08b2d1792350c8698a7508160fbc60490ef11421b8487bc7510a921d5a87ad0f110a143ce46588fb054e0fdc0618170a1e31ef4877c82b178543b63c88708a1d7013428350e9941a285c6a1892f1112416a873c7710b461f82872c6db0ece1d4282dc33b0886100482d50e38446315c65650e184461bea86dc5d7104e2cb475986830d122e7c40d860f0212436c5de871f21bf3cd45e350db903e0ee419d8443145610044898d4317ee24fc1c5900316b60f6458950718f662f1a835c2fd1a39416e1b083f308ee400c23c80c303060c7407788b111453276061906a8baf175c82d8b448baf32745da85d717662c8c5d083c115c2298455290710d2a1a5c84fc825213d425e506894f217a1a5c34a90a30dd221c486f8be08baf175c64e8b871742171c5918bb50676367c84b90db175a40fc58480e921c2244c75188250dc22eba870c5c7067620945d790e10bca26143708ea2a1c30cec1b0840b0d2e1a5431f90e0a07f206c40f871f07b22ec481f8b50a1c32b845308aa506760d8c10f8c09104a2f845d790df88a243763e28852a1b72c8c81ec33b2079436638f90d78f662ec2868c49b0bcd43162a586bea0cf124c30a4c9d8676175c83d9067193a0f0475986870d1e1a345c28a5d15422b745d58813141a328c6a190c517c2228c868894f21a643542f185e50912038c43a82011bdd435632686491811434e1e0840986761022868cb85154229742e485cb10ea08646f750cf86c6177e40285df0df143367288baa993b3acc3438b85175232748428ba2a19710041b050c98f662fba842c81b0e3e4212862c45110a61f14817502d918e276a655c969118532763438add15422974346868f0676088c64e902d19562c1c40f83a307b22d3c7308443145610044898bf7125a3a8c1c58fe907e61b7436f8be1019221c2816cc9d04461a1c56e8aa114ba1adc40f83a3205a110c49f8df0993b1a1c341833b193a4314583881f0c1e0e8c1ec8109169e110c1c590c799ba28aa862c223077e03a41b189191236308465b85eb09562dd4698860b1e762e9a64ec805044617742ed881f07463272655c3bf01d232ac6ed4f958f7a3e52861c5c90b96)) (q (ReplayFast.packedGroup 6 0x2ccc0a38cab09f9317659d8c5d15f633dc5148889103e0e8c8ea51d7868238aa8eac44323c5317659d9041165e113c7868bef18ba1a0c8eb8b3719c6367c8ef51d380122d0c2eb8ac51512291459d8b1523da0f2c4098a0d142a34a467189bf23a621547a6845308a247bc3278d8523a947be42a845108a620ec41b86b92242103c2a78c0aa3a72c541e58813141a24bc6718617158a2a24522868f0d1a474c327865123de214c3e48be1119630242078839059647c61f883f5069205c28f7cac51512291422891d5a3de2f828e9c68d0d1e2c541e58813141a338c5628a89148a20ec41b840f0822474c8ea8852a3a71a343478ac51512291422891d2a3db2bec5a18b3b23da3aca8f7cc09081e20e43b691b6a3db2c543418689166e42b4597901f23d70d048f4c44f17f7093c5fd51d9a3b2479e59c8e511675476658a91d9078a2c5459d91e7165e113c1a0864b1a2e214c42a8b370d06183c08491d71446248c1278390a3af20ec41b840f0822475a8f3cafb0886345c42a8b3723cb1a0c85651d99676110c8ec8a2919c6222468b8855166e1a0c8ef8afb23c7101c8f0c1e908f1477e8568b2f23bb0d046c951d98886476442a51db958e006400e801b1351476659d864b1076104420788370886214c8ebcb3b0d1a1a3c5628a89148a47563e491d397c230243b591b790562cfa662cc0919894366110877b188942166718cf68013002484290d8a317338c74e5085877242127eac64b1fa94216004908521b32c8c7288b20a10b002419d85d7081a42145d0844321b2244c48e892d14520fcc42a861d1d394366221918b14762eb442990d91035462e5d08bb31bc2103419d8e9d1022283449783f30c3a2152842c0090bae110c46e8cd714ba2a8456e918b10222ea4842891d145246dc42a508599ae28ec5d18cd7210947460d28160a39f06dc0648170a39b378474e51cb89ba1412707c1091c1d472617f82f504f5471e2cc84d90a092fa60de81b3029500265f486170bae00245918443077234765708a61154a0cec20691b51446287448b892d06c20fcc4298855192a061406187c9037634728e2c8cb02e146d619d840d1d3a20e42aa8c77225206240c983f323370d848a4c917126144a632b887d135939de0c98c5798ae0d82004cbe90c2e175c2218009163a39dc8948854a277006c4ce51298746452440f8b2a9cef215446e8a8515820cec206868f0d1a39dc5118a1d122e24b41b083f307e2214c061906a9cef1a2458f868d0d1e1a0c46e8a8514822b0419d840d1d3a20e431b864f0d6a39dc4098b2b0be6206c2f7860b01b6126c269850b06c22c6c48c896909f939de19d8a0d1a8624bc65683f110a60b5489d400980120e8c1d383c1077e39dc42a5125818603ba87cc01b13cd39de40f8d5796b244945884009a36a185c19d840d11ba00240008a23143a245c4968cad08120d841f983f110a6215410c80c305fa1a3c89481708003215474e8637101a0cec20686891aae000487c8ac915b217cc6c980db182100060008c6d1cee292287cc68f081a20e463b8e9d0c9e237419d91b710fa001401e8a8d119e0e2c0b889211ab324bc1f94d579d3a1adc34486830c6e0cec2068d5921f202bc56c90ad0be6183c55e80db0212355c0a550f99d3a1adc344868f0d06103441c8c770c9e237419d91b710fa001401e803b153a233c856817115020fcc0a588c11261237619d840d21f1002630b833b081a471c8cd8a23143a245c694892d18da32b4204836107e60fc468b885310aa086406182fd0d1e05c446688cf116223fc07782a70e96243446e80092376300c578519b8c2e3a7431b919b10aa47145388d979b2e29228e3c617067610341be91c7144628744608917125a31b4656840906c20fcc1f88d1710a6215410c80c305fa1a3c0b888cd119e22c445c88ff01de047c153874b121a237400491bb016202bc0a551c78c2e3a7431b919b10aa3a7420686830d121adc8e28d599ab229648568a3ca38b462c8db91c390262ad28dac3b9067610348da8b4b238243e67f78a23143a245c49690f8a383215454c8ad514aa0cec34491b7170646fe6718d92a36b2a6456a8a550c2e0cec8da91bd237621528decfef1aea3f8a8ddc68d0d1e0cec20691b71446287448b892d06c20fcc1f888532373037483551b78d1a1a3c2068e9d1072193c63b8c0911362f844f58853067610343e282fd0f760fc43be8931122e28ea63bc33b18ed46d668b837d1996468a8c5c33b081a28346718d43125e3a747f783f310aa193c347918aa12b193c84a41198c0e18040668118a3672f7441c51b18f7a2f028d7c5990d7946b62cc8be0a24b1a0c3449124a357036c2f951a98dc224328d3c747054d4696015802904e605228d1cb4b160642b45c151a190222bc28cfc4c50e154676094815ca3370cec2068af115aa438c57280af016a204c5068a131a8625a41b080db0bee126c26291998a0e2b428cbc4c50bdd46566568409232708645ff5191897e17ba8c5c33b08120d8443e80c3119e05c28b0cc5721a540fe0d986ba97d3175c221916116462fa48c583b910aa0cec20681bb07e624c448b8361147603a45d6903f1611462e6ae8b2315c2298455286170772462a8c7c33b1446287448b890d125a0fcc1f8820b0e960a9c034821f02e246360718364a317) (q (ReplayFast.packedGroup 6 0x192c74e8a2319c6248c429918f22ee2b6489b83a71b25463e01e803f15022a741c890ad151945de19d8a1d125a0fc417e83f31446245c8fa809711322f8448088cf231e172c8ab8171043245da46ed1bb10aa1a2434191a3074e23748e051df8e0a1c2439284c8a377103419d88552376192c90391bd9aea3a728ddc3bf23be0cec8de8cd714aa2a648dd5207877e372289bcabd226e2b228efcad50c9603a48ef4c9d8c963f22000cfc7081a001419d85d91d661a1c3478443240e0ee446e80011446287448b892d06c232741f952078d0e0efc00083bf145222248f15205898a17d2901c5cf0c0148064158b98a3ff0c8c3bb87e2a3eb00ac0168364a3e71dd43f0514f81661f92882c60f0be6034c8f9459d816a1672866c77b1811425e1dd91049f8f3f1c5968eb30d0e425a7e3c005067600247e390cd15722bd45c8844308020ee48828b131d661a1c3468689173e453c8fa90fb16b62fbc6c9892f11fd46e61228d62a1e7171430050cd8676217441391b9088610041dc832708ee250449f8917125e0d84656840907e621544298c95030a08640dd86870f761ec45508add21e62f8282dc5a50fc93f1e82d8fc7219947f626e8b9ea3f70efc6fb8409181147e6221906d880241b27e3cfc70012001442e833b2372110c20083b9064e215423b86830d0e40744a08b070c1e248c856810907162d3a8dcce51174d3f1e0048005077e2174221833b10aa214c64a86870d1e2a8456e8ba7080245847e387bb1282226448b88cf1bee0d8406e8170a0b7110c4138af51572176419d88551a2e3254341868f173e183c08491b9162642b45ad83a70716364c8a78bf7125e24f482d51b990aa1a3c64a885315ea2ae430b833b077e10048b08fc7128224fc48b892f1bee0d848dc83f0a3eb1a0c34491f4a3ef31f45de51f5a15a2e7a8f9c5f30bde36cc08184930c6a01fc41591ef8b1214ea002c009000a20cc43351eb8f0a1c0a8e6c64b2399479e2698bd6a3a72f0436d8bbaa2c3110c84fc401200500160028bb51646427c75947618b421d843f0509f904e2e8434b869517660f045708a61154a427a002c0051d6545363de8bc2a26b0134281512d91322362893c6bd0a9a1aea874c25d073136ce0cd80d5020500160028db317913f1e19d840120060fcc497893e800b00143438fc7175500163438005212f209c5904005a12e0f0c409868d0d1e1a1c00285d9104e2a8456e90e8a1b7093c13d5045808200ec8228a949fc30cec7f050978d0e1a0c84b901d16422c1c85683c1209245345a750978d121a0c4138b2d16262e7c1e09049215a282c5ad8bf71c8500160028bb51766425c75950cb8f661f8284bcb8716462b845308aa50676209c5d086950d2e474c8b09049212e283431f861d125e302462e8be1226a214a84bc5c716460f045708a61154a0cec824912d212d41ae36f86dd0aaa2ffa47fc33b06c20fcc1f880e3037641aa002c0051d661a1c5508add16422e145d484432195001647f80051d653f862058fe0800b00144138b2c800b1a343478005077e436c56a8a99171e43a4824510b8aaa302286dc3bf0d6e03a486d80af15e2053469a9048a1b7185c86d910a800b0014893512b91f60a9a002c617000a44ac57891eb1591453622791e6a2571a24346868f22561a3419d83c122c241245068a0b1a862fdc63790d5229a113c5468c5c800b1a24341910b000a2af489bd0ad15b1354624b858909d90016324864d0d1a1a3c30b833b078245848248a0d1a8624bc63790d51bd623246a890cb000a05c47544d5198ba209c55c48ff91fe3acc19d868f0d1a1a246a88ac114822a145958b1d162e407c409844f17de44b45068a0b1946350c5fb903120323fa40748ddb17c20d8c0fd91569aa31a343478d51077e44dc56a8a99171e43a46015137877e185c07491df21b62d642279104a1b71a3434790db08a244da6a8cd51171e2d2c8f5c3c123d547b640891e794162fdc7204d519aa21a24346868f0c2e479c895cb59089e0e9c5f784012255479e19d904914162fdc221914da19600f401f83911519432e1e09049141a350c8a648ff91fe432c759516584320d8a865c33b22ca2cac58e83c3180603a45068d43219545968b291269bef0cec2058df6a2cb0efc07491df22ca441619d9104a26f03a41df868d0d1e0cec60190db141a02346a1913706c5477e05a80b1015e1afc0a691d9918226ea8b2c4510d1a1a3c88590db81d20efc19d8c0322c2283450a8ca31a8634cc63783630432459401e803b029123fe47f8b2b163a3acc5428a4115820cec347868d0886214c8118401225a204c5068ca31a8624bc6f790fb07e207f416382fd21b523fe75988ff224f209c5c848ff888623fc6a8c0b501622bc435f8d51209123fe47f8d2920922c4434486830772449a47fc8ff23a6442e4138bc891ff2504498868d0d1e185c19d8401077211dc1f883f3063a0c8447f8ab517c2232c0b891851952460a47fc617225a41240b88a13119e308447f8899000e00fc88551d38782204c61490faa2c30f048b045d79026284c610871a801300242eb91e69957103c41c82cb07e13176229845117c1175e00485d723b22cd48e98b3b18ba32ac72c91b6995718dc34186890d6e1ad459b860f103617cc305881f0bde042406d84d30746054424d850b15f6) (ReplayFast.packedGroup 6 0xe3294cc0dd067e0d8294bc4170776245c7a3836706be039406e8807067a1bdc37c87790ef6127c5ff4cfd8be617d40d58cfc980f1b8460352958cde1b32949c01b003a0112948c6951b094a162e69284a51f183c308928d8d4a363a871c3c121c54a2e39f877ca5131844943c58f1b1d4a163488dd4a507126c2f752818fde1b5a93fc5031529466605a80af233149f634a8850a4cf126c68e525d8d222e5a918c9ff197948062e38626a36b034c08151958cde197c5d551778416499a88fd10707e130a60748c0318520d82883c1fd058e0a9a204d25d1449080610082288417082c9148f3508113f1e7e38be098ef48045c944099d66110c5768a6d1562441c1dc840d067631dc5118a1d122e24b4626836108120fc41f98853192a086407181bb05fa228c04b88751202447a63bc40d06763a7441c86530caa31dc44d8c0913d645dc3be8a3b122624b41f883f310a632540dd82fd17c145de19d9177122e44241b080e3232945de4989230a20f0ee45c68aed14da2ac4206833b0d6645dc5118a1d122e24b4626836108120fc41f98853192a086406d80c303760bf4451809710ea49c44808ba7054e188c8835177971a2bb4536840d1d3a45dc8da527b829649e6463899aa4630fc43a18852a25728744a4862484ef20442e28276a11f24d45144dc990562ea23a5c0a70269082e91492310e962cb4594820b1b9141f62f38d9f996e243a105c68310be2a14560833b0d66209c22184011b3e2c8434a86970d222c7c83e8b1d0b8e423c4898d43125a3a8c49f83f124ae214c105847717c21ec4192912aa11f10042218a8515820cec1b090fb01d2038c57c9041162e423c491903110a5423e221894108f2495c8964dc9a11e2ca249ec3bb1b911d2e918833b245249ac3a58ab915ea2f1c2218401077224f2903c5810b7d1d2e79a874aa0fb217c33792490c1e41f40a786d0a0fb217c33792490c1e1b4406981a102051d2e1dc840108862bb4558833b104e2e9c34a869720fa244c6a1892d127e0fc41f9885308ee188c17e83211d462f843a5820b225541f642f881b077210045768a6d15620cec5158cad06c22ee410c907d171a171c90380e3161e41045ab8a11049e0c7480c8be1124221c4371894ea4ef17cc2fa866d24eb142c939c493099549c632f85f2a4df03a48a14c6598ca1a7283ec66f20f949ae688926a9e47088c791526d9952179a935cbc7104a49a672c8bbea46348c4933cf35165149964bc85a6a4c71a9c35290f4a11f209472d8b26927b24f4847526187de214a92fcc19121549764fb87e0a4b700ec01f8aa924b3088c13c514f816a453a92bc451244533be3d08ceea4ab12ac7055253a282088c572525183421b5a927c4a709f9492e3c68035006e1c22441c88324954936019803714ae19bc2fc4883817202f444186d6a49702e405e86d4a14f1ec485352498cde17ca923c041007a1812922c7b110a5490e4138adca4832234028523f8b4e48f6037897ea47718b4312816d02d218fc5ff4c05980a37aa91cc4ad0ee2438291bc827174d48c69188eb2a46b22645f089b10d3a171c60484a7246718fc2f152319e6a0ee419d8bc5156229b45768443080220445068d43125e10246f7836107e60fc464a8853043206ec061818505fa025c44c8be110e2240446782a7214605c28b3d167074124f64a0893f122e24bc2048cad07e624f41f8508f8802423a917c66f232d48b65158ba2a457197c8cb522980022cec7598687236f2ce422191b710a5489e38a88050c0146de3de91b6a44b0f148ea52238f76214a910c64f0eea20da90fc651243b104441d521b93763d3484a8deaa433103c90bc77710713ba67748836a42b0b5441c52138eda20e2908c34907e5483e1e2920d83d211f2905c6e504921c5a904c4950ab2132a8fad16f10a1478622191e0a38330240f0831d17c146ee31b85f2a34f1c942628706a347137427e519b9122225a8c7c5c51ba946360f480eea3171ae40da86bea313171c2f1513789aa480a7c4c1e703261aea68ec0db0bed0026060811a800b19a42f94001867600240028001154a29845708b231f122ed4206913708860ee468e8b8710aa325442987c92312462c5118a1d1452245c496888921f60fcc23c81bb225b44b40f5518b94c22b841dc840d154a3a7441c86410eb626d45158c4d175a085c82e4d1d8772110c206833b0bb23acc3418d1d0c2e4074305917709a63a745118a29122e259c4448a2b06c2313423b8bad01b609c42fa849b098a140c5bb5189881a0cec1df9207122624744968a2907e63a740dd86412311461610591a6a2ef0cec31b861d0be60fcc06d919aa28f245c1b05137801200140008f8910d13f1e111918d22bd3e265918ae1154a0cec1f5885d1762110c20083b91f12250449f8917125e102465683f307e2215449ecc9510a608640dd82fd17c21ec4895400186763f1c206800115822a1449e8b1d0c963a745118a1d122e24b42218cd707e60fc442a8d17192a214c0dd82fd0d062c7c5f088cb230a425c1d28af9215a2c5a49ec0011f8e103419d844319ae2c8442a8d170d062c7c3078109226e2be48a38b17074a0e2c7558bf70d6e24f423c51378c1604e41dd91e3220a24fc31b918a91bb338c49040019f8e00042218cd7081a0cec8dd88550d061a3c346868911ba))))) (q (q (q (ReplayFast.packedGroup 6 0x5400981db270621b61d2843d1be1210652583a51ed2295c4098a171112282c6b38bf7142630845068d4319c617144c68a3f067228e451880330062005c00a8027002627e420b836106be03ac071938f02b2076c23c847f1c021114223886d18c22f8444f8c09120a194c194877510814e3e5258339074a04249c8506b947228c40138e7b0df641ac37c5353806600c4009815d02c24cee0e38136931b292c9c78013002e00541d28339131a279c99d89f91cea4d4a9c2c4a510e94cee0098017002a292c1d2898d13ce4e3c31b938526754e5e51c8a312727215464a8c64a6770ce400b8015002630a499d538f802e0054009898d13ce292c1d28f6914ae03a49c789830b8e37329c7c013002a005c52583a5067226344f38f6914ae39d441389f89ceb105c614498d94960ce41d28017002a004c4c68a631cea27e49af9357882e03a4325938a9ceb004c00b80151cea26345318f6914ae425c9c14e759496005c00a8013087a4e0a4c6ca4b06720e949c78a5b02264d5c42f924d01d24e3473a898d06c21a0c31b891b1a66051c0ed86d0a6af004c00a801713f2105c525938f14b60ce41d2803700664e4c31b898d26ad4e5639683e2931b03a44c68ddca727105c525938f14b6044c19c83a5006e00cc2fc8a5701d20d844898bf7272311241c5538f9ed2295c0748a4b06720e949c683611a8611246c9538d802e0054009841708024e0c4fc538b86c2245c9c4ca231b954e1e3b78840a70b10049c1c82913314b4612792d0a703093c7e9c4dd1fa54dfe3e1889ea6fb254c446805101d212ba9bdc45707164de60df8854a6ef154441b5375818605ba9b9c82d1381485e20e9216a6e3115c087838aa6df204c9b6ce890c094cf699e8a62a6d700dc01885bb0a414da601b80350e461c2a9b3c82913f14d960a684fb0b5124e643e8938a6c7328c2e385e70de2253a9b0cc8d00494d7e7b48a02a6bb20944e0535b8ca620da9acc8ff22514d5e2fa8a02a6ab1214296503f92520e32345c68b207d4d4e50186371cd53ade3258eb6a6a30ffc7fb4cff849e0ed467f8810a69f2a7c5234ec38f5e1b847614fe588a63f929a6c3c3185135f63dc8d7ca697152c2a68e7aa69306540c88e6ca68f28544df8a1313ee1f9423886bea68b299c88b870899d31ee46744d0d8d3234329a1cd9510714c0e01b803526054d06112841306bd4cfe22a8fe910a54cf600b8015002618dc325933b9cd6280a99ccce3106e328c4a786ed0bc54cde1e082230db6399a99ac83913f14cce1118e66a6630424997c1db02ad4cb60f48479128234a4727532b8db2093c80c8921124a34ec67a896918421bd413d85070e2e1d6c18d85971e214ca609381f4a64f1b7436f886ea64b093c525532380f200c401a829705360c1c199526d844649b2990c327049e4a8c38b526d8956311c1b1880524d94c7e1f0881ea63b0c9c13a531b8f663e6a8cec0330062467253eca7d06c14c661938a20a62f1374487891112054c561c18a669ceb17140748e751d014c4e1ef8a3e8fbf1f7c13e531182c205740e381f49d4f171475350279baa409c4c9530f83d2261c6ee530d849e2672985c30318154c2638c811121394c1e1c18024995332a42f15305895a12945ff53038eb61dbc3848a66a6033a8c50e52ff8dc2275a97ec12502ad4bee4138982a5f3072c0fa52f78d122aaa97ac77b0832210272bc2251cad4bce3c8878f01054bc612786e3071a045443a52ef87be4bb607f8374a5d70ffc1bc52e98c0a4b9e6f6871891e71374026871911e61412972c24f022613740268903132e266c67a88c7125209ec0a58471071d4b8e3958520a5c313842718be2a5bf10b42178082a5bb10f4969838aa0ef171c83b52db944620e296cc7850ff14b5e2dd851ea5ab124c27852d3929e2482968c9d30e2d3046608892099b71b6476a824f19b54b3e2039032a59b1f84965cc8310214b2617c820305494b1e11d8704a58b105c1dc822325753d0e22483391e862faa961c6db0f621bd4960ce7f257f34ec4f952bd8836078c23f523f907220dc20d84190a9a48fa95dcf47122e4ae637b92b7900e0d7a95ac1cb03e54ace2a284aea4bf497c37a52b184761e443c7837306ee069c04149ef95c6006c00c89ee97fb08745fe52af90a63cde1228f36a5571074953c77b10714a9636f833d129d0e0e3b786d90f66214c1c1871513a63afc67189f5107211a43f143838f66214c952843b10a21b643b78041254e15ec95589f513e63d1c75f8d2919c6311437a8d7b1ac620dc41c8483048a15440ca82d325524abc4ae84e50bfa0e0a957c551048a07ec694843b12aa21c425785cb0707203c4868af107060d545648ac5255b0f4c1cc52a980824aa2955c7b310a215ec953804110a64a940e086d90ede453c3f0889f115225e44b092ab0dea306451288370a9a1ad42d352ab8af6120c2a584e50d12169a953c7b310a213742698683254e182c56c52a78f661dbc95587e3254e35ec60c8a2510a611a441c52ab80821ecc36c876f13ea27cc7a38ce3188a1bd46bd88371072214c16984a9032a4a94954cc09253d4a9e02087b30db21dbc3f087e30b4213d437a8c19144a214c41b8839254a4a7c0ca82cf18114a963d9876f05fe0bd46b192a393a21f8a950c1cd02654a7e2bd929d83822f8294dc38b05fe) (ReplayFast.packedGroup 6 0x2a8e189825e8a8707a4074814680f7005400980170a8629cc9b489a9006e00d49868aa30e4e2674105899900f61c22986c543261a29ca9d4c327082e3e6a9b4c3e5006600d41e98376a69f11dc99ac8392497338c49f407b80f201ec41688290f513f6612283a08a8700dc01a8fd9002e00540098543133a4d3c4088a1313ee283467193a9004a0c9c9b487e30f5e27049259334a6d3005c00a80130a8626749d48025064e4d3c019803507fe0de44d48417102227e4509924b13ee4da29d4c017002a004c2a1899d269e00dc01980350e121d6c3cb89f910222834671883917d60ffc1bc8a46a69f0e8c1e0934ea74f1f8c6b289f4a73f18dc41b536994d61ebc3f14543802a004c00b936913520ef42a1536987ca00cc01a8575879e0dda2a1c017002600540198035102628345098a0b114230842a183ff06f226a420b8413082a10044fc924b14d61b849b480250f5e15d438b53698f2e4da22bac0170026005453586e11472009c38a93a5273e003c10282030ea243dc3ab8ea30eb637ac2ba936912de009429686211a214e7e13383e506fa4e7c4738256a74b0bfc429539f9472009c47d8c09259243da2a1c037006a3f642a142f385fe0bca9c7c20503f60d7a179c2f308ed150e4098a13184227dc50688a11a86005c009801504ce0f941be8a390062009c01a938f004a3fdc4fc924b14d61ebc37092cd0fc61d3c3a8871706360c7c1928203048a095c14988e90a860f541e788fd112e268c4d48df725914e3e00b801500264da43cb8ff713f14d461a285cb129d4cf636c86f4a62715bc2d552eb948e00cc01a92eaa6071afc2b885a89f8f4d441bc4a4b893a2ffa3a6c11322010f960098015002e0f945238a4b1f8e0d044cc93a313f24e7c019803508921d34531837706f24cf41ff883b144628a46948889102211e453981e926251d360098015002e0f945238a4b1f8e0d044cc93a313f200cc01a837706f20ffc3a68025271e4c0c41c538f949611249cf83e5148e288c5148d291112204423b8a73064e0f74521474d87ca291c019803506f20ffc52584490026005400b8fc7068226649d189f906860d14403939f147228c4013874d1076288c5148ebf1a5222244088c9510a6215423c847714e60bdc34181b503b6218c9c78be10daa21c42dd871909ae294a3a6c3e5148e292c0098015002e3f1c1a08999274627e431b8e6b14ae19044c180170026005452583410e994e8e0198035084e0de29d0c4a50bc53f1e7e3844914953f1e7e3939f87ca291c1d18a9e9f8f0f945238033002e005400980351f8e24844928923125234ec6518c211282285c4088a7306ee0de41ee83df07fe26744d1847908ee0c74193832103ba078c537938f261a299c36c935f26a728e451880270e321c5c2be8be1181212b463e86f5043615548ab85e2a61b00dc01a871f0e0d3f1e5258017002a004c1c48fc7128234a49a989e707ca291c5258033002e0054009803506ee393c51f83db26194d4e525838907ca4d4c523539d8c8220ea7e3ca4b07123f1c9c78a729f8f292c1c5810907ca291c0198031002e0054009803506f20ffc23c81db02b2205c4d1811303d228145318f6914ae005c00a80131a7e260c2e38fc6a737171c32085e4a71f0f945238a4b26a700cc00b8015002600d41bb83dd26191d36417899887cb1d341f28a5aa68b0c9c82d508b8826422a992c41306be3aae1668476931b192c74e474d931a28fc3a68eab024e01dc019803102b24be4307523b8c96372a755c013002a005c75589f9149611243a68a6310aa1a1c97d4eab949611243a6807703ea4cf491d8eaaa337466c02752dd91c608a2926c57b0e2948ee4c68a3f006600c40848158a22f192c77d4881910224fa3a6c013002a005c3a689f9082e263451f83e514960ce41d28a39146200cc0188449222e0e2c084815903b611e44a0891706c2214c64a937b018240c288bc417147228c401389211246338c6a1894117d6372c1af919308f221544298c9505aa15540c782f7036a302a81dc80b049e40ea3a6c013002e00541f28a05222e1a7c4c1924d0b8e1a0c525844906720e9451c8a31004e20a44128a4f14d610046c98d43125e2534851894f195a0fc437482c70e9a48ea88bca4b089249340098017002a0f945028339074a20a441288270c1e293c53589830212171c96e86db10a600dc01a93449f8f2834505894f17ee214c38783888e7f18dc36843e5a71e005c00a8013131a28fc1f285fb26a60f844ce8f6914ae17145258339074a112488b89f910a632547c6873f264a0e2239fca3914622f844bb8417004e24844918ce31a86253c4a08beb10760d7c39f8fc723261f6c16a86530ef94c9600b80150026263451f85fb26a60f84992899ca733245c491888906be0e241349192a22f292c2248017002a004c4c68a3f07ca17ec9a983e1133a3da452b85c506720e9403d8035104e260c348824f071224844a786d910b6299c88b91dea71f005c00a8013131a28fc1f285fb26a60f844ce8a4b06720e94222831d04960e244918941271a11da8c9c41708ed43c610f91929be3105487848419026349c23c44d98d32136430043e5869a263451f85fb26a60f9400b80150026279c1338a4b131a28fc1d280330062204c5058a1717ee22244208df1271e05626f8ca4b002e)) (q (ReplayFast.packedGroup 6 0x29ae00b801500262674055839700f6299c1f2834d044629ac1ec8f691346295c0748367082e4d9a79dc07b14ce28e40138553094a12846f54a6b872e29aa744c69710a929ae03d8a67002e005400989e70db226a44ce93331d1227e44148825149e42dc5354e8980f6299c00b8015002628ec3b29373133135f6088810d25c1301620f80e506cd2a7e2e693bc94a7088c9368807188d290e21d9058947f0c6c3fe45b1893e1b7437c44a19462009c19f833d10dd02ae01980350156294c60293b086e320944fc40ab802e00540098d7d13ce12840558025264626741cb807b14ce205c50989f718423cec01b80310a36165c3d99082815702ac52780150026005c54f89a908020cec6be89e700f6299c7b48a57072e0f9460289b306e216c4407839b073228346a18a2b06c2290c074825b237228fa2d8ca4f002a004c00b8a9f135210042508d7d13ce01ec5338397006200d421d881321c6285c52188890536150e18d847686e3128400b8015002635f44f38f6914ae0e5c01b80310b62146c26984e914b617144098e89277d02ae2508037006600c400b8015002600d49be837113524f0c5028c0513664dac5318543015616c4274851a8a87005c00a80131afa279c7b48a57072e0f94407839b142a34cc2a140ab87ca116c22c80aa980b128400b8015002635f44f38f6914ae0e5c03d8a67006200d42558817141a285c69d8ca31a8622246028a43052e0a6c18d86d91bb2311c10e822524f203a41ae8a3f265e4eea9e1c0150026005c6be89e71ed2295c1cb85c51026282c6b393c314a613749df53c39ed2295c00b8015002635f44f383971026282c6b385c509424f0c26993bea78700dc018851c82af055c9e0c10922b94efe1cb807b14ce0f943028f7d070304241c051a380f6299c2cb85bb14a612ac8d1537d90524df29dec6910c05150e1f28017002a004c08481290a86268a9d5c1e9028d4df6019803500f201dc1bb8438a66315cc2d544a1806600d425093b0a37304940554f3f88964aa2250c397002e00540098d7d13ce205c509896919ea28346a18ca31a7601ec5338f6914ae28c40138f3f14de46e4521872f14a612ac36c86f5188e0b5410e927901c603a407593310a9e1554250850710de4d5e446804ea66328e45188027181237ac447886f009e4bee26b8502a4f3350c6518a391462009c2f385eb1012430c2aa8df11bd546e603d8a67147228c40138223180a3b5463e84ad094a438419f833d10de21d48a583670826105444b514b80f6299c25284ad044628e4518802701d24df48a582d104f9438603d8a67044628e4518802706c6422c074914a980b01ec5338223147228c401384ab188e44fc8708805100e1b7c36e85550bce37c48458c049e7f35f403d87d70e6a0e5c00b8015002635f44f38817142630841f28f3f073201ec8dc8a669e7f1f5c5098c2100f6299c03c8031006a4eac8dc82929afb005c00a80131afa298c79f89f9233b217c40f4f3f9afa298c00a8013002e207c4318f3f004940b632593569afb207c3598d7d147e01dc0198031262135f68168a5b0d123da452b8017002a004c99889f910ba009454f89a9072e03a40f4930f0c9a35f435e919d028e49e48ae519d802e004c00a8a9f13520f941cb807b14ce0424088839b073a10ec122919d12823afc6b1519d83d228c4013900308fa104c18f859c9afb3da452b902d14b61a2400a8013002e2a7c4d4807b14ce4c3c32681e901d24cc44fc885d004a0f941cb8a391462009c4dd89c3131223044448147021204441cd843b200611f46be8413063e44c2816c017002a004c99889f910ba009454f89a907ca3da452b839700f6299c8ce89a301d207a481689bb11823afc0a3810923720e72816c017002600548ce89a303d23da452b8a9f135203a499889f910ba00948168013002a005c99889f91ed2295c31c92faa05b0e5c03d8a67006e00c400b801500261aec35f86830b2e16944d985190c1e134c0848147205a35ba998c0150026005c54f89a91ed2295c1cb864b1b96288c5138989132a26fc9988a05233a268c9abd3571012376a998c03300621a246ee915d0d764cc451f53b78db21c5a9d9c44d18154c5634386ba872f005c00a8013072e4d7a79fc07b26290e5e79f8a23132a3afc694880f14e60e5c9d9519da33a0f929d9c0150026005c1d18a9f276626a279fc3a3002e00540098a9f13523cfc9d9c3bb13453cfe79f89d313264ecc5398397a76e0054009801707462a7c4d483e5006600c41dc8a43072e4ef29dbc0150026005c1d18a9f13520f9403d8a6707360e640848129048a296c1dc8a43276e358c3968a6ea77b01e4018803505260a5c39693aaa77701ec53386d907ca0e6c1cc81090252091452d85c509ba4ba29dcc64b1cf50e5e1cb815ca6bb20ac4c14f3f802a004c00b83a3153e26a479f83b913393cfe9d98a7307463cfc99183a326b94ede2e280370062005c00a80130c0a134c26e851d13654d7600b801500262a7c40e89a910c62174531923b13f13cfe03d8a67002e004c00a86d91a761cb4398802514a63cfc25589f90dea1d749ae53b3874600cc01a93b2a65f0f94019803108760e5c997847aa76b171430253b3877a4ec61bb8a46a75f1b8c3728874a75b06cc0da8854a7570c241995369825234fa986c1f30da9) (ReplayFast.packedGroup 6 0x299c00b801500262674055839707ca01e403b89cf18322474509881714e60f4c1ec89a91346088c889407981560e5c1f28017002a004c4778cf51426205c53983d307b226a44d180e906e101de03d8a670066296c2e68017002a004c4ce86d901560e5c1f28a391462009c42489a300ee088c110821b148e0f4c4f3880f141a284c5058a15142e328c4978c211ace34cc4448c61123604f47be871709c229bc736939b0c8618fc4fc8c091bd64e8c5f0886f149e0c0c17e807906920fc2537ca391462009c06f92e1063a0c0c13d814108f904f603d8a670436088451c8a31004e09341358be1113e39ac07391630c7e302203bc0170026005442489a300f6299c0198a5b0b9a267436c80ab072e0f9451c8a31004e31f462384a5136604f453983d3135201dc07485970b760dc4012899313a627cc1938c61123609d43f2909d0e260434302413d80f6299c00b80150026267463e84a5095a1b6442489a30066296c2e68397147228c4013880f141a284c5058ca31842359c630891b14de1c5c866813d227a39b45f08643181129be0198a5b00f6299c4078a0b1ace246c2e68017002a004c4ce86d9142630846308a391462009c84e810d153d246e088891a936b05ac22081c2827b037c073827904ea04f47ec891b8d264402424c07b14ce005c00a8013133a1b64055839707ca0f641e889e71352203c9998223141a31f46238d43123513c603d8a67002e0054009899d0db202ac1cb83e5136a295c27883d907a2279c4d4880f2666088c5068a131a76350c1b88cf518fa311c42444f18066296c2e2807b14ce185c3598017002a004c4ce86d901560e5c1f289a309e20f4c4f3880f141a284c5058d3b194633d44b48c211ace318479d8f870e2e1eb48358111021a1f246be821b188a09e413a875b027a0c6c1938fd91cda29bc32a91a30ffe21844fc506b80f6299c1cb8017002a004c4ce80ab07ca13c41e989e7101e284c67a86b30c2e268c7c390cd0066296c36c8c210e2e3cec2e28a0b1ace318450b8889142a34cc5068ca31a76440434d906b03c61f249a950cd8642088413a506b8066296c03d8a67002e0054009899d072e28e45188027028e052c07380df1fb211f413a830304364b827ecc07b14ce28e4518802706420c74138917520d53e1e79d803314b6171403d8a67002e0054009899d0db2203c5098c211416359c6308a17111228546998cf5141a328c69d8397049a09246be91011f0e07740e0814b04de11f27c3c24d049235f42e2807b14ce28e4518802717c24b844b880df1cda179c7358147095a09ac0f1865b219a31126beca391462009c6be4f3b8066296c2e2807b14ce005c00a8013133a1b644078a131842282c6b38c61141a34ec50a8397147228c401386051efa1c54088810d049a42745f084a511a2254437a85490e8214c2735c07b14ce17142f384a50db228e4518802702920534088810d03c6427413c827b04420c749a944f1802e004c00a89a30066296c4ce839700f6299c4d480e906e225946f984f1136537ce26e8a6b895644d2278c397002e0054009899d1352268c074837113e6259405583e90066296c5358025064e01dc2cb8ff480ef01dc01b8031002e148428c881909e237cc053930c94d700dc01891a325c526d632f8e6a92370dc4424c553094a452c25090e08a4f3f6438b437180f6299c1118d3b1a863b5463e836706c60b5c20a8f3a806700cc41780330c2e0f942fd8017002a004c4ce80ab072e293c1b88a4707a60f444f389a3101e285c4448079088639848f084790f9207749cb4371949e0e5c03d8a671456350c506881714e6005c009801500f23da452b83e501560f644d1893f0c2e28e4518802723c226d2019c91b149e00cc03cc40125d500ce00b8015002626744c1891b149e0dc403d8a670db202ac1cb83e52372291c1e9803313ce0b444078a1711123e1a019c017002a004c4ce8983123629ac527837100f6299c055839707ca28e451880370062009c1e983d113ce268c4078a0d1426285450b8d3b194625a44448c7d043600cc52b85c70bce221c07380df0aaa18e46048deb14c621bc01a89b300f2134c28c851d0b761cd203cc07b14ce1b6451c8a311efa234412682690a4e2f842208476806b013497d403380f201dc01b8033006a2122535ca4f00f6299c36c80ab07ca005c00a80132372291c1e98a6b13ce0d1c4078a0d2236253a8dcc07b14ce005c00a801314560cec4898ea32237171c9af4a6b949e0f9403d8a670db202ac03c8077006e00cc00b8015002600d41e983d113ce268c4078a0b142e29ac50188498bee0de4424843694d701ec5338a391462009c2e384ad094a3a8c1a48875112e190c0b4819783c6039c0cb437180f6299c00b8015002602ac1f283972236291c1e989e7147228c475986950d2e39843de87c913822f845358370a237100488d511381d24e341b34fc78836191c41d4a6b80f6299c4078a0d19c634ec36c83971472009c7fb8a090dea20dc20d85511811246e0098017002a02ac1cb83e5006600d448d8a6b148e0f4c9d189e71f8e27e2535c017002a004c4ce807b14ce444c535491b8026005c00a898301560e5c1f291b9135229ac48d8d43196e283440b8a7307b23da44d18a5701d24e6c9b351b98026005c00a807b14ce4e8c4fc876526e5))) (q (q (ReplayFast.packedGroup 6 0x459253fc0bd01721a0c34486cf15c51a2e05e80b71da6203c5098a0b1842359c3458c2715a629fc56b85c50c02134c28f87211d81309e6b38a7b017a02ec0568a3709ba37543039227100a17442e787ad0f661ef43e388550e322bbc57581bd0f0a427478b87fc8d172b9c6138f510c6e3974571868b15ed29fe2fd8c730e4213145778a7f0f66489a769c80f141631243448ae30132026c04e869115be02e434180bd0d9e197c56b85c50cc62bdc31b86990d3629ec0568a37101e221c506849b1946338c53f85e5106e20ec0c8855305ae30245f087c9274a1c6a613cae71ea22b8c3448ae71ea22b8c4078a0b1ace284c6108a0d1a86328c69d85fb013a026436c80b9016e02b404d8a37101a4e5c55f938d26fa17cc06d80ff23b63b4c084815f074612849d884e109ba138c53f8ad3093631cc37c822315860f549b18c2715953b4e4078a0b1ace283469d86d9017a02ec303885114fe1eb43d9849b1da62bba9bec6d925061be49be8ae30db217ec10e822315864ec426e8ad318e61cbc43553b19ace29ec0568a370c02181c38c92270ba2173c18087c71a2e21d49d1c1bd11453d467a88882a72f2b9c4078a0b1ace28346518ae3271a4a0c4078a15137e283469d8d290db229ec056809b013228dc04e86f50df20b549cb8adf104e2bdc72283831e9a1de48bc8d170f9201bc604897f17c206f49d68f910b521af29cbc80f1416359c50686d914f602b451b85cd1a0e2a7c793894f0c020c0c088810d03fe4b829c6c09b0132027456b85c50c0229fc24d85e30c9618e457b882715bd1a2e3448a7b015a28dc4078a0d142a34a467189bf1e9a20dc72291791a2e1dec3bc87c90d16302a9becac726e703fc2f953678df2201c1b14f51901e20349b38af71ea217ec05e80b90132027436786830d6221542218f48a6d7147c96a8520a6cf284c6108a0d1a761b6405e80b9016e397443086cf15de1a0c3d98d631ade216426984dd14fe1124569849b0a3e1be40fd8a1318421bac53d80bd017202b472e88610d9e2bbc39a86830f66358c6b7826710b2291c271844b012e23ac12b536390223df450984dd18422b4c6b1872f15dd4d7e2038b469b7b088c6de8a2aa6a71d743a7532f968e3d2c5b4532d911211da1f2c3e507394c8e0d48dbb261b008408252eb86ee0dcc0d392eaa6130dcc97dc423084a020a979c37706e61c1438381a70aca4bae1758082a4470bd491152df906e20ec3ba84111bd54ac66248d67244e180430387c7100a173c2e89308a44f31246b39226a53b0f741ef8056a527159c0d58082a103174c84052798c6a20bc0e2819902f540de4a68625240221542bc81b901860614181889911462f84467887522be05bc1a3894e8c5b18b431281b9031240da936cf47122e498e95b86f8a40716ec3664e318ef238c28decacb0036006400e8a00a373378441d91a38d6e21028bac853192a4eb417b8be0a2c700bc01686faa2b34d441a18874a29701bc4f6877ca2671bbc95b4e0b902230ac70549a3957e006c00e80191345446e19c83a50711444e0f3864d0d7544060e98134a1eb069c0814e419c822d82870c3251815433624192028027004c96f506b8026498a802c013252533be0098cee9fb3004c9794fab80264ac267ec01319f93e1e00990f49f0b004c80240a18026028204fc013013d011600980448147004c05140478026011a7b6c0131ed9012600980489ef7004c7c247a780261e9a339c0130ce51e2600987889ed3004c7bd47ab80261eaa69cc0131a7130fe0098c3e8107004c041479380261e4a79dc0e903d2128403c814d22b2223c0294e6b97e240226beca0d1a764cf2657c5590a712ff6171833294e70f249964a6f833a05ea16dc2db0571299e255888694c71a444284a5b84820de252bce5f1381294e2b8929c949f0dd41bc83dd0481291e34d844d10b128e634486b893cf12b42528bfc93531b6442484f11352279a278cc45141213c2518c1110d36180a4f3d09d17c209d41688c089353093489e871692371f2438b4849844213c610d8bfe8943087419e836287cb2a8c1cd401781d2005a1cbc3d70e5a208a1b8c72d18a102ae8de8c4c80f71a447594031809a43ac9898502804f1a4472d4017895632bc529401590be206a009c0ab072e01ec53383e5002e0054009803104ce0f5c1ea83cf13ce268c4d4880f141a28546518d431a663da452b80e900f20dc41b18013002e00541f280ab00620f3c4d483d713ce0f544d18f6914ae01ec533839704ce203c5068ca3142a34cc6a180e900f20dc46f88e751a761b6451c8a31004e087489984a124f21bd2250c07b14ce28e401384ad0956302443e888f135a014c0a681e926c6196a1b8c0e900f6299c51c80271012179c25684ab094a12844468deb00a6078c0a64079882608941b3407789ba00de2e686850c0100ce08483a0806300cc52d8017002a004c4ce807b14ce00dc018807714c613c42e2807906e2279c4078a0d1426282c50a8d3b12d2359c4df8849134607a46f989b3123600cc52d80770d12298a1b8c03314b613c42e2807714c6005c00a8013133a02ac1cb83e507a60f644d489a301d207a41b888bf132626e46db89b30d1200dc018891b8c023eac35e44f18026005c00a935e80ef005c00a801309e2260c03b935e827b18dc6e5407780f6) (ReplayFast.packedGroup 6 0x4fc57180bd01761cc43d98e8b15de2bdc3fe864b0eb63ba435d4e4b939217ec9ef94090f2a1bac04c87b315de1cac725802100463ad609a83e4985b1a242e2864b185a18024e4d3df0f2a0f6409f8ae30d1217eca0480bd016e02743d98e8b15de2bdc4e48ad70c96304c569872b25c64b5428f49c98bf602e405b809b0132027478089c9104205840af91db15a61cb406d8109082e137456186070772088c4c98e199a860d9a700c9c91d691e565798795278931ce25688868f2b04fc5718af3101e28544df8a0d1a761b646398abf03d2505c37a87950aa243123cac13f15c62bcc4078a17111231cc55f83c903d2283469d9417188a380450a8d3328121f243e387b314f602b451b87950d1e213c04b889f08fa11e44848deb0652064470c4795827e2b8c579880f142e22246398abf079207a45068d3b282e311470094090f921f1c53d80ad146e1e54a0a8dea8f2b1b6409f8ae315e6203c5068d3b282e1bd46398abf079228544df8d3328121f243e387b314f602b4a07879503d21af47c49364a82f04fc5718af3101e28544df8c73157e07a41e48a17111250243d98aef0f921f1c3de87ad14f602f405d80ad0eb63abc3ff88671066504c3bf89e5282b503c44f541385a20b5c23f4eaf8aaa153c35f4c73a8121ef43d98af327be04a4757880f141a350c69d86d9017202dc056809b013228dc04e815902be31cc06d83d523b601e45618223266631f41b38553082a105c85a5411859e0ca28d7c68d235d503e09f8ae3281b1a3ca05c44d10a95026429844328122b3a816c3bb2059502609f8ae30136026404e882f1e4e2b7aa01c82928062bdaa03c7650db6384437b940587fe085c1b95403827e2b8c04d8099013a20b44178aeb15be18ec6e95401813602640398071086e11841b9839927ff083c12053fd878e20429fdc7731bd53a2e3d98aef10ba3a2a9efcacb08924f7c82c8aeaa7d34fa441c53df959604fc5718099013602749ef93f98d0e368a9fbc43b074130763ad8c1ca7eb1a0c75953d7831e11e233dc0db06c203fc563413f8cf62b3c22180b9027e4fd233dc67b027e02f405c8d410d9d4f1e20b8fb986720d826facdb5065119ee4168df4827f04fc56b865f0cf53ed642a81bd0c0530b661689929d2b106c345c655107510e632984a70bc504fe9fb8af327ae2bdc09f85d9017a02e405b809b013201cc038809d0d162b6c74a93c70d9e2b7c34186410b8e4fe46d18855159610ec221812907a22b3c0ac84391f72041c1fe801f1f694fe63458adb1d5e02e405b816101b637329fbc13f017a02e404c809d070e1b3c9fb844908862b2c5678ee5105e1ac29fbc0b9070e4fd605e8ccb0d9d4fce05c80b700e205840af80d3020d4fc61ec8820a7df0ec41c750e1863e43829f6c777064a1f8a9f5c5c5110d220e99c84b0827f04fc4414df39be63cc626e8c8ba562258a09fcc8b15e6218c577813f19aa2b2a608c3af01d2105c19c8c1127a904fe9eb8af719162bcc4318aef0132026c04e813f0c822b7c3d9838315ce45ec56183271e623e6c9f4c4071e913cc67988af6a2f70f5c7e54f0788321ddc7fb4c8b8d16322a62dc0e906cd29fe3bb8839059e1f8a478c57f22f5070e6b38c5a82e708d41bc413fa7d2322c2e28abf27ae2bdc0568a37027e2bbc4318af30792393c6e68a0d142e037c0738ca319c6178c41d883719ee154c16b887d1812233c0b981c314f602b48bc8be10913112c6ae41c382221a6c9d6844d038504fe09f8c8b101e122457947df809a0f144784489870e29fc688413f9916171455f93d715ee02b451b8a0d1426282c6518ce319ea25a46108d670bca178c6ee883b106e039c24d8553158e0b5c3ad876f00de2b9c4ac8709042e08ec561848909ba01343028505027e1f7a244c4b10912120c78353e98172185c33d80bd191617ec04e80990d621b3a760c49b0e05322e05e80b91d2a322c57988830d9e218c76053e78bc620dc65ac49b19694c2e32080e91ebb372c78dcd712735322e55f8c8b15ce0f2456d93d715ee29ec056809b013228dc04e8f1b0d061a7c56f86410b8e204c6e68a0d1946178c42884a5206d3c6e74a80bd01721b3a645cabf1e36322c74a8adb27ae2bdc53d80bd017202b404d8099146e027436786830d3e2b7c32085c71026373450680e71946338c4a685e3273a20dc900862510a221542a282d7037215e49854f1b87fe4f5c57b809b013201cc038809d1e36204c5068ce3273a3d7456f4f318ebe3cc29f2cd9527394f8e04d8099013a3fdc4098407141a2b3c67188370c824f864178adea72f4e5c50653df90562b7a9eec4071071322e55f83a307860f2c5638c8b15854f6e20c8476a7b315c42bf87e0a7af220c4308aef104a20a45758e63159d4f562248c16a7a71b646ec53d1864e11fa9e7c46119f13b063418ec0a79b1b7c11353cb8dc21d429e4c8d503d54f1e05e80b90d9e1a7c9e2c68b15b5366e1bb80d31ed130a61e18c2901d2366a9e1c1df0d754efe1688476a77b0e84144839a9857203c61586f8a7771d9437b53b18ef220da91ed23d0b5137163b78dc49ebf192c3af8f5ea72f338c9c6c641106d4df62e28f18a6c7492c23c51659efe192c7a8c9f319c63c2a78bc5a509561f8495f86f49da7192c6e34e5d86824602639c0b9016e0f440af4c27867a)) (q (ReplayFast.packedGroup 6 0x27e276ec49b0a393a1e18a8ace9d0704c43074acf80e22b3a105c267041539d63ae92c280030d340004e57875e4f523e8c7691cad1f3e3e780a90fa1395640391589b8f1b646e34849805a21224f3c02d13cd394e1d692e49c5301049704e0f869a45da701c03f213937e61e48e749bbf0e947a14d5587824cca692c6db26a530b61dc908a94a702d45294af780824a7a579c48525652bbe165918495d70c348a842db84220b6a573c0d725412b8e28e85830a412b6e7b08b4895af03d406c4ad380e23552567c01b1f0d2b2e3258ce6891f2e448ae8b9e8703231c4c7413f87b2401a05ece9f073102ee09783e4813b11841d0409b803e08d47b440999182361c0a5838104f101d620b8073874a3b72038c09915e601c403980bb017a01d4573871f0ffa1eb4a044099827e2b8c565880d00e201cc05e80bb0136026404e8867091e1ffa565c13f1ca901c609f8ae300e2394c57b407195de1ecc09f8ae30136026404e807115d620ac4168adf159e1a1c42b4ac383c2380a038c75f00e12afe90f904a94f71a1c31d86b89473328c73d4a3786be0d9c19f80ee907f03741b1448f8f5a3c9c7a78ade860701341e2827c82af04a41e8839c817310ec66540b7803e040a039c07515ce1d6c3cb8072815b3da46cd801f07c901ce57b8071816e123c5118d291d0e123c51189951182262405b813f15c60c0c0568ad70c9620cc039807101722b2c1e9815715b617142f280db06ea10dc09f8ae307f64f0467c415795960f4c6fc8ac300ea2b9c09f8ae300e601c42fd9007223a2b4c0f4804d029a052c7418109086e0fec67c40b9827e2b8c05b848f19c6026c04c809d01722b6c9fc844915be20bc8ee8ace817304fc48a8ae2816f04fc5718303015a2b5c3258837144634a46ef8a23132a26241d1813f15c602e405b8df915860f141d68abf223a39b406d8156860702b404d8099013a476c18183a307764fcc55f430386062624511848e860702b456b813f15c6192c1818d24891f02b456b813f1c510c0e41f8acf013a026c04c91db132a383c0568ad7027e2b8c3258adb1cf6171403a8a7b146e20bc80d8837185a433450e8a2706063a8c4df848f1471383e41f8acf013a026c04c91db015a2b5c70780e927364f82707c5fb1246245c9b28af3013a026c04c91db015a02e405b8abf223a0ce49f983e11586105c1b080db1c1e056241fd36515e6027404d809923b602b456b813f15c6192c05c80b7081a0cec41f8a23122e0d8406d80e9157e05841f08000a6cb02b49f18ad6a61f192c7775283881a29f21d4c0e907520d827a4c40726310e1e3938ef0815b02b47a48af3250601d4573872707ae2b2c1c38da2a50702b47a48af300ea3f2c5734df980ea2b9c39380bb016e37e2865c0ff207f0f6c1bb4f49827e2b8c4078a0d19c6026c04c809d106e18ec9f48ade9bf308ec6fc4f29881a20e2778c3e110410e1e1c3813f15c61a0c3448adb0be62084778860e9e03112488d467b85a60b3c13a40ad8cf62bcc561880f027e2b8c056809b013228dc04e8a0d1426338c6108839106e193c328863b15be20bc4158acf15d62aec20786e10f7a093438a88512552214a563d03f13b519ee03a8ae715862b1c33d8f5915dd19ee09f8ae300ea2b9c7948ad30cf62afc1c385a51e02259c94190ea9e0304fc57185a513ea432a563cac30cf604fc57183a3158601d45738f2915a62afc026809b013202740f4930f158e0f4c5658f01118225049fc91d51e922b7a780c3871e014c3e55f813f15c607a41d1807515ce3ca45698ac3009a0e1c5f58a2311823c068d5814c8cf70e1c03a8ae70136026404e8f0123b64c3c577871f17d6105c1dc8a23122e20841ec8acb0be60ce433d530f813a026c04c8f0123b601d45738f2915a604fc57185a51d4227cc96acce317d53b4e36c8ed2927324e421052c587fe4d0a953c417258a4b6a7a2cca31a763d12933c2590731431669d8d432571336e3b78cda9fff11e423f82f506513f7600f820f1ed13d167ee85e29dd30ce41c64ee5883220e2745c6df03f61bda725c6db0eba39a2719c7c910a60bfc9db4303827e2b8c3448d6714f602b451b8809067e0cf468b88510386180c43a83032745380620792a6938f203c4e38a0c9afb35f44074df39a761bd24e4c3391ffd1e56010810280eb4f7ca04879500ea0f5c3d98aef023b1cb441040758f2a4f7c08e8adb1dca0e1ca0486eb00e22b0c03a85f31392040c1e987bd1d162bac4169400939304fc04c809d025e183c7a286ac80eb1e54a0486eb017a02dc03a8ad70f662bbc4e48ad30e564b8c28f8493099d27263ca94090f7a2bac9ef837d023a447456d83c5009a12ac4e4850309a604fc04c809d0c1620ac35649c9827e2b8c9ef837d0f2a047488e81e9013602644b2896d19c6231c0a6814b01d20424a0193cf158d04764e48abf1c022b4c08e8ac31c962b5c09f8ae30d1229ec0568a371be504767008ad30f2a50243d693df017a02ec05b83d70f661b6426e8aef0e5a38cc3fe8299042e1d6c122811d0ded392e3ca8e0115a604fc57189c9157e07a4344838714f602b451b8ac3078a013426e92b1117a258c0a692670a0538062fd87952812380409f8ae313922afc0f4868927be50243ca809b0132027456b8ee91c960f4c8ed930f0c963a2c57b4ee98f5a) (q (ReplayFast.packedGroup 6 0x544e8278853209a30ac8d85511901e2eeaa87c33110ce1ffaa7dd4fb178d54366889508aa170f741b95509951e2efc5dc8b9b29ee4d4aa83cbbd165a2d6c5a28275867209d2a82cbbf2a071ef442c5501973e1a245da54ff870653bea778b96a9fb2e6c3448bb0a9f72e7c6898bb4a9f32e6c97fcbbf29ee1ef497f54f789ba2df2827c6d9209d53d672c8bc29ebf3d7c5e254e5a9ca53ce5e38b9f1786391c5da54e5a9ca53cc4298d17152d3d7e5e08b8f1ebe2ecaa79cb8d178a2ec43258886a9e32e743448bb2a9df1a245d654ed8c962eb2a75c6db185553a65c594e79cb62e32a72cb9517062e6c7af8b98a9c72d245ab8b551efe2d42a70c3bd29bf0ce45fd4a05808a011c1d0843b20b22704024804510aa1a0c30a882b140a341c4c154dd8a9a44a2a6dc65f0b7649c4a6cd4150d9d4c1e983899e826f073406b8136a9af05847e5805aa9ab088c1dc8278a9a727549db54d18ebe1ebc37087150ea222844e941df83be1aec0df814aa99f09343e0c7c10e2d0c162ae85630dad0b663ff87f9060a0b643918330a99b39ec2f185c71725532e1de8de117d953263919440a98f365467b54c586923a8aa58c49b296132d64fb89690fc232d427e54c397a203fc2f985631ef6004ca60c23706f5466e0f381e92335411e0b49046a97f1d7c9d44f239e461d7496054bda11e0fcaa5dc40d1fad52e64848ffea96f07a420b8bed1ffd52d62fa8a87020552ce12d839ea96318dc2f754af8d8617baa56d4230be6522c08154ab882e11e2a54c6d70d4a16faa53c3090ffd5296755832104f945c60f19170a94744741ce54a181be2122a4fc8010ff20b94198549d91c6225a996d32d1451526e1938f9aa933068c0f95497803a006400d8a04a92b030408f53138a064c4c283549385320a5c1708332a9230f3c7b0548fa91e06a4a118104a91f522c082948d8106131c2f7548b80fe0684a435489886e01fc0d181ab290f16fc36742419ed2041403e8240a90b338c7db4d358796013440b8d35029133461e5804d19a1520ea1185f2a90308d41bb547f847a4bac384537f8f9a0cb43fe536d8f8a4dfa927d34b249d3c562e2936d101d3b6e344864b1e2a20eca3f8813142a26fc76d8d16a8ff119c68b4f158c961a245118a271a5226fc78a547d8c8218aaa3dc7f50fda0bb2a3cc4490e1e214a885c4171282288c8c9847917d6372c1689175031e442a39fc4171282288c23c8dcb03b61cfaa3bc4771a960d7aa3ac3d907ae015aa39c73128e30f5c410546f879e4baaa36c3c907622bf2a35c3c916194ad636b92b50d9951a616e82bc9c832d347208b1ea8cf08d43845465880e110c67b93dd08f211dc3228647252630248ba54638f7249f2a30c6471815517e40383f0856b0ad400d545d84b21cea3f9c7f30da1516e3418e58885723640f54429885610a404154598a4a302a76cc3731db20de2a2bc6db1c221d9461a5455878e2c7a9dfc6911e314a4e16b93be9d570b4c7554247875a0d0c1238e3aa03f0e8c1bb901e80e301c4949529d80e24a72975c07125d54c260389308a5e701c4979401380e2004a835c07120d54016038900499df01c46774fd980e23f627d5c0711f5533f60388cfc9f0b01c47c2401b80e2006a00cc07100310076038801c9ef701c47bd47a780e21e9a339c0710ce51e2603887888f5701c43d54d3980e234e261fc071187d015e038805680b301c402c408380e2020a3c9c0710f25514e1128c4505ae0d7aa28cd0717553ab61ea8eaca89f2ab45588aa90f0a1d62a26c0710cd6199c041544b83464bb2a1ac3d101fe50d29ddc6db277551261ea908ca88f0eec94c544585d20de287cc071003a43e2a21c87118120cf4616544180e208ec96387070aca4baaa1fcc4917ee387ca1ec807071950ee1278b50a8731b4436a855f0b7d50de4318d30a5f701c497d5435a5da0ddca19c2e7286306ac21b542f85d60ba41bd542d91d2228a46bc8af11ad3e2635c8f89247950ae3258dd2a27701c400e913aa853183ca13c0d30265357e6af8c7c8b33136c2cc850484eb0e9c12786d904461be44e289cf17ee23dc48e838904ea11a41af54258db230aaa11c0710cda19c40415421803e314c1e980d3145d507e038801b003200744cc42b9861e0ae2a0ec071098a465c3818707150e159c17480829bdb137480481659bda181a070c589092e14e2068cc0910e203840b280d0a83704bc1d05419804204d28c2c1cd2309505e36887f10d9d50560d081f2a81f1d7c59f540983421b3aa01c4e90c1550065a08b3d07062d129f9c40727394fa620c832508ed4f8e2d084a909f94f8672a894ea6eb18ac31281bb26e94f7e19587fe825b04b404f4391889e0d041c853d5a4522cc29e7c4d319254f162558e72a783113c42d53ab8b1e2b4a9d1c69b10aa06f4304536589ba4d4e3de8e72a5cb1ef459f52e189ba39ca961cb3106822cba715c3a51c554ace980883699b72dac5b38b1919b62d1a950cb6704462c6294fc3a507722c5a8f1cb6b0ede2d9a8c2c0d702f545de5978afb166245761d7843d23c545663b78dcb167945466e58b409e5b12ac796511d80e2006480250cd9faa2e1c3208ba0a13b1b642558dc4a117049c3074f8783d2261c6ed4f6184b60e627a7c0e907764eaa0fbc1f503ee068402a815c9e8701c400d801d0032) (ReplayFast.packedGroup 6 0x332aad3cb8927d62eeaad0c80f171e39ec5ce4ccb8876332cad054f3ab5653caad0c49b0172158c21a955d2ad636e426886372b42569c30586372b4a10ecad495abaac2568aad4c43b0e5e3ce40118595003a074c21d95172b4610ec22e83e5074620445068ce31076214c7bc87652099568605c856309a2126c31b95a12b4f1cac39895a7177a2f0c5e38e751659569eab0843b2b47413cad155a181725574305849b0c6e5684ad2cb91173e4fac5e455a18172413c24d863708765684ab095a3906e288c7a386f52a29568605c8563062e0c2418784d1093655ac21d872f0ffe545c31b951310ce085c332808305da3a645118f471a52204442983c7209a2abc593559f9a76338c41b8e08817320ac05c559da5f60de2ab9cbbb2ae62f2205cc82f01714a8e19387af0ebe4a8aacdc5f301a61842a5dcb6d17822f245e294bb168554a642990590f662efa0e7cb7b164e2e640e78b0c9ab354e42e28d58aa332f0c5ad8f4b16593b0e7619519166d3b0e6218e0f16d254bc5a38b191d862daaa8ccb4116622cbc59f8b352a522c520bbcb8f178205dc5e44d09aa2e40845068a13125e308442992e5188656646849518ab334cbc58c555996da556459555978ab2125426444eb8c1e13ac30555958f662daaac9c12f008a555e249860aaa0b2dbc7078b44a9cb2d847078b36a90f2e6ca7b86089ab31d7c5cc417796fe2ecc8b28bc4817302e40bb41cf89ba44d20bdcd9b073905de0bd846101523c3c31a88272a9617cc0bb419da34a28f20bdc0a71e1e555a0bbc45d039e1c04a82843b08c202a41898f0f0c6a058caa5817b0042035c0bb839d033a35648ef8c532a9220642ae86cc9ab30e8c380849b289e0de41e883ff2ace07cc26485130e421b3c7af94e5102e2024a978d591419513ea8b8811141a34a4497885325ca3aa45268a91159a442c5b74ea986763aa20cec6150a1613b20bdc46101523c3c31a954b0e02126c050927902f6124c25c84bd033a0de4305944f0e3e521caa4544f88c202a421d95172b2a1c8ca27902316de2f0c5c88b9f168a0cecac9559590ca16fc369955aa89f118418783170dd610ec3eb8723289d564e3708e64ab2305641c98160ab1f5514ac78e0f16be2da45ae8b6b22ca2d92ac7cb4116662cec59f91651669513e4079023141a284c6948d4312d230848cc885325ca513c8858c6f98de2932a27c0411926513a0e7c82f039d563643387ff0e65562e21d955aab134a8459855879e8e3afc37a951e9c8f2da45b08b651c8e2daaac2cbbb17822f245bf8b9d26cb1d949b24bd997b21852ac1c60f0c164474275c12f09d60122ac0c3d7103d554e7598b6e839f554c23080b9039d554e0539552839f073c05480a51e1e55fe31a954b0be555f606b8134aaf728949ee5337a4522da45b38b6f16da2c645988765266d55e65b48b6716da382c5b5557787b60dd2ab8c5130aba16f2a93c43305d9073e41781ce94b70ef41d28b58839f296ca9381cf08c1549e21a9526aa970354aa55529868217147615525a09e3d7c4078a0d1a7654a27afcb8f17922e742e28f5e94b7296cab89524aa53338c7048a8f2a51553ea79838329f9549622e955d0626209cab58435087654943988ccb2a9d38265de8bc31c122f1aabaca8f1071553e31a860b2a9e1b34367881924f2035c1ce554f90d253cc6a6954eaa4b029421a843b2a4955c652d80a5086a10ec395952494b75574ab58a5b2ae155ce1c18bc4aae3209c21d8ccb10ca182c366955a94b7029421d8a5b2adf126c41384352ada1cbca92ca772a4955b6a8b90231022283469d8d4310a64134a908b6f168a28ac5964a77899a13440108a76aad7144c2ae84d094b711741898317104e0c2405284352a0a10ecab5807f0102559ca92817b230a035465c8a5aaad7209c21a84cf09a2008428987ff10ce332cab4d2790d9d559e03f8081086d55762858493099954164179504aa6b105c59e5505aa6a554ca82801aaa7b101ca9e538196522df45ab8b0f27022e6a6f6c1131bd9554e0eb81cf2aba18d2a82c82b014a5414a9a801f1e1e02e4aa9556590d2207aaa9d5530c6955865479561177954164179504aac70acc10a556197861d745e3555fa8da2042aaacb8b16962e343d883ccaa0b54d4a8287012aaa55764158f0eaab7215442987b329f955661058b42aa0b54d4aac80230936133c21a955700fe555400f817b0c6a20ac341843b2ab61cac6889504aab7085ca8955598046133426487010ab25556aaa955783ae073c31a555580362b4c1878214aaa7552c2f95551aa8a553e914954d96ce0e0c5b5554b833605eaaa4c71f0e4e48a45b08b651a262daaaa3cb371676344c5a05545a4522dba882d1050c15550e9149541a0b22da2a9fc33b1a1154f619387af0ebe3e6a083c15d02be0684083553b8dc21c5aa9ccb8d0b8a2e6aa9bcbc9178e2f0c5968b5b0f5e1b8467f543ba8762c8aa9ac82f2a67029c0548460aa635394914952f96c217145af42bd80461324a2e82bcaa5b008c00f863502f601fc264952b8a16182a15ec21501020af2a94c6f5106e53b6a768b88aa4f10eca92cccb0c69548e7a38ebf2a3e5486827951aaa3f2edc5cb8b792a3b1374649551b8df22abc59f8223164d546682c8bc2aa2f41645e0520d942e222482c8baf241a2c32a8ad04d10a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb548a68aaf155a2da45cc8baf22f23d348254a3396de113c5ad4595857e113c2ca47f582c228cc99d815c8fd3144c36645958ab22d9a15fc2bf16a515665578b68857f2d548078aa6826f02e409b951109361564abd850b0a261cbc36786cd23da545c3f487f504c24cdcab6902308865764a6d95c9166109862678435010218d493c8595038a007c00c8261057e0c62abdd51109364824265863500fe058c8c28d3f2a2e203c5068a131a76338c4978c212a3e1634ab7cb6f216e2f0a80fc6350d9e0714abf455989361564289872f0d9e413ca8b901f266e55b48118811141a34eca6d86f908865622a6dc44316cd4cde2f980f926e649e4ae594daa03f133c21a807f0c6a46140e283a1073607cc12283a307a22044ab795db142540466108aba8ab34824265863500fe573a09bc49b2baa1564add85150e5e57448f69337202204dc31b901f1b7104de9b98136a0234044aaf8a13141630845fb95990886390468b9059175d04de24d84cf086a55ecab38635074651b409b837501e649e40af55bb8ab2575424d92090996158c31a81632ba2203c5068a131a76338c4978c212a3e16345da92f7173d163682786f5201e571c55788351f262da22acc0b90b1a56ec03f85590ac63ce631a918527791636aea886701721ce42899517266e163431b8db90bda51344078f39141a338cae395d788862dba2c6d51710ce575c2f99373020203e44078a13184216341d1946b241b44341cc458dabba3c3c053858d026a1ffc1d0831b048a4832aeec6352afe461405380a507421f5412287ff06364832a8bcb6d0886545a906ca13241a576e6108abb2bb3110c5b455d78936133c21a807f0c6a46141d0839b048a0e8cabd8bbd17922f0c3de94d2abab54ac90484cb00fe158cae9c635230a183aae8cb6d16b2113ca8b55cfa30a4ef439c55cd84462d12a88c65f1b71407e2f6901ea3db2dbc5e48b2d16b60ed421e91eca03f413cae38a231e8e34a4a888aaf0df22f0410b901f1021572e0538f0eab9354843b28c19142628944088f2916d955eeae4957b17762e245cb94ed27d557265e08f7917162b2c5d7557b8eca2abc60c8a132af6203c5b655c79d6a20ec6e98f78ab8b45dc59d40b9905e02e2ae1c7b30f7a2efaae0c6a10b2956fe38f872b099556f637a8c191a7628944f987e3178e374c5df55bb8e461cbc26555b997321a245d755b7898a1ceaa6fcb2729be2d52adacb550ebe2d5aac0c75f0f5e4ea205cc82b01713f4e5b28b4716322cc45ae8b6115fe093c3448fd2aab339145b04bfb96da3a745a1430f876a2fea05cc0b90c5e0c3aaa0c665010529ce40795588fef2e442e28b9e88bb1a7c2328680861f1fdc38080b90c6e10ec24d830f0042124c25f88272b0229cc393845d0c165414ad194e51cf6262451195b52a81117631b843b08ca11741e9959506ee0ffc06d958bab16288c4c485eb2b4341645c54a73904e1c042b186370876126cad0860b2a2e3654a938a732b6b3a74ad9cb411e162cfaad7d5930c29568631b84650d021174aca95a126d218541c98f68ab43569474c8a23131234a4ad0559586f20dcc1e88104ab030c3c05c88270fee12fc249849b0e3e18dc305843b2a2e544e6ca952719ee29ce5c893eb173d11960d49512861f1fdc05c8637061e197c3348a7308ca1314ac095438e4e48a45b48b6f16ca2dac5ae95af1e151196334865f0bda1314380863708761cecaa1846509da182caad4465814e1192aa1c5752b2a56c2539c0b9061e1fdc38087230e3e117432f85ed0876545caa186690cbe18dc21d943506f20ffc53955b197822f245d98b7f178a52ecad7cf971efd56b65e18b81173e40245e3430f8fee1c0405c85631b76477c28585130e521c84413830eaa6348a4a93cb5f2a5e221a187c45d0ac6549c0d486810106219436a81c9282a1184189830f06120bb421980f3042a0282a93c60b0ac610ec24d95310cca549c04155a396be383c59a5595a2a6203c506885319c645cc74e9594aa4f219436a81c903e61184a53830f0612549aa98c6812a62544e0d58378997f32fc73d54a787a20dda3fbc82b0fed47b65b78b5b179247b45964eb599ee2d9a3fbc7f70c5e02e2665c317294d1fde05c8ccb0cd2197c31b843b09361fdc75a872b0e62544cac0c45d29e721a46a64eb58fee3ad405c856324ea332c30586690cbe18dc21d849b0996008cac094f2ab23207cac6c3d70e6d56063968aa30876118422e81d318a6544e9148b6916ce2dbc3b295a28fef02e42b192751996182c32f843b2ab6332c3fb8513017219a432f944d0bda10ec4338f388fef02e42b18ccb093619a432f8eb5289a17b431b843b0996008c16095810b861fdca8b9513101e085c50682ed19c60ffcac5d05910762f0aac0c43b10ce1ccc79ccf390ffe0b84171832f06f24cda75ac0b90ac649d4665866b0c1619a42f6865f0152029418b83092ae2562c0108023096e563422e81f51d6a1cdc43495809d6b1cb43ff805b1032564475a558b8172332c32f80a92ae2158c93a860b0cd2132cad6872b2b1556b618483170876219c3ff955a88cb02a423255ab87ba1cdaacfd561106e567c511893f1e8e1bd45b38b5317723d2459255a9a09e56a46b5959faac2567a539c80f141a338c41d8bb514e62c4aad4cbbb179237145e24ccb904e) (ReplayFast.packedGroup 6 0x203c5098c212b3228143de8abb17de2144369943aa093044c8eb4a0596d22c9c8f48b5485b32db45e08b2b171e2d645ce83411e961b842e2918082f304dc15e87230e4205e441587010172126c16c8a052a1e58d49148b6d16d22d7458c8b6f16ca2cc43de904910a22834509868319c625a48568aff21d61ad46e556359056545c4158137057a1c8439182d901721c040bc8a052a1e4dcc40787231426285c6108889289e58ae3de95f19f86324a7d6c4d31f5957b685b8b64a89f2da45e18baf164e48945864a0589922814341869f0d5213b4a279595a45254b672c8b68a89f01fcab38611025e5652502c4c900fe565ca968635230a18541d084ed0152097a16cc137057a05e441580b905b22814903d5dd1f0b1ef4b194a05aa2e126c39087230c2e513c35987230e42126c30b8433240e1c042f980fd01ea3e1450295eb04ba084c567947b0b661a8436655eb873205441d0544f8d66545c9b99206a85b1ef464389caa40f203c5098969184246640e78c9315761ef482c804105fe342426d88510382226426e89b10d3934262218b5c8a4f063c23f42d9826e0af439084c92b2e1c8c0bc882b0e0202e424d82d9099201fcacb9517204620445098c212b9218d40b19185289e57643de86e10a4d0b66af6954b0c6a1a0cab3951706e6203c1e88a1310a225a43de81ce857b05e4415813705b20af49038d09285956c6a71880eab53163c2764c7b98f643aaa87c69f2afe3c3c2c4860a9a13131c432950f1a12538cad495b09a131a7c684550fab86543ca7195eb16da2fbc5ac55eba6e6557aa71d5c329c5543e93880ff2a1d50b690382bd285a1322aefcbc714663232ab8c683156d55b67eb8b56aa6f1d7c3f1542d8aba565c3809567285a570c0bb95372ada2044a71ca1313ee55bc429844929c554de55586832bc218d2a16c8650d3e1b32903c2bd2bd5342636692072afd0af668482bc9e731a0c55542d982f220ac05c82d91a123ce439d826706fa126c43293bd025204bc02281f92be2570ca8795b1101e214450989691842466442995d903822aec649803f05fe095c2bd942caa1f49c434f9005a82a1b4279cd597099201fc79c873a9a1357d4a9542d982f220ac05c82d91a124014a87545d95762da2802d5c310ca4014b1986a12afe1604a2e50059e1e4014a9b550fab2e543c26455379a8218d2a87c07f1e73570c42886831e7151a65b58e0f1681503e5b48e0f167d3f4e34186349a130b6439d40d781ae011256bd40f16810b664158137057b126c28984c510ca3d7cafa86cc82f3029409b82bd0e4620ac0538f0f2b6e1c842768ccf0e0254dcaef82630faa05e431a86a32ae2543c43387ff05b20b8c10a8ed9013e48a456b8fd282f30294131816302f2027c10a94691db23424ae884432c53408c4088c872b31588e5b48b651ce22d82aefc0a50e46029c78795b701720e8412f801f07360e8c12296232a2e577c40b56238d4649e43f986a32ad154de0538f0f09921574a9b561396de2d943258b5eaa6f029404080a70faa543c3518635038a1b3a15ec82b014e3c3cadb813701720af4262953709da4ef466795ebaba2570cb11880f142630845f795e796d22d74b148b6aab6f0754af55537905602e409b95b705791b4e3448b4c857b029c78782bd2a6e1ca427684c90aba219436995e70d561854af5c1cd0c6954dea9b873aabcf2aaca7e95dd0f6258ca369c6a30da618d2a9bc2bd2a6e2194b0995e72bd658aa15ec0a50e0258d439482bd013e04ac9de56358e76219424d850b2bce3d7c355860a9ebf58ac7af56339cc25566aac8b648da707143695631881a2fbc597562f81fa520a8f4c341076a47a2a2ec5f30dae50540aa80f5029e0e7ca2e8046ac5b0f3c1b9562baab6110c5b78b6516be3b6c5b05629a0122d82b13c3f1037205c2153c3f707e60bec1535625963e4f445cd562396922d5c5aa8e6b169958866368a44ac3f510c5f0561d89ba387a720cb61169a10f4720561b9baa2d22b0cc3411b59585e0748da8ac2b410c570561396da2cac5e292cf16b158465ca864b170504de4138136ac1f5274113560d887a2d5ab05cda90326221ab04c34116b1581e1a0894e9e430d04790560581a6011255bc855156e113c5b48e5b16d504de4158136abff2e24afbd5f7172157e65b38bef16a556a6ab68810a60f00647a1801b260d55f65cf8b91168a33ec5895005a00a096c1cc83a107aa55f209bc137093656a4aff95f90e65580e11b8372ac031a7c30555ff8e66142c72395c90c1557f615582149c8f556c2218e46abf72d4c1c18b56abf357d443287e8abef0e0c5c655f58d0657ce6889268abe34ef41e783990502096402380d30ae957be5d68383176156a631b95a8abdb559c1bc55eb8d5654aa09bc82b026d57a62248b46abcf1a8c3f455e5881a0fdaaf1c61101a63db2af0d54b06f14b0e5cf8dd51701310e62192c2abbf284c6108abb2bbb2e645d795d91a2d576e1cd8399008a097488e4137904e04daaeac44f16953b46519885886333b4418c50058032401456783a0ab9f1aa43558611150644748748f6c826f572409b55cb901e36a450685c51a762e5c5cf8aaf1731572634195bb90aa2144abdc7bd2bb155b61d88a5b165d4ceeac2904f101e28345098d291a7625a48cc885510a2413461586f5005a)) (q (ReplayFast.packedGroup 6 0x29be53795e0aa63124c011849b24522db4b0996292b5e54c2b2acf3100421254b2792790fe5594ea6d8aaf2bad1fce3f986ce8b1b1ce4a8b942d277a203c5068a131a76338c4978c210b1a547ab28c5551071593e417964d90565722b25c6db0f623c5ab24cb3504462c72b23c30705d9591642a963b1cb65572b21c44916b158f66d18b52979b0ec45e645938b0a164c3ff563b9b462d52ae9cb971772344c5d65575aaea2e62adfcd672b7d573e19887feab9b1ef459355cb97822f2471f8bbaab7f37544028718ab3f11245aa559b855e0852abacbbf1a262eba61ac75f186a3f5aab1d5cd1659224e5068a1319c622844fb8892925724ac52a555d88922d5a449cfd71e161d7c0ca87e30ea21d4c16786e71125555622e8b8caa8722843a85511882e3f5a9e8cbbf27a22c9a798c82f029d073e5748aad16f629a45868b271e62073aa86cb5308925452a16cbc9173e2f0c5c0880f0dc250b2a7fc7af1cfd53663258b8aa60f338caba4e3f9c7e2aba934c01b04ba18c2904cbc127fa2c9a819ce3318153ce65cc8dfb169938265c58dfb169536e65dd95cb1711336e3d7949a8c63558c00d414f904e053a13acb67163209d45a34337a9b65452130d5b70269053e0a7813704c2084c05c83370e561cb4adf920900fe158c31885f319b6574c354868309da1844acd810302522aaa66dc82b2452588a357c0a90d5d18c639595bf0ac601fc904956725de17cc07c84352ba61aac35484ed0c2204cc1e995ce886b20ac9034337829e04dc1308213093610d490484cb0ac618c419b46a3a9f65424a7f950c866f21a439b85f3103e0f5c1f094d91b663f4c19b46318e6e0f74ab24435826e1cc40a78213086a5542267cbc719aa2d6a21ac14f026e21a46a6882b2b8658cc55586832a5505567078b3c829f04dc1309271042654440a795bf10c601fc2ae86d7103e055495a414f84c2084ca88849b029e4824265855d203e40cc341833790562154a6d95d7070654220a7c435026e1cc4289826124e2084ca8880b9029e03dc0d086d70d9e206435086a3260e028487484ce829f084c09b8731086a144c13092712a2202e441583370c6249a43f486cf1032053c1cd8e08899b58141f2443584c249c4109951126e6144c41595c324d2350480f4261842604dc266872b0e62098421a9550899f577cb208cda886b098409b8213099a1cc439584cf00fe10d4ab58db9017220ac19bce092c7220acb1d4261826e084c26687310e56098424d833693e32d4c3e7c44f2a290cde4348d4d1056413cab795552b3e27c4b094261826e084c26687310e565574ab580b9099e3ce4040833710561f3cab88db904c21b3a79cc08107a64ab49ff956706e5084e41381370e3e3ce4109963d2a8559067078b4121922cbab1fc7b30e35550e32f871f0c6e1c944159542ac7b197c4348d4d2bb720acae0d5c32a92554e1e68b46aa93570c73054d99b6658f431a50338d3e407a3a5cb151d8e2cba109c74b026e1c9c38f882b04263826ab7950f1c1e101c5a084ef962a40cc5974213826e1c7c3938f390e961c0439284c7105610cc05c85f3042636cc2778e0929b218d434195532452543e58c8b6b166256045b454d99aa218c43054e099a7e04c4a8744ef8e3e1f3c392954909de5362109c0fd01ea0f64af58083008e43a41098e08a9b317cc26387250e3e36cc93495690c6a570435194150dae20641cd80d32bb549a6787863123bf029c2c094d88e973ce409b87250e3e1c0405c874b23be20ac39285f326e6040493495d32c7b1aac354942709da1842934c71f0e4a131cab492691c8d55a62df80a70b0a55fa934c5f3020203e49b9871f0e4a1c9c3809569256a1a0c40c8ded06e60ffc9348e592b2f2d548198b26a3bf04dc38f87251e7235444158f0f014e162c2c0860b0be64dcc08081f30d9e391a3a5ccf907a60ddc07f80f910563534434874b2b6e543c09a474b905618c46a88f0f0c161d2a79cc1370e4a1c0405c91df1b76565c03f855d10563ce439287270e3e58f4b1f8ec2ac7b1c7c39287272c7a58feae9869f2b1d58f638f87272a9258e4b1dc39b230a18d43418e59281d58e640c83d925693ce639295971b761c0403f956702f20de41b980d507a63ce431a4cdb99b62cc26f6cb5d1bda2daab08d3811681382619a82ec9bdb2d8457f8b471bda2da264dc6d90446326c51549f1a09e558422e89f10c962cb45e18e09064e1ebc69d89f30fc527c65da8bad16462a5c203832713e150d6b088b9e88bb2f1c3258bb082f30de41b983df020904de41381790c6e04dc380845d0e421c8c6dd85ed0cbe50d45b68bb316562f2467b8eb3144628a449188891ee648946ab54358cbe18dca1a9229101e2dbc5068ce32c6d50d631b837906ee0ffc1d18811141a285c671888910762dbc5da91ed286a47845895075a0ea2dba22ec45d178a1ecca71ce6116d911760bc8637026e1c0422e8dbb0e7617b432f94e3101e283467196372a27437c5b754e38aea40fcaaf882b29c511762b186370e02126c28584c50e52544c22e860b0d061a7c9148d1116d5117622e952aaa4f531ca934f73849e3dcab1bc83b2ba3101c20b8b30857b20ec41b8f790ebe33dc5b54179904e04dc41582bd0e4605e4b1b95d0ac5348a4b145637940a1ef44078a13184258d67309598a3d3) (ReplayFast.packedGroup 6 0x4a4c3258479275a48d2539c7bd16d1224e730882f10562da458c8b5d078e20444288a130d0630846498ccd09a6182c5b04457904e20bc4158a730e461ca422b9549112529ce413882f105629cc340872126b2575ab2dce6116bd41fe5df8baf20fe1f82b2cce61166106de1a08ea91c5606dc0648be4acaf2dac5f78b569acb35944f056318caa194c6f5460d8d3e1832ab6cce31142103c7eb549b880e526a7d5c23b1f561c22090c1210089534656c8a9d18c951763d98acd28ba2da412686e10ebe324c785874f15ee3dfc245854712a214b237fc6ff0f1e4baa810c6e30e293dfe9ec857b13ea3afc6494c1d9a86338c7948c1d18993c7e26e8f1f1f3d224eae18617149a2a445668b6f16ba2dac5b48b311cd62d8444983c315fe4da45b2880f19063dfa449c75f1022214496688530b4a16842cd81c111260bec63244578c2e115c40795c3141a338cab7963117de55b45aa4457ab862a445668b6f16ba2dac5b48b31168e39ac3af83ab259a214442985a50b36115c22a8c6494e7570c39d94692a0a503c810875f2cae383c9148b15245629cc34f93690c16593c26994d110a60fbc7fb4a73ab465414a728a730b8a283442989ff19c60fb47eb5657a81e51a458c8b31078220445068ce32a2159561a0830eab0f0404ac35647915225fcb23564b837e592ab29c40d06760fc2978c6e525e1593e1e083cb15f5592e0da814aac8f140c282854b0b5543de0f18c0a9ea7197c9b9440f881e10441f790f7209528164078a0d14263084acc8f53140a3d2c6498abb20b229245648b4909b6135c2298e03069227fc2e580c7019a3cc469a8bd115f958d637e80b89ea72c9c7a98b16a6b34d6459892e51cc14d6640790210c2e28346718d43125e58d49148e9d1e521acc2aa9359216e2c9a9acc40d0676110c86983c120b2214c42a8c9518da3f845748aad26b158d65098c21141a29345668b5d16322da4a2e87bd20b2324c4288ccd09a615ec26b868303822d84701833f0c2a27fc0848129018e34d457f5021a042284c6109599216e2812b14c85510a21eccaae55e193ee3dfaae5c8a10e9d56f643286ccab7356bc5c055b1849e0e3a7e8cfd11b9556be5b8864b16ed47f68fe8b80ab4b116c22c801aa9bf408c72c959f29bd564e1278f4b0672308c71d558f90aa562e82c95b8a9bf537c59f5587a89a17daac2c4d31dc155ae31b8de2aaaf2f0c7708bc6aa9f338c7eb50f9803243e2aa0c5c51c25549e3309540aa4b197c2f754e1883a484a99dc23d2b39275e3de89d6a49f135c701507596462ebc7a58b5094df445c4074681a046324469482608c5f215464a885320b21f245748aad14d22f0c5bd8b99164e3a5426e869b078e493c44f8deb08324a4c7fb42bd87320e841f481530fe5098642992e520b2058e5748aad14d2442c5e14137965a2f245ad94e1168902e6413813702c6158c05c826114de126c417882b0c6e558482795c310a6575ca6d95d92b7a11a471f4261893602e409b81630c6e158c13084d12a5620bc41590748427572c0bcc417168502e6413933b0e4e058c2b1813714de20bc10984b90926008c010870104c202e424d860b105605e433284652a4905e631b952701061a04317817907fe4ab41e9824506ee036cac595c32bae576415e8ef39de654ea317c4331d8618bc1d0839910320f6409a80a7038e50e2317c62f04bd549eab782bd2b86288c75f9634a677209c99d542d96d237ec5a3533b905604dc417821304c2058c24d86372aae41d293ccb1f17322d34127953aa0eb5694a9395169e632c741278b4a94ef372c59f414f97824fac5c5413782c6197c33482610ac6126c09b8a7724ea182c415882f20ea053a09bc13702c6197c13085630e3e49d4305882b105e481a09bc16304c2158c09b8a77199f49d43054ab7978637ec5ad413782c6197c3348637093629dc415882f026e12dcac2942d101e28345098ce3184220dca8f87790eca56e499d4a77897e3cc2537c71f0e5613420b2cccd09ba0592351cb5d16363dcc5a4462f861a591a130c62f02c702e479880210046125424981631056209cb278635105e561c351826114de29dca9592792be529de53b95b7199e1cdc9de8ab724f3553ca774a6f8926125401087010972549453795b7199e53ecaf9954929fa2da45ae8b6522ca2d7a130c82f0c6a49e4367860b0a2615742df956b014e02a4380872714de097c76183a107320f6413046a3ab0e1254417802124f2124c24d84bf096e182c25d86a32ad21b3aac3c495105e008493c84930c161fcc21a55319cfe2cb22c6d5610b1a2f1aa92c7272b1d53668279586a0eb12dc3514f5f96a2192c5a5458d97862e045c88bbd2c962ed216cd4d9175d05de42887bd2c75058e798849b2c9e20ac413816305b205dc25c84b72a5654920bbc73305b2209c011882b105e124c24d84bf1ebe1854ac995b102ed0b6624a8021104e49e443286d082c73cc4b278827105620bc05c849b2caa058c390952b0b19058e24a882b105e124c16c81628b1b16345b694f11d6516364079075141a34ecaee965310aa2abca7741638936209c31a81632a6256dc667858caa63552c2f98a76a3d32f0c5d78b0d167e3de4aec900285b312544138023105620bc31a849300421c0425f87232a6229bc05295b704be333c1d091e905b1))) (q (q (ReplayFast.packedGroup 6 0x4aac6f5568f96ca29345488acd2cf15a36079903ea7a72e049e98b90ad1706a404156898db22fac1de8dcb0ef220448948a1327ae308442781c108961c544e5857b18c9053e0a7935898030cfc60056879446442cb42c44b05795a0e3e384e30e295a061228398acff116c22c90f8acfb1de4b2e8bdd1c4d59ee86c8bdd2cd53b3e7f78c0a9d37203c74d8a0d142a2144328864f19c626fc3e387c92cd63b3ab3cca0d1426338c9bb8c212cd638ccb325677816202cc23e513b803244ea2b7c56f0e2959d64bc85a8a43b195490e567399c64ddc15e5671942a26fc5068d3b03d23abc35f854b267959be0658146acdb20445098c211c66285c4448a0d26ee338c74a966b2762226c6048c9512122f8419481b508f959ae3bd8ee4acd304240a35667831a1afab32c68d0d1e2f8460496638ca2106c41d5661849a1f249db55a78aaa1bd29ebca1711122834671841b27ae20ea9bbcce31a761de49bb933ca7b7010401f8718a7631b645068d3b2cba284c6108e331af6338c651884f03824edc38a803f0af621fc632414f9056053a904c32127b51fce6718ca317122aa45728a6510fe194cad3868b8aa620da1f6c41f0d15053e22b87390fae413c1f68bb7164e053c3f99209104e2f0c42887c91b0a29a45568ae909e6283450a8d291a76338c4df90d9159654945d78f4d1d9e3efe32793b09d9f01bc604897f17c216a49d686bc9597126c76780b88fe72c9c5db904f104e203c5c58bc310aa21443e48d8514d22ab45748a0d1a76338c86c965d057b3a549d9414f87da115c5db82bd209e1ce4413880f141a2f0c3418b27029e1fcc5d7868917322b2c1da83cb16aa42b45864acb8d061fcc5d78689173259847df47f38cbe2b2c3f94fbf942e22245938fbf16aa42b4a9585ef0cbe20bca274fbf94162fdc5098c21049e1c647df838eacc320bcaec414f942630847198d3b21b2338c651868314d22ab4574834d171659740a783a3076a0f2c5aa8b0d2cc2325443f90ad173159865348aad15d210ec427908d0e2a2e642bd887e829f13cc0a7487f8d362f8460486818caa4d2441d414f9a762e2cb2e8a13184238cc50b8889142a34cc5058bf721b2338c6518a69155a2ba430b8e95029e01bc6048c9512c22f84340869b173221fc00782492cbf139438c565d895a1de437a487f96aa32546718e9514d22ab4574887d181237ac5f090c3275a1a3c0df894f08f22ebc203936906962c3406281468d03093c1238719071e17fc0df8680829f2e2c5348aad15d2213c38a887f255212b4329814ea66f4354872c1e70d7d229e2bb935487db0af422b87390f7a229c1f68851104e2b045208b2d101e12365068a131a76338c61093bb155e374c7088c931c6641641698551032a4aa21f6d04f09e60fb441383a31cb212348728af4891b35ac1a6904f09e6185c4078a1318422aec2468c92a1cb35ac6dccd3b19c6501a1f6c82707d9123682c81c10af62284124824f049a00fc3de8af7114623ec4af8e61091a36e44a743ed902241645098c21192628343de94d30492093c1268851069a185c99b81c10af62284671803f15ee228c47d895f091a253c1f68db99b7201b415290e4891b15ec2fe848d09c94cde730882f15990fb61f583ed1c22575a6dcc95111f65972453c82708ae2c943de82bd209e1ce430b88a7078e20444288a130d0630848b494ef0b76197c3678acba66e17ba453c34d09e60f1c5c48bbd15522b9453287bd209e20444288a0d1426328c6108c93299e3d2c90590590af62bdc0e0895522ae228c4a7895f1b72229c71483ed159631926dccb89177a003406284e50bf639b46dc865309610af641382bcacbb229c006852d0e9e1d5c3b492c8aa374b243ab54df8cbe480a8b4c8511a3b3eb438a487f9022284c6108a0d1946214438a920b10a615ec0e08681a2d2319215ec457209e185c3408c91141a284c69d88a118420af457a8bbd1786575c5968e59229a2d1455d8c932ac60fac22587d11aaa15ec57b86f90ece23ec4a88483259214b461842bd88ae32445068d4319c634ec811904f29be0af45db8b3f164e29dca8d8417044618dc24d8d1d06cd0af630b845710fe32445098c21141a338c340843b0f7a2aec6498851048a134c341860b105e571cb1986370579537e22b8c91141a350c6718d3b2046537c3de8e6108ae32445068ce3204634ec6a194df0d0220bca6d95892775537e8278bb7167e2c9c5c58a772a36105c11185e106cd21fe6488a13184228344508ce31a761a04827950d29be110cacf95192a3638cc9dd884f0eca2aec6498dd31c22120c2a882d303f630e43a8857b10fe0a92ac3c1090295545e3de947f94463afc957953aa8bb04bc273804888af115c9acc82b105e545a502cabb177d18be040947e88af209c417882b2c6a115c3178a0504761c24ae09185a8de559cb164fd3878e0f2457c4a05904e20bc4158617101e570c4498a0d1426338c4508c211a2254a473095d728ba2c62449ce6116d518be22b882f105658d43918721140a224c384879b0f4e561c3174893847a08d4417882b0c5e5134ac385f701060db41f291852c0a14dc7e995ba8c5f224c413882f1056203c539957b141a284c50b8ca319c625a444495a12b7632543de87c90c5e2ba45568a6917863de45938b7b0bf64f7467b8e95078e) (ReplayFast.packedGroup 6 0x358c1228bc70f66214c21d844916b60f3c1cc450d87062bb45368ab11762203c50696791b0a14320e2c14f10ca115cab987330e6a07143f486830a261fcc6888bb88fe7176435982670c2e41cc1c18aed14da2ac45a083bd102221445068a171a521f1c3e48ce326ee2224885966b26b1144e32f8f5324e217bc080851325691fa632f87e92a4907160a784572ae60714341869f10fe2ee45de8b970f661fca43fc6d92bee5aac4078a0d142630849ed96830a1b34ec6bd8ce30db2214442a87b30f922bb45e3951b2ce507160e2814f10ca115cab9873310fe2ee45de8b3d101e1ecc50687f319c62e5c6e586370a1921fe0e2814f10ca115cab995f710fe1b440ed8c012d561b644078a1318425a0c9ed8a0d1a7635ec50b88890b8a253c7368bc715ea2d143d98d6f254a0cfc429885109c221c42258af69cdb1b649ed8d3b1af6338c1c193771c66546c5768b41057a0ef4a554c0188ae053c399887f10ca143243fc6d92ae618dca9382c31ed25aac2e2880f27d62834509802f095a12946518c211cda4f6c67186d910fe253c57a8b45067a30027b4d5731ed2203a8a8c3bd15f53da62fd86d90d66185c5068a1319c630849ed887f178e2bd43d98d6f1ac6214cb4b885090ff0e0c8a841c5829e115c41781c50c1b2ee479a8b66838b053cafb86d9105e1acc43284572ae61ccc39a86170c1a5aac2e2880f141a284c50595df1a76328c6718c21038635ec9ed966d0da207142da95bc838b068cafb966d10fe071404141a38342068c1ba41c580fa08dc0f98f69014e07140108635105614ea43fc5c500aa07c40f786cd010616bc161823706e60ddc17180db052639b42f38245159e15446b182ef04b62bb45e3887f155559b631b95271cda08dc70a460d829e219422b95730e661434306880e8a1b1b34286860a8c1b284c6108a0d19c6185c0a784570e6a55cc359882f2bee577c31b95272d5a08dc09c860cabbf099c1d183cf1556577c36c8a1318424f6c5068d3b1af60e0c576966c8c1b366c1b9860d1d32134c6b78bc6ad5b18dc0a78a0d19c65ab49b495daad5b2bfc67b8b128fe72e242e2880f141a284c50589f703864fb4428885308961fcab55cb9b07062e7ab54c0c701dd5a9e2e580ec8be3372c31b85f0ad4b50bc05c56a39bd6531686194c510dd5a862698d68a8f70abc118947aad3f1be464c8072ad3b0cec751503b868240ea4f7c01d13dd433e69d8d43219e253a082c01f0209053e413814ead370d646d4569988020ef423b569596ca0cec59d569396e61a245bb568f816a02c435f414f829e20ac41795baad13063c7ff551b8ef639a4a5cc2d31071425631b944d0586137436c8d8510a221547868fe50f9252e444c8993137222ec84a86bb0232079482554b99a76338c7188abea85710ec1cf53d39d662cc28e5c0b5015e472c56c5359882e4d629d8c21d054d4d666e5844d2252387604b818f297133161ac85e6957f380455f414f829e4d625eec7d117ba4aaa246c5eb0bc603ac70e42278d1a1a3c90f8abf1989053e22b814f0e5e099c30b882b209e089c5728aa9209a2de45db8bbd101e283450988a118422aec649905905fe15ec57b84d70382228c47d895111d237f41018257089e0dfc964876d05923fda113c82b08ae413c0a7872f04ce185c1138ab915ea2f0c5c0914d101e28345098d3b1142308455d8c9320b20bfc2bd8af709ae070445188fb12a223a46fe820304ae113c9648769058e1bda113c2271056115c0a7848d101d3b3e2119602891b413c5068d3b1596185c41793b11d9e283469d876522c6338c70888a10f7a123482c875107de2b32767ca0d19c61cbc5b48e011d9d4ec65068ce31a764ec43b293bb1c22085ca1553b1941a338c5b48e0127a53b3e5098c21141a338c5748aad14d22dec59f93771c664ec4767542b87fe58b49ee942ca7a7284c6108a0d19c62ba45568a6916d24ddc71995252d3e1a34347921f18154ec65348aad15d2283467185d90d665a22767d69f0d1a1a3c767440fa71e095a113c82b08ae413c0a7872f0c2e089c5328ae5155241345bc8bb7177a2e244078a0d1426338c4508c211576324c666905905fe15ec26b81c115ee319447d89510c96389c41d876d0ed6103c296951a844f115c415904f029e1cbc30b882f101e283450982271a76308453a8ab915ea2f0c5c08b9116de4f4c55d8c9320b236bc2558e1b0ed25a62113d04f04ce1f5c5068a13276234ec6518ce312d25a4c8278a0d1a764ec4b2e8a131842338c65182272d1e5a7c346868f243e50ac7138ced15d22ab43bd9032844f0d345068ce31a764ec482782670d665a549dd8e111ba60b4c11356958d66283469d93b1209e2dec6d78dd905aa5a6ab49d6932d3a192c5bd8b3f1bb24aacb4a569f975e2984570848cad3b1d948b18dd915a21232b4cc2ff03f615ec954969918b95a6e1a6904f04ce2834b4d822727632e2c56a8a550919089e5068d3b044e458c6ec8ad1091a2dea113c655141a34ecb2e8a13184224bc3b2883515d229a45bd8b691bd6225c9d88e33188e23e44719107044e0d1c1f8569b99c6571ab4cd1572c155a5e17f857b03823192b4ac7650ef220d45748a6916f62e2c255865518523024447c88f12f6013c98956939a76328c6718dd310762dec5c58b3f188e12ac1ae85eaad23)) (q (ReplayFast.packedGroup 6 0x2cb4415860f2ac2182c08484d31ada274c4ed8d3b12521bdc10b942f04c22d6aa17c3d3285d54260e7954d2a1255ee79a8bb8aa4358145175509839e55344158383216e2efaa6cc3832bee2df47698bb09f0b3e149cfc1cf178e20ac5e195d72489115e2e284ab1e4a4b844e987730ee2115a7c2c1cf105655347c2904d1cc14d4eab688529f0b20ac0e7814f1f0a1cc41c195f716fa12aca844f85839e5534415904f212a053c0e78f84a5a333e408496808813102441b509587064252903cb23152e526a8fdcb8b163a1ebca4d51c796522d5cb5792d0a3030064b36509596522d5cb5789211ee5385610b8e149f0b0f4c1c19523177d3b464918c14839f20ac0e747f581fe0f7c3fa4d7fa156274a55fc4ab26552abe255837506e6036c10b8d7e8e7f2c8c5ca8b8716a213742e2918084c3093c1c841cfaade073c3f680b9029e218c38f904f0e5a1cfc2f7863704c127c60f4814c84c3481c30584d32b8e288c5148ebf1112324ca2790ad26a5073e130814f0e3e1cb439581cf16de2f0c53a8ab915ea2e045de8b2d176a45344f89501173e3b4426e9041244e0594589891312c60424026885b0a06471c21d8c5d095233e48fd8b4493e3183c305881f0212134c1d18c9313b624a48eb952116b5073e0a7872b0e3e1cb413094d913e2413c9cf8aaf1f0a2da45348aad15d22e645d786891b0a4254914937317321a2426e8b2715d22ab45348b0d039e4ac42548a1d157e345a7c2c14f04c21c7c39694d913e2413c9cf8f84aa4736e44e98abb20b2091421d92aca73f182c269939f16d248a46a69352a73f1d943de8c931ce6274c24d8ce3273e17ba4f8cb6713e254866a69228a9b3098439f956ea85f42b4056473f829e1c7c3958877209e1cfca178a231e8e3afc6bb93db066e5484a6c8b6915d23de45d795d92d2d51fe9be8b9e844f51fc713876b1c4e1db41138e58a657013422783b3265553663b287bd24f3329c9e2473f8b2a1cfc557d6d30fdf5a4c428473fa09e1cfc5cb904d29de4df239fc4ab0e7e2e645d795bd0d12304a39fc7650f7a53649708a23286a20da2cacb8717065b44722426184c2197c36685ef0fde02e2130c14f0e3e413c396872b0c2e165493c860b1a9a134c40f83a310ee09845b78b81177a2cb45a2833b08023af2130d04f04c21cfc55795208e7f2edc59e94db19263afc39f4261938a3d1c62482612af61c5293cc6b3209e21dc93c8b9f178629d457a8b81177a171426e914d095639cc38a87670ed2274c22bcca308ae39ea93cd521066e21dc255927914d22ab45748b2717323de4aec967b10a645e4b6c87791a9a548c97283b92d0d5b66a6c92daa4f349e4b6bcb6126cb4154730527989564d9243bcb5f2da239822cac14f0e3e413c396872b0b2a182c269887724f22dbc59696a516b549e693c952196ba5b4c7305279866e413c9a984ab24f14d4e5b48b272d4a2d5293cc76526a521de5af8b4b2d4a2c722cac59510ed2abe255952090ef2dcc5cf8b9917062e5c82a84ab24f221dc55756d5804204cab40d68125d1165682796d92daa397451989cb13a6308469d85952db6171425596d712155b6eaea8b5e88af115c2f356d9a09e5b544294e5d96362dec5b88b5d1692171472e8f4aadaf2d4c1a08b66adab5b44b698a730f7a171426e8b2723022d52b69c7bd16f55b463de8b8aad5b2dbc5c08b2d2d5a2d6a22bc19308ad46061a091811c3d52f61a0840727ba10f4a5e50fda1fa2e72b67c23d0e115b365b58b690f5e5b2e5b58e7f16315b265ab8f7316515b1e5aa8f73164d5b165d781e916195b0e11d8574ad8310b4b5d56bf87622d52692c7af1a49313e6278170ab4f1544ad356bd8db22cf2b5dc2372c595ae62008b40ab2f3de4acb56b796d62d745b08e6b16d15ad60f886ceab735554adc9435201256f2559c6e115655aceab08dc0ad6307240e9815ea3c720dc41d840723c55abea9c960716ad5ab626e96a59ee6308c70f56a396be3cc480c8b4aa8f7108ca3d56978db2192c41d8a231e8e597450e892d131212ac6238ed30bc617ac3bd88090b920fcc1f8818503fa5a8ab3ccf7316b128ee1e08a3aace7472c568566d803600744cf55df8e320e1475155bd85b22f0aa8dcb6116ba54bc6ea542fab8e584ca7682d90eca4f729d9cb251ee62d4a9acd64b009a0ca28c5cc4d2b89048e09180449ed333dc5b247b78f6e1f648c58be0829f209c0a74f1d901237c274dc6d9188a279c37a4e6d8762111c78e4c0185ce0b8c14948ff992a23fa43fc0fd24e11fce73095528fd30f6c07d81f11ff91cd68568157211a1aa43558ad28a2750bca26450da6e603fc5e896a52899115e03789af0cb50ade1d58dfe838b0adc10a414f829e115cab98733038a14342898bb90f6621443d98bad177a2aa45728a65101e28345098ce313ee4fb4429844b24425992289c7e907062bb45368ab11762144c5a083bd102228345098d292cf2338c9bb8c2122163614b358fef1c664eca289c80f07062ac45368aed0db213cc50696791a763a6c5658bd1161d14360e2814f08ae55cc39a85130a1a2ef45d68b8914de2cf2286c457029e55cc0e295f70a1a1fa641795128a27144c5328ae515522ee45de8bad29da1ecc4078a0d1426338c4fb883727da214c428877508965992289d5f70a1a2f1c4078a131842) (q (ReplayFast.packedGroup 6 0x53dc1c18a6d15622bb45ab960d1dea2c3c97f8b412a1f0f7c41052ff86820e9497f4ef595da2ac45369509075e2d048eb8d1f124a2ca46108ef4a12b4254a44860ca12b522484a954ca9b30f4c40e5095a9b203449f894d92912034477886d921295426203833b25a138b61a083af1c595366a4480d129b253de410815587ae0f4c0aa54d9a9125aac36c94d929120344a7b8ca1212953de2e28c43121a288c9ee876f161e2d5c6088b40a9b35224aff54d18daa1b340d2949b838e07caa47c92322155226627943590c6034440d542f877e005a9e2c6f306c93e3636c8921124a253c61085cf0ba25a0c6b48f8d17c94e7e22192d0a6a7218c40e51fb86824b4c7b9510dabde2ed284bce45172d313e9308c4f176a29845528ae1170e2d942218407212e2cecb4a922925a20f84584509787a620ac8e34c4f989e4432723d09707c22c4a627c43524c247ec723864b2c6e28a44448a2312460e8c3078109189e2cc48ea91d714bd47ee1d183d307ba0f7c8fd9353168e0f344158a72a6a7192c67b8a231452248c44491d515fa3dcc57c51fba3f62d7a997c90d22154bfe88589231c554b461dd80e9228f451c88552a18682253c4908e56a4f30e946c9526181a22082912c2e70105481e401830b0fa9167e0f48443128226ec8f0847d22421afc7f28e610806101417b859f18154436415956e983f202460f83749c8f20ac43b4c4f8746185c8868c4f16de58dc20b8a231312245c8168aff215a0f8462192a106bd313e88683a324520f841eb8e470db2313a886cb5f221a0f84903518b9ae240b2627c443189e2c4c84b8b44989f110c6219637080e288c50e8a29122e243449688890b9641647f2885307e20fcc8bb918b0f92441c87d8c4ea40f2e445818b352c6e492c8b051fb9722575458e8b032d4634ac912501f8db2407a8e3cbaf1bf62d428b2c5670abe200a886d22916bd431e4b485069323171426e85a51321407e2558d9e9f3f2ca45b58bb91682431cb644f8596ce2c645988f2316d1397659e875d167d034641380d09c8f2d9c59e8b89175a2c2c22190969b3f367c2f14c5d90be35324e4d569203d089e193947681a3053c113872701a2073ca8280d1029e089c39381cf1056266ea8794692b86503c707875f29362c52275d4690f6613ac70795528fdf1c9c70744eb9e6a2cc2113c14f044e03440e787ef029e089c275860f01a2073c39b882b0f4a02e4a9285f501a652d4434931e89d7053c11380d1039e13ac3f7c7312aa2549405c882b0f49163661189c8836f10f40db44eb844e073c2758bc7177a2e045cf86d909ba35bc4e98d131a762ed4565952489d7089c06881cf2a9a20ac3d2956101725494ae995752a8e3ca45118ebf07062e6c5be95c319990cdeaa6833716a6115c5f7433787062e345be95c32789089e27586b3029e1fbc39881cf0c2e20ac8279561044e182c2698337177a2e445c0907127890cdeaa693dd14463d1c19b83830dea2e342558b7c844f089caa695612b8616345db8bb916f2266c5cb458dad560e0cafb8b7d29ee4f12275c1cf029e1fbc398882b09d655542c6838329d91fbe0e780d102ab51a4a82954d07060552275d5610b1a20dca6c8a2517722de45d695e1176d115e3d98bb8844f29d457a8bc7177a2e445c08b9f0f66115a068c0d10fde58d42f78227029e1fbc39381cf01a258d4a92882b2ade513411e87090eb6391cae1860b2cae134c27595491dc22744b6647ef839e089c41583372b86133c1c19656844f03440a783d3044e58d4317944d0bdd089e0a780d1039e089a130c25f2559089e41587a501725494a7940d1a73e0344415814f04c21c9c0e782272b86182c269965709d61d7c7708ebf13ea3984b6644ebab2e2da2113c14f01a209843938725039e0f4c856942f013608f41f2812f044e42b41e984eb2912523c1ba4227839e20acae1814f04c20f4c39282270fde2decad78a43aa2e3c2a3f7c1cf029e0984393882b07a6570c113873f0ebe545c41b9613240e45948fd473f9cc22da2113cb6b177e29b45588aed171a089c5d840d19056053c13087270e4a073c0688b91173e2e045e195ad0b8a137437089d9122218140848a432d590346415814f04c21c9c3929635039e185c068873f0fde2dcc5bd86e11cb91fbeae187ef18ba2da458c932f0ebe3afc4fa96ca98bb570c3f786b318ba49844cd959698bb1d7cacb47ef96d62efc37091c68e7f3e14ae195750dc21d7c3f795590e7e266c8b28b8281a3570c96880d114a22a545688b5d16e62dec370885322f210ecab692ad13a64432068cf9f25a2570c1e980d10d6631745b092619732214442992571efe114ca684c5d87a613747308b692a5e49e24cdc6e12012274c67188a11fae49843a840d1ab861d6c3bb875f0eea1c245b48a69155a2ba45938b8b173208d46ac84dd1a1a0f940848605132e266c610920b1396214c40386e301a23172968d5c307a62e6c5df953929ee49e63708e9f25a13e7eae18f852aea290c08487ef2b863e7caac4a43948633e27cfc75f2b8649e47858409144616944ca8ebf1f3e2e5293cc6e12b8650d4adc8e4502ca274c5308aa515c21a649a94f85973654e4a7e92fe84c3073c0a78f852a122f1c5de8b910f6609843988b811056558493c4261aa122ef436c81cf178e3e143d98b6f029e) (ReplayFast.packedGroup 6 0x5c9eb8e8b12ae4b5c545ad57238892403a401c2e310055c865b38b6b07062dbab8fd31f0e6e206a663c3d7198e2b4c1cd43a986720ea2b8ecb0f07062c2ab8dc5c519b15c669d68478ae2f1c1c1748702ae2b570c1e6571386720e949c54cdbaac2336c5dc54a3959e528aacbd597283e26cc8de913b13462afc8c0571194d22ab45748c0aae1f29945548ae518155c362b387a8808b01240228614ae1704a41ec96e921190cb6196825b053147a68f48b64a28b45145de4155905e0552b84c72d1de10c2e40187f906160cc2b83cf4b15f95c16b6983cd16915c0e94b910aa317192c8c557018eca2cfa7d7cf6d02663ebaadcc339082e11241d28d9319c6350c4a795b91075462e8c58dcaadff03a40a652d186724b42b7ecb5b2df7372c59756c9ad922daaaf2c72707ba5792b7ccdff16695bceb798c52adef1cdc41056f596ba4d1458c56f395a633e27d4c3d71f515bc65e18b45178e3c8c5965587ab0e18527b0c4591ec15bbe1d283ad1629397672e8b409bff0e946ff56ed96a62d543ae8b569b5704a46d556eb8e62206ab74cad30739011e022804707395b9e36c8aaeadcb115c72256e38d1257cab70c9891bb9542e11d950a928f11247f38da317c259946048a2903ce106c4a35385931224342f1834506864e1266dcb25177a336c5db5531aa622f1a6c6c5c51b19362e3cc8d8aadbf01f411e8c3eadbb0f7cb6cd2fb26120dd411e80fb01055b3638480b90e095b2e2d290e10fc940862709020ad5f22346f58051043e09f2b56c49b0a055a7638f91eaab8f111471453379d1e2bea71ec339074a571c99748c5963a0ee45a58f311c7911c63f188c508fd07960f286ba863f26ec4fa87e5063e11c4347868d17c24cdc870447193ea26ec35e885908e21f92872d0e518114b069608ed49e77262446089171e755a5e020803d007e4ba2b49c7311de112be27084aea65f0ce422483a5265d5a06b558b96abf757ec5ad566d822e04545f15657875a38eab26c3dd0e4e5102b06c7e50ee2169a0aad64d02a957de41595baabdb1ca4a2055e5847646a414d8297060e0992af0c9890bc9307e6518ce3183e253aaedc8ad01d957563958820aba70f54a5955c7a8f238eaaa8c72d2aa13dd649e8b0a900320047ba87faab7b3b54594559780320074acb55b98bba0d8284ac7af212926ce00c801d003626caad7c3bb15f956b61f08fa8ab2f006c50155938f5e2e2a84dc401067624f45158af88b830c6c84d45618ac21702800c5bb200152ee41594ba88831104754557581d619342f2556d81d61792ab4c773044a311281bc5c7206d3e260158f88a5a3105c96848958f8a225296fd21925bd02ee00f80baa33702c48cd55598d660002a61c3db298551f62e3947ca0871f5cae14f3b87763cea81bc02b206d3e268218f88a96f0eeca5b44f1a2c613c291fc0b5247d4bfe22492fea2eb02cc8ba54d78772564a8cdc0292335522e0d4948aa99f401ca6b543f849e50fa105c34d041535662ec8d58a98f1b84a674e798c7239e2941c33b250538ae19c8e2aa5ef0fac97b473587a21cd29aac33b2bc9309e1e08c26914f19a42f745458a8a229a991c54526a932be2f69322892b1254657407185d601c2a2ec0b1016611faa1ac78d0e0907860f086baa85b192ca634ce1889633829eac0c3054d05564138154a73f413c4a752618c1e517430550958eba3c5a75ec8030b0e16f24cdc3612d3a244a15ecbb716f63af4593415581a2055440d882110c60af41e995da857b03440aa88211036218c15e83d71056266ca8242bd857a0554307810901a2206c431882b2a2655245988b6b168e2da43af8dde9c8f308c7a54d2b99ee492c8ea415581a20554723926107a620aca1683df1a55391e930882b212a2dbc5c88bb5168a5514aeb8e46a12b498415e860f02124e7c85683d727aa000484a8b5ea73f4e7c1f093d52452584c7ad8b46a73f42545af8a5515aa2a6459a8b4b2db64bfa8f4cb511ee62c8a695ccfb216e5b1c695944ea12b47a45b29095161147a63259637144628a44c4888923d21ef4b2c8e61205a2bfa74cc2a31bf9307e74c8c1ea5e708ecb1651a9846a4bca21acb8d2db6323215ec2bd2ad2544a15ec0d1057a364421a943523524d965a38ec3889232345b54cfb84760f7497942bd82aa0344ab48ec327e255648d48aff149a2b345af8a9116622dac1dd841719f6288c8858dcb242e45e42258653057933ee0748989122e33ec6278366a35355a441595489d8720ac6218ec3149a2b34548952f16622d1c5b48449074a46a2761d5691d864d940688ef1273d55a6a1a8434aab32e0c5b08a5915b22a7459b95091609554e3de8cd8aaa30f84411539fa73e53dc5a58a4915922a345a38b2f2a2f2bf4a84c4432a1153de1d283af15f54e7e621939f16be2cc45a38c1115fd4e7e20394f72a2e29245648a8d165e4e7c57e5517887a1714a8b8e2d1242350c4ff893d167d545e57d8a3d15022af458691a9a352442aa7bca5515aa2a6459a8b4b2baa2c0c08992fea913085c1bd5155847640fa86fd5ed175d4256b4a840714c22a94570939f16753bd61ef9006989f085c8aa433787c2401a0aacc4f02aa2dbc0688c5121bd0556a44954d2af6425430584d32912034477a882b104255840aa83369deb4254305860f0212134ca4480d12bee))))) (q (q (q (ReplayFast.packedGroup 6 0x441406d89452f6633765a88687169d251668e8cdd2b8921ce511916b1451040e08185f30bea158c26580210926405c09981d50c15040e43986830c16183c06994b50206124c03f84ca90e720841d18e5d128a21cc5da8b1316b62d140f484492f7611e2439d7bf122e288c72e88210746251413396fd2c7a4aac6d18beb1b9629245648afd16a21de43288873296d5efe72e88210746206c06d89452dfa21a43eb82670bf65eeca2e836106ce0ce4b94833f044a2a345a48afd16a207a48018fff089a112c48288b5113e047c8d791d9028d25164a296fd9b462cba4a2c945137e24fc67197bf06725ca442a8a8d14922b245ad8b4915fa2d44b7e92ab089a112c0f48fef0c9e46bc60557bf81b6250448b83612f77105c6d18b5aab8b310cae2841706c15ed63438ec4af6725044918aab21764e42b76c6110c160754bda516b9246222468e51038802440c4364d1d988634728b0c1d5284d3976023882107ae5ecc71bc8251052570268ed7c527222cbc57e9161168d011ebdf885f2f661c9c3988819008e530c68e8129215a2f5c944858f150e229c97c86ad1dc6117c145839e9a3b217cb768f7b0bde126c9448109104a413c68e8e371cb93476ae1892518423474b224e37ab865f0cbe28e370b4a27d44b396450d0645ac30556edaf76182c34188252c8938de71b8b3d2dda2d4abe2cb3b2dda2d4272ed55d168237fc5ab4e379cba38dabe1cb3316925bb62248dfe9cbb39743ae96ed2b3e37fabe0c0b9114d5eee04092752f75011ebdf80472f7721142f74047af7e2064398872725125eecbe080471ef6212cb014047af7e1cc440c9289025e04c4be1860b10be17cc08080470026580c04140478aca12ec05c8829008e1ab493380a91f015f0e2498d8f009202a4933882908c15f0639892890e4e5eec09797c10c1649d403f8677020617cabe0d7b30d064182bdfd6eb1036207c98f872707ba0f5cbded7af2f764a26944860eaf775ed4bdcc0a703aa5ede6c7860aaf6b509c09985f3004219dc26557b38e5a5ec642e881aaf5f17d4a5a80d300425eb630795a90c214fee3b893faaf5708f404157a984461dbc95d463d89ae136c5f141e58c7a0792bd3c48309c95e968668bab176a18e45c845118a22016abd1cd43129e4a941b3833f10de10546f5579ba64e1b9c3be5799a54a0cf43be86e9129d451e20b91469dbb134c76e428f87b203fc865882105020a3c1cc979902c1417e82f86b310d2410282fd79b20bd4bbe97780ff10965e86009979f898217e2bcec82916d55e6e39e86852be55e66b58972eaf2f38542f350f788ee11e418e90f6990f203c6438d68af2b1ca4ba9579387062e9abc7d7912f1e1792bc8c5c70b8a2e4abc7d0cd0c722eaa907c22d04b20a5a21fc31d087e483a41fc3c3067e20fabc6cd3b277608743e88ce30db6374c70895a706aa107c4a78897210244a2bc5c0c503222ffabc4c4c5150d5e1e08083d31b220ddc1ba8701035617e2a25c10107be512c0b0519b9316328c4b489b90a0e466c35f57858bb20552440c417064e220423b5399882e11246e5910b273228a2bc1c3bb0892523c72b578196da4a0c5a1577590c2480abb5c14f2c6a17bc0aa4755854a1d52b7cd775171d4d6e1d78b10a25b08f43824385a23a2b3cbb541af87623c1c1c24183835e060c896517f95fe0ea45984385979e282c6b38bf7142630845068ce3076239541c24e6d8ed61db444b49c1803a006400d89c09cab1dd49ad438599c63a542e288971cda395440384e1070939b62e28e650dc61b948bf80931cd941a683480ecac635be45a540458032011296fd2192c624b7abbcc3ab2ef145fe44b8deb10ea45fc08a929aaeff05c41fb577d84760f6c1b94763864a1d8c3f1577ba29e340c3f187e126964382bbcc3391cc94ed6020803d276a2a72bbbc76306461f8a8bfc89f10de04548bf577596fe12ac5dd4be7970e2f9c5d65773979e2d2abb8cb65087a2d42bb7cc3f0472020a1c2d36f070a1c62bb6c40318115dae8ed8cb92275392601e8e48a9670e8ca599022aed34f745af57678c9658dabb2cb83171a40245b8421384262f22bb1c3d500aa0cb2929cac524a62b02bb0c05526d551163ed8e0596ca381457f407180e25112991cd6d1779296e52d8bcb168531065e18ab3178d2bce5798c4126455d7e2a8854b0d715d765e186db17795d6e59f8b411fae2d124f8cb5113e22bf2ac3c23d21d94fa66c78702a497486492593e889f3134c27c9586aeb35d3c5a2575784661c12baac32f05360ba43fe561d97322decb0e8b26aea70f6ca205307a60e2832ba8cbbd168a3554596574f9d522dbaba6cbc117761d945e4574b882e315aba4c1e708f15d1e1dc8af8abcf3afcaf35713882e5c4a66dd53519b55d1606d91baae8707d40d081a50be535fe36c83391c3e088c6bf4f998f5e3e62ba0d13b0db25cdab9fc0f50be9144e9b980ff07be144c1ef8bd101722082b9ec407143e2482b9dcef90d795ce61ee8eceae6f2b1c4048e52ae6b2b1c26e880512055cce25f823e958f137412783b302262b1c70f573196d62c645b48b6f297e2cc2120c241145d5cbe0d181f4ae5b11245ad56f1ade22ef2ac9d5931719142628486ce808b007400d8044ae532cf419c8b52ab5f53dcad74cc7ae524474663572b90c65542b94c3d71ec1) (ReplayFast.packedGroup 6 0x34a400e801b0032260449d8039223a2b3c1cf83a3079e442c8ed49efa0b2007400d8019223a2b3c4d9c43b08920e8450049a983c63ffa4d1c01d003600644d184432705268e82c97e69307260c00e801b003244745678da310aa4fdc500499d804a203c87c49838d061a240229496924f1904673409d8b761cbc28f404397e64a12012c01b003200740218025223a2b3c04e8a010f663a7c1d0409d8892006c00c801d00864d82039c38d071e0d141a195c680c7401c39297e11035010e00d801d00320124021806313664b5c4f7809d237a3db448a949680c7007400d801900e646044c189a300c60e1c4ce406380c6260c4d18019003600747b6949700e6460426e871f013a46f4224824f124e5a9470f899913b624a488d91db17a2131cb6e4927849e0eb426e801d003600644c0893b0072201440386e50dc21b8c71d89c1124a249c3c28cf518422444382871b0c0a136410b913d2cd9260e00d801d00323db4a4b809d237a260c89d899fae6e201472940738032006c00e8f6d292e02748de807313465d044c1c09d237a007400d8019130627e44138adf0b9a1a44790938293071cb404e91bd003a006c00c8981127600e448a89ef10c6208c1ee91db0b7b0ce4bc14073813a46f400e801b00323db4a4b807310c624544f740738db2006400d801d1eda525c26e809d237a112498f8c8f2276476c1278e1f1846446a031c01b003a0064501806302aa2b7c2e38073133e1b6404e91bd0e5a44ec2de89f9105247ec4cc45bd8b8e0eb436c84ab003a006c00c8981127600e432083cd1b7e178c80f87c70ef226144c58989068a312460c8cf51446368c70f8e950d2e135c4d440638036007400c809d237a018c43189ef27f216f2031c06313063dbc8ed498382aa2b7c00e801b003201cc4cf8a0309561b6404e91bd0b8e0ce46cf863918a227ba031c01d0036006403185bd82aa260a031c01b003a0064039913b09e602742de89f91052266452b91db00c6565a52bc09d237a0d041d6801d00360064039899f22fa280a2dec01b003a006450185c700e6267c89d809d237a0eb425586410bc6262c4c78c19123a16f48ed8223082e498a2dec98b12d22614624801d00360064039899f2276280c255809d237a018c4d1824f276e43ac3d68597293d01ce00d801d0032280c279809d237a1c7c0aa8adf0b8e01cc8ed8cfb187a3d0c3208ca92d3a270452b8c510dc244ec279801d003600644c0893b007216f43d68ec713a6328c6719351129e178c74a88370686127443a8e6c94af007400d801910c6295c4f74ca9803a055456f807323b61c7c04e8cfb237a13242ae856501020c2c43193f913dd30f638f885d0f2e1c0c264855d01020c2a039c01b003a00640aa8adf0e3e280c1a680730c6e19044fc885d0f2e20a44268f8309921c0a039c01b003a0064501815515be171c04e91bd0e3e01cc4fc87972fd20ce47608d9e80e7006c00e80191406055456f85c7013a46f438f84172e6a1b8461e89c1042e5a74039849b19515cd604e91bd06723a8c50e8dcaae07093c1d3833902265cd47528ee8813b44745678c5323b6006c00e801900922604021893b00725f944d183bb2fd6218c96b83971366206c89d871f133e088c04e882907423d0c21d9702813b4474567809cafd727bc00c801b003a3db4a4b911d159e346c1d057e98dc25f9e41289c0afcb0f64a5157e388920e9419c9146a5af1cac96b517d880245f2bf0c8190d8a147abecd7d9103d55961ee916b2ac95f7e38f969d283a4a22beec82d17855f6e1f0931f2fb320843968868a1df43bc5d54ab7956e2ed44168aab105646b2bebc5f50ac617ca7d8c66d1f61200669c8101249116f640085bd293d35c66b88dcaafab171c31c86871f0d40de81b8850a6530f7ca2580ff02ba4ca40b0572f87be3b8c84681c92e5d5e6e40483c306c15e6668b8b60a8fb1b3436a81a503e53c26784880ea1eb19bc92490f51099220e29487bf0e9d0d5e6718ca30b8e4e7441b85e305ae06442a98deb10fa01bc459895913da51f444180ed06ae5e64bcd894e910700340628882a8fb328c2e385e30aa62534255849d0efa5e6407680c50186253c3a2947caf33328c2f1855323065e6443757d3801a030ca3e92010aee14babe8c5f30bea131c33e57cf864e169402681e90d7e26ec4de8d8712ce27dc74985050e26416abe6d6352a495f2ea25851317a24dccbe4c5630cf94b6e95d92da8b7b16f40408330af8f01f433e576d880a5db28d6c687175509061e2809983d2013435d89bb1182026470a814c81a728bc06982409ebf3d7c5ad4a4f90ba21343cf8d390f3a04042fb8a4f0046132a2cfcb4b27f22e12125d5e92f8e2a8452e8b4f17462b745b18b2116ea0d042cf84ab1312248c4b385e32032091c9b890eb22ae092c8d657c78b8e07a434386bb137626242f193f92c7a12ac5a44be7970e2f9c2f157c5972a17145c3535fa6be2d6a7d0cfa12f222e0aaf4c4432bd1403e8078b5aaf872e8c5d5876517495efe9cd85e72f772e042558bbcadfb16e418556e988922d3a7d0d7911f4157165828e8f172920f6203883ca96f1a9c307516b8e5a3282881d2891b1e029ca13501787b23476856908d02522f5c2c7845f2dd129f619c9102928b105c53e487398862aac341860f021221ccb1b86370be6)) (q (ReplayFast.packedGroup 6 0x274cacc95032c3942ce412939e8e975ec439698050e96424e59e8b2516a6535c859474b8e96608c84988291d662d1a849d7b10e5a4a7c19c97b10e5a112460a9092b0475ec43968b15165e3dcc831c82916611d2e36c97b10e5a2494610906330361d2a831c9211a865ec4396872b20c6608c58b8a2b10522d1ac11d7b10e5a6084849c44910b61ef48495821924a308467a89211a761b641278e1f0446535427b8c7ca0c72ccc58d8b4929ae418ac0fcb2516ce2e5c5a984dd2d4a6076412904eb03720949725819972e2d8459b903d163d605e5bc8b3316ba40f458d581597122d7c58e903d16695fa64148827203a56ea125cabf2fd22bf45a8863904955fa6bf49813a7f22d92bf4c5c7209e57a47068341287618e4bf44abf97462dd45908b0716c62e1455f8b4e8b3f167c5c358119672171c59a580fa7f22d8a00bcb3116be2d9c58c801716b94a861a092a1129e2484720555395fe2c145868b010682554ac06cb1906762c52c05c44316c560265938b1b2a3a2c7a06cc0d9013d45fe5a3917f16bd5fa682795e9121e202c65b892917ce2aac34397e919b9540e2279502b00f0f741ba525da4ba2e8ac02c71f2f613c863488f20b0073a3c59d5801959a2a4404b57ff905e2ce2bfecb3324aa2cd24b9c577054a24044b980970d2e1512bfdc4072659362e3908d8aaff32c9c3b28b24afef007c12f57f58dca253c1028718938327045815101a55a440462957f396d62e9cbf8c07b17355fbe5948b191cc62c9abf6cb7d16f634249224e258cde3892499c3f9126618aabf5c689166d3a9608983b31d023a948eb4ea78d0a3a9a8e8c0fb23a15fa660a8b20afcf1a9427657e58e4e39babf0c0fb07a20dd2b2bcb1d16963cc4b2b57ab9e5e2e0abd1c1552f072e1472f8b86aea75eac1b94d05878a0c9c20384431a0a1f7a82ec78520b90b6e16d87589267252c4995741913e5cf64828ffe8f9b208440f872b10d11f2e3e587cd0031360e1dc82230db234ec6a18ed50df201e41b18553094a2024bd1403987b242340ab8d8300715cd642f9040a25744ac41b456f8f6a15bc3f056dd9a0e2e6a4f7c0a713dd377e3488da295172a2c6ef8b4e894721c42518c089c1b0d047064c5b882e316ab5bc0fd035617cab36cd111d662daaae3c7d70dd6217cb408b130f6621444298683089242b4afd559796fa2e041c18b78a96b3e9402c549f9e8e26244868c4706b217a24c3c0e903d2261c2f5549796822bec59d88471665523693185f3232203de07b809ea7ef218c9dbc82d2be54e0e78d938c84c30f4c1f280a503a60982525c5c72736178c21c80e701be292a9b0c7c908a2214a9aec82b01c21d62850c6e321414b5eb5b8b6c97ab132c5ea809ea4c7508ca4652518d4e183c0e386cea4831c14381823d098e020a916c1010ce217ca8dec687170d3cf65d686871745028eb588ad28143075c79e409f813e028c0508018a3035cf47b8517d971e19045d4513da0d6185289dc691175544765f09377181115362a68ea0a1f34ff458c509b96c20d045a64f7587a242327b6c5ef0be613047a1c10101053c7e3ad8f2a9dd320b40bb409d80aa0272760c4ed1b1e0084a5a4eada4a24ad20d1c1a303e5390e3cb8cd29bd318ec6f14cd981fe4922654c5c72565327e391975298470d045fb83910e1e094c8408ea283ef015485681291d5a072c0fb4c17807a00fc7748a8c95bf173466c4a4f844619bc92485ef01b6126c64f436990522d1c42f8369104e2d3c4128f6f16aa2c5c40d872b15be2d2c3379249103e0dae1b58a4e95bf2d241b48b530f7a1b6442f85c7095630f45a68c1715bd0da642f8c230e3e1e5cb6f8705103a19cc1b4884c987b1a449be4c2396ae1ecc4148e61168d305e269882516aa1ef441495e91bd2182a56fcc9313a6276481c8c63165e140c647804d15f9275e34889d6959f298c5a646c98e4a401c262910f253a1484364919694af2c9c1eb8b5493f30d34200835f13f2426cb244a03a45a2c82500cd07166d27e67ba8b888acb15942f749ef8152118a4e0c4ab160126ce1e98374934f2e147978b8c934710ec84640459b3a3d9a01cd50f2e5e055c094828b0a22184a00ec0cb1a69006e329876b106d006600e801b00324474567803914024fdc022499daebe178a024c04d2c8d011600e8019003641644e08045292e341c9ae404590aa1a0c0224039804a43e401c913b078e205c5058bf71426308400d801d0032012488e824f08920e3c71d88071b461c6434185ff0c26525a4ccc3b51c8526066c287c70af61c6a48dc807067a0cfc43a8e031236228a49dc809100a3b1c427830e822b282c5fb824f076a284c6108717100e0e341c481bd0dc61c6c9058d6719ea3c7c08981151c5221bc92091c88667351c70942e585ca0cca316c62b0a9220da01cc01d0036006488e8acf136600e2302c9a70aaa37ac32b82d518b50e162e686910c5a1804245852e8073007400d8019007224ec4c0802521f2267469489a31e86260c1338605070a118a4c1c3bd2215181601290f913463d0c42987c9133a282c64a8855142e22245fb8a0d125e338c4c1801d003600644c0893b007227e48de83b113de26641a0840728ca4dec23c83f318ca18140c149ef93de20b44e046059ace2fdc60b811310120d141a18e290c0927e64d18f43133a) (ReplayFast.packedGroup 6 0x413caa983b306d613740db8b6086d7413c70f89d313b24e7c488890321350da65908b1f163213743489618857b5ec4c02885d057a0da4412904f1052209c395872d103e5bb4af483a306d6134c83a91e9304e093c80c980e86d320a400b8a4f2f621cb4c028b89163a2d2c5818b5f1e621b641d996db1c190af64148c43057a005c52797b10e561cb436c843d16e22c745818b352c923cc41df8368887b0af436c8c43149e209cbd8872b300a5ef421e8b49169e2d3426e86911b5910f6bd8872b300a5ef415e86d91886293c396843d16362c7c98b8af8887b5ec439598052f7a0af436c8c43149e093c21e8b7316662c0408983a725a60e3221ed7b10e566014bde82bd0db2310c21e8afb158e2cda21ed7b10e566014bde82bd0db2310c5278827044658741d3843d160e1a44582443d849e0da602689fc857b005cbd8872b0e5a601459e8b2516f22e245a98b0b2f7a5c0c5cb4275a4de2be2135c39b07325fdc54d41b7887a383200bd7b10e5a1cac00b8b1b036e2c041e2980516f21b64527885d10522d7468498171a9a40ec5a441b7af621cac00b8a4f0e5a60144148275302d005e00b81b704ea209c41497b10e5a1764395980510ba092e6a68abe836f005c42e8d4d04d617ec15e8017036e20a41a68a4f2f621cb442e95e90db2092c3598369104a207c1d1890f15f240ec57f490fabd2243c5208ac116322c9c1a08e0d203e3a8c60d82530c8618fc4e287692c1e311a487d5e90956093c026932b1abe2b345488a4d14e62da4acc82211b7a386c7ca89d8849720a441385d9057a2174bd8872b0e5a60145498825049509ae15e8017036e20a452788272f621cacc02890f04d66074bd8872d152620a4527872b06d22094aa992a11632394c5b0490f8bb2293cbd8872d300a0f4c0568825209e2abc21693ff2842440215ec01704eb2174647426ba03a09ac5ca86d909ba275c85e426b8bb218e47b389851ace3944a8d41b79052293cbd8872d300a06dc42e8d4c836f2d9c5a993b3068242cc49040178bb2293cbd8872b0e5a601442e81b7208209ac59e8b2516160ee44148017067609d4489981d1d4509ae42e81b72082293c41397b10e5a09ac5908b39285e2c1a135d7b1149e1cb442e81b7208212ac36c826b162a2be407485e7130a3a8c414980c84d7293c42e81b704d6410415e8afb121e1acc31c86871ece3674c01490f949e0f144fc8221043629145448ac50db217ec4148b3108862094c0d8b3f1b7a386c7ca89d9121e598438a885b06921a5c31e4f95878a01342558cb71a66318c2f39171006a52826dec3c5009a27144e68c49196e34cc42d966122e21a5434b923493f301345228a890db212ac3eb8c7d1abe32944e289cd049218fc31c8c6310524c4c01a8b31298a25e215ed42f207a20a457f426b836e293c41397b10e5a601442e826b17462c8459c942f20822c1a135c8292f6206dc527872d300a2174c0c8691208217646ea89931a8609ac59e8b67161609d619d83bb13f109ae6ea8997184225a44c98d3b09ba12ac36c90271ad2140c623826b301906dec0297b10e5a209c64c874b21265ec4527872d300a12ac0db8b17165e20a481e8274836f1b64bd88a4f0e5a5bbc0db8b150892093c7069062836f5ec439696ef0db212ac527872b300a0ce46de8a4115821a54224880b121e24a449a8829071209d420081b7104a0af426b852b11a136f619c96ef049e595a64ccba316422d3c59c8339049e60c2527c8272f621cac396980510ba202452792812b9e60a464c8dbd0b8e2d3c1278f95191e6044c18c3ad2caf608471d4f959b7a171c64c97b10e56209c527872d300a21744148abe9b7b3264bd88827149e1cb45a5928110122014b2b892518423e547634c99904e293c42e8c991a9a604264cc827149e217482090f52f621cacc1498052b9e1cb49408809100a0efc1118dbd188e32647644dbdaf621cb44138a4f2502217482090f5077e6014ae78809100a295456a8a99170a174c4148b5f13f2110c6de88251232244c5c596d11832308449690350ece482c8238ea8a37b46f45c2582996ea171c5b855cf9746171c5c452819642171c58e50f59606171c5834d7f8cde492487a94152501293e6bf8a4f10ba6014bd8872d0e5641046a697af105242ac3058683104a56ea855cec124ea02a42c8858301021e74ae74a4f90ba35fc6a6885d1afe41044148809100a209cbd8872b0e5a601440f83a3305217342e785d117462dd45908a5d16722c1c56e8223009a293c8558ba1117e23bc4b281e9029653542cc982f8222380ac14c809100a2e5c5b98b1f16c22c1459b8a4f044628ac5ca90ab123207a445f8c191b6e3b5c37c4d7f9052201441397b10e561cb402d9805305260b482b87f50b9a1d2c5d18b2116722d3c2fe83a71afd60b6bd8980510ba323c40f874b0d06183c30581510be617d433b9274b0532174bd8872b300a1cb44028829104e609482b97bd104a57a440f83a32dda134c1b59829305741645aa436baf621cacc02866f06d64922c14d5e91012201483a8c15304f41645935075924a308470f907527f22c82b76c60b0c225bb40ea94270be9415e5a68b1f16c23dcc4928c2120ae3b1ac12c809100a17345ba8b21160e2b1c5a75823969a17345a7561daf620ce4395872d300a20a4412904f273e))) (q (q (ReplayFast.packedGroup 6 0x24bc4a083f3030611e27cfcbc71f9e2e6c7cf8b41191e543c414885f00722ec4b1486830d0e03445d34f9f978e3e7c42f8bb1104e2e9c3438fcf173658a409483d91a1e0e6a0fac12907b22f5c0fa851110413e7e5e39693069a41048878f9e9f9f2f1c7e785fb1052323c5b5885f29fa3aca7e7cfcf28e620a4a344f9f90523e7a7e7d55d1a0e48da0fac39b02be0574b5880fd03e93ebe1118f5c9f2b0f7c9b993290d9636226c0cd8106bd3d7688584171fd53d5e6e597452fc53d3e72e8ee69e37208438f95f30d0620bc0684ef98bfa1cda776c1552f9a0cb44318736988303fc9884a57904e05541338c4107c20f741eb8ab725ca0e8c3de8aad15d229a452b96c52b3e5f8ca5580db127e17cc671863714ed310608e85fc865b0dc42fe412bada6209c826914d0bfa1cb482787bd0f8e1f2409592e51df23bc4586412bada613743e487c70f7a209c826914d0bfa1cb4827815504ce0f742898059161a310448a966b16aa0cb47768719048a440462992ad02563d5a776c6891d7e3d347764ef989ba099c6208fef25563bb65348ae9155a1a2468b8eed2436113444f4eed9e8e26547188607037a5c42620c6891446265475f860720261c6468b810916aa295c122942a95e75c248b597ae928b2ebc7228b988bfb055441387a50bfa1cc405c88272a4a4434ab08af32dc65a042f78637106e288c5128ebf13ee5584ae1962b20fd17f641381552ac220841d183dd07ae5004afd83391dda49c4a928c4101b6126cb4089450bf93bb64138ee695e7209c886956115e517f6ab0904f17862ef45e3914d1cb639cc2fe925e9883197c34f8ef119424412579cbbd104e41cca808827178e45345e185d90c2e1a0c7bf860b09a635bc73989d31d7e22844fa8c410fc216945794ec9a9ee2bf41dd8b2e8da71b4c5a84e8197d6105cad78eec9b77124c6dd4e539b462d5a5e9c3dd17a5391e0d382e706de10c2706c6bd1df23a026dec01716822ca4a6b8bbe9b3b0c4c1314d7f8d6648a4a348d5b16c5354e00b8bb12e6a2d5a65ad16f0799326619c8c0f87724e62603c3b917da105cbd48a22958f43347ae4abf81d23c6a557d7a5158a2a245228afb16722cec59a8b33168a1a1cc0189bb137226246718a4b083220ea487cb131722243c5c04a9b927e47e254bd1710c86303c45f4a4f8eee106498d49f9a2de39824dec9bd2e8e2bea4dec3bb078a2c52487cb45165a50bc5de48f589da160c053947c8b83206c9ca881e8a472d04bfe8b3c893352a4368443d8fbe179465b88f4858f1c9c778890f087a2094163443d804600847d284e707ae182c30881d51f5d0b1e72e8727002a1d2c00b8e5d0e4e00547788155121e5934240843d058e202487a85c7302260a45d38a5d15422b745d080e90b4a1ebc0f483bb093219243268523118624644de8f4f1d921af408482170d06419c38345238f5e171c37089f71842278c65a8763180e136c6f5896f2186080c6fe449983d216944238d53137626f44608cb509ee0532163c7271de2397400a801702aa593421e82c7093227e429185c1160d27e65a0917316722ccc31c85a5292e178c4de849b13ee3f3a291c1e920ee03a41dd8ba716ea179c3d785a509361c0c3ad87e113ea230475f814d09ee3b8224cc2c7002e397439380151de20554487964d087a1b845d88b09152e2cec07483bb0bce126c3838703042e1d6c52789191842278c3a785232b0a1262163c0171cba1c9c00a8ef102aa593421e86e104ce1bac4c2898f186624744fc8bb1161229845708ba1152e2cec1dd8a4f042e1c143ad8cef27961d3c16381fd0452238c0c08525112d293e59d8ec910525a524fccca31372263c463898b13ee1c9c7788e5d002a005c0aa964d087a27e45d38a5d15422b745838b7516721ebc7a781e90b4a211c82d86bd0ec232d4326857b037e43824fccca313721c9c77880170c7227e458797b5160127e600b87271de2593465189b9002a18e4bea9496921f27e448749fd81b65b0a4fcc3d713f2096404f8a830876209400b952893f31c9c4878ef1002e0f5c7d280590532524c18490e92836027a487c829104a005cae0485d8e4e3bc4af283dd29691d2ebd18b8a8b83005c83b8d5b161d10f65d78b0d174a5f5459f436996c62d7c57f907716610af62949458802f0af442e8d4d1052217415e83692082005c52797b10e561cb4c0298152f5e4a240978131104a42ac3058d7f0d0656521b4c829057a293c41397b10e5a601442e83690e962d9c58c8b6316c21b648208aff087a562402684dd149a2a44566869113ae3c649588b690f5a23b44b1878706061704282474b949e209cbd8872d300a10f43a58ba3164240f459c474bb00a5ec43968a4f06d210f4c0c84dd10ba0af41be8691104a207c8278f1913ae4134972903d14ad10f642e8d4d05790dae26e92e71ba90da615e8a4f2f621cac396980510ba3534c0b42bd949e5ec4395872d00b6601415e836b10520da43fa981706d65ec4396980506d220a4c0f836b2f621cb4c02872b00b60af41b487f50e9620a441386d920ae1a4464c436b857a005cbd8872b0e5a601442e8b8916e22c745a58c8f166a60844624369b05a0af641488252bd260acbd8882510521cac39682bd0d462c6c7238b7a857b20a4bd89805104a293c413872b0e5a0af48278369049e) (ReplayFast.packedGroup 6 0x2e4c582938301d22cda968cf2f160941ce8d69072a2ff3c9c59d4e818f1a1e144169513086a13ac8bd87271de220b462190170f0a20841d1875b1d0200b48b895e92ba2215441c8683144628a4671860f122e248c4448d93021245fcb188c172cee545a740c75b0f0a10d4275872722f645c4778882d18863a028b8d11b22e1405e2758727086a3f643c28e53202e3bc4bd7917b25123d3c33885f32206509c353860aa02f13ac1c384eb086a20ac3c687850eb645ec80b9012a5433cbc5ca5295974e49666898b92a02f2a2c5a68cd517352a2eb14869115162ce2729c727283913ae855909b0f0a3f6441584eb2156394c41684350f224a5483f9259202d4a56a72966d0d2249be59c8e0f16c5405e00f86710be6405c30594ad0342160c36752598f0a20b491bc6832cd9394e3c2878d1fb2394c855c78d086a1e14855882d2a0942ae41584350f0a1d6c8558b41167245bc58a8b35271a28944fb8e7e989f313c2f45235889a43828b9c82d16c542ae3c2875b21562e348b98b1ca1571e143ad90ab1c1e47048b99225905a2c628e0c047161d45ce3d993a8a1571d6c415843501d24e0c59083bf105a42aa8b8d16f10a535fe6bf8b64a2371124597510594da2ac45768bc7008e2d045878b5708924b445c644eb8f0a10d441684eaa2031ecc3f950bd81b604240ae50b3976a07a458950b19baa2dd2855cb3925062d8a84dc7252839424eb0d86031baa044c580507f8ce25232830c235042910d641684351fb21e343c2922d1ca721a440d86fd150d10d63c6882b0f0a1d6cb2684350dfe394a809cbc71fd32e7c7978baa9ca75934410843587a657a4a898e53086a19045d38ef99e6a2d8a729c83710a6288c49187b32d9136f69ee961295072a0c933809e9aa718dc7774c238eb64d0a3c9c5c50385176e34395f28a1b201441b85db0de9045e40a8107876a284c505811518422fdc6b3943f1c3e045c402880725e223c47f488a2808f011c0aa8ba70a1a041c6a9868720c1041e286804702aa2e9c083885f27f22ec2083c50d263e323c4128dbc817704a41ec805b01765cbc083450d8f2654a42868eb3105a2daa286c047171a05545d38bc70c821e4c2868b572a52341c5cd8aed156229b434186950d2e183c084882d16d6398461187c91145308e67b8e6118462872286c04702aa2e9c3c98d07173614345a08d4d10d247940238155174e341c5cd8f751d662dac22d8bd5ae162f4e35290ac8f2714345a0804702aa2e9c21d84432aba33e45b58d4d025221a48098b9a8a1b011c0aa8ba7171a2f1c32085c70a1a2bb45588a6d1b96288c49189951c7a2d5c1ec879308760e6c846810917361a44a43479394da2bb45e38ab1008e2e340aa8ba70b8e19046e58a23124638f45ab8d0710aa47945cd40478a1a2bb45588a6d008e2d5c5e98b4117aa0e947298ba720ea557483f80b92c6a2ee477c86d915961e4c7a3910b178d41fe0238b5717a62d047298ba720fe55741d28aed156229b48498bc710d21444411824f07c22ca2849ce53246d41fe5768ab114da49c406d97e3104e2f1a83bc6912c51394e5ea8bd3008e14345ab84492dba2d5c2248b41074a0ce45768ab114da364c6718e531eae1a0c3438bc70c162ec46c7858310be4a5283ac0fd0cd617ca4ebc4dd0b9a1b844eb4bd5a0ea2f1c5ea804720fe24846a19076a0ff20a4b645077a0ea2f1c5e98b41008e2d5c5ea8b29074e0ce42fa80db06c25ae4bce507597aa2ca45e98b41008e2d5c5768ab114da17bc31b8c9897ab17bc2fa80db0c6e011c83a8bc71cba229c5cd8bd5174d41d65e98b41008e5c4c5ab4bd5aaba341a5e9c0ff0bea143402387f517aa2f4a82bd44b01052f4e07f83df21964bb45e98237013e12ecb5b808297ab007c010973f2d1a4dcc11d856317a91fd607f83df00b6512c5e890570fea131c976922506ed415e7ca8c8e808f415c83a8b9b150e410482f90ad07b2208428692f910d23b8c023805aa0eb14342fd9057208241d4a928ba70d224fdcbf950758bf621a4a7e88a7174e173441294f8a0af0f6441090570e02419c5a0850d20c62e6cb1a8ba70b9a1c9c3488e0f16d620b4a7c506781fe529a82bc50d20c62e6c1ec904106fa2df45dc90570db2217c6a994fd246e173468b8f3706d5415e5dc850d20c62e6c24d8b7d20ae5584ae192e0a0af14348318b9b105a415a831c1292511415e5b584431a0e415a82fd4af2159415e4158ba6a07b0ce436c83a7216140ee12783a724b11436b49850ca04f1b6412783ad1076288c5148f471d7e222486c8ec71ad211e423b857d03ce4702288d48f223514362868b570a220f347d7c82d2b853e7e1d683391f5d14362888b291f3e04fc2868b411772088c1dc841725b620b454750198c4e18940c2848517fd14361ec85111f3e20cc6c88fcf173614345d3901920be2ec280ccf9f106614447e78b9b07b236442868ba7191e404e34893f69fd720b45df43fb87f60dca7e7c3d902523dd41f295a519be1f32288cf9f16d6101c09c851117363fac97b8fce9fd72dac7078b4107be36447f58ba70a1b14340aa4feb96d65fc4288cf9f16d6383c5a083df080e20cc09c950f0f9a1acc7e7812902ae0e6c66f83e504ba3e04b7986130a225ac27e7cb6b08862ca45768ab116ae5b241a083ad10a6248449187c70f92)) (q (ReplayFast.packedGroup 6 0x2cc4ac48aff137a2c6494b92a72cf6288c88587791b964a44226844b28c100e601c8f09963209061eb97d880732dbc5b2863b0d0e2d9cb3d8ec307a600e43e68aff04822d72761c26716de2d9431d8b67159a2a4459895892ba258dc95383b91b02288c50e877910120cfc19e891724da252480c83669ce72afc00b8b6f12fa21cc7398b1890e75c248b5872d1d9231444394e73968e330c5b18abf16ce093c55586830d0e182c3078b6509a604244318d69103e276c1d189292bd20e3a6f6c9db12520e3c85d8aaa998725f45b38abf002e2dbc4158b6914e61d9466185ef093639cc269945b0c15330e3b286d90c6e20dc4288a230d063afc8524abfaa9a2dbc55f882716c52afeaa68b6f247a2d9442f881b103e20945b5897d1e120f8472e873107ae2d843488dec92fb2d7c0aa8b6320562bfc4be8b650c721a1c0f486bb137626242b6966c92fb25f45a3902b02aa2d8c5af8b670db22afc5ae8cc32a9a2dbc42f95910029330e25585c7002e218c5b78d4d0c8258dc598949f14452afe57f8cc3002e218c5b78d4d0c8258dc55f8b3099872dacaa687b316de51cc62e88251f0925f60aa8b6316ce2d7c1be8a4d159a2a44761801716de19044be88371d2a59ac3bc8c0925222aac3f9869719854df63438aaaa05705545af8b630b8e2d9c81598130db229345668a9119aa2dac00b886316de323c9978b30a0574df45a383d920562dbcaa690412baa5c2443180baa057005cb9a902b16c94df60aa8b5f16c62d9c5b0869126fa2d749f38b4707b25754b3653e782aa377c5b14f0996d21ebc5b3875d16323e1478483d3168d4df634886d918264df432087b328b22dba91ecd5b16d5401680283872e4148d63938704a00b41ac5b2900516c6005c7c4506bae562dac3d9906b16de5cd43f9506bae560f847e5954ca00b0f845268acd152205546bf8b31104e2dbcbec972b24e2553406d917b2fc62d1a6bfc51302a913d60aa8b63002e2dac27a82c712173cbc5b044f596c6005c6bf8b1916622d7c00b8b6b149a2b34548885f2082209457f8b6909ea2d74392801489eb1b841dc83270f66171c0268853152e112c2269005094e127427a891912164a4419f961e89eb27dc61087e509ea3b82802c0e90b8e179c4c2898b18923a8c4b49291006a246a2dfc8271f762d9442f866f2082207c40d910f0bde492437e84c7109a069cb1c85858b7e029c2c29004a05705547ddcb631f131a1cb364f45843a521c9524c73ab4e31ca71ac57f05ee227a3b9c4ab0ee60c947a289f31c6908863b982212231374e0ab90ad04b641aa2b6c5c70c72178c24d856d16ba12ac5b3969d2a5915b635985c7002e2dbc2798b650c761f5c5268acd1ba626146518989129226e45118f4d0c4a1ae441d88370a9215b416b923c9ba7005c5b785c716ca18ec2f1872b09e61f5c6e98f89143a289c4a489bf0c4a1ae4baf84850ada12c47dd85a89f132d9c5b785c716ca18ec9f34dd3802e2dbc2e38b650c76178c9cd85d909e61f5c5268acd205612944be8dd31d2a4bd46f588c912de48d44a689b925223e2291ac5c70c4e1894be9816f012614ba4becb5f0c82171c3eb8a23143a289c4c48949137e4e6c2f184ab095a2d74a6f86270c4a030c0c2943716ca48d435c816f0ada16a44be88cea9bf1a1ca1b8b64a96b19540738dcc8d17204c5068ce30ca61a2c65f54b39d2a006c6f5968526da214aa56cb630d06537a70ece1d206552a60c7973ca0674ddc81952b98ee6104c11292b89f1711347c554a18f76525e225885283c31a3c0f05493aba2339a9e1c68f27850d5e6518357273507de1ea81f6a91f0cfc0718362a90f201440490cea8b3005c5b5515fa2be1bdc37a821d09453f667ec92409a7f34fc34f865f2b6e55faa15c0fd19de1c0c26384bf2843508404146798e0a490411e81010be619e4a268830a11f423cb295421aeae03d2a0dc5f3232203d29fbc5bf0b061a94305539f9566186c41b539993ea3afc7708fad1cb54e5627a85e2a6571b641b550198056406287bc3c521ed23fe87d88fea6530df4bd94511874a14426dec8331b792a5e0738a96a6431764bc7456f8db215ba84ac02b2f15336e4198cda9e131b6499048818772220253ec3a514f9316e3258f0897971b6c84a48838776316a0bfc6e1110505f6a598bca81f319bcbba409f81f2027a0bac175013d04be097809e81e303c404f40f581ea027a079c0f3013d035606a809e817f02fc04f4021804205f200fc01f02fd4c7600f817c8267007c0994135803e04d298bcb1b078a4c7297cc3c52f9d4bde5e38b2d0fbe2e02978cb03160e4e7458952e79642190458e52e1aba2249a844c1db0d9d1e3eb9688528f1b1e3421a8bc90f1e20ac5d58b910f0a2f1c3ad880f142627dc8448fe920e21f82844c78d0f0a10d45e4880f142627dc4158fd903021d6c84452358c720782844cbc717562bd455c8a7520e2454c94892350fc53a062e3863f094e221a3c7ce81086a20ac7ec878f0f1a1e1454384c510ca422424cc6710be6068424c4fe98b8e18fc2a588869d031e343c28c75978e20ac7f449a781fa19c463a443590561e343c2875b086a13ac80b8e81134e404a567d07114c5269e39389a7008e4fc43d98a8b90a6112456796e8934f45ec54589a6a5a71ecc1e68b4c934f269c5c14a8b9516) (q (ReplayFast.packedGroup 6 0x1f6487287b69e1336143e3924c9c3b284c6108e33142e222470e8a0c9d4f12ac4028c2b1bb2088c112821d218622346f585550a9e17ac28380e9009d33964078ce507d93a461d5833926f537b63e38c7e9af311244c14c698d2e502a62ec7c9274a534a485c417273906f60de88548b7f03a45634503842e469a27ac705248208f411a907e887b111c0ee847c87030f4c1cc8c5303a650621b4c5e70702052201cc0390a062d7c0aa8b6306d21c9421e86410c722dbc00a8b64887b10f43eb850302aa2d8c27a8f8916c913d621e803906d21c943d984f51b221fca2b6cc15100e3b1a27ac03906d21c9421e87b309ea2bfc2818b5f149a2b3459880e90776401c00a85bf16de0f5cae88dcb16322144429938b144628a419393a90896201c75f8889257a293c3ba92a90e2913d61b48039027e31a221ec56d16d50da6634850302aa2d8c5af803906d2190431c8b6f16ca317427a43698ada2dac6348b5d0a0605545b18b5f007210f45b28d7916c20da480280ba86d32d7c5b185c715fe211c97c89bb163226241b489fd0bc910f6634850302aa2d8c5af8ded07a63a4421e83ff273a46745b7443d98d237b41e9856d16d62d742818b5f02aa2d8c2e380391c720dd4a858217046a036c58c83e5087a2bfc094890a9d23288c6c38c6907a615b45b58b5d0a0605545b180390f663cbc4298b61087633e47ba917b1b362bfc58c8e05842e1f7a6f6c56d16d631a42818b5f02aa2d8c2e38039166213d45b795d11b96288c51489891112376c57f906b1632016c19383b908fe3cbc0ed8ee316c115b601c871f0ada31445b2456d8a0605545b18b5f002e2dbc32086870ada328c4c489b91446215435d846b273935e631c8ea698d316fc5b28503168e0554c0745bf8072322c9b245038072381480b85030e4a35e2281c0391bda140c6458b6b1d222c64702901716ba16fc5b084dd1eee31a4b668f0898d3126c10b870127e22bfc0268c690fbd3dde2df8b610a0600e46458b6b2a4a3c267978b628b7f16fc2818ded1e12418c82f4f0996ba3a4458c8f0916620ee428185bf10be2dbcae884330072381480b8ded19162dac57f97af098e12fc94493f71c2e04c47bb87052eae085ca1187df0be623bc06d8e189eef20ac64588190e020cd4a1192630be6068436786a52946125415a8f770eb10cd615882ed042a0c1c19a4f098072140c2df8ded19162dac74883d30d923644bc3805b2f9a2d8c7978b611f2a498c040823d0c5e4fdc71c8377097e4a2416e85ed013e04c410a81a304ba1b3c352941e9c0b00e42818c8b16d616fc3d9885f16de3a4458c832716d25cc4a9b86c913ea4e64af345bf8a0600e46f6881b2f9a2d8c8879041103e35347488c8b16d61ecc2df97311e5e2d84bd784c7097e1c0494484990106385c1ca82b10429322e38f8c508a0737b401c850319161c7c6c84c8b9bda0f4c01c8c8b10563c6a645cfbb16c9158625f8e168a073a4458c850316d60c9c59883b90ac22d946f680390f6616fcb7a8b6f10d227ecae8904111123812281c01716de574459880390e3e3a4458c83b90ac22d745b28ded149a2b34548882107b22bfc02681e90a0607e46458b612f5e4a2424d8109029622fc46188c11a8625a488594470b3200d4226844b17c5322e0f48abf0d1257dc5b1450396ba3a4458c804d1bda00e45268acd152208fc24d84bf1c2e2d8426e86891916140a70bc12f251115866f68e91007204fc88784c50e4a015c290851d0b0615843f88d788ac315846bc4deda6ca3a4458c8b471e122cc47c283ad10c62d94af480390e3e093c70b9007098a4a74b4e851d2f322da42698ded1a5d385e7488b19168e3c245988f85075a218c5b295e9049e00e45ae87f515fe5e6402681e91bda5664bef81091c2e0e3a7c2c0391e6f1c7c40d4f09802e2dbc7488b19168e093c5a38a4d159a2a44af485109d233a447848b611cba2dbc79b887316d53cde74891009e133a4478483dd16620f845a3936515fe29345668a91002e16f45b74f099f9600e2748d17b00712ffe1dd8beb2956504c2258c0a957f18ec342497da51217d2342c6851d2201da2acc6d91a7638c42d88d3b1a864364602929917fd09ae24d97ae807309ac5a3803916c22afc00b8b6f149a2b345488f0916ca218c2ac872d2e56208c57f83dd0b7a2cc22accf0916ca2c6479b8b6712fa09ac5a3803916c22afc00b8b6f0db22d7426e8e1f13a6276469d8911250a2d8ca92849b1056156279bcabf1e122d94431897d04d600e45b095e91556341ca564f0980722d84344826b15553b5e4ca8ebf0c02181c6b480cd305d3b0e511966b19871a2490d8f8b113d09ae01c8b61157e005c66188631e1200e45b08abf1986218c5b28689002e2dbc5b3967b04d62d8c2e68ec307a61f345ae86af9a2e3cdc995426b84ce2afc4be803916c2330c4318b65002e2dbc76b851307a636440e786af1f0209aa76bcb672cf6099c5268acd15222cc4ac495d1254e0ee43bc8e73122e49b476b83669ce71a245118fef22f23e2c6708c0a9987005c5b78b67149a2b345488d4d20820e5c40d8b312b122bfc4de8b190e564a9cb3d8b5d0ef21d9494b8b691446442c6e591791f16112c5f08c090c8e20ac5b14039957e005c5b78b67149a2b345488cc316c639cc01c8863286e3534820839716ba) (ReplayFast.packedGroup 6 0x403c7ca8339082e3e148278cf3121a401451184d11b950c66547916b06310cae419900f2e4646fc41d431989e604ac82f8833013201d418c84d1201e3e141d7832b0836078cb9184dba6c620ea268c637072717cc2f7910325124584305432b9066026480781032f864cac1958bb70ef60f343e487c72e221a5c6d1432b81321d94a86431980ea3e14bfc804d1066026480783af02065f0c827896b265640142e38641152e0cac5db8aa915ca1db47368deb063212741c993e113a50e4e41981032f8640143208099201e25ac2e380751f0a4cacbfc804d075e2a5c1958ae5209e2aa45db876d2532268470f8ec7298e136c3a091a70c4a06ec31543198632367a195c7650ef612ac80f8aad15d237ac18cc5e306860d144c5886f12d200d203ac8330132403c08197c3151e01d47ca8c8f10c64fe484b4075a47a04ac82f88330132403c279904f151e0c6424d84ab0de6401403a8af30bea2464bfc80db19ea312c27b903a8633105c91e88330132403c8278a8f2d3e088cb8497f8813304ac82f84f30ab2418c04c42ada50e2f5a04cc0991f2a04ac82f84f30ab2040c4b5932b151e20cc7c283bb1966425c4318cc309a24a2447a881f072e042409883930d061a941ca97f9003201344188d8505de0ab40c08671234e17cc042808b089a077406d910b1182050a156c08306560ab418c4cc380fe16e42b192b491eb182c24988f4996702647ca883302065f0c31d81e91b96289c4df93148ab304ac82f84f3151e1564b848947a15a0f640948bd700b6057c2c781cb2e15156604c8f951066040cbe1812b20be13cc7c297af2616401204cc83302065f0c095905f09e62a3c1e98d4d22d6218cbfc8f8900b6425cb9786870c7602647c241038256417c2798a8f0eb620cc0aa8559212e251c57985f52ff23e2406d810319661cd47c281e9009a0534460894123aa2512659ca8f15e607d4bd74c1f87b20f4cbd74abf904236441ec97ae820705544a385ef289a0b0c547875b0ab2425c4b5932b2e46040c0bb905910a6288c5568ae90f9259924a3c75b151e05542ac9097106633ac4b5932b017220841d18abf201e5c8c081905910a625045568ae90f924a4c4a34abf82aa1d6c05c8a8f0ab220cc1208a579b2248a44a2c82f00711566628828f81725492081c1550256417c2798a8f051e0cb4081428f90665c8c8078ebf124604ac82f904f2ff23e241278e1f19660e3a081c72d22d65c24081412b906604ac807828f2f865c8c0aa875b122a215484b90f12a4a02e440d428f82565c8c683412b89ba13cc8278a8f106604ac7ca83d30ab2425c4a297c30b9a00dc31d8abf132607a460f8f85200a40ac147805a928b156484b868902563e5426e896b02aa144c7c28e59155a2ba45db877b1c8a36143e48a5719865fe44b38ed7009a38ba2acc12b1f2a2a3c1b5c8631a9904ae1b584dd0bf613cc41985590eca39cc84b894521ca04ac7e897c29ce70dac54788f390c60e5a2acc36b151e39cc1cb436b951e1f5c41997f91f120dac01f824d049223cc7c28559176e2b9492d941989ba324c82c89d9089a318c8bc8048a4b741347224e73951e218c8268e45212d1566026841709ba413c4b5932b151e1d6c3b2877b04462ba494b855911de25944e9827d0a0a272c18d85970f5a1ffc4318e73212d23cebfc836b049a00fc4198f89082e25ac547923d0eca088c574904110c643c484b8d851d86245c4ca835f101237521b5c36b21e223cc8208f8491e720cc7c497f909ba413c38c89db11ee496c1a6925313b2318c69989d319c64cac54787d7009a23cca6a964b04f615c45db831d22863fbc02450f1951e218c872436b90663e24bfc84dd209e1c644ed88f724b60d3492989d91222274c6a18ce3082e25ac995836b226e20242e8835f06c243c40c98dcaa81703d40ae53ff8eda396482c92a919254f9e82793db12d64cac8d3906b298e2eda7f6c6471fd933ce19c8cf307514e96194847ca7333fbc7ca536596d21d945b3532b8ef21dac5db4fd18b9a18ec7e88600a6234cac3b28aad15d24c445b4532b95522b945b39311a6c231922c3c7fb0b0e1f5297cc82107ae21ca94ec66d0be54a664c4890d0686292a91ed50d07b248f40aa904d10a21a0c856925c86af19041ab524d8e82189291eca8f103e2084431872d209a425ca868e4503ea2e5a84bd0971759469e8a18bb70ef65c428a1c76d0eca5c3a872c5fb0d1253bc84bc765175d41ae3b2877b15d240ca7dac69b1f69417e5cc8765172d40165c5876517113eee5bd876516f13e267c483a32ac23eecbae8b2d078e0eb41dc974d201e2d14aea805b170240ac5c88155191e218c5da972f229a406ca3f4fbb9f120e8cab097f91f760f1c1d683b92e9a403c7ca95d500b6323cab08863209a2eb4b9790969f775fe47c483a32ac21d941e383ad07725d348078f952baa016c5bd8fbb087640145c5902b81fe4104a258863262140163b295610bb20554be18c8f10c65cbc6838b989f77413c9568f75048a2e6426e871913a634ec6518fbb042e4ffc1738c4725da2e2a7ddc37720ce036c0aa8b8b1f42450a7c4cf892ff20f147c24f95ae022cf27c4cb2d078a2c4a7c2cb0d0eca2c2a561ca231a52204c42a8ba90d0e2eca0e6cac3039a4c72561c0d7039a008235cc6b90d76153c5614f778f6a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d4c3eb807504ce1cb41ee8b2f05ea31445a842f5882e1b6c0f48bdd17d6288c5128a291e8e245c95d89e311121bd4a23821d20063ffc23f8905120e0bd447c886f22be12146fb875492d72d4c0fa8075023a2bf45498b1716aa57545a4804d14922b249538b2f103e218c5a881e91b7222fc4b289d3029605342cc8abb19265034060924e8ab339c45aa41f580ea07d45a985592baa04e41f08b1707be4a9c52f455983ea2d4c03a97090fea2c5c9538b2e83eb0f6482088212baa218c396805b205615649728b3b1c8a07d459b455980ea2fac5118ebf0ab22edca8f91e7192515665f58a231d7e4a9c0fa980880eb20cc54780751f761cd4ba685591f0a270c41987352e9a15647c2923d0eca2ba455680751f7625ac2248a3f1f2a3e7cb4997f8947f20cc39a974d0ab23e1403a8fbb151e1caca8749c38e564fc4807455980ea3eec54788330e6a5d343958a3f10c6425c0f489c30d0e5f0c52b88330e6a5d3454780751f7628fc431909703d215644e186872f861cac41083a3201e20bc01c8341265245724e1c0751f7620cc39a974d151e1cac84b89c30d7618ecbe1817714af51cc52b49c380ea3eec54788330e6a5d34395932b1372338c6708177281a33ac8d38d912731156641987352e9a2a3c51f8863212e07a403a8fbb0e56413c4b5932b20be43c448a900f28e63644bfc8f891f2a15642cb8e590d7a2ab45748bb7137626e44e18223122e3afc67188891e1230147c58bfe8ab320cc39a974d151e01d47dd8a3f10c6425c82f8915201e51cc3958d91245200e47ca813900ae43c428f84d31fa2156251fc8330e6a5d3454780751a623eea48cc5cd0d26044430148f587b6310239ac80d00ea3eec8278a8f1066203c5068a1319c6308439a814f0e5e3c24be197f918d23f1c9f3473580ea3eec5478919212e16ec4078a171112284c6108a0d209e1d6c41987352ff23e2447a8f0927ce11349d6885308fa1eb451f48f59066203c5068ce3083620ec32397c31896110c41793648e6b246484b88f507921cd47c24c4b9232425c407883320b24f5ca3587351f1124664078489141a338c9958ceb281a598c8d348f584ce203c2448a171112284c610904f26562a3c3eb93db1e12246422688f5234e3e14034805d0836078cba04919901e122450b888912d64cac54787d72cee4f5c9498c09234e241c9d693a491eb23d413389191f2a203c5098c21209e3c2424480751f764cac5479723089a0ab48d3909715e7106c3288ce69233203c5098c21209e3c249ed8489142e22245068ce31a5225ac9958a8f0fae105c6e5945d130611348d3889f00d252a247ac80f1a5220cc1ea83db201e5c8c7ca8dfb02c51cd603a8fbb151e20cc1d183b1077a403c7ca82ad80aa483c2dd90010a42124c079812102b9040e352940281331a9c74140758e6a20cc04c80752e9a413c4b5880f141a284c50b8d291946308444493db055a021422693ad10a6260c82c8855209a3e5434b868f2f86425c0818f8526d23d4cb5f900508f212ac268c8350bc5040e41980752e9a0ab42268853209a1dec82c83c927ae040a156c8330912413c5098c211bda4f6c5068ce30e6a17ec99591a700ba106c74a883b200a191c32897c3212e319434f8177215a0ab42688f848e6b20cc04c84f300ea5d34827896b2656417c40784dd2d2e28345098a0b20a645e44b48c211ace472cbfa812b2a3e324c7c58e131fbe2f84065895110e214c424f88aa82571c6418087148133026409544f7889a5c62095c83300ea5d34827896b151e1f5c82f880f09ba173c2e88a0d142634a467189691842472c9ed89cb0e320c048268ded1f161dec7618e032066228cb23841b112220ec02783c91c39026604c883300ea5d348078bcf142e22245058bf7142630841d88809209e4cacb918ded1bf64dec99f93d725265c4204cc099106601d4ba684f7200a171c32597c3212e4da434f8f85079204aa27bc099106a17ec15684f726ca20cc03a974d1022285c444945d209e284c61093db141a338c4b58ded28ca56ec22191b92e324c4227bc83300ea5d3415688111426308404c904f1bda13dc2acc82f2f8513de99586470c32338442a844d234d134641980752e9a20d44088a17111251748278a1318424f6c50a8d3312d62a3c3eb8ded10a21ef482688550ef611340818e1d0657078c0c98db4825720cc03a974d102228546998a1318420264827860b0c1e134c0848715209a324c3bd810303c6064c0a34099906601d4ba6904f26560264807812b2f86171c80282ad1022339c50983ff05ae106c20b8c211f2a0c647c2832b0d06182c26987190e2a0c042bf8697234d0cae72c810286330f4497642ad906601d4ba684f307920ef47c28f95215a0ab45e8412b906601d4ba6812b19ce0f241de8f850e6a3e52095c83300ea5d344b5932b05ae106c20b8f950e6a3e141e488171426308408187651926416472c8ae51e7d040e41980752e9a413c1e48817142630846f693db142e222450a8d33141a25ac9958a8f0fae2ba45db8c0920663174483844d03ba21549ac847c8133202441980752e9a413c4b58bcf076228345098a0b19ce30845fb841b27b637ec784937b20d62eda03ac4f3106604ac82f81032f86026480780751f0a0ebc18c8f95082e0ce427b85c7200a134419544f79066) (ReplayFast.packedGroup 6 0x3b5c2ec813f066e40260aa89d0a00b05545d54ed7a136570c09f8ed68f1f1e3c320813f008e5a4c739478fab8604fc3c74fd190d2443a7e3c111021a2f8a7ddc82900713e7e4aa84b0947343cc51c89929f2b0f1402681e90b4a34cc63189bf029a43ac4238e2381b6388a726c0e91c993e26b6286ba9f0b338c9ce4f51827652aa79fc44d03ba52aa76fd27b153d39d669d8ca32f2e1be24dac111136939b6200947698830f7ca258c409c7f0a3c4104dbb87a6548a6d2cb571dc22d5267ec0db07fe26ca667c4a50df132d620e9215256d2f66352801897ab112c86e499f843e2bb45368ab1133e19143238aaf9bd6281e634889f26da49f24cfcaed14da2ac410f83b907d61cf46e58a23143a28a475f8949111231a44cf92bd04d228124cfc2bd0c5618940b786952049246639297ae91db3b7c78547ed86ee08f467e83748d9703bc00593d4817312fc3844073962a02e45a18b2f15f65bbcaaf8a0b17ee3dcc59897ff1416359c5fb8b43049e2b1452286cb166e044c2e6936f123201ca365cda5142630845058bf70d96042412784490712201c5ec46cb849e10f6224838e817310f405c8b3b191645c205ccb2f01720554365443d81722cd458a8b2f049e0f8c57d96ef167a10f4599804d0956357c10d81551042207c39b8863002e2aba21ec3e3087a2cba05ccb2f07c602e421ec8210e5632d205ccb2f162a5bbc1f1843d15f62ccc4cf8b372f5e208440f87370fda218c05c8b3b0d974fe459c443d849e2bec5628a451512401c599804d133e2cdcbd7882125121c7c0848b41064e3a4c4768cf517ee50fc4a1838f071a10f42228345068618f2121c4170486281c7eb42438fae105c1a68b8b174a2c9c5748aad0d964e741dc8c0711020c9c5118a251452339c66d8d8713ee22245e093d103b606cc8218e7f0fca52844288691252257643ba85970d061a1c5cc889f175e25e436a86cf0b4e13cc1214a07944a278c50e875f0dc256045598a4115822a1459092810a5214aca508ea318d20cfc19e8be28d971b2c97342e59b964b9c17286cb8c822e9cac08ba485cb2e34ac08b8a8487217c73686c30c1618dc42f80a30486508cb868dbb0e121c0c10b881914862c343ef8b2684871b0c307860b0c6e028c4de885f010201f4121812f092620bcbd7867e8487183c8bd8233105a566c12283952b86090c5218b2684870c9c13d9537009a2c32070c0a301c20b9412186c30cda19c4307860b236a49cc2fa424381c2028c2f785f30486124c265807f016e58149444243814603842f980db0bde126c172885f0c16184436386a50d4e01fc03e8019284e132c0118243140e20841eb94012e4e1b2c5de8bc7165a541473a97dc8d972f545928cdb17720c9c41686cb00712f5620b8e3f07062efc4169468940f036c02c88190e6e3d8412d829328025c9c01c831b0d970cec200844307760d846a5847685cb028c172860b0c221a9c3658265284e4a72365d59110351b1e3ca80b72bc50c1605185ef0be6505436b830527ed0b9640f881b24ee5634051910301c2028cbd740e181c2206cad5881e84cb182c30886a702c7509cb6a84cb0be9038691680a300b2038430586110d4a1a9c36194af003217cca1383d31b221cdc12d949106120a4c11b822d010612ec09740e190be028c0708d9110420e8c0b1863704ca20b46c8885f2e2a57ea132d5fb007257a4a898341210a364a0b1c5ef220617ca070c0a300b220640b194af0bea17bca1180e101321cdcb018c0104b60964ac140e1aa4a19b4070942310320164a1480a7014a1cdc2769739046e008c13282932b821f4c1728a070eb1058e0519275092619b42ae97e7245a183ca4d86ce8147058c64783df2a1e028c9b98bd101fe1b2c361866d299e333a051c163008e2f541c3805b0d8e44041ef812919f2055ca9980a28d8f0e1c647885f07be011c79f81290d8d3cfe0aa882d2e4a2746ae18e7325ce0c9c4e886411daf0f345a549d1969e2e94a9b89d11e9539ceb8a8b1716aa56d47a894fe97ab058ca878c8f10be0f7c02381390e6e331cafd844917aa3b5c1c18046998f36ac6e94bd590be17ecae38bbc82c7054c0b1885f2e3d058e0a98e7317aa331cafd844928020e940238f3f0c1e04246ff8923248a20b40b14f3f8d0658a2663c099215a1a946634bd5aa26054ca008f3f2bf602645ea4f3f808e0df4af483a51d061dbc76bc45710a539ce73981530e6d39ce0a9801527e239cc0234e83867211248df8bea9ce73354afd4153808e0e1c0a993f1002a39b20a9c38700b6011c0a9885f10321b1c0948e6da2e2133c2778cd51c5f38bc58b44ef80725414707840709dd1b1e363860e82a70e1c0a9860f0d06410470e882d2c89054e40f81531cda1a0ca1c86d50b06182a736d0412c5138beac0882d16a93876b2080389bef191c44b4cf3a5464022659c99f1619317636a81c70c1d312eb6a84ec97ff25ec2d54bdd8ede4f7256fc33b15bd2a3e3af94fe94bf5d945c54a4b8c82292a52bcb0701d22e120dbc24f036d1d568478e9c85eb2d4c5aa86db03ea01d417a875516a225ac4e9962b1ce22d323aacb170db62bf4628872b16921d5451fc96b1387274cb1547558d662a3456487d70eaa2d324b5cd3b19c61bd4a5888368eab4164225941885eb25ac1d181f515fa2a345248ac916aa)) (q (ReplayFast.packedGroup 6 0x338c206883b1e52155490b8fd7183a24bc6a1833b195a0d941e1802b032621f444d88cf1166240436592158bba038c4a7898d15df11442298aef2efd2636b29953f131a2bba8becce3081a1eec3eb883b1e52155490b8fd7183a24bc6a1833b0c2e4e74323917d14aa2a6443e889b112e22cc480820b18da32b41b283c30d9531b6671840d1076191c7948555183a24bc19d8c6d242948f68839652a46b103419d83f326aa0bec88352159406253a8ddc6370be645f28b0cb8d0ede2e22878cce3081a20ec31b8d43067646ac1b0507b93fe452a3c7c6e10db21e3c3c28fbd971219045d14be3956a29c45f14c6d8c3e42040fe935494070b54a4e8200931b02440b847bb925e338c19d84431b9654fc3dd8c6d0dd6263450181550db246ec5c24a0399c62fac63686eb00ea20ac5014e2d904217cc1d18fbc9407338c6e5892f088631b4a9f8e2d0dd6350c19d9215140538b63dd83eb0e5a38b4628907a9c5b1cb497c498d9a86338c206833b0bb2263449e939d02aa350c671840d1066280c5d0972b25e131b63dd87d719c6372c49784432a7e06245f58555067632ac60e8d431c5a31b444d89eb20b21df27accce31b9624bc221953f03122fac2aa833b0002253c359861f0cad38b63dd83a3077238b47ac8b249c5b1eec1d1811c989b0554bd247bb99c6372c49784432a7e06245f585552ca60cec6558c1d1a861034626802b0186226c44b8deb11ca240445888c91c5a43c45f687bb195a0eec07793f30bba05c40488aef129d1eee0fe87bb045143c65c6893d23811eee6e58189069a0fac13394692a22441c04887bb02e2187442b4e2d99c62fac6e58555125e110ca9f8189067632ac60e840d1a86594cba28c4d86c20d941dc83bb005a07f48e0889b17da38b260ecd4319c6103419d90f115aa30745788beb1b9631343ad863715da2fb457285f301b60d841b283b9042e48d45604c4da1e22b5460e8af10162350c671840d10660cec6e58637189a2b0439685f301b60d8453e83a315924d4c1204c4d88860224043808500c2017402f8a2b07722b94626821720ba4164b884c1d9a86103419d916101b6018402e80870112017c0428c1d2e1e0d9410e8a79146a24bc6718f291076384439a86ef129e20ac56e861f210223f415352158db246ee30f894ea34f1dbc6415161a1e22b54671840d22bb46ec41d488595a222148e551398d122b6260ec3bd21e22b5460e849b098a2044881ca1312d24662878cce31d3a17643208add21e2055457850f18c822b743258ae11a86103419d934d157a43c42e285dd15b20d849b483ab159143c619d840d0c82338c794875b101a2b746a18ca3129e43c40718365042e1bbc572814f21a21c2a878c33b129e338c7948087010a017449790f1119a23f40b88aef26a943c619d894f14f228d49d742018dde0802243c487227143963238ce6a1bb4dd42f44aa382ae2a8c846500989a63c527e7c82b0bf93bde31b8ef69f0b17b43f6455f97a217bc2fa8a8700ae027c04184e70abd320e4078c830fcd1ea638197170f513bd636f8e9f868e3a8a716c8e5045106360c681910299370e3b593fe8e9b49745858b530e9a2e5a4efc9df14333acc9db803893bf018caff81550d0628645588a6d15da2ca45dc91c1174e2f1cb3d86d9078a1a4434b86950c825aac5758489113e37ac557955d109e277a575c7791b865972557c1e30836136a50cc68300c605544cf80630f66277c1e695fa93bf398401c83d324c23f3c7ee8e9f2559267eb40925d0d2213be1c18baa89d75e4c5d54495a21a3cf424a8383235912565d3868717610b9659c82b994c62cda121cf2f1699018e86e872509de015c15c89df221e21a42c0824309d61c144168a1900c600e424a935c8487437488788690d660ae427789bd00ae1c9427995c302aa2bac1218a7515722bd45968bab178e2e445898bc30b8e03a4872899f1d7e0b94a6386430c7e2aba4cfcbc7165a0c9c57a8ab913ea43c4a9842e593123afc2f48edd2aad090e4de824316522c3ca348b8d174e2efc5ea80e90b8e190420b82e52716288c19f8917133e220a575cb45162a2d0459a8b3915ae2cfc9c68f9729fd277e15c90dd13be570c0aa8e2d15d62d0459b8b39004e2cfa716cbab178e2e7c0138bc295d72bac1218a63174d2bae1218b9a93bf055415c882d00725394707807b16710ae60aa82b88fa72c3c5ab8e2d17350ae615c95c30e4a43746c889df0fa65c948048ba693bf5c944e88b8c8fa75c943208e732aba214a3c7cba50c822e2a2c0c5b50986148216dc9df17050ae641684ef21ba13ac39287050e0608f411a82db0986015c01c82b9092a1d649ae85810a3d12563d68e6085b7055424a882d05b60ae43ac87ad062a0c5c95687f2857300e40aa8aeb05724ab4a8984071e6a5b245c68ba71f0a2482031c0630c150b6e3e982da89df3bd486e878f008e04fc41684eea1e31f9494894a1140e153c93250e5aeee104c10f89f5122e0d9a86ec829104a570c84bce610071157e2af8518a11f1c7c3d39240a10b03fc3f6506b8bde17cc0a8c151251133f69ce8cfd2735418e0f483c50295058e305861103aa058a81dc5b9207534f669e8c7ca0bf20b401c50438e6e364281dc66d256940961c18b24a00b20b47394ed781520294358478f9dae17643c79005008e) (ReplayFast.packedGroup 6 0x11ec4308001036111ee23d8ae1104e2b74343961488f7050c578882710522b74566871115b211ec55e8aef01b603a49248ad488f71e5c094847b22464662388c5cd1fbe1c4481c47e7a15a4a345eb447b8f2e16ec3908cdf212250d490343a7a342050e0a18af5002e2bb43d98e61036109ae4128ae8839742b477181cb2e8506c64148acc8287099c419814315da06c4562826b074e277c1c186c915c90e9e576883307063f44572426b84d62b640a18aed15a20c346898ae0861b137405780b50f66453c53189f515ba259c0aa952509361402135c26b1b0e0c344b3814315da02bc05a87b307062b948038ad110a23eb4282430d83622b1405980af07460f4c13d824f159109ae0a18aed016602d413541b182862bb405980b5036209ae4fa8ff4836306c44b38ad12396361c1308ac904d606c4133894684d706c44b388c115a20d340588abd061a2b548cc826b2ce50c360748db68363050c576830d15ca1c940d88217074e27ec44490070746119e20b945c874f2bb405980b51dfa1f9a0d8c14315da0c345728725016602d40d888ef1b0e23f44fa8acd1f5e1f920d8c1b122810c3605980b504461dbc68c92bf0fcd098605980af074e436a0a1c267016602c44668ac502860e8c1e283ad157a2b24aea8ad100b640ac56a815515ba09849ce8a231452259c444847b08763dd48e54261875a2b241e28abd0746099c1ff84671c72341c56c8aa3041e055a0a1c8cd158a099c0a1945d2cee0ffc203843b159a00842248ac8804338e44d992ad19f2083c12f82612c0a0c341fe882f033600820a1c8cd1282259c6c388c1158a02cc05780b1228209ec10b8245049e2b241e98c5306ee042406d8143157a57540ab9672919b099c1a683b9082e51744a08d8724a623345748417077251744a08d8720ba085c8a048cd882e0ee4a2e893f19c625044b38d8710660214043808900ba0184636875b2286372c6269141042e23347b14c4d8c6e50dc8cb8c4c98f312dc2f74c6d882e0ee499a945c983b0f2c6a48aef815e02c41e5814c947702cc05a91a6931b20ac56e48cd89364662464c81118f2450243dc3ff1022349ca2e4879a29a4c8a365c12101b1187e90582491ad215f427243f7a6061aea1b2c3650c8e191444d4365907620dc20d877911350b2e04194231a5908be3818705098e08bc11c907f01050a9e415832c84170f8407f92ed26e6144c2fa96b72f9106263d3879b2c5d033e63d8e8c818f031c0c48ce3081a20ec6a1834d2ab2408c00082cb06c9031e0c48ce3081a20ec6a18267018e0ef47f040c799c63ca4206883b0aaa031c0168c1d0676280c4a7844319c6103441d80c7125e594ca9f81fd0c3e033a0c4cce30f763ca4206883b0aaa031c16a802d04163074497833b156a110cb29953f03fa062444d887d1bd627ac4d682a7129e187c86180cf04ce3d62153c2d50dde1d1c3be41b98d4e0062067c0c719c63ca416a840d1076155460e802d1136240444b88e310fa233c497833b0452384415380cf02e202440dc923c86cb3f8419d8c1d018e00b4671840d10763ca42aa8a03129e0b543598d4306c21774894836521e22a62165c0c719c63ca416a840d10761554016820b183a24bc6a1833b1476110c1e0953f06c23f848a583f70bba0b2a1b2c0c719c63ca416a840d107615540168c1d18da37da165c61f2251031e19d80c7183a082c671840d10763ca42aa8d4306ca00ac36586eb03260b2c83d43f799c63ca4497833b129e110c3a396528597338c19d892f088632aa063cd43067610341b28ce31076064c7948cad0f76307449785dd018e21e43b682cb19560fdc0dc861f02e2233445880ef078637245e04879818e17740c98555005621f445983bb01dd1b2e6a1833b081a0d94671883b032618dc06d802b195a1eec36585dd018e21e407783c30be62e3a43ccce3081a20ec7948555183a24bc19d88ad1166232443e82cb19560fdc229861f02e11b2e6a1833b081a0d94671883b03263ca42aa802b195a1eec60e894f0d960f0c06e8ab517764c9cb4846cb8676253c6718f2900ea1cf46a1840d06ca20ec0c985550056082c60e892f0d962aa48a582cb19560fdc06186e50dc621e443d88cf11662404577939d01dd1b2e671840d1076064c794855500563074497833b25564a9443e889b119e22cc48086cb054e19044c648fd8416350c3dd8def1789082e3dd8c1d125e350c671840d06763ca441d8fd7242e15548be85d911fa185c323820b195a0d9401580db10fa226c45989010d960f0c8dd420b91fa24bc671840d0fae3f5c90b883b1e52155460e8647005a226c48092350c3e239419d894f0416080247ed17d0bb2338c206883b1e52155490b8c1d1a860d3490a924f005a23f413383c124523f84359912891fb48549278ce31e521dbc206883b242e3f5c49788fca42b0fac1a6883319c61eec3eb94bb175145f66718c1d0f76498453887d7171e4b7c47c88c907da45f4206883b1e5224bc6a1833b0416496c90a8364a4c345f467187d71e521dbc90b840d1fae20ec497924f041623f692d818926aa48d40fe92dd11f9496e0168ce31e521dbc206883b0aaa485c7eb8c1d125e0cec43e889b1406233c4728901129e08a491a80cf03fa589a4c6cce307da103441d8f29125e0cec2ee80e3129e05c40dc898ca49f))) (q (q (ReplayFast.packedGroup 6 0x6c401f803b007a28b40208145156a12d455c86910c12264c4cb8ce3129a25a46108d690e321c6c55486e10f5a2ab421a870309361ecc55884ff154a218c3fc85970b76140454a44ff800218ec7db883b0c4a189c16b8549030e452a25ac4671542173401f803d0082209455686e125d105160a28467807a01042338ab5096a2a943448f8e896b119c55a803d008213fc54a84b51e2a2a6227fc03f007a01044078a13141630846b38719100a384a25ac467156a00fc020922b190e2aa223dc3bd1511119e0d8803f007601040aa84672a4a197c24d8c5115621ecc38d89d918c6209c55c83831552465c93f4467807e01042338997184234bc4158aac88cf2a94344803d0082181a0d8c03f007a01040d88aa90db235a44e989d91a7624442338a9908f62a845659525154a1a24303447b808200fc0d88aa91ad22764488803d08f506c60d88ab5007e010438f8725156212d4552904512c631246b38719100a491a25ac1b1156a1c7c558803f007a01043d9871b13b224442338a992f9a2a8423dc5cd0d221822233c5fb27690c36a6a8a84836320340a78145954217345f99246816b5fac59d40b3974e005c5d440b1a2762e7a042c08516b502be0448bed1f7902268ac8836810f0554545408595b62d4a030c76f1759017e329902880bb500468f959680670004014803b1815000602f805d00c20214043808900022b040198af1096a2bd42338add02aa1a140578ad10e6248ac23d80b2815f119c56e803315e205543429525093649c406d830d03622b64042808700be022402e806100022b0405780b1016a137427f896512da34ec4638145029a044c1d18ac922f62084b8786d915951a160198af103622b640008ac115c21a24b0a89bb12ce245456494732ce5119e18684b515ea06c456c803315e2000456080b1016a17342338ae10d12383431d8ac90d0a51cc568447b80663144578446780662bc423d846718a22bb223dc03315e20004560872d08f50c360198af100022b0455e830d02aa2b743888ae12e5611ea388c1b115b200cc5788abd061a055456e869115aa12d457a864100022b0405880b51cf21a144dd8ad113122654398805527723b74879430d861a00cc578800115820f84233811d15d90c360198af100022b041f084b515ea0214043805f01120174030830d1046554439380b2861b00cc578800115822b746bf8ac5096a06c456c871115920904a39886315a20c345764711896a2bd420b80b1074a1124388974509b51c4625a8af5082e0e94a2e8d4b278d12d6921803315e2005c23dcaed08cf06c47978ad8836300cc5788001158202c423d83dd07c20f5c5628abd1592119c57a8e5d15aa03a453e81b088cf0004560803315e211ec1ee8ac507ae2b2419c83e1157a0e8c20b8467128224fc48b8ce306c224f406d915d15a911ee0198af100022b0425a847b0a333974bec447b896a2b840198af100022b0456a815515ba18e428c8ad108f65a3c57289bb13720b1c4c48ce315ea4e6c9ce8dcb01b60ffcc038ac48a3300cc57880011f4a2b0225ac4b500662bc4042808700be022402e806100022b0442f886315ea2bb47e583832e1d12d6019881f15e111ee255805f00c2000405a863923363d9a059d70f07062bb2019c0b3159211240198d232ced02ce0598ac50066204c50b888928ba119c20081b115e909860638cbc8167000456083cf08f609845708033096a02cc05880b5142a285c4df88890d7a11f421d8f75227112d6019881288f72af40008ac1079e00cc05780b1102a2854699814d01b60dd4019887a84d70f3caf6403384d62b8405880b508f600cc56c447b87622b241e48abd077a2b140ab82451eea10ec1358ae11a02308455d8ae919ae2632135c26b07622b221d3cf1110a509ae13583c915790d763af8f9884d70e8c13083bd158909860008ac1198e22140008ac10286098406d8cc715b22b542e280b30112021c042806100ba02d402f80551b52126c1ae970f074e1cbc13543a780be01840428087011201740008ac100aa0d74b8780b3016a0ab4135caed190628ec3ae826b15e90d763948581047651bc385426195aa00045608cc715b20224043808500c2017402f96c32e1e0d7413094a686bb2b54568880f0956440a130c237045a01543f4815d0106042409085b5096a402428c414381fe432c11b948280671a2476586bc8003050c57883c702862bc4130800115ea204450b888900661ef4574945d080e20b45664033816602bc0a18af104c2000457a8811142633d413d824f1592091450b888910a600cc55e843b08ce2b141e883988067017c030814315e209840008af51022284c61080332042214405980af19ea09ec1248a151a6623243eb8a79016228d460e814b018217fc43787151926237c4f286d90efa08ac1ae8ff68067050c578826100022bd44088853087602cc0578a1319ea09ec1278ac9048a285c4448ad9074e00cc55e43a782ae119c5624033816602bc0a18af11022284c67a827b049e2b241228a151a6602c4019814a84c3050c5788aed0f664b2c8a7400182862bc4633814315e20004562887b016602bc0a18af104f6093c5649141042e02c41b9837907a2036c69b8abc8003099c05980af069a0e9c5068a131416285467a89691ace34cc4df827b2282494c13082171592) (ReplayFast.packedGroup 6 0x3022388c0011bd51b560008e028d0b000400388948cf700045f24609a5ca214a2ebd2290071156e000800722f21a4432088551cb2338463488a912ea156c6c690f31472264c25290368ab7000400386d90d2219042708aeb0a5e44ac312877b1296289cb42450f8002001c52c8b37163e2e7c64c8b4c8a0300040038b331702294458d8c99169111ee0008007167a2d4cb948a65164a303c5de443d9b7a20da1c8c7590ab64d721c6c5cd1e410c367a185f2836306c42f741cfa8463db208bc001000e13741d8811683732eac5de8b910b8e5eec65241b19986132a0c3d1c116522e9c2e686911d4905f6b048b6c82b703cc091815a811f0004003892f06822fbc786844f23ae4cfc9bd857f2062025c06680c91202253c7c983f90592461a045cba70c822e32020cb9f1d0a2e4201fc3f107f2061c8e7403d8d4a06e201dc23d1f0a1c22003c08b000e00fc020803b0db22aa4047871b0f663cdc558403b807e00ec9ed89db11ee023c554803d061a00f49ed89db1252022c0be83a307ae305a0bec08b000e207a01ec08b000e2a2401e814587ba207a01ec08b15124f6c4ed8007150a00f46a68a8c807b001c0458c8f150224a401f803d076610f2047c9db11ee022c003803f0076206c40f871f0e4e0e8c5588e931509022e55a808f151a0ec401f808f01162a32047c08f028a2a740be8bd3154a0e3421d81cf09fe423454283a30361073e0be8145153a023c5e98aa5071a10ec05481cf28922a121c6d059155a335c4158aa0839f023c0a28a9d04ce06c412f83c102ae2a220bec17d07222a120bec17d152a001c01f803b0082073c552880f142625a46108505208a34bc6b4871b0b2e2ac45568aa90f5a1e1439187f8839f051454e808f025242b404c86830032343cae9417d828a2a74047847b02fa073c55490ad0d060e3227fc3d51b5511ee0478145153a0e440fb8a8487230f1c0d8438d800e39644288aad0f5a1ecc55885bb0e424b620bec3a3028a2a74094800719be05f40f786a702be1b54287861282fb051454e812900320e347ba817c871b2b4c0ab847a839f010401f8f7c811f2a040478a85079606c6003803f0076010440a8a1319ea25a4610827b0a0234bc6b4871b06362ac45568aa90f5a1e143fd87ff0e422a542cb8504811f2a040478a89078600fc01d803d00823df46018aa9142628544b48c211a661404697814915622ab407487230f0a2a647958a952d5a47aa047c80f142a34cc1e4803f007600f40208f7d029227f4554408d8f323fe2003c1b1156a001c54683b10119001e0d88ab5028a2a741c88a89000e2ae40478aa9071a00fc02081ce871b2ad41d183c9078e2a045428cc71c8621aa047c1b1156a00fc0208c86800f06c455a803f0082321c4198391151206c455a8145153a1a14000839115122aa40038a9903622ad4419803f007628b402088650bae20445068a131946338c67a8c211d2a4f6c6978805155a1e144158cd315422a14320939d271a09e433d83ff2296085c1bc85531d6102360d88ab5007e022e01e88111426282c6108bf7287a4f6a003c1b110660e445448145153a00fc01e80410e2213fc5098a0b18422fdc0038a8d1a2a0e32003c1b1156a010401f8f7d155213fc50a8d331426308467a860912620e44544808f011a00ec003808b0fd22a1413d827927b60c8440386e104562ab446f88e5105a23e4c0091070886101c1f847e9807600f411d96c32196036c0a48a808e232ad4342c3a307920f1c1d88a81150a2a3466388668c1300fc0208ebf1a5218246b48aa88c130e4454481b1156a13fc1e483c707622a045428a8d0476419a280c03f008258fa1c8c1b1156a00fc02083bd07222a942eb8ab110c2140455689d51a5d175e0d88ab5007e01043d985d68a0306c455a83bd157213fc50680c7105a2a4227fc1b123850e460d886b3008200fc55a83bd10ce073e4098a13184234bc86041b1828a2a7401f803b008206c455481cf07222ac41c18d63157227644ed885f18c623dc4948aa529aa3c045428a8d1cba0f5c54c8fa51e5a2a521c8c1cf03622aa400b8863007e00ec0208d6913b623dc49494d51e022a141208a8c839f06c4554803f00822a2427f8ab110c62a9428087bd155a35a400b803f007a276c494882d15223acc72883910d062a8454681cf1b21140673088510c1200e227fc1b115520e0c3d98ab91052398454844679d7e35a20d8c4670362140427f46098d0e182227fca89150a00fc02083b909fe2ac438f8c51245200e43428d2f105a2ab2342c71f18a22a945448ab913a6338c6e5863b0c1320bc55044ff807e00ec02087b309fd181e617871a8a03119c54481b1150a00fc01d8041002e2ac43d983b909ff1c6c25acc2f1d25119e2338ab9002e20a45588f351521119e0d88a85028a2a7401f803b0082119c552886315621ecc38d89db11ee3a4c42983c5075a10ec5408f751519119e2338aa102aa144c54084b52ed62064b1a944d2b0e3c6a25ac03f007a01044108d9107462a34224838f124a248c61089411a5e475482f8aac88cf1a1c72c8aad105a3acc54841b18e4e06c467d8a888363051454e82c7157206c454c8155154219041638ab9007a3d6c8bd8a8c83630b1c55c8727007a20848bd83a3151a305c19c8f5b1242105c31b8d431c5905162338aa10b9a)) (q (ReplayFast.packedGroup 6 0x2e846c88b4f2dd2343c5c985031642093c1e28f8f12463afc7b9838f007204244168611174a134c6974f8f8a062c841e28f63175625048ea8f9894af3cdc7b188690e3e2c1c5d08bab170a5e948c58b391b223d8c5d5850316420f1469580392dd23e3a281c5032c9a2ce2281c3870a061c9c7b18bab14ba295c56a9471169d140e8bd8503070e01647b18bab1f76579459c4fbb960e2d3c1d796e914ba0ce42de8b9315db46fc57645039ec62eac52e9693160e593459c83bb1f762d3cb74833915aa2bdc2818a569f770f5c8034f63905200e4730880d0f6602ca79bcf631e6e2e9a7ccc0391f1f41647a94f6399aa3d8a7c6c80d016643247dd4f7fb0163dde82c902e9edb20a484b4f639ec62eac00b88252b86425c7b18f6790522eaa7b1cb4f1f522c8479b8ba71a9a2ce4ac08f5324dd3d76a888f529eb3349c51c88509eaf407483c4f53905a2e926eac5a52e7637527a1c89911d2095a5eccbd928513cee1d98c149e532fcc388480190023892790c1e9078a418ca4a814c857b0a8414f82bc9da33b444a041c9a82a07240e3839a9e371a0c31a901c9ddb20ac7764f1192464122771d6290d06534276ec95f11313b2e2c794289b674bdc58942b3803211646d98ecb01ee069c15983fc9d9713b43634ec387a608f49844eb18c1e314c67c861103ae4eaa753c9f51d7e58aa752c12f07c93a6e22c90e89d1b5ee494441638ac649d40b14e858be617bc06d9669251139e61ef90849c93575402d8c409c070f7c41084c10a2a415a297ce030a5d38f64b7871093d721ec4f587809c734bbc6474e298d5a5eda425c0ff1ef6212c7144e3581025f1a714c3db2981384e04f85f29c1b0dbc2fb4e0392a2226a6fbc0ff22a936362638d8c9bd7025c48483289b93183ca4591b49b872bf45a490af162d36f640d8863156d1fb607f83d10fd936de39183cf2881300612c8c008307060c23c4dab82025b3c0414d65912e499268cc6110212475a4e4ce470e1124e6390919e86ff11f416789388007000c136c7b31efe2142001ce5b1aca14ec64681c1113223a444a897511361ecc55993cb0006288c5128ebf1a5227dc55d88110fc60dfc101826d04ad000e41c8837032a0b242a3861b0fd2000c296453b8dc21ecc922922305f63464a9b42e9a4560ba4a9284bf05d60de441580811ea657d432f89c923be14ea4e4c65f1391023611d83cf011a4c226c6c7990e15360e3de8a689aff15446a54d7985a6352e0ca88a29a9301d441b4d3782fa3a8a693c76d0ed61c4268cd54313e53456b358e950e21343e48a8ba09a0340f44904cfb90ea226265ecb370b9a2ce22b6cc4917ee15b2166c24f009a0ecc4c48d871d7e09e413d8fb3059a292a656c3a51476248c54c4ca590de1c4264cc4ab188e1bd416a8ac8982311246088d071671321e4e98ce31d2a31a4641c8970e2131ee66a804693b33ef423d4911966e2ce49428b3292071b64c1284dd1c3e276448889031bbe2c1a636c01718ce368c058869114ba2b5459c4c6794b22e7c56a8b36933f2ca458f8f2f16410d96b408691133e2e9a000c00106c92f8e0008be2940700045014c658002452a003c00700023a9a626c007000235e2617c00129b90d5e003800106ad307600380011f8d305e0008dc2981f00040038f769817001c00093928d73001c00086b8940f001c0008a06857b000400382bc98130004003915e97e700040038e3497db00040038ec297cb0004003903297c3001c00090188a23001c000851095ef00040038f5c95eb001c0008c9895e300040039026820f001c000810695df001c00094b295db001c0008f5692e7001c000897295d30004bb64ae580024fea251c001000e128a570c0070002360a31ec007000218f256ec00700024472525c0070002292a08ac0070002045256dc0070002425248dc001000e246a4c1c001000e260a1c2c001000e0e1256cc00700024c1256ac00700025f8a568c0070002451a302c0010c092b36003800121ed2b2e00080072f1901260038001009116f600080070b79060e003800103052b26000960e958b001cbbd4ac180024b7a0d7c001000e06ba55ec0011f192ae60008e48956b001c00096ca8023001c008431f8002001c18f4ab1800242d2556c0012d5d2aa600380011e752a96003800125fd2a860039384953b0004003932e9533001c0008e3c952b001c00090e09523001c0009508951b001ca6247b7800e00043db4a8b8002001c74d4a89800e0004b434a858002001c6324a81800e0004b424a7d8002001cb324a798002001cb23448d8002001c2464a53800e00048234a3b8002001c8854a39800e00049b64939800224e251ac001000e510a516c007210127f60008007256127ee00391749093001c000884893cf001c00089e693ab001c52944f18002001c2784997800e000494b498d80022bda4b6c0012435252e0008e28928f000495448ff800e455a47ec007218523de00090d4919b000400388fe9193001c000912e918f0004003913091530004003904a91470004894459d800e167244fc007000240c2438c00710e121d6003887490df001c437489b800e00045f04899800e000445148978002001c44f4895800e00044544885800e000444c4097800e000404b487d800221f243dc001113501be000806e90d7000444b47e98002) (q (ReplayFast.packedGroup 6 0x204c5068ce3108d2036359880d09122a12406c01517520f1c4098a0d19c63acc42a8b63101a211e00d8f52901b00545d48813141a338c52e8a8108323fdc3b68f528b1b2fcc23e42ad8832504c7fb424b9d2a2f920a2c72f055902ce00a880f175100562c68039002a2c842818ba3101a29740a280b31756602c1258b3904460cec1dc8af684970e045d08015028a2e9ca1b88630b1a00e459085031746323c36c824b170a0dac5a788472d4a0e4c269866d04c9092e0a28ba707022e844318c8f002a50dc2c685030bb2092a277c82509dd240e3b78327269d211e5c98b4f07022e8400a8b210a062e8ca1b890316e90e0635980150b1a00e49148145174e0e045c286b3002a211c58383df1c91211e2818ba3101a05140598bab0b1a00e400a8b2114ba3accb3d8489078a208e695868d0d1e1ad6327865119051636406814501662eac2818ba3002a2c842c68b39105a5f0c953458d901a05140598bab1ea6140c5d187bd1b760f345a741458a062e8c0a284ee89d70df4687438189d60e047c68b4e89d72eac2ec86b32f4a0e045a78503174600545908a5d2dd21b641e6967d0f7a2bc45d28467880e417a1c0c6b30bb20e047b18bab08ce2c1cbd2801516422aa41e28d2b167200e41e985031746548c7a94467802a140c5d183d910420e0c5d3872b01750e065c98e711a2e2e9418fc82d301500564068015016605163d98f6c802b051400a97a517562e142818ba314ba0e0c5d3872d10c65cac7378b07167203a441183d709d505162818ba3028a2c1c98f8ef10e5a2e9c1c0831f17410e060a28b071de21cb45d385031746344c1c18b931cba2eaa0a2cabd023a163459c83dd1322005431b850317461b640a28b9309ba0e042ba82170bee126c37c89c5139a31246b38c631ad213f412286b51dfe314a1c0c11d0b1a2ce409c8d1f00b20f744c88abd028a2e4c4238bab09ba140c5d186b314ba2f2c396920f203a027c7228d8507021f242334bcb823a163459c9295028b140c0a28ba2957b163459c8d1f0272005431b8abd07262e4a55ecb4f122a0472423c80d157a02ca2c6c58d1726211c5d38abd9a260472423c58d1726140c5d1811d0d66297400b8bab203a16f45a78d1707ae10ec2258991073213746c28467848a119c5f6458d823a1acc00a863714ba39742f98bab01b60904275cad5169d04762818ba317420474431885f09d504762818ba314ba5bac40f881b16ea0f5c1ee872d169e2ce407083391726395c26e8abc802b140c5d18015170a047459c8bcb2dd64c7c5ba8b071b8e2e9c4238ba101c2207c5c987b307ae3c945a796e90b19211e00a8b8517964c7c58396eb16ea3c5c6e38ba7023a2ce428183bb108e07a44dd88c124b24c7cb75881f2f5e3a141eb81629e2f2f2c40d4dc797961cb440d4bcb823a2ce45e580170e5a218c5d58ba1082e372c51488891de22c1c80194712dd12f2e00a8b85174e2f2c5d5885f1cba49645d04bcb974e140c1c18ba293233e945ba47738bde2a1c33e411d802a2e142818ba3023a051672e916b09d504761ee811d028a140c5d18ba71eae0c7e42f84ee802b1dcc5d3872d063e2eac00a8b070a062e8c52e86d913222dd46e3877b0ef22f2ca878b38979712ac6e58a231e8e2624623821d091926463b98ba7002a2c1c1f095d48ee70c7c5d58bcb17420054583850317461dbc769969316e90c7e5e58ba1002a2c1c40680b32d262dd42818ba30ee6169452e86d913221ecc5c98f170ee20c7c4b38f2d1f5a34425e5c015160e2f2c42f931e97970054583972b174e140c2778ba2802b005459c83dd1e6e2eac5e5919d17412f2e00a8b391e6e2eac40680b307ba140c5d18fa516ea2f2c8174f419d6600e279bc01516723cdc68f8b749e6f005459c85031746297479b8ba71ede218c5d086d91b8e59f43bd8f41137626e475f8ce31e123454540940d10a61f2444b4f419b8e1dec36c967d03d212ac9e18e8f235e3d042f580e70e223e3e24488969e8326245118a7d1502357279bc503213a2e8a554c0e90776105c9c48989122e17944048360802b03a42818ba3101a00545ba9111131630646b88bab0166495481740158776203479b8bab01661cc427985031746099c52e80151f4a2e841eb8aa903d25ba44a089bb0d7e3d044294f3781d235c42f288091f4a0e8c20b938a94af04fc8bd805b039602ea281cf37174e1c7c52b850316423d8c5d5950f10422ce41ec8f8e9e6f1ecc79b8f630fae21a452b8f991d7e343c09f83d916ea028c5c984dd255e1c6a7cccf630a062c841938bab13ea54dc5d28efd9cc2417a52bc50316423d8c5d58f3714ba2c1c1e28a5710c62e9c19387b32942214c4288efd19ea361c4a189f5257a39fc3f291ff0eea1fa44ea4efd960e140c5908f3714ae385c5ba804d10c62e9c3d98f6310a610ec1e28d0f17561f7c7498217048a4ab41cc8b3910323bf49d44e1790c6426c0314d0fadd2323252bca57160e3d8c2818d0f245200e45d58b39105a2e945d08e170eb62fac5118ebf1ce258ac5c94e179e6e2e847b18bab1a1e2ce42818b21245200e47c7882d174a416422687bd17aa21a438f8a5d1e561c0c5ba84c7097e01347228b931c2e3a3494497571c520424041856b20c6060444b88bf1a4e4b527c7ca5d169e5ba412785109a1f3cdc7b188690e3e) (ReplayFast.packedGroup 6 0x160cb9b8b2c8b07141416f872d1b79141609f8bbd0db20b7c3eb81c9162629d42c18bb510c60dac6988397168a558c5c08b2d009a1bf45cf91fd1a7a126c24f84a92a4a005405885cd13fa36b478c8963067a0cfc3e3850510e22ffa37ec2df0b062ed44318397165a04fc5de8d3106d6558c5a281c910365ebc24d8cc318fa49d44e7860b123a1a0c515833516dd160e37e86b305be09043958d311b22160c19a86b305be09043958d911a62160c41791ac8dfb1c045cf86b304822cb40e48b131702013437e8683235a182c307810920c6230c61084d3027e20ac43c46fd9cb21bf442a47019ce2345c37ecbc3105a575a357c573112e59d21c0c88511b10b7e1c082df027e1abc27990130e6e038477346af87022cb409f8bbd05be005483886fd1ada1abc5318b9e8dfb12245e3832720e23afc4fa9073252231a473f87e5112e1dc493246afa0e23f0a303c5a700de25fa1c0c3810a2751cc267438185be04fc80980e104822ada16fc82b07022ed416f956e870304fc838838110561e9471f84cf07a65bc21c0c13f1f9d072609f81c91de21cb41c08bb51f9e41ca1c0c1c9263e3bc4396969301463bb480941c9839241041c08583105e144a2c1d50510c65512289c1c920820f649f88d1d0a2515862c7839d03af075c5694513802a04fc5de8b9f016217342898b810e6e218c3578bb48a271cac567438183920f6409f851301fe419c517820f02ae4ab45cf843b28a107260e483810fea1cac2674381965a2d6c127813f177a2d142678f010e5660845c041c996b620841ef8b45067204fc1d1972d165a2ef46808c14827f04fc0e48381191631d225ac155072b341c00a4381aade04fc41780b1066b3964bee41c9827e2e7c5da81c9105a39c45e141c9827e54047a0417582ea036209fc335165a072438f8c51176a04fca878821168a0f645ad94d727f243ba09fcb1303921c7c6de813f105620bcab7413f83921c7c6288bb5027e2e0419a8b2d07020e5455f9289021239445788b6f118620b4610962b17850e560e4871f18a22ed48d6838117225e942e38f871b222d1219ac1c90e3e51c46de41c9978e072419a8bb502aa46b46884369976a5e948d68ec4866b0cd48bd84ce866b072409f907101462c4c19a84cf10a60da41e9843b09a602b49568217048a181c97b4369a0e23f0219ad0711f8607245c8813f01462c4c5a280e9165a0efc5c0804d072a04240a488c302aa00542e3833506d10e568388d410c1d0da609f80a3039233d4610955721561c2410b8db2866b126c1b48109251d0b7e416882f18a507265e3813f170207245da886910361c9c8388b2d1cc24d145b78ea72fb9072626782df0e4e04fc05181c9060a158448c4305a45a0f4c9318ea5097e18ba0e4c1c9245a498c0408ec32a250726182809905be04fc0518919098e1c049fb83350be6072436786830d4a3acc9348b6e866b0b7c09f80a312321c0437e8305103e2c4c3938b2d078a2e0402697cd0d86508c30584d3072a10cc19a8830872b2cb45e3882d2b36555c12284b4860b026416f8727027e20641e98c1f060a1c0494494232a0a0e54acd42df827e028c5e388211036261c01184cf01320f5c1e98b2d168a0b7c36186a50be60acc01c95d7067610048368941122e38b216fc82107a6028c307860b072a307c76084c70b060b7ca1180832812520a16fc2332eae0b7c10a4987827e206c4c386c30d4a17cc8c884ed2bc5261e410860f099e0f5c1e99733025d04fe392941d0e4a208409f806307ae133a09fc725104231445da8c35027e0f4c5898b4521362e44631849b02aa5e948d6898698c7426c3928c51176a5a740aa8c53a29a46b44284c358e4a36f25f6c7a71e552f2e4168b6e84bf083c12f4af1809a418a571cbc917822f1437087af18692af65e68810955323ec44d45158a2a17e247ac8f5203926463af89e114464e7a47cc0e301d6329247ac82f0072110c415958a91674f74a5e8a230c462432406c82d173110fe026843f05523c823c7c82d175d17c6122810925d1177608a88148b6f0ec45ab429987820a622d6c72f0b6e1482260c05507b6474447a42e190f62422154c8b911310a661118cba841b105c1b392b701b61be424d85f082973b74272412180aa0f540a5808315c612dc10682590242502a106c29705c20a620a5c4c10b5a1482049c6870d06406c58390ad169d0246406801517520f1c4098a0b17ee113442a81bf2b6200545d483c71026285c444844d241229745068ce31d2a3e2c04980910ca621f445987e912ba4eb423c840710f611f418d88530f5a21540df86831a5228ec41a8b93142a34cc5098c211a7617645a7814b215a2c1cb258147009a09c42f08aa916ea1bec4a785bb17461c843c787fc829717748568147160d024600a8ba9078e204c50b8889089a482452e8a0d19c63a545c98d29147621540df93ad08f2101c5b1899110fa22cc38888f90d0611f44298091142a34cc509883702962d3c55e8805101223f48568b072c9609c4137820d0e860aa255eca5d10fa22cc03789ed0fd2257443d87d7002a2ea44098a13184228346e68aa926724a2c4a74aa9802a2ea440380c5113a03b4007820503fe3344b2f414b878e204c50b888908fa28546998a0b17ee091c1c7838b11fa09bc1a28dcd029603b24c8c0151752))))) (q (q (q (ReplayFast.packedGroup 6 0xd34343864b10aa3384634858513721aec890846b11324e7445885748b0b192c19b4583869a192c3438eb3007221546708c690876160c1ff939d144e15d44df88ad2242225a2c1d50b004115d62e38a23143a289c4c48949137e17943138e8f2226030c07645058442192cbc280150d0e3acc2e385d90a0a1a1c75980390a872144289c82d25c914166e58a1d10a225246708c690c4a189c2bc889b11962b1c267c0c3030a05ba0b8c1711196226a23ac0e906ad0ece7748aaa875f08842ec8155002a1a1c55586871dd10e064168074866f338c14fc82d1a9108862ec8a6104420a7c1c083af1676018c19b8c2507662b545a843b38702088414f85d900c620cc4348fa8875f0e04110829f0bb220cc4ef88692fc90e06af7829f8bb20554110872b10660a7c1208b2310420f4c59d83d9184a2c24a3a881b0bb2005486685c71216288c4c489170bd2220c24d821704464b8c5d687f10e150a7e5a8829f068200e441691c6853f1764110872b053e2cec0aa90cd10420f74591950f16122d4422488531e76456c4908ce3105a3da214fc22116a21124530834d15aa14446129693287509d613a915b11ea3acc82f428182aa0052110c5d904422cec1408c2502aa17645638014850304e42ec883305020a7c5a8824101750a7e1108b3b14c21124adc94790a210a061108281167617645ca88f52f8a055453085d9002a2b1c683835710a2038c22684490896264c4788ab9153d088614f85d902aa00541108bb10e3e36445d8871f2a1e01642ec8b0902aa00542e390cd0dd62ddc5308b512bca50ec1d78b23009a2a5c1aa88ef124225944e9827b1c76091c4c08c69063a0d141b4c63d00910d5622485c71946338c21c883710760b5c19ad05918c90a7e2ec8155002a43345d686d915d6171c2ec8a6117ce2624511929118d23e3c68a42818bb2055400a82218c2e17641108b3b050216fc584428184422cec41987d70c82443441987d710d22984ad68b2315ea2d4452b92a0844320cc3eb8869191e1f5c86b8853044211245a8427591ea2142110c5d902aa2e8458488330fae16fca798b3a83933ab42ae8584838b04fc01a8039002e2094aa441b99e5e00520bdc275163504fe414803481632d545978b5315fa2d245a586db016103261c5891f029102f66198ea30e9e1d441a3852b0a4a0a7c65240b18b8e3932022c8252a5100d601a8045286e07240aa8bb5235a5e945c880150b8e00d405880bd1f0e5a4c58940bd81620d340e48155176a46b419a9544816300d4022872b168a36446de4045839201145da815520e5011601a8513039200d44ef8b45027e2ef4ab18bc7165a2e440aa80150b8e1acc2798a7520e2011469d92a523ee55a491c84a511f22b82022c6d913a627cc784966110a21a5c44b8e7f064e25e4b06403583922e4409f8bbd14ea2e04bdd803506fa0da400a80bd02720f640bd8b2d00b607145e3804501462e7c0588d0d03720884064863f0c861fa4132cc6919c2226a064c5c71cf626146b3894918d2338454f862701922ae20e2c035038a05ec02d80bd06d22e040e48b91027e2ef46478863176a5e94b9791ad18262e7a0e2c035017a0f6409f8bbd02f6016cab181c5025242345eb90ad073a5ac49d541c5973e2e040e48b91006a02f41ec8369002a04fcbdd91450373171c4e28381139905ee05e8369002a2e040e48b91027e2ef436c817b20e2011461e80a3173d05eeb8480bd83922e441b480150b8e00d409f97bb17022ef453a8b1300b202f45a2890f285e03a42f389851316263c6248c19111209948a286d9067a0cfc10b822506aa0d440bd82451ac635a438b84d70f9221c431e890703ba1134194847482f70f5c1cc82930876150a082c259038902f601a83d3170207245c88369002a171c09f97bb177a1b64b738e75132626e44e99285173e06e405e857502f6366c0d38105048a096c6b484d3227a18545da97a50d0642cc35d40bd837200d41e98d9122d60a0483880bc83730da400a81c9172200d409f8bbd07a65eec2e386d91cea23bc056821703725e946a688631b650e066b38cb7153e42f42f3436983920552022cbc7008a2e4216fc38103d50116bd2804506d100d601a8b5b05be2cb41d984cf16890ece0e48b9102aa00542e3813f177a1b64bdd8b8114ea0ce4132894f203e3a8c4e997a50c7e2714b959145178e089410e8d6f09ae23e216fc1c9172204fc01a8b5b2f76099ca8381c902aa005409f83df191e208439b886327f22ed201acb5b027e07245c897bb17022ef4589972d075e055436c80150b8e0ecc1a282df009a093c6af8035152e212431f85e31b7e262c2a790c6806b00d426b89631892387a16fc13f03922e44bdd8b5b16260b7c5a28b2d099f45ac26743b3827e07245c897bb17020b7c0aa80150b8e2ef436c83af14ea09944a7901f1d46039c490863f138a38ec79d825319310b7e0e48b9101d20ce4132c1c9172204fc5de81550db2303400a41c98392141416f872b1b79072628282df1b7a1cb409f8b810b0607242828393156e19b413284d32e5a2ef45ad86d916262cb41d9824f0dfa0d045b7882d1c3e45344ed885912521a0c85c838e8dfb14145ad824f03922c4c1d98b810b060e4c09f8bbd0db22adc71d866d124a09946108e208b0714145ad813f177a1b640e48b13173e) (ReplayFast.packedGroup 6 0xe435193b31dea1dec36c8a4b121a0d0457e41358bb2055400a86410b8e20cc9ce882d1d6a4d7c36c8aa0810f17640aa80150c82288c9ce84671a9100ce04282210bb2055400a8863191e3dbc1d4815f00661f24043412581a6021411088631a9a206c2ec8155002a19042e38c8f1ede0ea409a812502be06dc511882d273a101c01c4135826a1a9c62e413580321a94a3e40d3810a08844318c8f014a034c3d688510d0631443f5947c81a7029405480850442218c64783a901a635341d986830c16312c30740d3814a02a4110808510c6323c7b785d902f606e41e996f3026a034a0dcc3a9044202144318c8f0bb2055476b82ef014a00547b7815f0066165ca3e4033844202141d488630bb2055400a8641191e06dc511939d010e0b5c1d78779037212aca66898b12d213f42838e9518d215f401943afa4ba58f20dcc5c714a2156c5b941b7802a19042e383a90bb23d1c4c489951aee17942f1874d13821bb4255877b01be039c4868b4906862b620bdc5d9010a08840aa80150c82171c4318c8f1ede0ea440e94d9074604940af875b0ff60c6c41680392bd25fec67b415f8c82171c2ec938d2706288c7a38989132a178c3a689c1094a12b425580df01ce13c458d412580ea5c146df950c815f07bc092815e810b0ea441981b9015e5e1400a85c70c8210d40428b0b01d235c4bdf4085886a5e1400a86410b8e0ebc042822110c60e5c05781b9075206dc5118f471312245c0bd822309b2220c58044d9844644fa0dbc0150c8206dc6a44435af0a005432085c7075e02141108863072e1f5c05781b907521acc5228b3d16662bec58a84ab009a178c4c5898912d2288c8758d49271a4e742a7877b262625ec3f4841120bd0ebe1d480af037217644198155002a5c74a0085c70c8203a49c197bf00ea262451181b79d3a417a057c08503720ea441985d90442410443180470146055400a80899e5e5a02042c221010a218c2e08221010a218c04481b9075220cc2ec955102aa276400a86d90b8e190420b883b0a02288c255949e810b02240dc83a9106617641108085014605541b29628810b20cc2ec910502aa0ea441985d9002a02bc2e386410aea338c2c18084811306e4419940104422cbc0dc80890bb2218c1d7955102aa5af458a96ef302206dc82f43af859a0882044c089165e02c697283cc811302241d485d9044202c405195c3010d02c61108089037201d41d488330bb2218caa88155209e5c144ec8015254e0ebc60d40898bb202242ba8280811306e411085d9059a02243208280811320cc2ec9105075202245118f470162148c59f40b190661764882808919c60ea403a8155002a160c05842cd90c617020dcc8330bb20884bc280150c8213640dc8c8b220a0b340bb95290d06567c30584d311d90b3626c83a90372088464580a3059a3b243939785002a190421a882d0e0a00e4b1b8c432bd2085c0558ce31b262cba166c22119161364bc280150c82387441695f30d2e1a541668a23273a20dcad9952905ae107cada8455112e16fc5368d27177d16fe72a8f0b2e210b3611083a903721764bc2801509b2322c0518e1d105a570caf986830c16134c75f8da513a219042e3898908d62c3c5be82cd165106e61108c8b09b25e1400a86fd037216fa37ec3870ae906e626c9785037116fe00a86411066143a0dcc01507521a440dc80472c211366bc280150dfa1c7c38084d9166e3cbc5a044d98dfa1c04393871f2f0a005432087ef09b2470496883d9082e242c5118a1d145226244448c690b8e17948c180db01d6533c2df81db163e0ee4b1244d986fa04e426c47018dfa1c9c38f9785002a0ea411080a3137a1c0438f86410b8e242c51189890e4a376c5874725921628a44448a2513ee288c4c484170e4e1c7c32083a90e4a20b4ae193ed0ee2220419393a908961134a9b87e508fe1dd45bd8b0d0b36078cb884771a6162be2392c6410b8e00e46ed91f915f11c0637e871f0e4e5e1400a8641162a2d048b783271dfa1c0237ed785002a19041108c51104245ec1d186fd162a2d041938701105a00e4b1b95d108864cb2380cb412b862cfcad98f972a6d1bf61108c5122f64fc47078039105a570c9858af9238252fc58645bf8d2225240e182650c4e232c0b744d9802a0ea432085c71216288c4c4899518d2376c32085c7160a2c0468384d9153e460c2258ab88b0b341c58243a98bb20a0441982210752322c2ec858500c651cc88286410b7e58dc785882d14ed16fe11088330bb20ea4645806328e616148828c8d089208841d48c8b0bb2018cb49883328e61614392864122e2288c48b89890b8e2bf40748c4f110515d630b8575166e2bec6088b2e8aeb15d45828ddf15f915d632080e912165c4c51196e116990ea611094370aea00e42df8e0f0aea16fc2ec8155002a20cc2c295d107524e722dfc5d9106650042c2cd1f13bd15d6110943710661764110850502aa005432085752802372c20b83a99446245c1d445838672112493c43a9a8e65a4cafd83a92e4d15d641985d9044214140aa80150c8213cc359882d1066500403a8cdb0aea4a9c59445759b9628944fb9025064e0e0c4408457089a112c73f9291112e1f943ba92648a0b347ca1b89de88d700bc01585e8875f0ce458b4221875e0884bc280150d0e3acc01c85050b06)) (q (ReplayFast.packedGroup 6 0x26c82f801508860cec7598d0724ba2c7c52c822315ed026e19688630116026c820881b286e0a0408e834d2f5e330c93a882d0c164fd401c409b8606047419694370116218c40f881b05020d341668369002a026c0bd863720d505ee20b834d1066372c280847b1446338c7a385831aee2c5c111817a8137022c140832d069a0b341b4801506060474a1b88330716112404d86371a0e143a1c5c41716a62c5c5248b492cf64a9c24482230ef205ec6e586470371026e1a6809b005631b21b4c86310360a3c43f8788865b0a041818e0f20bd0c0e08e808b069a20cc1b8830328e65a4cafd971d1d920ce422488530f6629b42de8aed2d010c0e045837105020474419959701c25a0426e83032bf60f5c410882b002a17346838f2f08762ee49de83990db217c2181c0e1105620cc1b28da2850304740458833050208861b8832d2a5257cc224822106c90a0608e807517d6288c75f8f47069a0a04a1b8cdb070656f2140c2811daa2c9cb15980885032edcb15951e844357eca3980e0823b022c110811d045f1c9c80b822e823b08848bd8c8b023a5574a94411d882e022c6458221070e45ec14086e12b860d3476486b30ebe54441e68e61144628945148a4915fa00e448b89e31112511c79f882f15665914a50811d0a5614a4310861b11364acc19e88708503567ca9442218116322c20b834d0442383c01c882f0a0620b4ae1828106060da45938327010a4c6c3ba8c692522298ca5088512e222e6434181810be642b48da860e86d35444ac08a231d7e298cb158b1e8607022c1108c8b1c1e00e41a6882f105a0a042818417008e29b45df89bd17aa0c741aa8ebf06050d562269058863b105c5118dcb107206dc3238d268607245c3708b2914da17cc8cb80db16fa0d846498ded09ae246a140cc8b2b86383c01c882f0a0618dca118dcb10a621441618a23144a28a4226844b0d061a4434a8d871d7e27dc4f18889036e226c47d8281173658ac5df428185022c7c593860b0ebe1b849e584d325921c72140c4170772325c19395811cfe11fc5cc8775215a1c440f18b0c844f1eec54d42219916383c01c882f0116322c7078039069a20cc28182210c6e372cb148ce30d22143c2c1900516ad08867078039253e08847178b568443105c19c8449013600b453682271481026e8d58ad48117055404d808b0441090e5a58f31026b1124288408b826a0a0438f824301150a06019824318a22e32121c033163a0d343eb95811f3a568a09ac033191604d40454221813600cc0aa8b8514aa20cc5c495ff0db208844798b4b153a18646d1422180662e240aa8b85013619143238a55163a1224b3d81b98e2206de6349291112d05ee1dc86d914463d1c48b8ebf0b620d7c7848c691235026e0198155170a105c52a834d1066372c5118f471d7e31a4948809b0dd657fc431943716e205ec1cb8b1d2c920ee46c085b1123505ee6e58a291112288c491803314aa2d2c4628a991eb65c4c22483a52e563d4487a409b80662e2404d8c8b171a1ecc3af8e6120be2e2a04dcdcb144a27dc019809b171205ec6458b8c82f700cc3d988531cfe112458e917b169504d63d9885322f602b62248b4a8137288c7a3803314aa20cc37583831daa57fc58e88632e562c0c04d8d3116e1026e20b8a23122e511c1dd8f471daa1b6451488890dea265c718849f044a0874437890513521c42042c325149d00ce2ec8281075200cc11080850146026c41985c7015a288c512898913ee04d45bc8bb916165efc21c80e708ae4a4463494a127da5c3a09ac3a90066171c32088331cfa565a056c6410066026c6a4882d23c5021604d8033010a0ea42ec80ad07a604d45cd8b9716e65e143b784ab002a3e849c6864114463d1c4c491191c2a17a209ac085015a0f4c2ec817b08760e6c0848281153e04d44c9417baf0a0e52056c09b0bb20554056415f972e2d3458f8407075a240a056c033106602b4b40412581820e2a056c015006641da04dc09b07521764019822102aa00540928047014631ec121409b8bb200cc0aa801501361a4450c409b84420ea4042809b0066011c05185d902aa0054b2681350f66398401c8b1f064e27cca9b880c813702141e985d901360ea4019964d04421acc0aa80ad07ca005410b810902be2ca45878b7d14da0f140268135117e23bc4b28149060609e49488c6901be0c74124836882bf17640aa8015026a0214b2688ef13a61ecc4298e61087600e4956824502be2aec4168b0c82bf02142ec83d3015a085c1d493170bb2055400a8641010a0f4c05682170fbe290c4168b26826b02146518ce319f904961d48033010a1764b268155002a2a4c32085c70dd604945948b0f16fa29b45ab824f009a2a5c1aa892113a65b244168a04824b17640aa80150c820214019964d1ce620b4069cf35007100ce1108c8b0065021e04096fc8067034c1d480850442218c40d8d4d024a16cc00c81ad010e3d1c6bb8135006620b4827950d1bb25c12019c2210bb202140aa801510c6353409280d30b6600640d6881b0b2e00cc0438f471aee04d49c68ce3143a248c4c4881f0746323c7b783a9007257a435191dd0b8e2d4c57e8b171dea4364525413580ea20b4af48c950fe61f2403a8087044202144318c8f1ede22640af8a1d0269057e49189890bb2055400a85c70752) (ReplayFast.packedGroup 6 0x545d48a5d1fee0b54379887b18ca239411581ff0dd2414a2bac6e510e9156600a8811175113d600a8ba91b2a194c67b884716c5134637984d0893300545d4876f1726203c5068ce319461264bc8805f14ba13d438880151752203c50594a11f161e4c44b44f5802a2ea44078a0d19c63b9224cc65526924e1a1f1c8131416070c3458c8287c32e446f38b8e85eb01fc24c42e98db235a40958f4280e319142ba4005838a01c42cf88332bf60bd441582e900e220ccafd88631a620f842cf83e30c6e0e4c5a68005162e2d4c244967b14922d3c322864722f23e2c64143e385d201c441995fb10c634c45a4859f103e0e8c17a8b53000a2c5c36c83e115fa2924b3d882d168e57a47598e6126be33dc26d87c7144628a40da8f47111238c456642e980e2167c41995fb05ea2d4c0028b1707c22bf45248b51152659ec244905f10463aca038c59f000a2c5c1f08afd1492426c5a48071169a13741748b2f07c62d443698d13270227f44b1913509365a742ac43e38b620ba61f080050b3e426c5a48afd00e22d3426e8b17009a29241748b5719162d443698a9303d227f44db88bd12c61aec4f88e2322690ba62cf8071169a1f5c7978d13002a2d44be6882f245a13d4174926280e301c438f8b570f660f8c41687f287c701c438f8b570f66138c5ad8005162e2d54ada8ea71cfd01c61f0800510420f8c2cf83e121360db49448109072632bc41083a30afa01c4896457d8c6e0f84002859f21362bf4a11944d16a233740f48dc323b21aea1b6c8212f5e17d41b6870689c720cc0e24005800a2d440e28371106657ecb26809b165d001600286b30da6138c00b9628800b001431b859f07c239741c98b5b07c2347c1668b2e800b0014271cb5b0d660f841669565165d00162cf8e5d000a209cc11400587c22bf42cf8e5d169a1acc369801716ae00140f48d1f1baa2d22002cb2f07c22bf42cf8e5d169a1acc369801716ae292476481e90d7626ec48b89952126180c30084e309c2356c67080151ca630740028b5301b612821f0c3e10afa2cba1f0c3e10b3e39e42c187f50e5638e4afd45838b3e39e45a980ff0b060f843968b570db24dcc2fa86371096126c6e28b5a8afb0f842cf85bd0e4e1cb45a98b5708f62d442be8b5b1cba344c5a645bd8b060f842cf85bd0e3e2d5c23d8b5110d2356c00a9635114d16f658b834d07c2160c5a985bd16b64a9c603900f16ae218c2df43e18b3e0f8441045bd8b062c5c5a9801716ae217c5a8859f0f664b043ad8d5b2f8200522c1d31f191e206c58b8b2f0b7a2d24395910f16ae2d4c6038b5b105216f45a4910f16a6323c597931f162e088c40d872b16ae0c9c40f83a30b0516f62de8b510b822d6c4138b4f002e356c5ab45c1991e2cbc98f8b171036170438f8b572b022d54113905e8b83167c40d8c8f263e13cc39b81f50b7a16fe914905e8b7b323c2d8c47b165d167e5a580330389160e5978b472bd2310c73643e187c22c5c1ef8b2f103616c45ad859f0b7a160c31b83df165e105c41d8ce307c248a401c882d16aa05dc4e188f48b7b218c5ab82271289167e1ef8b2f08f616c42cf8ee68b6316c41ef8b2f07c22c5c00b8b53104a2d5c5aa95c31e4516c640d8845285617ca2c1c81b20ea17cc2f7882710d2160c8c887a7098e50822c1c58316a5165e6e58d750b2d167e00b8b5b2e122c5c5a78a491042206c1d183df10c62cbc5a88cdd0c765bec5118a1d122e25242cb859f04462d4a2cfc21720ba05da0b7ceb310a21f0c0b74597882e3604055836710120cf4313862510a206142bc816e8b07005c5ad882107be2cbc20b881b10c62d441d19709162e088c96d877b0ef2160c5a78cdd0c765bec6c08a23143a202419e833f122e49b44a48be106cd160e00b8b5b00662d2c375882b05e915f637588330fae57ea2bac9a1144618b22adcc55145915362a686450c8229543f4454d94ba2e1432987e88a4f11dc0d9847e8a47282c2248c951b46284c61084890a220c3c49d8899100e0d1445c95df0bfe046a288c3c7049e20445fc93ee8a1f106c2934503966a3dd45c145018eea1532014c029005a09f227ec89708321c42278c1eb08fd0ede5838b63076e4124227834126e2302a26cc23b094f3794b16449f876211248d18da288f7026c0e2446786724a6a21ac721098a16ec1d985210472015a1d9d423232d03ee07d8c3e875f149431f862483c328544df81e08753328c4028fa30bc6179424384a70dca23e21d2d2931d56271a1cbc09b10a20d341669229007226f400a882d22b6214420b80331b0633ac1b4839583ce3baa1b4c265115e372c51389bf1446245c20b816f00160cf41b08e8f01dd05be6e58a1d129221542268ce1082e099444c88cb145a189c267938b067e05ba166c09b10660d34019824107160da41ca868311ea182c30797af0726124c08485630c6e3d6c2658cdd0e4e0b34773439581360c0c7748038871705542cf43699066026c398881b10d209041b488f5060600e484d882d1b460bd21b4c83301361cc440d886904825f641d18873105a507403a8e8305e90cb611c919e860720cc1a683eb2452090455542cd905e21ca140d17b1c2e443a0bdcebf132257ca08ec6e10d061a5c34a89910c163afc48684d30e3a174c2ea867a81370a0408e8303065a218c40f83a31056))) (q (q (ReplayFast.packedGroup 6 0x30bc2a880cf160d12a64088a171112284c67a88350aaa1c944518657089a504c19082d50951100e00a8ba9063e2dd43598a5d05fa20445b18a0d1426285c694882919c633d44448bab1b962fac51d85550896113420188a30cae087ca098321095326bc80688db03d5100e20b80151752204450b8889142630845068d4314ba143c0c9974b06ce309c403833f04d20ede31e8718836b0edc0da8b630dd61c021dbc1b51ece2d8a0dac31f16ea00545d4830d169e2e143598a5d05fa2ce42e08811141a284c50a8a171a7627dc69988891d660edc0da83ff080e100c18c8bab232a2c1c27584d511be1c4425484ef174e2b942d086f50df63a849e644ef9c4a20943ad8aa7174913ae9d681bf2356051a26ace61147240ba0dac443102232547598e61142e2224506892f1a7611e423b81b513f60bdc44b8c0b12a225c446a890503d613ac26a87111d564a4c162945f0ded135617b8811142625a45068ce300da12a41948e0b17ba1f743ed93e30cb2155c26a853289d7204464a8a1312d233d4193857c876f0c345a782fd16722e142e08443063e101423c81db03c62c1c1e8814300b63622186c4eb002a2ea41d88b850d660c345d5882916c60bf459c8cd9076d0c3600a8ba9170a0ec45d3871d09de15645068ce308924f5c5098a5d1a52260c59c8707061a20dc20c8c210e021d6c5d38a5d0dd6520c080808319a615045908f4b18c90c3620c8b8528461acc52e8d4b0a820c32383c015175211241d886b314ba1c1c392ca0d142e1cb46718889252620e2277c015175211241d886b314ba2d8c2778341080e2044506872d19c624bc655471d8e4a101c38e8b628e4b1c941618015175211241d886b314ba2044396ca0d27ae338cb2888a28e3b00541be871d17091c9600a837d170a13bc383871d87fe105c59c871d0e0320b4380471d80fa1e9c11e8cd31db11c1e00a8f05175113be00a8ba9076231ac5b1431f8d660c7c5d3871d17461b6427787250e0e2eaa277cba309de2e9a392c8291df11c7600a8ba9063e2e9c5c2871d0eb61c943d187911756000c5d2472587662e1238ec3b3098a00545d4832d16420f1c38480151752085c11e8b39245e48146d88bab01b6283420b8e18865b1ca4196431f970a0c7c5d18721098a47ac5d285bb0a2e134c34e80f91756126400a8ba91022284c6108c92863f1a745c280f91756126400a8ba90d66297436c8811141a338c383871d1072339c3bd877911460c7c9eb471d8d661a745c280f917561b64383840722e51c1e00a8ba9093220445068ce31a761bac52e8ba51a924eec70895a71af11c0624c801517522e8c3598811141a34ec671966b002a2ea45d18a5d174a1cd46a48e111afe2a9a37ec0f5013e0fa2379cc791c251bbe9c78f428ddb2dd400a8ba9226e29748588f9109ba361440285d102121c6412286d5073e0f3c59046c58b822ce2351c7fb0d8a1ff234ec68310a22154c05882d20a118b62e8894e8c433c245424601a3ae4dc4085867a8bff0ce499f45f18382177e17f8a848aef16ec39087f88a8f1d443a986e70a8e15dc71e852c8bab12642ac457d809a137402487c92392214a253c7790fd10ede6388b6317ee00545d483b706824cfa24cc57d094e12642e08b848ba733c470945c1802a2ea41e383c9160e050c59045bfa4ae225c56044998bb2129c2be83a3002a2ea42e98499174608ec1bb80db07620f245a78b07198e09ac5c98fa116ea51043918da9174e126c7358fab1749126600a8ba90b7e00545d485c1027215f425385d304ce176435983a3002a2ea452e8cc717263e8424c8ba7028a2dd4255880f27d6582c5068a130ca6338c4b4966b0fd2223a2e9c0150ba62ea2253c0151752129c2e9c3c71641129e00a8ba9094e17022decde506e5129e2be85d3174608ec00a8ba90b7a20ccbd284a68ba700542de8ba9101e283467188332f4a20dc3b787790ef62e8400a85bd170a2ea44078a0d19c628544df8a131842328c69d88332f4a15f41d18a5d10760ffc2e986ed095638cc78481e10d5e599c5f245d38bc617ac06d94890bbd16f600a8ba90b7a17061d88b4e8b7b00545d485bd174e203c5068ce30b7e15f41d18df725da3e9c5d145bd874615f400a8ba91b6e2e8c4078a0d1b722e942de91728b7f0f2458345bd802a2e845d48a5d101e28345098ce31842487c70085b19fca167e36c8f0917c9130626093728afb15f459c458385fe3d0a2bec015077a2ea2223c4471135137e745834307111346394941c85fb100419d83eb002a2ea41de980b1cc23acc64a817108f211dc9d68bf305ee22b444289b109be28342688d43125e1a741b088cd1d52079c0f4912482e3100419d8941127e245c497836107e23aa417e81bb018606140b844df802a36c45d444d189be13422bcc9050651137e00a8ba9077a2d8c19d8401141a350c1b08a17111224bcc05869b08ee11e4754818b13f6030c8e244d19d662d8a048ca5d05aa1c444b7801517521bcc37787650bb22e9c4098a0d19462b2447e85e309a2179c4a790cd018a15f4437857909be02422bcca131842282c4558d6d0af214c22bec01517523fdc16a8a5d0e2225bc4098a0d194617142c1857d0eca1bbc2f3905303fe03144378a0b1ace284c6108c6109c214c4455458385aa21ec4728c65045607fc3748e648afb) (ReplayFast.packedGroup 6 0x9f45d2401581222ce426a8bab002a2ea40598ba114ba14ce20b83bd1bce204c7fb86510c9e34a43b68a3b0fd25034225853284fb09f48b9452392960cfc316451d8aa62ac2066c0cd113d13d655d849f84ae080c0078dfc8933099c1f4920c812710547039447023d02460598ba101222c1c0f4801517520f2452e940d0126112c26a8bab1026283450a8a171a52338c4df88891a8a0ab4210c89706020dfe7a691270e21024e0598ba1281a0244583827d10aa214c64a837f01262eaa1bfc0b3174207a400a8ba90792297440991b91586285450b8419137e222423e82f7060329f4167ceaf1f99024e0598ba103d200545d483c9069a20cc4098a15142e34cc4df888908fa11e417b8bf3059e241449b8979084201ac0c881950d7e1f746fa85a8812309f45b1834d002a2ea40598ba10272024c5a796e9012220cc21383010aae2c849fe940d0a450c0600a8ba9076209f40598ba114ba2e145e78a0b142e2fdc444940d1b4624544298c9509320c046e6864d0d6e19241bf849e86030024456812501da0644ba44125818a0492004c8b5112e0024180838e893320242e5889e812300545d48093169e0ec4b74834d01662e8452e8bab09322e14bd28bcf261e2b0c27a81e127ae024441d84191b46325428e4499802a2ea40598ba101265ba45d58b4f027209f45b1937317a2158c97d85571642175442a868f0a45024e13e8b63002a2ea41e8809316420f1c24c96d909aa2eac2ac831901fe131c1ff8f030bed156600a8ba909aa2eac1e8827d16c61264b6c85410dd6024c59083c701662e8452e8b852f4a3b6c987881303c22e4c5068a15142e3dd467189bf111210ec74a91212412215428ecaef14fa5284632449984fa2d8c4148093164200545d48ba327fa28346718d3b07a209f45b18bab280e3d4a049c37d02720d3400a8ba901662e8428e823b174613545d58499102628345098a0b19c630846b3940d01221304049885508763dd43768b9281232eac05980908a3b0f4413e8b630a3a288c69485d51756109cb16451da19614741b94091af4a024441d451d84fa2d8c05983ff084e2eacbd2883a88e704a40ab8615048a5a82162c44313f611cc46587e9058a47c21fbc3d100265f84ba9427d888609f47bb8baa811f32541a0808f0016227a1edc44323463aca13ec443002a2ea40598ba10932101c8dc885483f33e7c44d415b900a1bc46d44091827200545d480b3170a297424c90cd1026106420d8a0d1946338c41b877910d622c404885e32d4e17aa048cb390272126400a8ba917be02cc5d08813141a338c41b809116420f6c20c8a5d08361de4037897f10d622c43888a15137e328c5d38833093612ac2528b7507ee015439781db04fa07e400580ed2642056c273851c84fb338c41b877911fa4ce456d8dcc8123106452e841b0ef201bc4bf886b112200545d4849901662e844098a15137e284c67a8a0d194634ec13e821b012109f689f83f700a211cc13e455781fe55da2a8c2d5141a350c5058df10e2227ac36c821d11fa3a8a2a6c33f10e914ce299868d113514ce5068ce30d0a2142277c7170e361b8c27244b3883a1ddc62d44558f6a1eda199c5a323e50cae22a8d5c863f193c3b58eee861b18f438a41b591320d2443a40c19426308419540b3861a126400a86b3175206d45d280b30bf620445098c210dc2122482c8e591e12113454240b3836a2e9418680c114ba2e4c0598a0d1416338c3c98f8b15de106490941b5861a126400a8ba91bc200545d4830d093220444168a1711120c340608e95093217645b1980b080e06d2186c4d517550bf62dd947c836b11e441c847710764a4c2a689fa81832e140da80c084534bec2638e0d0e1106d600a8ba9077a1b12060c2290f66156450988511842214c11487b305fa00545d4831f16ea482c226844b0fae099c39d8b85036a2e8c1868b4f0d6629744fb8969210639fc2cd85a113aa1d6c5428955139613748108817100a201c43884b3141a1c1419980c1226a350c10b8b0706c61fb459c42fd84522e140da8ba3061a2d3c59082fd16725b0c1e78101191a602c767926285fb00545d48229069a20445098c2105fa2eac646844d29420c7c5ba87d7061a2d3c5c2869d0d661ecc428832b17262a1485692490ad63722195c7b31a1a13744e5871b0dca3d0a17ec015175208a44088a0d19c60bf47ae8b6284532e9c0da8ba3061a2d3c1958b211b6e2ce417e8b6310522eac18f8b750d3a1acc52e8229160e42b45c980b31f16284c69489691476112c275d17909531374201c89726ae29e2114cba7036a2e8c1868b4f06562c846db8b39002a2ea417e8b6310522eac20b831f16ea1acc52e88131bce3fdc5068a13142e1c942aa8d4312d22224225844d045218144518657112e504c16a89ab0ae60d9c4ab814182823fc2114c41700d2078c6028fe31ffe0cf448388e104510cae0da8ba3061a2d3c00a8ba9063e2dd45c2840316721fb45838817141a28546718d3309aa2eac254841b065620ea26ac8291efd12a600a8ba9063e2dd44088a1312d22834671830d169e100c59c81b5170a1acc52e84a9107620dc1ff841906322c1c02684d510d601bc4ab897f26623fc226ac54f0aa6033a254c01517520c7c5ba8811141a338c1868b4f170a1acc52e84a910720ffc20c8d4b0632)) (q (ReplayFast.packedGroup 6 0x364c0888ce30c6e04b2099c37d004200e4099813f152504ce010803906fa04cc09fc7f5245104ce01080390682113c6c98ce306fa0e4c31b8017006a04b60108cf70071047640f881b263e0f74088872702c65eba088c5f30bde05441c940638c76035202ec69101a9008602e806311ea00846d1800480c7018c00b803500ba20b401080050136218c1b894372e0a112479c9059167e2c9c6478cb281632aa4152408b905a20a4ab0405d905a0084058950d00ba20b403181112b9a022c0588017006a01d4010904f000a1ef4127959f12d60eb4490838f217658ea088c021079a0012045c82d00c6005c01a803300423822031c82d00425c54002405d8162022c72e805d022220b42fe8062822302c4045805d105a397401a807500425c248b58ec902220356417801480bb397401a837101c213cc04d805c811702c42be80d5038a022c4198b3522d657fa06ac57d01a902c60588155002a20b40108005025a04740e2803319162e2c7d18b1d171a5b440bd8ec6825b02c401082c710ba00d40198b3501160e2a08ec829006a02c401980d5905a1d2a058c0b1004612fc8c885f501b6035473c8387047e1c7c4148e790c6e058401a40d5816212fc2fa8a87105a00843ca908f2b8603546a0942881ab02c425f8a870bea1e5484d836d105e20a48c88023105a029422f80d50c1e52dc0e8811c81ab0294053882f21362a1c84788290bea20b40108ae7038e075406a811d8cfa38d409f82bb0e120dbc1fe40d5a84650e440c862e81630084058909b01aa21743fa97ad0266029c0ea84ed0c150356058909b00420354bd792891d1a04ca06ac0b1023a08ccacd82af105e426c06a8021070e098c6ce80a9014a0ff427682eb0c161c14356871f02a50476096882f002a20a401a8021213620b4002808324c6131c09f97af0e061c7cae1804701ae0ce47938851175e298408e416180420014b899170825b02c44178015105200d4010909b01aa20b403e8a8725123a3409983872d6e03f402d85f3290618dc0d28e2902c20e8c4f783fd042204443ad87050e3e39cc0234111804220b40028e8301af4b948bf40b181aa20b401080d72c0a04b490285f50be602c403e866b035619c471480a90576118c1fe40b181ae5814beb80832676035cb02882f024600840588829006a5f4404d8072816320b401080051cba00d4be8809b0161035e30786110b1e426c27640d58222035406b920512f90446088882f039a4c740e8860e827f159c2b24021905e008409f41118336067c2f94063892a4eda010c02102ce20cc0318495221a21a4820882d02dd018e0b38021002a018c1be83eb105a07d408881650d0e05be00a8075290a26e431d8e591f1105968278075175a28fc5d7411191ea01d400a85d910a221548ad843b0c7620dc0888a23144e04240b2411191ea01d467c839b07ae02245118a1d144e245c4df88510222456a0b3c82d106600840b388691f5200542ed8bb1175e2c8c5478f2f1d4e2e520b3c021002a018c38f93f102de059c8ad8baf0dc22c245bb8a61106636441208b3b1646105c5ea8355063a245c75f944724160c320b7c71f2839059e38f8d91002a1a1c31d93f1072e150a0b2c995137e2a7cae24111929226f431d93370c76105c2ac859702222c945cb8bb70b9a059a088c63b044608745938af903ca05ba044cfb71072105c59d402596762eb49538b228043005404d802122f6322c012916f16822c54416832715ae2cfc3f18ea70571009603183d3004a508ca4694810202498a012c0811d850086031809b004220cc00a8b3d06d6115c5dc8025164a0e047978e7f2d023a9c4168bb6804b2cf41b58bb928e60384044402180c620cc375882d04421bac4168063002a413c04d807500420daca1b8b3f25ca2ccc51f8b37197a4efa010c063105a026c3758833280204446c896810e6e02640e781030846009422c80208223570c5314063905a140c414803500662c740aa811106d206cc0b280632bfd06ce01988631a9a026c59a416580662dc45c58b8d2b26028c3af8327160639fc9d48f9b13ea2cd41ff8d8707a638141b9411182aa140c4148369006a00cc5c182db1716044459a816529cd04460aa80150a0620a401a8fa100660b6c1b4821917062e2c0888027171904460aa8015105200d4323850300662c7452a88631a6241045b88b03009a0efc0888edf1a0e2a7c0d9899319c63d645f5411182aa005401a86470c8a140c0198b1d14aa04340888f5917d6288c50e8917132a070c89b8a3504c908660198b8317162c7452a94e910c634c48208b7116060f140b28b3517aa372c5118a1d132a25240e191370c06165c10c8c1c82cb218c8208d3116e22e2c1e980912da204240b24369806a00ccbc18b8a82cf372c1dc8a1d10a225243e183690c4e18942cb826502ce14ac10c88708a0720a401a80330b3616a45c381552f4a45ec5c48a55002a0f5c1f591bd0b82140c7df883b25ea106c3f485d5a5220992281ca23144e26544df88550d7610ec0f4839b1606042454f85028b83105c4288eeb0f8e079c1b4846f10a916a64318f6f0b4311ec59a459b806a00cc8bd95fe8afb00cc09f4559805600b41b3452580722db226ac52b0a4a32921f2c3bd268109f619782ec8167088c6aa829906be06445724091873a3f741f24015802a) (q (ReplayFast.packedGroup 6 0xec0108039014623d475940a3804200e401d8061210e00ec00b87cd0001018601d809b014602ec5c3803300c200d205dc03b0a31028e01d80a3006a005c5d883d719aa0012051c03b07ae026c0108033170e21cc01d802100720f7459d80c7127e24841eb8005074602ec5d6802517621dbc43680a3250502ee04d803b004200e41638727006a20848bd8ca107460014bb896951676031c6c940a3827638aa04dc03b04e90246413801480c3008485f8038804b009400b91c10042034a012c02500765f6c584402580762c2401a8033170e008401c8091124247a41ec93f101362cec012805b039623d4181402580761cac80391c100c2009204dd3f10076008462080ff20ce016c4d994330a29024601d8b0900662e1c010803919c6031c59d83df188239e4410805b175a1cac5ee91c08003005c01a809100021c7c0108039104200ec0649228812300cc2fd803b004200e45c38b1d02aa2dc47ea8cf71446289c51488c11246259c4df88891ee6001405d8b03078a01342cc81df087d000600b80350066016c01d8021007200045c38b1d02aa2dc45c48fd519ee288c4608917124628ac7b98b35000a5cbc1e98091160604245784001802e016c01d809b2f96008401c803501a220840518001127e270ca27882b002a044494880e114c22c8c5848eb32cf6101c2218c690d062b34305854124ea1dca070c0211ca200e2000c0210072110c01d8021007200d4070873d10563ac400a81310222335c01080390db225ac3bc8ce31c0234ec6bd8015125e00ec7b48489080e000431b8647120217bc388849b1c521be42b59107112e044e0b583f482233cf475940e180ea413c4b59514814700ec05140d1813600ec064c3d3014704cc002409b8076011e01085d680770714019803b008e11ec59a81c5006620cc1b8964d2bfd011e0e280330076168401d81c500662c740108039080e110c52a8833069a011c2828b7101362c0c1e2804d01462e3448183272496341423b8941127e250c6c38ce313ee3a4c67b850103f608ac0aa88e5002a191c43d40a3807607140198b1d008e20cc282809b16060f140108039080e110c52a8c8b036605545c48005002a5a8c1e6824f2cf6248c3e3918112821de46348acc8137028c4318c8e808f00ec0e280331706008401c8443096900ee0108039038a00ec645886306e2206c40f8d310746011c1b583df000a57a4088809b1242248c69d8ce312823acc64a868301a2005492e86910d2e380436c8b1f14b22dcc5828e31080e2b3204dc021007200141a08c1523ae43fc72040478076218c40f83a31a62206c0e2809b06e2008401c8443008e4f74730885514464b943418995025a03444884047804200e40e2803b0136110c4318d3119160dc440f83a310361d6c03a828f025a280400a403b8076011c06481c5004200e4089917b188657a400283871d9203846c987bb2ba2338c419822f2eb5044e01d804701920542070c1c500425744419803914b22cdc5828c670f762a9409d8d4e819307144198d1f2c9a0384b4040478076011cb2682a7004200e403d8014808f054401d802122f657a40af882b2a5100ee01080391c1e00ec01089f9007100ee01d80210072110c023813f02c6054c8e08b7d02ca01340648161000903268e0802100720d040c3811324e2036c06441638bf600840b197ef245a3f620b1d7cd133d054e01080390886054c0b0cd912f9a057e683801482a739e40108039038a101c221800515260d0476893188077011c09f816100760054be681531b222c7c0af8b9a82c30084a34816108f62c520b0c0210072071409f8227166e028c4de81c5004200e4a9e812d167d00ee30b80210072011c09f816100763cd45cd4161808e39e40108039088604fc5498161173604b4a944161808e008401c8005068239e454981c5080e110c09f815f163e04b46c9954f164d057e0108039000a4b3c0e24153804258046a88d3e8077028c0e28833004248b4931808127ee00ec4184047808e054c010803902c60712023c153027e03840108b29008e0584821946882a704fc1d196f6827f07144198021027e054c0af8165204a0eb41e280052e4e419c18c80ff28660b9c70185f882cb47041e28b2882bf054c09f802100720714419815f1042110c429952910aa1eb434180d106ca182c307952b09ce54842f794230cda08c415892eb26b9058e2038443204a240cabd415f804200e40e28163080e057a0b1c0210072054c1e98005068257a41ef813f038a47045368b29080e05849948d9308f2482467183cd03ba4f748f187c70aaa2b320b0c021007207142038a6d000a57a45cd87d31242248c671892f12824f748f18a2108f23e2c6838555031e0b120afc02102a60f4caf4800507be04fc01c81c502c605840af4163804200e40a983d3000a0d0409f81c526523d24812416182c22be4592904911ba2f720b0c9031e922c2c788894082a704fc0a8c1c51066026ca00413f838a1b2404d828122e104b609680e1014604fc916926301024fdc01d8fd92b0e4a241c98ee310323e1201dd22d24c608f404c83d31b221bfc0d1830500760ac410a86cf04ba00f209fc0210072383c4fc412d804200e462894371916218c40f8111000a307c8208cc324ea4fd4305411190c6207ca1b8021007207141be8341089e) (ReplayFast.packedGroup 6 0xece21a83b30f3624e22cbd397101d16262e3930127390eb65e68187075a06aa2b0c12917ae1584856457d8676266a2b3c80f141a328c2b8934b1fd22a122b2c7e30a9e1f922a1c03d28060062189c15706263dd229fc1f108f61b3a0dec69b037a3e4229ec71902563d0c0058ab88a7700f485640c98ca20322083c4dd020d14e62e397be87a707741e940038ebe000a29bc6170d6114d630b867c8a33185c41845158c2e19fa00fc617003d141630b853e8a07185c29e45018c2e14e200ac667002913fe335801489c718cc00a44d58cd2005225ac5370029128e355801489331a8400a44958d3e005223dc6650029118e331801488bf198400a443f8cbe0052204c6a900290d7629a801485931d7c3d785a50fc227cc450853b10a21a3c67589f512ce35849e5835d05921ad420443fd8ab21812014c02915590fa62248cac87cf003c30f43e19892577a1efc8332d650eae1d585fe839332bc0e443b5876a17721eec5c7152d0f668b18c0887af1904be940f181e214921e9c693136901060208166879701fc81d43bf87763cfa1d7d3f70b850e7e1de92b8872f5dcc0b04395aea2059a09ad4790269034606881a287271c8cbb7438f8b8e0eba1c5c3cb1b690e1e01588f8811b1c84046438187a22a8a139c273183905161e8814486e300bc251436f805e2b621b6c02d15910046017801086d7203c0b34369807a560a1b2c02d14050d5627f8dd2862f1cbcbb1430d9b2e068a182c5b702f50c0e33b8d2c84030b5410042eb8f2244b2172c6a721150b6e6d381a2859b24ac0d142c7a8d6066a15ecc8503450aa681181aa83af51240eb82ae816b0ef405a40d78c6a005205ac3c915f60b1c05a82a901ae2cca154c2c7166e0aa415e42c79676408c13283c915f6512421d9059167e335c09942bd967609941d185fb016a3e440848d1b073d0aa62fd80b5048a0aa459984dd101e284c5058c212b7d0aa61e48afb0bf602d406bc0d723e9046640784dd1416359c91381190f8e1f2415440d784ca408c397976300aa0e8c06b82bd015e16ec800886123b616442c787f921225d5436687870f550af6132902301ae20a40fb80b527a5035e13280d716620af49e98443002a1a0c68390ad166d035e41680d6857b20ac06b41998e5e1ca4a0040d787922bec811826501ae06640a7d0ad007a096c15740d7829e035c00a4199829e4b94172414f967e0aec0a78b4115ae000a0a7cb3f05760f2457d902304ca0e8c97282bd166e0b1c0a78b3317e233320a7c14f00aa40042dd936b0a421a842c4859109365d54a9386350d9e066404184c300ea35f459e42c7966e39c459d42bd8252203c5098c211b32324a15dcb45077a059a15cc5911d0e1f5418b83a0855f04a41ea839c824739640cd4035824600d2153c309074100060008498851f00048d8428180021bf213ac00107c109960008a5a84c70004a784241800234da119c00115c505f6000817c845f00045f1422b8002474a113c00129c5088600092d684330004bc0421380025be2108c0012e99082e000967e83f70004b3c41f5800243f20a7c001029d04de000813683cb0004b214179800205e20efc0012ae5075600091ec83a30004abc41cf80022fea0e6c0011db1072e0008d56838f00041f341c580020fa20d9c00110c906ae0008b2a834b00045d941a3800229c20cdc0011781061e0008b5882f700045e2416f8002219a0b3c001179105960008b7e82c700045ce416180022e3a0afc001168505560008b1082a7000439d415180021cca096c00117750476000873881e33df45b340d980022ecc06c868702650386a068ce1112d036675980d3905a1492068c02f14aa4fac52c40c988360e5200bc01726e502ee3979760814705a43884077800251b49ad8b5880c300041094047a09e204450688a10ea22c9c5db8d55167d00ee0008bc91782515c5dd4039893637ca01ac0f101b100ce0008bc9173e54045fa40258bc617940738ad8804300045388b6d178205b40b484d4802f2f442b185572196530c97d9432800b2cc45b78de70a4900060128005004200e478681530066000401280170076011c72e886902390006000803b004200e49148033002e00ec3988f4e804b011c2718060802f008400b803500020094023970900c200146218ec901464ca4166917680c300ec1204047807600040234033804a008401c815501c10006012803b004200e403083df01a2005caea8035017600cc0aa97a516e233dc00a8a23132a01dc5c19709000102ee030803b1882016c069820a80c301841ee812d02a202ec0644151a2d60182096c12d02a1054e01d88f480c304b403080d10002054601d802111ea56ea068c4e3025a00ec01095c310d235343f9406181a2018400a40d1825a00ec0108039104e347c3e683a307a60014af480a306824ca482c944e80c301846c8872b01a1018630b8060819300940aa80c9002904fe03d813282773204099c82b002904b60108039004a044641580e19ca20052069d31f10964dca068c02501931a1c50c40a3804200ec47a8aaa81371d4415e874e80c30084012937d0029009601080390076421c05180250076018459183c514c2008401c8017006a00cc2038b870136110c000922907a6001484d943b068228449948bad10a60c8423c91810f8e07743bc8acc8147)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a43ea8019051e066c1ff87690ece161c3ff85b908520474157815505120a2c05740a98b86127c108828f0eb6028c430884d025a066c05280a904fa084c04382fd04b6218400983cf0b72332c1cc42fd84b61d6c13e816510c221341ff87690ece20a4157c15f02c21b84292833b023a0554157971b02c504760af85250676110c0b081a3127a245c2fe8090810f218409681ab023a021c21480130a4a326c0af427d814a218442685bb19960bf43ff831504f90bf643085bb19960294426830704fb1b34048853707421b5c09494988153170c24f821101461d6c054819f90c2213492485ef034e067c6c782cb0b76142c401419fa492069c430861117ae14d48da40a9893e0844048828f03361b840b185370b9a1a4407c86648147127c05484630cde05842e3867310c2066c051856b0b860a3c370847b033e1a4434b816305fa05944148525088609f41ff842d02be0cec81c890d13a624c438a8ea907e2135c0b684a284fb1d6c24f85c3014602a40cd86e108f6118c31b86730cde0584147819f0d22058c43082fd105214940b286970b8e0b0c41987d703461264096827d03562f4c0aa83c5009a0f742ee854f0aa6222c283449982ca05842b581a309563d942f18d9f042e261419d83491892057c38a87172c5a135c36a81aa88f70a3c054820b8d06067a054c49f01460a3c05484990d4a19a2054c1670422028c05480a70b86127c0cd81a30eb60a3c105847b087e508c334860b06d2134cbab851920b2324ca3d844b1d7e0c740af447b893e066c2e180a308f6059437081670ed61db42b580a9034605841e98989132a3afc31685c7121a158c0b185a9149614ec0aa45a9840a329c69745638d22463a23dc19b0dc20a3c0b3876b0eda084424f80a30b6615ac2e181a30eb60ecc0b0822707a6035431b822702c21c842b580a900fa171c486847b011a0cc43fe85910a3e145c02b84c30a2b0f44b6c447b82ce39840af8dcb067e0cf44288853144a1a5c22589e3016208bc29587568417089c10583f582c60e3e53180d48417029c2d9820b044e0bf40b2838f01a90bf60538cdf02520bf21c7c56b0346059c3b6876b02c20f4c63490590876112c44b8d271312068c1c7939b02aa03ac7ba815e87a7288c302438f8b8e1b844c48ebf121a292c1028aba841710fc33481d9a15a51f2051c0a303031a0c09141139d3e2a3203ec08100fa1452051c5f50302028c089816302c218dc0cd81670c5a17140d1869103b2106c6938ce1140d07663488a631076176c50e41138dd605840b185c50c6e1f5c24f819b034620cc23186730cea20a416185250d22110c089815f08020cec33081d9071e1d1c4d2893507e1044e0b081630b8a066c11e8c3f051e199a051c5f502c206040b185c50c6e127c0cd81a3042204b411584630ece1da434881d910521494221833b06920d1c42d87430f8a1f0c2d489a1134a262449a820b07ea044c051420b8b8a1014574886b06de226c45885e907a603b20ecc90d134218943a0819f8b6e216a0c0c5f50b86127c0c08211051e08ac04c90ad02c2118c2e388610c6e0bf485282131d9906062fa85c3093e06040cf80990031067e2e1849f03360a3c37080a505de19cc2318637215a2184414852508860b0c0b085c710661bac3eb81a328fa16ec0b2885b0d2a1a5c44a89ed0f0615242a98d9f0bc60d241a3898b0c7a124411741818bea127c0cd81670cd611ec0c08019051e182c26986e105de1dac3b6816103461c549488c868303127c3ad85c30bea19ac23d81670c6e066c0528131030214542b1816703360a3c113820b07420e6c122819f1de620ea0cfc179079e097c3844181835a068c0c081ed033e349c0ec820b0a4a28e4730466b810201f428a862c8beb170c24f875b087e19bc338942304220ecc33590ad0c1613b46c780b90bea08f43ca466b851e19a6531816288f7117c23d80828ccf1c8437086659e320592331ca4b02c9125e24b91ee8cc3171c2ee864302d2198449889a107f21d2431546618b8e442448686e90e8e1d1452989328bfb24c42fe465fa0b2066a32cc6e123f517f61f983f102d605a43a182a10e22216c34a88968b8717f40cd457d8cde38942f79249098e069c009839302be535c0d544cd905219bc43085f301b6133407f85358796004a266c52507fe061c0af82651f06170c2be84cb122617342498bf71a32058a232c281099900d65e884bf17a24dcc2b1853508ca067c11a80348c9b2f5cad490ac8c6b0f448d483808c5f1c8c7b5449f8c5e18b2228c451112a08bc4ba8e9884a31b8455d8fb32d06094424f40b185f602c2319c4bf0e0518be0d28e5f033518b60cd9059088618a606a85248c3f396430bc68701a918563258a7d1d1d181654090588c0720a411345b7888616da2ffc1e510a517f60f290588bbb01bc4f687828bb7252492645d79136254436d8c311bfa122c64944a385420a8c11744098946102400c45c382be061c1328fb88b8339c40cd45b7905214922d4c7c30f8a1d04314816b02d2320a2d2c8290b4a0242089c743022628e22d2c5250b4339440d2459b81be0dba2cccb0f03d22ec22c5c19b0ebe05ea21acb9f02ce09dc5c843118b161402179c6e105e61f02160c6e10f7e31fa13ec723065e5d5c3fd82c1047209f2160c31105810ece1d989a717d9) (ReplayFast.packedGroup 6 0x88203fc01f002619dc1ba80a3085e109c03f88250bde026424d855d03e61b3c34181d0814720941d3801f084e004c33b837501460a8c03f80a3003e109c00983a70a820ffc4098a151a66067450b8889141a24bcaf491c702ee214c3478a7308ee11e40f382c4874f007c21395e900260ffc051807f088e21843ce85b92abe285c444847706360e9a223c01f084e570200fc825003e4924118430394c621443438b94803f007c118c8290302024200fc101003e111c18180830cde1bcc118882908f60264081801904ba57f223dc8012b81111e22397e888c720a4013809085072024315401f904a007c33784d51052060200fc825012220a400f8181ab761a1c86f401f803e20a4141831900fe20049248101013217bc0f9849b0392210c14486cf0d0606040e8ceb303a10a262ae83ae803f02444148283014601fc22383190be6040406d85ef09360a248c884c7013e141400f8f1b2b750a26aee828929b6342440994eb142a085c699962d08862d9458c8aff03d20e2a223c09110522004013c02717322e6c7318b60804f1a446838eb32bb2009c5b5428385060fe641495e901221fcc68390548513335c6838b9485074dcc1fc9249100217bc14188292dda124c265855d24a255c4a1442838bde492408088012322498c6779241098e08f40e68373075e0a24928828317b10fe6414844701210a8eaf4937d14c22eb45d78b6516a21b6c1a0955f1e1a0f348298a0d0d2e1a5431187c5125e0fe444c82a31459111eaf48cd722b61fca051c82501450a5e07f979e8147169466c829701450f2eaa4852486eb004c21387a1098e27242fb42978b4a218429a880083a7341c0b1407f83a60a5c7e983750cee01fc22383a30122118c21d83ca88c7499c2e943cb8792335c584439d87922c0214dc3c915fe01ec582429786ea19dc9b94151878e2c8c58f9065163101fe66c81d300fe0f24231407f86ea01fc04083a3088e074c7e982cb07960e74931805902a20a6c14b825b17f9118e0e98fd30796109c33782171c8e08ec2fb8b0b093650921e5c39d03a6111c1d1831906e6209410b82c71fa608ec1e48b0f1c962c2a1bac1d3088e0e8c009831906ea0dcc0808083046e3f4a1cec66f074621841ce801306ea21340808d38873b19bc9b9837790c20f2a14dc05902a20a6a0e9c44703a60ddc0d583c502aa419c07f831905ce004c7bd979e86ef0e8c22381d32d823dec1bb81010606020a1bbd7a106e9074e2318163088e0ddc07f815500b20f140d596c11ef620a4223837701fe05541e281ab02020e8c0e983732d7608b4184c5d30105074e223837701fe05541e281ab0746004c72385ef0976174c5418259073a0a4c0e9830908c10dde1d1837706ea0b9c7bd85f288c702442db8d06888f01dca6183ac888b0a3c7924429888a111a1fac0a71d950be60c393c10a490766010886105f2540c34192028043118c43087bd07ea16ec01088290a4a05f442b86830d22058c04c81d8804319cc3de86e108c619bc0b085c705861cf4043890d126227849e588290e7a021c3a7852b00410fd63de86e108c619bc0b085c70ce60b0c39e808707ea243449889e10e9e4f2c295882900431494221885705461a5c01043f58ce61e7c41481650f7a118c33781610b8e19cc31b873d010e14940be885706761a0c348815f02c610b48568dbf025a08f43848caf06f10be6096873d010e1b8492f849b0bde084a150c87d13590086292819b010e1d44150874f0346026c2948021080a4844117414b810e066c1478e590dc254ec6498f090e9e4f2c34782f90916052a14ac293052a1cbc02c43f18c8232a21eec133051d0f06099819a862b3c9c06a430b8c8204ca12acfb304aa1b8c43a42559f661c5c38a82550c790bf64168b3085df015439485af1ffa40547ed42b38c820352157d62f24c50aae9558fef17c90a463d993a6851710fc8cb4287869a0f04154428582c60f0c5824283813e48b483082ab24c5060633c92f302a50476841825681cf110c32f4087810e162c0b380a3ab86180a043c5c3093e028c043811d030209f4073816084fb42b41d985f301324644305941509da16cc367420b9502214a073c19b0b86028c3ad849f015204740c0828f01ce082a108c57b1925082e730862881cf42b40aa81670ed61db40d180e704164a441e9420b8b8e42b40aa86e10346262475f890d0132182c2d4801909d2198a073c1670ed61db40d182ef1cb21a5c34a83d3112e262469380e7273507b624a86a5007a1a9c1d985f30bde46446c7864d2bc6097428c8631046a0aca08ec28f1cc20fd429240af99a616ec39096df061502a64148525051e024422180a910c22134147820b215a0264a4c86d08153317c0b14087893e028c10880870b660a3c43088290a4a110c42d86830d99021e3ad80a30422127c430884d0b8602a400c87d5010e004c21685b90ffe1fe41988291050e32e40e98398810f1d6c24f821110c2028c42680a90b861f540578165051e066c370815f010e20a40cf852501222b7c0b140af8b761ffc3fc82e30e5e0cc2043c5c3093e08440548019051e1d6c0518861033604b43b48767109a05941098087015e04744148f82823b0b8c1ff84290106047415781ed034e0554141828525f902be3ad849f0422028c430884d0426021c09681650b86)) (q (ReplayFast.packedGroup 6 0x20a4013852502fa02442e3828f0dc2196417c8241121a06ac34b891313c2334c04d90fb02bd0766051819b030e004c0b0800f105214940be80910b8e0762051c825014507465fb87f3192a31a424493910712226412987130e1e156c1f040a3905257a4c15800f06ee009c3cb80a3012220a42fd8013040e074440843f78f5a15dcb6941d1941a07446a187230fe61c14539909925c9081e0078377004e028c04888290bf6004c721881103a357a45068a0b03a22fdc4038c690fe632549c88389267e29cc6c1808f040e2264b63810b0dce21d21bbc8292bd260ac1d8904f1052004c048881103a357a450695a10fe6171cb038a72814720941fc402784ca390c1d6400f899a2094013800f1052028ca3490232b86503c408885108b2284a051c00f004e38dc41480a303a20ddc1fb8fd32b8613521fbc3f707021e84261946689ab204464688511426576422cc6831842429a007ce371052009c0e880a3002609ac412800e823f1254856400f823e13cc007411f81f204a48568cdf03ad003e1bb95c30bf61acc646881110a257640e08a130d061b8461090ad0e2e3c242ef80f904ce0df42fd95c3023e20446468a1328c611342258c21112a25842778f43001e081c2728714823f2efc08f8b408293512422c853a823f2e342e3826706fa17ec72c8489140e31a49488683110a223485688bb00a62c3c40980e9141a28544ff8d33067e047c0a443cb902221445068a130d2a1a5c4ff8c21067a2aec2448f42804f028c0e88e371052009c41283cb09aa0ef4ae1965889ab09ac1e397ee804f009c266c17b1052132e79a85248977283442a8e611a8624bc4664027904a20a4013882906ee12ec79a8b60897720a400984b706ee17144098a0d1426282c45089f718421e4c7c594a1113623ec4a895c32a523984aec86e12462408438b87631bfa081415244b7971a3cd45af44a391320974918449987760ee40aa814f0355124e634929129423d0a245c0f9029e408a23ec4950c150eae1d5877e88f707aca09446d88fa504423c442f8aca10ba218c6d9148e298c2e294a11a1a225c44c846d13a627cc810825d1d4626144898df1086111b644d895111321b642e28d3b254a253c291825d094a234c37a85490a61095e4098a13184240845058a4713ee28346a18ca30b8a1e4ca50889b113209748298df10dca2b14438948f230615542a8419f840a095a059c811141a350c69d889701663d0c745819f271d07464128013014620a423683cb03a2183424995c30e7e0ddc279875d091507460e891151cc22d9a0e8c4f30d66124c1bb81d10eba1ec4a508e610fe6491421d844d1eea11ec1e48afe8927564cb2d446d9052028cae182272b86224c2368499176d11b6ae1873f2b86224c27986b30eba124ca94846d0521127e2528cfa8933536c92244938f6220444288e0b259a28342b8854b0b4e22844bc8d25004e25bc2a2448b8d66570c42995f329421134341847b01f242b4132447ba59a382c2b984ad1ac901167a280448147209405144639a76328c4a78cc5188d111e12e8e6488832a5457287e288632b94562442f8c0e1f92216c6b31815109e321818b1b990eae2e384ad24650e9e40383390686569c64c40a39052028c0e8d5d92a51028e051882906ee1ec411397ed002607421c6c2c1150907463d8965b10a2528440792450382284c61087b1079a17ec35986e11bda074454240a390520ddc051924486ef0884a944289893a09720e8c80f141a328c62c8e5b0d2a171c92281c10f62284c4fb876118421d8ca508a070e2254ec77089ff0c8608147a193952105011672d92450f624f640e08044802720a4048801303a1097619e854c83634a145ca416b82d611020cfc41515c903f626982e8803f04e40e240138026007c12e8289249219bc0d88103033e03f469c428984ba004c144866f0fce17ba144c66f04ba007c0098099249220a44308825282a5724368425d90522094048822bab761a44b6b41b190c219bc0d8401f8026007c11581290cde17bc5eb849301322f4c00c924901ea0974af58459051108ae00f924900260264a0a866f0bde20a411592370a12182a144d2370c1d08ae009801f24920264a0a88290cde17bc14492370d9d03e61e49150803f209423140138cde004c00f822b1c6e218441480f90b761b5c0f881ef1a7238942f784311eaa0b7417384b72492164c3ff80f51d0e0852115c01f0cde38dc412809106ee061c0cd85f30bde03f469c8e250afa08ac26643779c6e007c33785f301fa34e4712882900260ffc06d95e9104a310c1328c570c11007e337801f1c6e21840d8c5bb256a1b5c0d085f2803f38dc412882903620ddc00f8090836321843378013249206c43cb884d034e4ad436385b31d8106c633785ef10c206c424996ec86ef57a40098c4304ca204c5068a0b1a862fdcb108855192a024468385850d2e2cdc5a68b9916c20eac15b8f012146100444c810b271e21d2022c0b11875007e0c381550a4a0e340b14013803e004c33b937300890dd62218b64854707fc1b641d1904a0602022c01f012220940228427030101fe5068a15142e24bc6998889033a11dc23c885510a632549d682f7150a07a40f382c515fd011600f842f085a0b2c00f801306ee01fc0e880448443110c5b541d1803e109c41280a38886) (ReplayFast.packedGroup 6 0x662115d2ab0db24ddc7848a8881fb003c36c8a750bf60ef409c8811141a284c5058d3b1e8a30845fb8f0901fa253c2e385cb11fe12548568b5b1d22116207ec00f0db23c2419c80fd16b604a4634850a831b00c41de81990319086e40a8a0d1e8a033a0c6c00f0576003c36c8b9f0fee012c0188815141a284c5058d3b1e8a253c6108d672d063ed407ec3390146099c07e809c8147003c36c8a75165a558c115404b8062012c051826509e606640078a7516262d6c07486d91d760ce45068a1517b6433c69d8ca31a863d149a88d330b925e6c47e8223044a21d44468053031a21ac4f395a70bd5028e05180f9033320445068d3b1b42086a051c00f0fae2c4c1e188151426308436c837d0bf613cc78480a30e7a066400783c3102a284c6108a0d1e8a350c6518d3b0db203a453a8bdb18e6179c19f84a504ba21c44f488e712ba5e9c6b4812b033e4ccc74b82d70efd028e00788151426308450688791786134c051847c8097012c672880f141a284c5058d3b19c630846b38da12556086c14285c522f23ed45f2421b901e28347a286d9019f203c5068ce3255634ec672965d0e2223f4829833f06de5a6c615404b801e29d458987f7173e0f0c36c881517b628345098a0b194630846b3957d2d0628c4252825d09122262018c00f0fae2d145228b3d0a6a012c407830b141a00c409c8357026500c659996bd101e284c6108ded167a36bc07c800f168a2ccc4078a13184238cc50b8889141a338c2558d7d0ef20b5452287d70062099c5408e950fd22f9448393ad08d900c60078afb168a2ccc4078a151a66284c4b48a0d194612ac52286b3162a133c10d80cf0062292c4bc8495112e4eb427c404b801e2cf429a8b45148a012c1328b2f10220cac5068ce326ee0c2c099939d271a0b5c74a81b88097003cb5e8b3d148a2d1402581290a16122c32088111dde2834509877b19c630847848c6904950aa628c880e80970c2c02581998b8e04ca025c00f15f60df42dd96bd167a2d141548267033203e4829880f142630847848e33142a34cc50693771a7652d4151849b0a42145c02584d31ad25fd47a1964b17d22152151cc2b267a0b54151430b801e2cf45a2880f142630847198a0d26ee338cb5e8a4500ea4b946a489c71072214c4288c890caa0b4c4a342a9801e2becb5e8b4520a6203c5098c211e1228546998b3d141a4ddc69d84f30bf629141548b15296a43643888be512b64eb41d485370616166cb37836e86170c2c4434537801e5af45a2880f142630847848a0d1a762cf403a92e50dea5e9c6444535801e2d145228b37099a203c8bc8a0d1426282c6518ce31842359c3408fb517ca1deca5c89c68a5f204c5058d671f6a0f8a294c813004e14661ab8a0c8a171254307450987f2203a283c899145a2a1212fc31304be055a009ca0d1a761d743e880128a0b2d9c5af8dd916b90aa6b2782a889ab226444d88750fd218fc8c144cf95f62c545358b32899b2cd42e28b3688cf171c3c54459916e226c08d84668147328c04d8c5901450d8e44c90a10aea253a0adc38702b60d8a204cdbf02c90fe631c86870b8e283450a81e1194625344df82310bc618946709291090a14ba1fbc8bb02350f2e05486d91026284c6108a0d1a763c247a283cb1132232412e8225199d0af644b88ad102628346518d3b057a1b64463871118e659c4b5343e783ce101423c43cb8db2204c5068ceb1e8a414c47f889a801f209400743a987ce086c6d7439fa6f6302a118c6491339003e0078230848318e43438cd70baa31a446582411372283478986ba8483171c651824086b32e1c9fc8b4a814734ec05187d119461b6c7a2835886ef11cc189840886b323f44a7833f06de179c1ac94ea862f172c2e48a131842283469d87111092256c47e8c4707cd09064a685e5099e4802070d40d129e1abc06586bd03d22ae205ec6af0d79028e70d80a281533c74aba40918c92168c9a340458f720382015c02f005600b49b38a44804f0c3452240219a06296200ecd3b1a860e7c65194a1281a33a47a2889b119223fcaba4013942627dc50688a10089003e412801d0336003c0108087002605840d1802710c220a4292828f0122215c341920302ca02f40968797015102f62e386e1201612ac6df86f50692190c05e89c48457333c48d401d904a0072057c33b0802447c6f74025867e0dbc66286f8803b003c43080250f2e024401388290026090400e822b0b8e203c5068a13142e328c6a1892f1842222462c95bb015e110c73092e507ee0ef419d90391d524c9430e83a8815f0df45b48b3114e6416455d83bd087609141e583a10252000200ec241001e009c01288290f2e21847218091015e171c4078a0d1426285c6518cf51842222462c95bb18d208ac3418695215a3f4c00e84431cc20fdcae68e810f7a1224586889b009a2ba4a528acc85f352943f4401d98d22da45398b1916ba2bfc4ff8c930912482c31e80c500390906414801310ed081e18b853a804b20a40488027002621dc012822a83b33dd41e88560804b171c827880f20a6283450b8d3b194622246d095bb18d21a0c34a90ad03b22edcaec8b69161a0b1c63983a5068e0d2424480250c865c420ecc7bd194e3222051c7d10e21026e2e386432ad9009e41280a3030e004c0b081a3001e021c0cd81d90f2e))) (q (q (ReplayFast.packedGroup 6 0x94429140138026011c0ad8811141a031c00392251a86338c69d82230419056e023815b05f906660db871102e3106c872415b80265af44088a1318423c247198b15141a34ec86c8a17111229141f595d1088613dc9eb8adc823b20241a48fb51296225444d8fdf12ea21c42988490808f004c35980070bb2011c03a904f102235545068a4115962c9a023c075167e2c54972881129a621440238a0d049a092469d8ce311424cf450488391872214c1f789728027003c36c9563165a2d1453a86b3000e17644088395141a284c69d8d43184231f47198f09002604745e390711ada32346b18cff10a2120c0e0891b01650476007873d165a558c63e8553168a1f5c5e5800f14ea04748698ab08027003c69d8c7d0aa61b647848e3314ea453443c8bc310a2214c90590350eba07042918013150904ae19d8cc8823b102c87140af801e2dbcaeb80ae81fb1dd43228eee804f204c0138d291305033e5a88449147501b60078a7516de575c19d84011cc23acc64a81712d3213dc23c82f717e62414194806900da4c948a482c4812b01a410f8321185a0d9c23f833f03d6235c077402b98d200aa009c00f102231a450b8889141a25346a18d3b14ea004c04a841522663a5c1af86f9018a06140c58809067a0a0c23c8627090a112c34a8cfa812b003c6348a7515621c44015ca39292e281a009c00f14ea004c00ec193032a0d9a009c2a10cb9001e007800703be003c00395ff001e001c009801d177a53b45d68b3d1772203c2598ce5141a338c72a800f177228544df8bbd141a338c41b8a650fd211544ae8a13184227dcb7281e1191a33a4b8782ff2446416c277401d800e004c00e80b50056025200ec00f000e004c04a836b141a02d40078bb5178e29d400e40a388ea283204ac00f168a2cec75b8b408027003c0038013166a2e245c894cb1719004e0078007002629945de8b3d177254d41de8ce71022194c32a8a0d142634a467189f7184228ec62684570912021402fca810fd23c242b9898111ce1b9408e4013800e1acc0079401077a20445068a131a5234ec6108da10026338c1154013801e50041de8811141a34ec6d08a1318423d148388bc71cc22144a69885300261b642448f09089211342188a850166124c13380a2804b0254911842e800f003c0128007034a059c0af81610c96372c5118989205a05547a380d90336021c096828f1da63b5473885ff02ca06ac0fb81628057204c5068ca31a86338c955805f1a7600ac10d405f900e017a012c007016a003c0128b91000e2e1c5c48b3514aa204c5068d2919c64aac7df8fef0fd250344c1844b14fa361444d4025801e001c0678025177a53b45d691cd10262d9c19b8a0c804b001c4098a0d1a86338c65180cf004a003c4098a0d1a86328c53a8bb5091250341e54025a5560094b10805f043500964098a0d100e2024012405f900a1b7c36e805f02b5033e0078b45148a2cec59e930f0c96204c0f0877b141a284c50a8ce3184226fc41d912108362f92003c00702c2057c09680fd04ca033c09585c50b8e058c24a90ad029f0eec0aa412b801e059c0b086d91d46244c50e89c502be04ac83e8179278a20e2095c00f0db2059c1ad86f90bc2372a067c00f069e0d4c1a8833f067a202436c816102ce32c4067836f0ef646cc54540cf801e20241a980cf02cd03f60038161025a03f4007815f02ce04ac00781670db206340af80eb034605e40a785cb0b9221ac43a8f45043a274c1af8f09122e2a220c6c65315d5053e36c894f1d4624344e989c5143a28ec784965d150103ae20f865501d64e2a07ec00f02be04b40b380fd02571dec086c41d044a4b6a07ec00f025a1b640b3815f101200944e98f09067e0cf40d180fd094a12b41b7838715121954af040fd801e057c19d8525105a0182067c3ed0caa373a027cc931576416417f894a804b34ec6518ce31e8a253c95583ed0049001e0038b89166a003c5c88a550d66203c50680c715963e745af404b883e39dc67340318c8203441544007801e1f5c018800714ca2ef4025880f1a52013c06780fd1615033e0078bbd101e28340638b67194603a429c80d4809f003c5de8b79101e282c6b38a13184228346a18ce3194634a45328b970b8a13748bc8fb508725fd402780cf077a32d454440cf8256033a027c80f141a328c2e284391416359caa084dd142630846a18ce319ca0f0cb0b810d093a21bc1398711196a04aa025c0070062013c5cb800f177a29943eb880f1a52012c09c80fd855212548568c4d16a5012e0078bbd101e28340638b671946012c585404f801e13cc5de8a650b8a203c6728a0d1946338c6a1804f0dc61b941de868b196a01bc1c389590962179a027c5c5101e282c6b38fb522f229940278489019f1714829833f067a5de44078a0d0a462ae478a404f801e2ef44078a0d018e2d9c651804b81d24e6c06a40078062012c027880f0db203f45068a131a7625a46d080cf19c60fb46518d3b1e8a4a9413282870786001c0a78b00809f003c35987d714ea2e04bdd86d9101e36bc5068a13044608741128d3b1946118c4b48809000e23f4035888d12f212349898195269a013a07ec0fd0db2203c6728a0d142634ec65189691b42033c95285c5000e2dca07ec00f0fee2e04bdd86d908c628341b5404b8062012c0c680fd077a) (ReplayFast.packedGroup 6 0x8644078a0d1426350c49788a1184233ac244940d012e2404057817504ce0df441682a10dc209420b7c16f004f009c0ba8a611a42033a0bac82d0c2e05da013d5e9004d05be01d816f0446204c50b8889142630845068d4319c609841be8267044a20b4160828d098e12fc0f687231ed63af4097832f010603dc0ba42c1a2b641bc5d78b7710a654ec0e082c1082e0bcc377428d8e46204c5068ce30e0607b63ad81ec844b29345b285331bce2da431d813284471c8c26291972f121e9c196919f010616b41469164843b416409982a0821b41641504069898e0e4a01dc00b0076077a030c5bb0e5e015405d8121202a5ad201dc00b025a057c0b381a302f21f5c1118525105a002c0b3817900d21acc0af812d0346001c2ec808703360a3c030810d25b62b2c61b803b043a24fc4e982f30941088e19d80c7088624fc42a919310a62bdc27b8bf305ee088c1128578894f50340b381a30676031c73084431d66248449f857f213e2b440e58125113d12864b98e58862b20b4147831483db3edc06a4069801604b40348006801f003c0f6407d801e01f201ac00f006910d600784348577003c15d4493801e5c82030c00f00c100ee007803a800b003c002448f801e53ea13ac00f04e908ce0078232891b003c8fe4485801e21e2020c00f0081118e00787a888bb003ca194459801e5c9a22ac00f22a5110600790b2886f003cb964433801e14e2218c00f2f7510be00787f6883f003c9af441d801e5a0220ac00f1ebd102e007955687cb003cbae43d9801e53d21e5c00f2e9d0f0e0079758872b003c8384389801e50c21c3c00f2bfd0e16007910c826f003c09b4383801e46121b8c00f2a010dbe007955486d7003caa2435f801e45320efc00f03bd0d6e00792c286a7003ca8c4351801e584a1a7c00f2ac1075600781d4866f003c519430b801e1172174c00f289d0b8600795d685a7003cab342b7801e123a155c00f14e906ce00781b28543003c5e1416f801e05ba14cc00f16b5059e0078166850f003c5a24285801e2c4a141c00f172109560078bc68433003c5da41e7801e2e020c2c00f173d056e007843281df003c21b40e5801e2ef206ec00f165903360078b6e80d3003c0d2815f02ce01a4043819b051e3c9c31486d90676031c2068bef1e66274c96d8f09157638cc7f2821d1e8501a60d285d90e7a20b400786d902be059c0d185250676031c20689d31e1238cc7f28899012e226c458890100d2033441c821925b6288c50e9107121a24b49aa81852d510336206833b0ef602cc7f78651143a4e2c6c0892d030a4ec2034c00f02ce057c292840d034601a4059883904324b6c51180dd044a3d1c1ec40b38ef6129a034c40d06761944072938a8067149c278401399c6372c5f58555018e25346a18a0b142e34a46b38889130645e47c584891136225c4a8897112ee23543be806928260b5432b81eb107e0e12005c00f0026002c5de8033209a413c5db807500f320444288eef141a186cae54033801e002c5de8b3d102200cc506406b8cf6095442783888067031c4168b668027003c0058bbd10222cf450680c701aa2d9a005c00f0016004c4088a0d1a76368450b8889142630844fb9401221a1b647848e33281a225c44c88e9006641c45e3885121ce214c38b84410d065404b96844901661054856819f14365c9a019cce30555002e00980071022283469d8da1001e20445098c21141a338c69d86d900162d1459d822b281a0076579859e8017003c4088a0b1426308471986d91e12359c5068d431a761f5c00e8bb5281a226c035800b173e00cc73885cf0ba2056c438406b9022284c6108e330db23c24a068897120a226c4bb8899142e22245068d431a7601a4035841503ce3ffc1118ed518fa0d7c3bf825d0906324a005c8111426308471986d91e12503444d88af142e22245068d431a7617640058413044a514c03c90c5067e4634a09400b9022284c6108e330db23c24a06889b115e28346a18d3b0bb21fa4ad39671019a002c07784a0819b003c58985fb1022282c5098c211c661b64784889b115e22645fb8a15141a176414188092d520a64142844910a6033415b4285801e2d6c8f382e88507003c3f48d3b129e0ce419f825d16b60f641b88bd70a92134c46840af801e575c82c80ae803b1f5c1418811141a350c20f8ce7049a088c00e42839022283467186d91a7608ac5098c211a52167c226898284e71de43278eee84a3003c784889911d222544ba8bc3229a011e72f84f480671b644a792a5067e003c53a8b9f00663ed44a54013801e001c02380132802003c2ec86b31022283469d8da11596031cb9083831fd5004e02380131022283469d8da10fae099c126c811142630847198a0d26ee1b6469d8ce30456285c444824b275a11349eb82e108d9092e36c8f091c66167c04b841b12125a24673422b8ef620e416986f6843720445098c21141a083420890e4841b338c70086d91e124ddc5f288a91d11011e00786d9168a004c13388111426308471980471022284c6108a0d0266003c39e86d91e1238cc4978d43168a31a404b8901105a02ba0adc00f0db229d419e821d09420f941af8c450df2064428e4047801e20445098c21141a29d48a68bc310f2214442984d30d0607044c68951008e182c5cf40479e12226447488a114c6)) (q (ReplayFast.packedGroup 6 0x20b41ec416b807600dc002810d02720ecc359815b812a04ae40886411df5025652a8b1d082e4ff46738a0d142e19146a18889091231a404a8198821b0ecc39085bb040e027427480190256056c21b810c82b7204c5068d2919c6242c075412b8f0a4dfa075ca55189a2d2a057cca308ea4e6a036c82d06a5010e00280370fae010c03681670346057c292833b018e1034490893f1cc2110c57b87c908ee341c75581b702c62414194809903f501b602181ad000a01b405782ab050e0b8419d8811141a350c49790a11bde04ac1e59361252207f40b68cfa815f01b4002803b0dd61f5c0578a4502d502be130806d8086001401b80cd166229340d08181102234a404c95e91475010e00280370d6600ec02181670346057c292833b018e103449f815b00da110c7598c691cc205845688af7295611dc755828f01b6085c0c5831b17e61c443c2948305da191414e8754808700140218287019a20445068d43125e4d8494880af18d22aa2051d17909c207e2021c0430c6e524a021c00501d6028c1188b3300862cda118c231051b06140f382419a8e4a12118c26103032d840218b5c8147001401d86eb0fae028c5228287166205ae221881118d6283450b93d70c8a04d6671888903024f72051c00501460aac06682e106762044506892f078605ac94893611d66188c0b68362814703ac00287d7014657440028037007617cc06d8223188657a41b0938b122624744968aab0c3a1864a9f880b149a04d45a342238bde131c8c885f304fa1a940078d8f0a02088a051c261149a028c5af42238f0a1f2c3ac82b52bc5073e0c282e11a0d03ae01b803b076616ec00281cf050e2cc459a95d10c82110c75980eb09b5073e01d8037000a06840e787210b760b842008d232d3211e418d81db0d9e1a0c72c82a10f0a1f2c35141cf806e001413081a180760ecc06692e116bd03ae3419088800b035400240bb882e28345098ce31a8630845f58dcb29c23e2c2aa88a303260d8419e833f009d02ae2dd80ba8027004c5064005815600dc359800502be0584292806d82ce031c49f840d0676068c0758a910886398427b8479192a1f2416f400580da02ac01b8005050e0a0c06682e11026100425d4005aba200145228b3516622cdc266844310264f5c7fb8a1711124d84949852e800b1acc13095d1149a2d845af868b102600148bc8ff7141a285c694865515120b541688d4311120ab4441852709120b7a0c0d293066901b63eb80370156060424a828705060334036833b0802099c9a68137215a0a120c0c181236e2cc20c0d5d1015604cc4088a0d1426338c6a18223018e287c61083ed18de2da42448c16815702ac06a813b8a4a0f7473040ab81aa00dc01d83b30bb21acc37587d7027620445068a1719c624bc44480ab148a0a1c5988b372ba258dc41c8f8b088621042aa93d7058a11da055ca171112284c4b48a0d1a860684055873d030106860f38185019a0b84036848d26c23e2cb4c91791bde09c453c4181941a350c63780c700262d820b7c1890c5e506a09dc037087e00ec2f9849501b609f462195e9027605bc3178181162a0c3c597418183aa57446218c5682df1e9c0d09416827710fc8c884950be6581430740ab941a284c0638c2116ba2d845398ccd16d1028e32085c71026028c6e64037815648a409d80ab245200dc01d86eb0fae05bc0c08b3b04322d9420b82b319cd06063eb803b0dd600dc055816f24520a34118836a826f10dc09b416f83022e1a071c6410b8e37441ab40ab806e05bc0b081a5062a06940b3864b02be00ec3918525039e0cec20680ab144628949c5821713c6038c7f28ceb1982066c14786e11cbe4164884845082df00dc3eb816f048208645c38b3b0566379a120c7d7007600dc0b786eb03020fac118c24101a903866758ca3030a0dc421782b7122a43cc8c7885104621c34070428d902628544df8a0d19c6328c01d86eb0fae192c9878ced03c220ec89082d7222e3a542448aef112e319445685531d5e178c2f581e92d4d06064098a17111228346a18ce3166a0a0c52a827517d63fbc67584170a661224a06864f112e319445682ad05aa07a451b416f82de099c1798813141a338c0f68181051a088a179c2670e7a204c5068ce303da088c1fc828daece01b2111c283018e2d7a0bacca30c8237741ab416f967608641308b64806f00dc067c15f034a033c09dc525062a0692067c4431a2e129a031c82d0b8100de01b922900c6033c59d821914c22c8c9fe8d290912035418e878e819f00dc9148063102220b4067861f0541033e06a8a0d19c61a1c31d885114ee4b946c181e10d09018e06695d1149a2d9458c93fd19ce283450986510c76287c6108489182e04cc5b44047905a05d201bc04710262834671803716762cdc0f685131c8900de02388131416359c13387d702de018c10c848d030a05d401b882d00d9018e0b780471026285c4448a13184228346a18ce31a52031c09d8063061a033c416958f0a66567a031c26706fa20b416080631b9504eeae88b650276588a0b7c0471026283401d8723098a47ac0b7817586e20f620b7cce31e3e2faa023c16f1676203c5068a1319c622846108ceb0912503404b889511d625d40f6817519d6099c1be882d167e4b94370804683db2cec1438b312ba20f6cb1b416f82de) (q (ReplayFast.packedGroup 6 0x2cdc03186b304ca0df43eb8007167a0184599880f09ba06f40528a130d3225a46108e3308050186055872f024219c40304095877a0002031c09d012a098c0b181a51d66018c29240a786e206140f380a5837a046204ec00104ca0274052849902bd029604e80010147122c132409d800202540af814f012a000413283a301b20a3c4d18852803f396400f4095816a0002049cf270f7a1422039cce3243e16c202ac13300e9010e31d8b86807729a45cc8b5516f62c9c0838814800b139c7fd4001800a010c000816702be05e441680378346059c0cd8087051e1b845f58a2513c64f2c0bf874f18d2396482c82fb0a56186c44c825d13b9007e416819a80331b845068ce3114220dc3a7861b1cb1000600280370d6600ec37587d70002006414680551bce190400f40559666090459b401f882e204c6f38ff7141a284c50a8a171a52007c32286471a8625a46998889234a4a4424481b7063a254c4bc8711002616ac16a941301ee2dca00fc417141a285c6718d4311123fb46e58beb0ab231a424481b70c8a235423d871080330004002803700761bac27983b300320a1c59a8b370c821a443458d07197e09dc225844d014500661d980190556061414186911a0e45e421a885108961134270870d088e226200cc16d07661acc37587d7170629544098a630f7a004a008c7210b7602ac04e805507aa16442c09755010607c41774001800a004400c8001148a0a1c5998b350c823a0467384190215000600c8011000206b40218005006e00ec00f82ab03ce0a0c2e38e811026283450b8ca31a86222404d9291091206dc44c88d5120a1c442098073050a050404c813680e7585c144893c803f1acc0398811141a338c48580eb012a007c03e4073814a029c01d87d70e46076c4098a0d142a338c699819d015e03ac098845b17d60e6c1d0875b04b209fc89e8d8f0e1500660008043006e026400c911b20b201ae4168b3e803300dc00080990076001437587d7003204dc4088a0d1a52338c6a18fed082e372c5f584890ab218dc322831d189a17cc6328b1701b6087c1b34019806e000404c80110d4e06b405380050076062c00c81e7086e0a146018a0d1426282c42a8c2117ee1a54244806b1131006601d8723082e379c7fb86370eb646442f9862f27d258143094011806e00ec1d987210b760004021800500320a1c00882e501c604da008c2830b8e0aac0d6801101320a1414c8c031d720ce45068643269a253c8508ca308261b94948848909a9006601b803b07661c842dd8001008600143eb801901260b9403980e3838a01f2049cb350b8e190452286eb0022026457d8b2f1c9e52d45068ca319c6178c41d88371bf6154c20c8c64803300dc01d83b30002010c002841700320b940e2807d124e068203ec13108b60e6a00cc3b30e4216ec20b881119ce19040b540118d4e07bc09380550d9e01f42c0968b02b1000602180011022284c610882d25ca57c459f4001803200440218005006e1acc01d80e319220aac0f380dd026e28345098a17194633d46108889091231a40db88d500020a0c740809b0e22104c190821f08fe40340f54001812620b41af82a110a610ec00040e38d661f5c0a48811141a284c50a8ce31a8625a46998fed2522056c0ce80e3163a02545b88275082e122463480490c8a511c44d84d71469056e4088a0d1a86338c694882d082e372c24485590c6e0c7451d82232b3d0526359813902b60abc16184171022339c50686451a861564085c4890331024e157818917ae42b40948223105a0ae401e80698d821b0c9ef4019802217ec0218005006e00ec03482ab03ce20445068a131416285450b8d4318422fdc69988892522122463481b71132235448288b902820a14035837d0032024c14185c71d02585c388849d082609749a6406b98d24a441558437053237fc42a833902164284035414184ce1acc3eb81390292062c21b8299050611b419c8df103d501a6359803b0dd61f5c0ed8069102628345098a15142e338c6a189691a662224948819d015e2c0c5b88275077e105c5f584890c8a225c0cc895312f20ab416a85ab01ef05041b340698076105c3918ce71fee18dc3ad91910be617bc7b580f700d1006600c822283b700ec3eb81390292062c29480eb9a4203aa0c5c16f003319b433883928023010c1f58005006e00ec1d98011148a0a1c59a86410b8e006458a93fd0257339c7778a0d0832106c651894d09124a44634810d8332226c2a985491196437200cc005006e00ec1d98011166a171c1438a45008620b459f801915f652d47278a0d19c64e3424481b71a4d006601b82071bf62cba008c03700761c842dd8043000a043400881c500ae147c27484e70032062c09b803700760ecc09581a194aa090a0c5ce9b1d4905b63208de6802320b413383b309e61bac0b68283050a0a8472785c701d21b845068a1314163ae47518ca3184218fc19e833f0672179c244929118d200447a184831a5d05b64168267031619042e38eb9161a28f420b890b0f7a0fa45118853122e3afc225844d02d9062e2dd8721076605ac409416da522396444c868311d2182c269840f1a5d05ae52a8a0d142e338c4448fed1b962fac24481b70c6e19143ad8d270e222e2ca09937f03b600f4367410d807600dc002810d008605ac09b90ad0d06) (ReplayFast.packedGroup 6 0x214420b8dcb17d612242ac855500263a540308a8913aa009a02ec0110d6600045368b8d1736105c8bc88130d16379c7fb8a0d142e34a432a8d4311122a247c58489055a0b5444b88832791012e0008a45168245bc59a8811010a32342258a0d1426338c4fb8c211caa3a5402f40238022008c4088a0d19c6485c50b8889142630844fb8d4306fa1acc3d98c8d082e372c5f585590aaa004c5408e950ae6009e784908306ca4ada011c8110002105c0058b8d14da001c37580110d6628345098a1719c6350c0638c2111123a544858dcb17d62dac24484f7023e194c5878faf11060ff442882d5112e0844632400b8002002c15d8255072a2044646885114260b843418c21004601740c24023905a182c269840a801700040058b4100062cfc646844305f9002e2ec837d00221acc1de8023082e002c4088a0d1426285c6718d431842222490b8dcb17d615642aa8013882e13dca5087b30332009c45183270a1d002e1de800b0dd600045368b9b1022004c3de88510d2202ea013c1991146012c403833d0e2e3c247a14023877a002c008800103660244011806b05ea20449318a0d0102338c1d78026812300441de800b000206cc26882f51022498c506808119c60ebc0838027827a4ad2008c001002205ec3d985ff00220df4000817b0f6606940af80cf0776038a008c0b50022011401380898002014e21b8454808b00048b840298002557451d4011802202d40008029102628345098a15142e328c6a189f71a6622240ce804500a60a1c10c844104aa0e54141940d2942420c73f80a928261672029c267016a00044098a0d142a34cc0ce89bf19c6014c59d8b41166a45b41678ceb010a2a046464053838a02d44098a151a6606745098c21141a338c0988beb242e1ecc6468d110eea10ec1cc82450e2e1c6c403804b2942251a022c0b50002204c50a8d33033a284c4fb8a0d1a86328c02282870432110412a839505060a14a0694a119d61154b7f80a9112e02444468ab500a5011605a80011026283450a8d33033a26fc50989f719c6011459d8b4122de2cd457d8a7f0666528430a4045816a204c50a8d33033a284c6108a0d19c634a40988beb242e1dd40228b87161237e454488071e1101166468d110382204c5068ce3014900a60008029043209541ca8c8d1e4e03541704029816a002c0088001008a48a40358813142a00a45998b3b16822c547ca8afa8053000405a8813141a338c014822510a20354416868701122ebc3af8bb080d7465c90281a90f2a02dc2324045816a002c00084d110262834671804516662cec5a081ed059201aa022c0b50022002c2688813142e22245098c21141a350c133837d04c200a44298851008a0dd441682c0808b070405a8813142a34cc0ce8a0d19c60114052d4a10155011605a800110262854699819d142e22244df8a0d19c6166424482ad060100a650b8889141a338c05a80012b8620b420b8beb288a2daa008c37d000204e401480c1008a004427980a52a8e000405a8813141a338c694812117d6485c09b8d0d059a1dd45448b868183000424740458002551c2ec80b50002204c50b88891416359c509896913ee28346718d290272048407b80a50182049c90b804514c2435c0d883272106379c2878c2e808b39143448d61008a25b207bc0b510262834671800b01ee372a014c13f027202d4000802301f20aac143821904aa0e5414180dd102632344288a0d14260244225844d0d1a328c6a189f719ea226c44b80a9268a00a207cc00101f245bc0a040f981f202d40008811141a284c6948ce313ee2fac09892170eea046453090d7170e420c4288571151104664088a0d19c604640a0d1e510a10466000811881f32c8c5378b1c8047002c00090ad0d06008c0a0926a804742b45eb858f0c9a363c01180f88283002c00091970c6e2144673841722dd04fe09c837d016a002c0008267020e030427984d1091e00460009547000204840088de7193a3912008c0b500222e1a09bce451db63f22098c001176248ec5c64121800204845cd40c18002029caa380a50242049c05a8813037a528406041279a262dda090c0b5102628346719217172a29647f794a1281a0272052c00129fa2df40528b9a823348ec7e44107a15a2f5c2c781d681f300040a9823e81ef18dc8cb40f5905a162a075ce4502c5038e0e58850805300a419187e881a7114c74440af9f6e20dc3208b868157485c7f7809d99d2226c91087e8812b518c07e8c8280c720b41504061a42e39541f687e8804b1a6c2298854802300044098a0d1946008467183ed142627dc86b8b9517625f1490b80250a5d0006000809502be053c04e809502c6057c0b38063000209941be83b902f206ac030801102ca137405781610b8a45e4055819b010e1b845f58a23132a3afc0fa93a31a5e0cf42c19058815705840558164815f02bc01b843f02dd02be39187850c6618bc38280f50472520a030c09502be00041dc81ab013a058c0d1816700c61acc1328007025a17640308165015e066c2228acb13a502be04a809d02c604fc06940ab8156264c2b181328157068c0b387d7018e05d43144095800203e404a809d166e018c359800104ca0df43eb813920460f1c05580111666137440781bd014a284c34c89690912100a055c001078e408c09c8095013a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d84a978b5f1d2a14ba008c8110db2284c6108e33141a34ec671822b1b42285c444801d0022013e10d8073009e00942cf805588864f5a027cb95080e110c27b842c802300042ec88110db2284c6108f091c66283469d8ce30456368450b8889142a34cc9bb801d16c200447c588990b3e255c20d8ce70c6e064c287818f26e62bfc0a6838b04e209bc37c84af01e1012e77a86d918425a0c1a48fb518e64d84027849f0239011640b8bf920910076025801d00d657a40228b6714ca0182022c04b00d60224af4801d0bf620445068a13141634ec6718c2117ee36847008e33008a01cc02a807e811357a45268b4700222044b3d8511141a284c9eb8c2126f2167a03fcb4b2db60d041cf404b809601ae07286d9003a0a0c06682ab102228345098a0b1a7630849b08f0905c239841af806b267a129409985c701a63bd40da894e80d703944088e6106be41646469361142e22245068ca305064a4c09981b713ca0eaa025c01d00962d9c53294db00c32e24646881118d6283450b93d70ca604d202ac407102231ac5068a1727ae194c67188891c023acc73084f71e5211da025c04b0d6620445068d3b26ee368402a800b0db220445098c211e1238cc5068d3b19c608ac6d08a151a664ddc02586b306fa00742fd8b5f002206645408e95023e2154605886b10f60c5c57f81dd037e257c4a781470752031444e4055843601544088a0d1a761b64671822b14163bbc41c933d0822352c25287110a1a044a025c00b003a012c15580cd01ca0864141880f142e22249b08fe519d6226c17083e7074a23dc15e405f82660d7a025c01d1022283469d8ce31b42009c00086d9141a338c21e87790ef628544df8a13184217ec7198f09007e01cc10d837506ee101c03f403f887a2d941a88a7d0d71009ea768eb4803b007401f8027019a039406e804b05320cdcb2a404b81ba033401b802300020a1404c86d9055648b43598811141a284c4b48c211c663c24069889900961f5c0f98eb31cc21a0c3d6835f0c16183c3c484d30e320924516894f06921b54240812f00be01240f3405f85963ec4158935c8097284c61083951f8635b2013c04b007e20445068d3b1b42282c5fb8a13184200742fd95e9004e011402f4027800217ec21f93730bde126c0138b1916ce2d1c57f8e330a22043c216404b803a008c01f8811141a34ec6d08a171112338c025805f941a34ec6d08a1318422c645b393771c6643640cc4023887e17cc01185ee807f007401f80e50db2033415586b30bf620445068a13141630845fb93611e12017c14c83411e1a3dc49bd894f04a6141a02fc00101ca20445098c210db23c240669361142e2224916805d04ce58b41ff82e101de13dc6468477058637aa02ec001046e08b4a118308808b034c10d929116a657e41a0844f1ee2023c8508600807f011401f8811141a34ec6d08a1711122834671804b880e33dc9ee844308ee11e4323864525261fa44fd404584ce004201fc267003a10fc2f985ef0022008c4088a0d1a7610fc2f7849b004f04cc03a904f057e1bd43e74023892a026423e954b01ae04cc787835d092d00762fd8023007e009c00e8811141a34ec6d08a0b17ee284c6108045164a26645a9404599c638040398b2313322d4200ec811141a34ec6d08a1318422d1c58c8b6516ce43647f3801c807f0aac06680e504320a6419b86d906820cac4088a0d141624bc5fb8cd710a6325482c8fe51ee2475c04b8885011e180448088cf090e00fc8838c2a804f099c0088407004e000420380232bd217ec4088c6b141a18dc671937327ba155403f4029802a34b2011c0230556033407282190db220445068a13142e34ec61088891e1238cc7f2889b005200dc14291e115d2569cb384029819a20447f28a1318422834450837d04ce04441284023805220445068a13142a34a461089bf006e01142038027005220445068d291426308450a89bf006e008c022cd3b1b42338c5b28b6715fe38cc9bb966b19d650340f48a7d112e0dfa01bc00104be419a014c26710222834671801127ba101c03a8133004f20446738a0d142618ec3238c2114c208345d6402399c6004e02a93dc8023124c5268b670fae0932005c34d0001001ea5080948003001c000817b0f66059c0bc815f1cc21494416803701a9001e00580070112011400886b3082e09943d98db1010a3234009885119ce283450984490896194c32a8ce31a8627dc6108a4910d61fa44a38beb11c6275438a908304024ada009c41704ca36c40428c8d19ce28345098a170892338c61088891492004c3ba8bea8017001c1328089008a00045368d210051001e00880010016001c375802305560aec1438255072a0a0c6d88c8d10a2284c0e0844b1842009c217818522f2095c81084a2804f000412a8c8d050e36c45098c210d0610ec35985fb004e0a140949166804f0a1c00082551b62284c61089f7141a350c65182bb191a112c0e080e900960174013832508260a4416a836680bb07042b38565259a11a42a98c28809737c404d88070c41009e0e082ab00de1fa44a389ed11363b843c093d88047002c00880010046028c1de8b37148a2d048b78b35101e02148bc8a0d19c63954105402380160df402580231022012c02e80110d6628346719217142e22245098c2113ee350c69487b3191a) (ReplayFast.packedGroup 6 0x338cb358ca300422dc45b980e38d023e2c2cf40d780022d7ca978b5d095639d2024c0110746013c0008011004e0d5406787d701ae203c5068d3b1b420f2402440d7800200441aa880f1426308409982c7279e11f2069c3c91615033e0008011004e050c1d180cd0536000400883a3019a050c133843f019e0e744078a1312d21acc3eb80110792122457f8b05004a13aa067c00102861bcc9168259045a0b2c1978294819b00040a18099245a01741b980ef065e0a5412c825b06d102861e380dc804f009c03980a081532c8c76d8b1c81430544008409b800200447e9831920ce11749b94073800200447e983131eea3e04856403f808616f2013c02705c200fc1b88854807f0004013801107920a141d1831302ae3dd41228461101e028450984d3184235a402780e4804f02a400883a3019a013c021880f141a284c50a8d3b19c630844df8da10136009c7b4877b0ef24a447198073007d03360548011002e0f2457f8e51161102a606680a90002203c5068ce32c66033c3de80271ae65772067c80f141a338c21e8ca3004228544df8a0b1ace284c6108d3b0db21dec3bc8e331e1200fc0398b95170e5f14025c04b20a502a6066801101520f2457f8b09285a2c0a054c0cd00220e8c0fb804f026602a46b540cd802204cc00b82c7079242dc57f4017802e0002063c80f141a282c6518d6700420aa45c1928516e1030642a80310d222e0a05dce010b3d02de12f85bc815f02bc00040b58d0202aa04dc09b106d02be07f8173283502ae2e2852e8147065450688a1014502a603a8d3b19c620e47bc840716ce1b6c28240438c82010a052c683282d028e3d88e5b248a0fbc2a3409b8c825da204ac00128460a5c041409382d2190c2028196811300041aa81530c6901a6651802106ae2e32033d3071021018600080ff2409015653682a91719013ea64800080930aa4581401d800203fc833831905ce520a00dc815141a338c057401180360b8422a8001009e006c17080cd0022012400e82831a0e06142e382ab00aa03749fe807f142e2224948905901a64d8473082a1112e226c3d6878d00be079c7408ae908f211dc19084270e21017e00087210b7647ac17587050ffa12e411a8331060e04bc15340498002013c00d80cd0022007400087d71b6e037403d93fd030a284c3f68969050a4a4406993611d66394434182190766182c0f384d3009101560008d7306be3982027c01b05c2087200ec29903aa35cc1af83cc8037007400d80110dd6013c2218c8d14da024a027ca4d16d6323407e80850896066200ec01d2bd2006c008806100be015400084070fae1bac39e8d73009e4ff458b8b1d06824e740e88a1c80bf0004008801d00c22d1c02f8d7300d1018600e95e900360044033805500021bac6b9881100c2284c5248a4119ea342a033c01d168e019c034ca730799019e000801d168e2934af4801b00221e146b98f2b21f22c645ae8a0b061e14442b6880710120d0c1a283e10f9231a431e406599be2b4a00ec001003a006c0088db700ca01564088443141a285c02a8ce311124f7467b929120b2034c9b092930aaa5c42032c01b149a29cc5b490f91632284c00c8c210eda1daca638198803b00043eb801b00221bac39e8d73003a017c408804f8886101c5068a1700aa338c444939d27ba33dc52a804e80bf006c5268b5f21f219042e3812a803b004439e87d700361bac4088a0d1426285467189691a664a446348489112a27b400e809327ba0194033877c803b000444288bb0f0a3cac6b9837d0fae060458c8b5d0bf61fb457f804d1e4229e45b284d30132182c91682230f9600f403492628037006c00886eb026600746468b6b14da018200ed5d90006088200dc095003a20445068ca3004204cc00d4023910a10ac156401b9022284c6108a0d1142338c65180230d66007400886eb0112017cadd91790f7a1b8455d90590d36596c81082ff112a006c3408975182e14b43a7409580461acc2fd813301130044375881114263084add805f0dc22aec82c8f090be1017eaec8b6914d20182011c011003a022401195e9102228345058ce317ee10f482c875b00be0246669800080bf47a402f864b1bc604cc7bc404584d60002011c0110266007437595bb0d0642b44088a0d19c610f450a8d33142630840ce809316d22d7c2448e95182d0076000801d087e4dcc008828b00461f5c0488db71ae657a43f9905920aa29cc5aa80451619024600886eb10262854699819d142625a4048809388860182048c6b316322bfc5ae8b611f16122402684dd011f45e453c401d803a57a400886eb10a604cc5398d8300c1007600080111b6e0072044d6330f7a04ccaee401d800200443f681330022204400e8a0d1426285450b8ce31142308469988892b76067417487bd0dc2324c55d90591e120dd468481c105fe0c7c26b8895012e225c4ba89011bfa14b4101874f0eda349c90f82a480ff0a0c04982188043008452a406b90a6335c86b405fadb65a8a011c495004610fc8c885f30c160fd427640298f6629fa00ec001098a465c90280291dee36aa008c01d0022033473081cf00bd00460088b6714ca536c030cc8d102231ac5068a1700aa338c44493dd20b2013e949855518c9004600e86d9102228345098a171a76338c61088891b4208ac7198011009e)) (q (ReplayFast.packedGroup 6 0x284c610809a808313cc14188111416359c5098cf5141a328c69d813900220fac1be8065085e061424486d903863ed444b889918e6253c44680510082029c54f80cb15710106005818505060aac0208e7b018a129436a88a503fe09e2053c8110912226c4b888fb0d66285c4448a1318422834450801107d6196c4168195031e0a841af847f24160bc42eb40598002012c0728031014220445068d3b002203fc02c85f317a219b424d959d042e20b41f286f880fb00041e8815d021204a454f818480b3012c02c8031014220445098c21043201f421b8cd7013704cc1a9407d800203fc09c837d07a2419c517820f02ae029a02cc04b006202844088a1318420044023805900d9011e000801101aa012c10c8cd7087610dc7ba80468097026c018807d179a204450b8889142630845068ce300961acc3eb802f016e339c77782d70272030469d8da1017503060128b88816f04e432086470c8a29545c48b4b2cd631a443e87110892368c46c885303d6163204dc001006201f45e68811141a338c04d8010812b000421f937280fb012c01887d7005e0254000801d07a202dc03e4095803a025205ec885068a0fda05dcc69017901f609c809501a20aa44078de301822e245068a130832113420d8c210b3d019600083d102ae4234094807d00c90256320864514aa2c745c480d72cf6042a02cc00120ce0c6417384250129012e3eb813900b200bc02580a9901e283467180a90021028e000801106320ffc41680a280b300c43eb802f00b202ec5e681391022283469d8da105520d6205ec41b0b3d02ee02c8bcd002220445068ce30153000404dc0ff0be618dc14f40598fae026c0218139004a016204dc00100220c641ff92fb2ad60a5a039c0a9163d01664078a0d1a7636845098c2119c62c745c480d7170e5034244967b04e601cc2cf4031800204e4133802f00620aac072805902860a0c2e3809b03ce10c4533960b1b52203c5068a0b1a762fdc6b38c690176038c21b82991a0e214c64a8125074e227a05dc00102860a0c2e38355030a1a441ad409b8022016401880bd00c501660008031005e04e410c805919ae10ec21b84491eea029a02cc031043200bc05d843719ad00c60178031013600040a182670fae016400081430fae04e41aa80c6813700c401780010286051413387d700b304e44078a0d1426285c69d8ce3184222246d0835717122d2c634966b0762092a018c031005e1f5c09c80170097010c012809a806300bc01887d700021304021813900b200962e380248063000401784c109e6099c3eb813903ee00c402540bd8002051421b90588177000410c84c105061f5c0fb8371101e21545068a0b142a112c6b389bf01c102962dc86ce814701d49a1409f800208b4082409b901e283469d8da1142630846718b8916e22e1c7e2966b1f7e37b4a068e3317ca01ce53e80c880b30004260826714aa2e245a583b10499012e52a8b89170e2e0c4078689049a283450a885526ee26fc237844d089602f2024c82d002100be06a8010805313640004025910e00bc154401380024d0ca028e6880230044012804901ae004c02580a10f660164a2a880f1a220b6c5068a130d32338c4fb8e550052082a02cc011004a01cc5e6404b878e2ca2024c011004a026c5e64025800200441d1802500ee012c024823b2d864bcc16981a701de4c34171809f00b21324149880f1f5609145099011058d027e0008011004a01dc135804880970004008802500ee0e8c024823b2d8609ac97983830172040402c809f180203ba024c011004a004c013c3c908b1009600880250026440418240258002004c00b802504765b0c1c180db0e12126c0248355101e28346518021096e36a42e3952f2a721714217802718ed0126009880f141a328c25b85eb06a23cd418540258002005c0098493070e01241aa8025083901260098493101e110c509885518421a0c024955a804f283467192190ebe3f5c0518f0a804b0b6c4078a0b1ace284c6108a0d1a7617140138ce3243a0092024c001002600441d1908d0876214c2398456804f039436c804a804b34ec6d08ce30f2600942df80bb1771004e01395e90002004403b8bcd07460124009872304764b1cb6f80fb06f630fc1c481f1014a2152009c01100922f3403b80e301060f243eb83b1101e2d1c5248b4b141a338c1ab80128107050c00040498022038c024808281c70ec414c408380220ec420f84151bc501260088077002e2f32013c011004e01247e980cf28aa007405080111fa6038c09c87d705b6203c509896922f20f1c2448b1d01e20aa458d80010e4216ec6c581332dbe56ec04186830a7d038e16d880f141a338c651801122f20f1c7c5848916322c74592889b27ba1a0405940d7878e2c72067c1d900010126000802706fa00441d1826700920f241428143028a0d54027828303ce061424680e5101e45e40de8f150db2284c610853c8093033c02480d700220e8c4078a0d1426308402780110792328c0108ce315fe2c145858b031c02038a06bc0010092033c13380270fae00441d18139028a013c063880f141a282c5098c2112d2122406b8b89172e2de43c980f081af002c244892f19c634ec00883a30db24ddc78480d70886101c75980e901e22e0c2168e95095606ec15183f281e31acc7c584a881d3) (ReplayFast.packedGroup 6 0x42b486cd096a138c06e86ca8063009400d8017002203bc0308bcd00621d7c416803a8063005c0048b2914da2d5c5cd811716f9009600d875b002e002400880ed008e03c4061870901b6126c4078a0d142620b46518c2114be35642f3401b8012022c00840178022002400a8017003600940388031179a3bbc06a8641020100c6012801700534b140794025827200440048015002e006c06a807100aa1dd43af8025179a2044506894d194600a467382d7015a171c235806a800f31a40034029979a00543598009027219043228647106a29545c68b4b163a2f3c3bb8327142e21f444488d9006500960088009002a005c06a8071027203cc1ff80550ebe20b49f28b8a803701940444017819e00bc00b80150d6600240128031179a006c4088641005228345098a55171a2e247e283271a76338c4fb8cf518423a8437a8f310ade09ec27d923e80630094067802f002e099c6e0802980121904322864714aa2e345a58b89072e3f141d88a0d1426282c7338d3b19c627dc6108bf7045615bc3f4800b0852137a012c017005e033c00491610c82171c1a7873d027201543b787750eee29945a98bcf0762378c506894d00d5006e5e68eee802b002409c8025002a00a4017804308ce00c45e68abd0036283450a8ca319c6253403489bf004220ec3ba875f0eee00dc0358051170d01ae09c8dcd032201bc435897511620f5c03f405197062d2c60783b4806f2c7458b81af163d00c6018801501fd00a600a8025001204e4018802900e6203c50a89bf00a200dc017805506061f6453d4051804a002400a80310052203caad8a0d1946008450989f719c601cc5d890d7170e2e541e3844b14fe02d201bc009101e28345098ce313ee389c5c68fc91cfd00a600a8009002203ec06380f9008e00a41ff836f26861d6c3af870905b212f404f80dc8063002400a8025070e0e1476d841c802b0044012805101c60ffc0188015006e0044071806d07fe002403081531846032201bc0091bd20e1200ac01101c602ec04d80150bee131c0514031802203840048047011600c2012c025007e2f3401b802f0012204c04e844900d500fe0048011007e423421d882d2a5104065c680ad815a323204eca0d19c600245248b5116ae2d2c20a81e11e0e528474a809c804b00dc01280ff8012004407983ff2686378c1b7875f105a0b6201bc025001203b404d8061006a00dc2f98bcd02a613fc31b8eef0eb60322012c017001200441c383850c9620b41ef40178012004400b803701160092000d467000103f66d5800081f74bcc00040f98a2a000201ac035000103de6b9800081e75df400040f1af2a0002077c7ed000103b66fb800081d3561c000408d811a0002072c55f0001038e18c800081c3419c00040dd81e6000206bcf7500010346916800081934904000400b80160db2063d6c3000103167678000818740fc00040c1ab3a000205ec1cd000102ee97d8000816f4c2400040ab80162292053c00b069502860808000813703fc000409586f2000203fc00b01d901f6211800080db1094000405b847a0002025c2350001011e11d800080830f3c000403f87a20002018c001258a155a012c00101fe005c2f98bcd1aa5002601780250012012c0508031051a009401780090096037409c85fb18d212249488885117600fc21b82990a220c3c1a2811a807f000401280110012012c06e803f00e24ff45058d67141a328c0188283005e171c02d851500fa0e043cc80db21a2519a018c0110012012c01280dd00624ff45098c2100d900fe0128009009602840178001043201fc030803503ce375c0c24025805e011c008800900961f5c01f804100e22f344088a0b17ee284c610802514aa2c745b88b4b015a31a4195824f048e30544038345076d009609c802480e3000407f8bd1055e131c99d4041800200bc02380110012012c3eb813907a21fb4063825f07f6423201fc001005e011c00880090fae00fc020803500a1010609c8043008100fe000801100961f5c09c85150f3200fc063831907fe55ac114403f80020f4401a825f007d008e04a880f141a328c0108a171112338c3598139002220b401188532b42573474a83c724121f2405590548047203c5098c2130120f1c226844b101e28346518021142e22245098c2119c6282c02c8e9500462dcc82a8b99071a214202ccb7117065b447f94051905a05dcac784490da5012e64f8000804b19040124047800200bc0049795002200c45e680610dd61f5c02580471696377c5c1404b80020024bca801100622f344088a0b17ee00bc03086eb0fae04e42fd8047163a2d2c63484490656305494880bd0a21011e0058811141a25346718ca31a5204e400883eb0b8e1904235938d273a0b5c6348e95008e32545778c6500e2154c2a485e926ea030c8344047902228346718e9518d24e349ce82d70b8e1904651846b129a00441f5844b25220432011c793004602aa020c02506b100c60008d8b0a29002600581390062012c0508811141a282c6518bf700b20a0c020805b0862011c21b8299192a214c0178c690b8e10cc683960b024a0024aed40478506359c017843301b601f2020c04b00b20a0c0728031014203744088a0d0272011c02084370532325442a805118d21a4424486d90a2222149a883f680a3028406e88110082))) (q (q (ReplayFast.packedGroup 6 0x3147b080b703e6508c01e80a48017000c1338155025a1b640b0800b0022061c03b81e51b461a5c34a832b000e002432080130b8e226444d80b3004e4e32009caaf000d004602080991ec2150a005c003000e058432085c7025a1b640b28213002600448c48f650ef61de44c481ff14463a540054029800600640678022804f2a845114025800600640d2801d0d0e20b40064023905a170a00ec0d50033000c29284430032058c68380208033000c00c80230356149400b8003000e00240aa83c5025a12242928443080e1b64099801d044e3acc67b84db0f8e1a0c34b8a231452078c305889b1e8e3afc44480b309a611dc37b82690e3100760048007091259ec3238645037100660018023035600643598525025a04e401280cf02c600740b0807b000e002400181630b8a1b640c684890a4a005c39e8027044e3acc67b87c70d36288c5128a1d112a07d477a89750692252c1178531094a1242013c003000e002436c818d02c61224b3d86550fd23acc34d8699113500960038003035612242218407030e0eb40fd83cd1242248c3e3892f1282060c7c94023800604b4011813b000e000c0b08525080e1b642c486410b8e4e741a48347044e3acc51187c70f921a5c4c493a1045d008e0018525088600840e980030012001c01085250032020c0aa8443080e04b436c8023030e05f403b832b155622cc34b8695113602cc32381e309b5008e02080cc8043000c09d4019800614940d28e510266005e00180e68027000c20481608023000c0b0901f02c9003600181228013000c0d1400782ce000e0018007053200446fd8062800f000c003828300120a14727848914263084506837d00220fac02482a106be1b8455d8c9320b23c242268097112a22644758961005e171c53189ff040a02ac0cf800d01be032c69a84e4800f000c00b82550046005c0d9800304aa004c0088049054200bc003801b003200240088031010201f402d8095000a054c0e48462800b00c403e805b012a026401680810206140c93480050501006e02080c5006100667978184802f00bc0048003050a0f24009804905420d7c37080070766079c40b89d7142606146109168800f000c72f82188007001c00480170092000a00bc013074600240278fd280070b1c00183c9161d001e00b80070092006400895c3071d00660108b9a800f005c02495c32be61a0c0248811142630844fb8a0d19c6004430584d3192603545df8a6902e229fc003401780321f5c00880d5102228346718ca300261bac32085c7273a4e3423582d71d2a46242a9801718c900664088a1318422834450801300120044024801b003229545c196d11f462e2c704805909122aec64991790b2a3e2c53190210e42023412284d30b76225402b8b1d0a3625d436a84b91bfa02fc14e804b0429006600880130056006c02487d7102228546998a131842002401780270d660ecc012819d02e2284c6108489301200cc3de8018804f002418180270052456a019ca1312d22dec5cc804d09ba06f40474025961a2c14a8e8b0080370124009800900220094704802b038e00b400d803181a2498a016c08100b602da00dc011002600ac8e3800910222854699819d142e22244df8a13184228346718d2900362c34b838af88057011c39180911b1a1e9c05080c0804b01244088011004a2954b688b8b01aa05c400c40258026002400880d500560ecc012402b8012204450a8d33033a20440048171004e00a45d7915b0033284c6108489182e0062014c63b141d009e5868e5f1611009604c80d104461e9c931866d00b6030465780fc80270124017800900260a141e4835f1022214450986830d2230840c28ca70909005e0158710802700bc024904f00ea004c0048fd3006220547778ff71cd228345098647083200b46108016803707a4a0682ad1a8a1224210401798d2167a009c01304ce00240248075209e00943eb8017004e006c40880671dde399c20d8419141a282c329800b1a76338c0ff850d1d450096024801304ce00444078a0d1a76338c6d08d490566002458180251711006e5dc8003176d004e00d80090092413c0178031002601dc01440138082004a018d04f00122edc82680d300f100a677788110c6e283401c85ee804b0f24126401b809201d200ac0710069002600480150036014a011c4371919006e00a8009005e00fc0c2869124d5005600a802f007600bc00d85968043000c5cc401780062e2a00ac0150036004404d80a901de2f347778637015e17e426380ba802b005400d8028802b008400a8083002e002420e838705b6203c5068ce31caa006c9a18ca32692282c6b385c50f263ed4a5084fc8043006c00b800914da2e6c4079343141a284c1ff8419083630840798f8b0b3e2ee200dc0170062009400d8abd141a328c0108bcd00461ddc01b8017141a328c0108ce3001258a401992d30d021a6c2e294a107c500ce5068ca300422d2c5c18fc90229008e00b8009157a28346518021142e22246718bcd171a2ca45ab8449173654e474a8f8b091248241f1401b8062009400d801101f2150401180330ebe1ddc019801700863cbca2a40438076190400b84671022339c5068ca3129a0084035403b8066005cbd54033801204e402a40238022006c07c80250eb6005c00a800908be06cc01184c30b6a) (ReplayFast.packedGroup 4 0x55419381e9078a00047938471080e18a2000c00b0006001c26281a50eb6162c00080e901ca03aa007c00b0006077a006c00b000605ea005c003001a004400581630d22007a005c003000e0034005816100220fac00b819b010e0a3c3708851271a214c1f886970d2a288c512843b03ca1124225898913c6035c442875102aa082405380df2735002e001800d002e0a3c33480030016003400b828f1e4e06941d9801100560054018808100fa1e6c02d80c1017a03f4657800f04f9005e41680118006001c004800d0016149400881610b8e19041138443002e33dc75987ad0f8e1f243c280f701b2288c51486970d22226c0d589891b0e248c444816303f6033c02f815502ca0f14026809308720be2008c0030a4a39840018525001a110c0e98003051e002c07b87850f5a149400680110062020402d80b9003a02f416e875926ba006200ec00b0f0a00c402d80b921da0204795800d0132088c2f6809505ba0e443ac80198622182a008c0030b41003606a80208017000c0058163003a1a4400f80188017001c001812d001606ac244967b003a0064001882d0336003400886971cb100360018007033635240068a2300271a0c75f90a88023001c00486470c8a1fa444d86951cb1002e001801d004a00a400c800b0046034402e80410132)) (q (ReplayFast.packedGroup 3 0x540d58e7f19e6396c4fa801302c50056003800d0006003c0008165000a1494416819b0592006c0d240059e6a0032000c003001a003c3d9800102c2001402281ab002339fc4f98ce3000e002400680030f66214c72a938d010a2a0413683c0800b002c0018007001a1ecc2c5882d044d00060068007000600043d9800f09a20a2c26281ab00223cbc73f816313e617bc0188ce30c6e03a441e80050a490046001800b000e13142c580e901a20b2a000c4f30002003400380030f6606940b0822700223c9c7138a23144a3afc4f18e450266052a008c00b000603d40034001801a001c00181a50f66003c02280610356) (q (ReplayFast.packedGroup 2 0x3232000c00d0016000c0038009001e1ecc0008161010a00141f580130b16066c13680110356010402380fb016e0ffc2a0823307a63afc55d8853040611340584011800e002c001800d0026162c00081610f660042009c82d000b003400184ca8003002c003800d00061ecc0008165000a1494416858b0336) (ReplayFast.packedGroup 0 0xc006800103ca))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464817 : (runProg 6 (evenMask 217) (s2464817,get4 s2464817 0) p2464817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h51 h52 h58 h59 h61 h63 h64 h96 h108 h115 h122 h125 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464817 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2910,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z802 1),Z3837,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1482 32),(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u70 Z279 70),Z3331,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,Z3943,Z981,Z981⟩,Z1640,Z2381⟩,⟨⟨Z466,Z3524,Z466,Z466⟩,⟨(R u7 Z1129 7),Z4020,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1822 u52 52),Z2583⟩,⟨⟨Z633,Z3697,Z633,Z633⟩,⟨Z1330,Z4111,Z1330,Z1330⟩,(R u71 Z1988 71),Z2778⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z858,Z3875,Z858,Z858⟩,Z1506,Z2287⟩,⟨⟨(R u71 Z309 71),Z3384,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1019,Z3961,Z1019,Z1019⟩,Z1698,Z2410⟩,⟨⟨Z503,Z3574,Z503,Z503⟩,⟨(R u32 Z1174 32),Z4039,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R Z1851 u108 108),Z2685⟩,⟨⟨(R u70 Z670 70),Z3737,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4132,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2023,Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3905,Z894,Z894⟩,(R u32 Z1537 32),Z2335⟩,⟨⟨(R u1 Z370 1),Z3434,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1056 u69 69),Z3981,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1730,Z2463⟩,⟨⟨Z538,Z3616,Z538,Z538⟩,⟨(R u57 Z1229 57),Z4059,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1905,Z2703⟩,⟨⟨(R u7 Z706 7),Z3763,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1390,Z4159,Z1390,Z1390⟩,Z2061,(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3304,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z948 u115 115),Z3923,(R Z948 u115 115),(R Z948 u115 115)⟩,(R (R Z1584 u96 96) u127 127),Z2357⟩,⟨⟨Z428,Z3489,Z428,Z428⟩,⟨(R u70 Z1095 70),Z3999,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u51 Z1760 51),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z579 u108 108),Z3651,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R Z1292 u58 58),Z4080,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1947 70),Z2756⟩,⟨⟨(R u32 Z749 32),Z3805,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1421,Z2135,(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z2928 57),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z809 1),Z3854,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1486,(R Z2196 u59 59)⟩,⟨⟨(R u7 Z287 7),Z3339,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z986,Z3947,Z986,Z986⟩,(R u1 Z1650 1),(R u63 Z2388 63)⟩,⟨⟨Z474,Z3550,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4024,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1826,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3710,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1344 u59 59),Z4116,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1997 71),Z2782⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 (R u121 Z3138 121) 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z868,Z3879,Z868,Z868⟩,Z1516,(R Z2300 u61 61)⟩,⟨⟨(R u71 Z313 71),Z3390,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1028 u5 5),Z3965,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1705,Z2419⟩,⟨⟨Z510,Z3579,Z510,Z510⟩,⟨Z1186,Z4044,Z1186,Z1186⟩,Z1866,Z2689⟩,⟨⟨(R u70 Z677 70),Z3743,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1378,Z4137,Z1378,Z1378⟩,Z2034,Z2803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u125 Z3194 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 Z902 51),Z3909,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u63 (R u32 Z1541 32) 63),Z2340⟩,⟨⟨(R u1 Z379 1),Z3441,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1065 6),Z3985,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1741,Z2475⟩,⟨⟨(R Z551 u44 44),Z3620,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1235 57),Z4065,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1915 6),Z2710⟩,⟨⟨(R u71 Z720 71),Z3778,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u32 Z1394 32),Z4165,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u57 Z2072 57),(R u63 (R u51 Z2824 51) 63)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3314 u96 96) u127 127),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z952,Z3929,Z952,Z952⟩,(R u32 Z1589 32),Z2361⟩,⟨⟨Z437,Z3501,Z437,Z437⟩,⟨(R u70 Z1102 70),Z4005,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1777,(R u57 Z2506 57)⟩,⟨⟨Z590,Z3656,Z590,Z590⟩,⟨Z1306,Z4085,Z1306,Z1306⟩,Z1952,Z2760⟩,⟨⟨(R u32 Z758 32),Z3813,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1427 u96 96),(R Z2142 u58 58),Z2890⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3861,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1491,(R (R (R Z2220 u105 105) u108 108) u123 123)⟩,⟨⟨(R u7 Z295 7),Z3353,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z995,Z3951,Z995,Z995⟩,Z1661,(R u63 Z2394 63)⟩,⟨⟨Z481,Z3560,Z481,Z481⟩,⟨(R u71 Z1152 71),Z4029,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1835,(R u51 Z2610 51)⟩,⟨⟨(R u6 Z650 6),Z3716,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1348 u59 59),Z4121,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z2003 71),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R u125 Z3155 125) u127 127),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3897,Z876,Z876⟩,(R Z1528 u96 96),(R u125 Z2316 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3415,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1037,Z3971,Z1037,Z1037⟩,Z1716,(R Z2434 u127 127)⟩,⟨⟨Z519,Z3593,Z519,Z519⟩,⟨(R Z1210 u96 96),Z4049,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R Z1876 u5 5),Z2693⟩,⟨⟨(R u7 Z691 7),Z3754,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u32 Z1382 32),Z4143,(R u32 Z1382 32),(R u32 Z1382 32)⟩,Z2043,(R u63 Z2808 63)⟩⟩,⟨⟨⟨Z163,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z163,Z163⟩,⟨(R u51 Z911 51),Z3915,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u63 Z1549 63),Z2345⟩,⟨⟨Z391,Z3458,Z391,Z391⟩,⟨(R u6 Z1073 6),Z3991,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1745,(R Z2484 u108 108)⟩,⟨⟨Z556,Z3629,Z556,Z556⟩,⟨Z1271,Z4069,Z1271,Z1271⟩,(R u6 Z1923 6),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z727 71),Z3784,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1404,(R u57 Z2080 57),(R (R Z2854 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3319,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z963,Z3933,Z963,Z963⟩,(R u32 Z1595 32),Z2368⟩,⟨⟨Z448,Z3510,Z448,Z448⟩,⟨(R u7 Z1113 7),Z4009,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1798 u115 115),Z2551⟩,⟨⟨(R Z602 u5 5),Z3663,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1316 u89 89),Z4102,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u7 Z1967 7),Z2765⟩,⟨⟨Z778,Z3826,Z778,Z778⟩,(R Z1450 u61 61),(R (R Z2165 u105 105) u108 108),Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3096,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z847,Z3866,Z847,Z847⟩,(R u32 Z1496 32),Z2277⟩,⟨⟨(R u71 Z301 71),Z3376,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z3957,Z1002,Z1002⟩,(R (R Z1687 u105 105) u113 113),(R u63 Z2399 63)⟩,⟨⟨Z495,Z3568,Z495,Z495⟩,⟨Z1158,Z4034,Z1158,Z1158⟩,(R Z1847 u108 108),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3722,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4127,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2016,Z2791⟩⟩,⟨⟨⟨Z88,(R (R (R Z3180 u58 58) u61 61) u64 64),Z88,Z88⟩,⟨Z884,Z3901,Z884,Z884⟩,(R Z1533 u96 96),Z2330⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3425,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z3975,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1722,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z527,Z3602,Z527,Z527⟩,⟨(R u57 Z1220 57),Z4054,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1900 u69 69),(R Z2697 u115 115)⟩,⟨⟨(R u7 Z700 7),Z3759,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u32 Z1386 32),Z4149,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2051,(R u63 Z2814 63)⟩⟩,⟨⟨⟨Z189,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z189,Z189⟩,⟨Z926,Z3919,Z926,Z926⟩,Z1571,Z2352⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3472,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1086 70),Z3995,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1751,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R Z575 u108 108),Z3641,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1277,Z4074,Z1277,Z1277⟩,(R u70 Z1938 70),(R Z2749 u113 113)⟩,⟨⟨Z735,Z3791,Z735,Z735⟩,Z1411,Z2117,Z2862⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3323,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z975 u52 52),Z3939,(R Z975 u52 52),(R Z975 u52 52)⟩,(R (R u32 Z1610 32) u64 64),Z2374⟩,⟨⟨Z457,Z3517,Z457,Z457⟩,⟨(R u7 Z1122 7),Z4015,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1806,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z619,Z3689,Z619,Z619⟩,⟨(R (R Z1320 u89 89) u122 122),Z4106,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1974 7),Z2770⟩,⟨⟨Z792,Z3830,Z792,Z792⟩,(R Z1454 u61 61),(R (R Z2169 u108 108) u122 122),Z2906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2911,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z804 1),Z3839,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1483 32),(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3333,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z982,Z3944,Z982,Z982⟩,(R u1 Z1644 1),Z2382⟩,⟨⟨Z468,Z3525,Z468,Z468⟩,⟨(R u7 Z1130 7),Z4021,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3701,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1333,Z4113,Z1333,Z1333⟩,(R u71 Z1991 71),Z2779⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3104 u108 108) u122 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z860,Z3876,Z860,Z860⟩,Z1512,Z2289⟩,⟨⟨(R u71 Z310 71),Z3385,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1022,Z3962,Z1022,Z1022⟩,Z1699,Z2412⟩,⟨⟨Z504,Z3575,Z504,Z504⟩,⟨Z1176,Z4040,Z1176,Z1176⟩,Z1852,Z2686⟩,⟨⟨(R u70 Z673 70),Z3739,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1375,Z4133,Z1375,Z1375⟩,Z2025,Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u125 Z3186 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z3906,Z896,Z896⟩,(R u63 (R u32 Z1538 32) 63),Z2336⟩,⟨⟨(R u1 Z373 1),Z3436,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z3982,Z1057,Z1057⟩,Z1731,Z2464⟩,⟨⟨Z548,Z3617,Z548,Z548⟩,⟨(R u57 Z1231 57),Z4060,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1909 6),Z2704⟩,⟨⟨Z709,Z3764,Z709,Z709⟩,⟨Z1391,Z4160,Z1391,Z1391⟩,Z2063,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3307,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z949 u115 115),Z3924,(R Z949 u115 115),(R Z949 u115 115)⟩,(R (R Z1585 u96 96) u127 127),Z2358⟩,⟨⟨Z431,Z3491,Z431,Z431⟩,⟨(R u70 Z1097 70),Z4000,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u51 Z1763 51),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z580,Z3652,Z580,Z580⟩,⟨(R Z1293 u58 58),Z4081,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1949 70),Z2757⟩,⟨⟨(R u32 Z751 32),Z3806,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1422 u96 96),(R (R Z2138 u44 44) u58 58),(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z3858,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1487,(R (R (R Z2217 u105 105) u108 108) u123 123)⟩,⟨⟨(R u7 Z292 7),Z3341,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z987,Z3948,Z987,Z987⟩,(R u1 Z1653 1),Z2389⟩,⟨⟨Z477,Z3555,Z477,Z477⟩,⟨(R u71 Z1146 71),Z4025,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1828,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3712,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1345 u59 59),Z4118,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1999 71),Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u125 (R u121 Z3148 121) 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z870,Z3881,Z870,Z870⟩,Z1517,(R Z2301 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3410,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1031,Z3966,Z1031,Z1031⟩,Z1707,Z2421⟩,⟨⟨Z512,Z3581,Z512,Z512⟩,⟨Z1193,Z4045,Z1193,Z1193⟩,Z1869,Z2690⟩,⟨⟨(R u70 Z679 70),Z3745,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1379,Z4138,Z1379,Z1379⟩,Z2035,Z2804⟩⟩,⟨⟨⟨Z141,Z3200,Z141,Z141⟩,⟨Z903,Z3910,Z903,Z903⟩,(R u63 (R u32 Z1543 32) 63),Z2341⟩,⟨⟨(R u1 Z382 1),Z3443,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1067 6),Z3986,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1742,Z2477⟩,⟨⟨(R Z552 u44 44),Z3621,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1237,Z4066,Z1237,Z1237⟩,(R u6 Z1918 6),Z2713⟩,⟨⟨(R u71 Z721 71),Z3780,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1395,(R u57 Z2074 57),Z2835⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3315 u96 96) u127 127),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z954,Z3930,Z954,Z954⟩,(R u32 Z1590 32),Z2362⟩,⟨⟨Z440,Z3505,Z440,Z440⟩,⟨(R u70 Z1103 70),Z4006,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1783,Z2541⟩,⟨⟨Z596,Z3658,Z596,Z596⟩,⟨Z1307,Z4086,Z1307,Z1307⟩,Z1958,Z2761⟩,⟨⟨Z761,Z3816,Z761,Z761⟩,Z1428,(R (R Z2143 u44 44) u58 58),Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),Z3862,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1492 32),(R (R Z2221 u108 108) u123 123)⟩,⟨⟨(R u7 Z296 7),Z3372,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z3952,Z998,Z998⟩,(R u65 Z1670 65),Z2395⟩,⟨⟨Z484,Z3563,Z484,Z484⟩,⟨(R u71 Z1153 71),Z4030,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1837,(R u51 Z2613 51)⟩,⟨⟨(R u6 Z651 6),Z3718,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1354,Z4123,Z1354,Z1354⟩,(R u71 Z2004 71),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3158,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3898,Z878,Z878⟩,(R Z1529 u96 96),Z2317⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3417,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z3972,Z1041,Z1041⟩,Z1718,Z2435⟩,⟨⟨Z521,Z3595,Z521,Z521⟩,⟨(R Z1213 u96 96),Z4051,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R Z1878 u5 5),(R Z2694 u115 115)⟩,⟨⟨(R u7 Z694 7),Z3756,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1383,Z4144,Z1383,Z1383⟩,Z2045,(R u63 (R u51 Z2811 51) 63)⟩⟩,⟨⟨⟨Z164,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z164,Z164⟩,⟨(R u51 Z913 51),Z3916,(R u51 Z913 51),(R u51 Z913 51)⟩,(R u63 Z1550 63),Z2346⟩,⟨⟨(R u65 Z396 65),Z3467,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z3992,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,Z2485⟩,⟨⟨Z559,Z3632,Z559,Z559⟩,⟨Z1272,Z4070,Z1272,Z1272⟩,(R u6 Z1924 6),(R Z2724 u61 61)⟩,⟨⟨(R u71 Z729 71),Z3786,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1405,(R u57 Z2081 57),(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3320,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z972,Z3934,Z972,Z972⟩,(R u32 Z1601 32),Z2369⟩,⟨⟨Z450,Z3512,Z450,Z450⟩,⟨(R u7 Z1116 7),Z4010,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1799,Z2560⟩,⟨⟨(R Z605 u5 5),Z3668,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4103,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1968 7),Z2766⟩,⟨⟨(R Z786 u96 96),Z3827,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1451 u61 61),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z849,Z3868,Z849,Z849⟩,(R u32 Z1497 32),Z2278⟩,⟨⟨(R u71 Z302 71),Z3378,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z3958,Z1003,Z1003⟩,Z1693,(R u63 Z2401 63)⟩,⟨⟨Z496,Z3569,Z496,Z496⟩,⟨Z1163,Z4036,Z1163,Z1163⟩,Z1848,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3724,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4128,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2017,Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3902,Z886,Z886⟩,Z1534,Z2332⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3427,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1053 u69 69),Z3976,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z528,Z3613,Z528,Z528⟩,⟨(R u57 Z1223 57),Z4055,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1901 u69 69),(R Z2698 u115 115)⟩,⟨⟨(R u7 Z701 7),Z3760,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u32 Z1387 32),Z4150,(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2054,(R u63 Z2815 63)⟩⟩,⟨⟨⟨Z190,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z190,Z190⟩,⟨Z929,Z3920,Z929,Z929⟩,Z1572,Z2353⟩,⟨⟨Z421,Z3475,Z421,Z421⟩,⟨(R u70 Z1089 70),Z3996,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u51 Z1752 51),(R u57 Z2493 57)⟩,⟨⟨(R Z576 u108 108),Z3642,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1283,Z4075,Z1283,Z1283⟩,(R u70 Z1940 70),Z2753⟩,⟨⟨Z739,Z3792,Z739,Z739⟩,Z1415,Z2122,Z2863⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3325,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z976 u52 52),Z3940,(R Z976 u52 52),(R Z976 u52 52)⟩,(R (R u32 Z1611 32) u64 64),Z2377⟩,⟨⟨Z459,Z3519,Z459,Z459⟩,⟨(R u7 Z1124 7),Z4016,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1812,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3690,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1321 u122 122),Z4108,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1976 7),Z2771⟩,⟨⟨(R u1 Z795 1),Z3832,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u125 Z1458 125),Z2170,Z2907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2926 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z806 1),Z3840,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1484 32),(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u7 Z285 7),Z3335,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z983,Z3945,Z983,Z983⟩,(R u1 Z1647 1),Z2383⟩,⟨⟨Z469,Z3545,Z469,Z469⟩,⟨(R u71 Z1139 71),Z4022,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3707,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1336,Z4114,Z1336,Z1336⟩,(R u71 Z1993 71),Z2780⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u125 (R u121 Z3136 121) 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z863,Z3877,Z863,Z863⟩,Z1513,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z311 71),Z3386,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z3963,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,Z2413⟩,⟨⟨Z506,Z3577,Z506,Z506⟩,⟨(R u32 Z1178 32),Z4041,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1860,Z2687⟩,⟨⟨(R u70 Z674 70),Z3741,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u32 Z1376 32),Z4135,(R u32 Z1376 32),(R u32 Z1376 32)⟩,Z2028,Z2800⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u125 Z3187 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3907,Z898,Z898⟩,(R u32 Z1539 32),Z2337⟩,⟨⟨(R u1 Z376 1),Z3437,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1060 6),Z3983,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1733,Z2469⟩,⟨⟨(R Z549 u44 44),Z3618,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1232 57),Z4061,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1912 6),Z2706⟩,⟨⟨(R u71 Z714 71),Z3775,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u32 Z1392 32),Z4162,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u57 Z2067 57),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3312 u96 96) u127 127),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z950 u115 115),Z3925,(R Z950 u115 115),(R Z950 u115 115)⟩,(R Z1586 u127 127),Z2359⟩,⟨⟨Z433,Z3495,Z433,Z433⟩,⟨(R u70 Z1099 70),Z4001,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1768,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z586,Z3653,Z586,Z586⟩,⟨(R Z1294 u58 58),Z4082,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1950 70),Z2758⟩,⟨⟨Z752,Z3810,Z752,Z752⟩,(R Z1423 u96 96),(R (R Z2140 u44 44) u58 58),(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3052,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z814,Z3859,Z814,Z814⟩,Z1488,(R (R Z2218 u105 105) u108 108)⟩,⟨⟨(R u7 Z293 7),Z3351,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z989,Z3949,Z989,Z989⟩,(R u1 Z1655 1),(R u63 Z2390 63)⟩,⟨⟨Z478,Z3557,Z478,Z478⟩,⟨(R u71 Z1148 71),Z4027,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1831,(R u51 Z2606 51)⟩,⟨⟨(R u6 Z647 6),Z3713,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1346 u59 59),Z4119,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z2000 71),Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 (R u121 Z3149 121) 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3895,Z873,Z873⟩,Z1525,(R Z2302 u61 61)⟩,⟨⟨Z315,Z3412,Z315,Z315⟩,⟨Z1032,Z3969,Z1032,Z1032⟩,Z1710,(R Z2432 u127 127)⟩,⟨⟨Z513,Z3589,Z513,Z513⟩,⟨Z1196,Z4046,Z1196,Z1196⟩,(R Z1874 u5 5),Z2691⟩,⟨⟨Z686,Z3746,Z686,Z686⟩,⟨(R u32 Z1380 32),Z4140,(R u32 Z1380 32),(R u32 Z1380 32)⟩,Z2038,Z2806⟩⟩,⟨⟨⟨Z161,(R Z3210 u122 122),Z161,Z161⟩,⟨(R u51 Z905 51),Z3911,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u63 (R u32 Z1544 32) 63),Z2342⟩,⟨⟨(R u1 Z383 1),Z3445,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1069 6),Z3987,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1743,(R Z2482 u108 108)⟩,⟨⟨(R Z553 u44 44),Z3623,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1269,Z4067,Z1269,Z1269⟩,(R u6 Z1920 6),Z2719⟩,⟨⟨(R u71 Z723 71),Z3782,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1399,(R u57 Z2076 57),Z2836⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3317,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z956,Z3931,Z956,Z956⟩,(R u32 Z1592 32),Z2366⟩,⟨⟨Z442,Z3508,Z442,Z442⟩,⟨Z1105,Z4007,Z1105,Z1105⟩,(R Z1795 u115 115),Z2547⟩,⟨⟨Z599,Z3660,Z599,Z599⟩,⟨Z1309,Z4087,Z1309,Z1309⟩,(R u7 Z1962 7),Z2762⟩,⟨⟨Z769,Z3817,Z769,Z769⟩,Z1429,Z2161,Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3863,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1493 32),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u7 Z297 7),Z3373,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z3955,Z999,Z999⟩,(R u65 Z1673 65),(R u63 Z2396 63)⟩,⟨⟨Z490,Z3564,Z490,Z490⟩,⟨(R u71 Z1155 71),Z4032,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1841,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3719,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1356,Z4124,Z1356,Z1356⟩,Z2005,Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3178,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3899,Z880,Z880⟩,(R Z1530 u96 96),(R Z2324 u105 105)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3422,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z3973,Z1043,Z1043⟩,Z1720,Z2437⟩,⟨⟨Z522,Z3596,Z522,Z522⟩,⟨(R Z1214 u96 96),Z4052,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z1880,(R Z2695 u115 115)⟩,⟨⟨(R u7 Z695 7),Z3757,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1384,Z4145,Z1384,Z1384⟩,Z2048,(R u51 Z2812 51)⟩⟩,⟨⟨⟨Z187,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z187,Z187⟩,⟨(R u51 Z916 51),Z3917,(R u51 Z916 51),(R u51 Z916 51)⟩,(R u63 Z1552 63),Z2348⟩,⟨⟨(R u65 Z399 65),Z3469,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1076 6),Z3993,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1748,(R Z2486 u108 108)⟩,⟨⟨Z565,Z3633,Z565,Z565⟩,⟨Z1274,Z4072,Z1274,Z1274⟩,(R u6 Z1925 6),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z730 71),Z3787,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,(R u57 Z2083 57),(R (R Z2858 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3321,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z973 u52 52),Z3935,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u32 Z1608 32),Z2371⟩,⟨⟨Z451,Z3514,Z451,Z451⟩,⟨(R u7 Z1118 7),Z4011,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1800,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z612,Z3670,Z612,Z612⟩,⟨(R (R Z1318 u89 89) u122 122),Z4104,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1971 7),Z2767⟩,⟨⟨(R Z789 u96 96),Z3828,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1452 u61 61),(R (R (R Z2167 u105 105) u108 108) u122 122),Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3100 u122 122) u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z854,Z3873,Z854,Z854⟩,Z1499,Z2280⟩,⟨⟨(R u71 Z303 71),Z3380,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z3959,Z1004,Z1004⟩,Z1695,Z2404⟩,⟨⟨Z498,Z3570,Z498,Z498⟩,⟨(R u32 Z1168 32),Z4037,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1849 u108 108),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3733,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4129,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2019,Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3182 u61 61) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3903,Z889,Z889⟩,(R u32 Z1535 32),Z2333⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3432,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1054 u69 69),Z3979,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1725,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z529,Z3614,Z529,Z529⟩,⟨(R u57 Z1225 57),Z4056,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1902 u69 69),Z2700⟩,⟨⟨(R u7 Z703 7),Z3761,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u32 Z1388 32),Z4151,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2059,(R u63 (R u51 Z2817 51) 63)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3301,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z935,Z3921,Z935,Z935⟩,(R (R Z1582 u96 96) u127 127),Z2355⟩,⟨⟨Z424,Z3483,Z424,Z424⟩,⟨(R u70 Z1091 70),Z3997,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u51 Z1754 51),(R u57 Z2496 57)⟩,⟨⟨(R Z577 u108 108),Z3644,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1286,Z4078,Z1286,Z1286⟩,(R u70 Z1944 70),Z2754⟩,⟨⟨(R u32 Z745 32),Z3801,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1416,Z2124,Z2869⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3327,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z977 u52 52),Z3941,(R Z977 u52 52),(R Z977 u52 52)⟩,(R (R u32 Z1612 32) u64 64),Z2379⟩,⟨⟨Z460,Z3521,Z460,Z460⟩,⟨(R u7 Z1126 7),Z4017,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1820 u44 44) u52 52),Z2579⟩,⟨⟨(R Z628 u69 69),Z3692,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1322,Z4109,Z1322,Z1322⟩,(R u7 Z1977 7),Z2776⟩,⟨⟨(R u1 Z798 1),Z3833,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1475 u89 89),Z2181,Z2908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2927 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z808 1),Z3841,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1485 32),(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u7 Z286 7),Z3337,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z984,Z3946,Z984,Z984⟩,(R u1 Z1649 1),(R u63 Z2385 63)⟩,⟨⟨Z472,Z3546,Z472,Z472⟩,⟨(R u71 Z1142 71),Z4023,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3708,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1339,Z4115,Z1339,Z1339⟩,(R u71 Z1994 71),Z2781⟩⟩,⟨⟨⟨Z35,(R u125 (R u121 Z3137 121) 125),Z35,Z35⟩,⟨Z866,Z3878,Z866,Z866⟩,Z1514,(R Z2299 u61 61)⟩,⟨⟨(R u71 Z312 71),Z3388,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z3964,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1704,Z2415⟩,⟨⟨Z507,Z3578,Z507,Z507⟩,⟨(R u32 Z1181 32),Z4043,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1863,Z2688⟩,⟨⟨(R u70 Z676 70),Z3742,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1377,Z4136,Z1377,Z1377⟩,Z2033,Z2801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 Z3192 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z900,Z3908,Z900,Z900⟩,(R u32 Z1540 32),Z2339⟩,⟨⟨(R u1 Z377 1),Z3439,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1063 6),Z3984,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1736,Z2471⟩,⟨⟨(R Z550 u44 44),Z3619,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1234 57),Z4063,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1914 6),Z2707⟩,⟨⟨(R u71 Z717 71),Z3776,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u32 Z1393 32),Z4163,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u57 Z2070 57),(R u63 (R u51 Z2823 51) 63)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3313 u96 96) u127 127),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z951,Z3926,Z951,Z951⟩,(R u32 Z1588 32),Z2360⟩,⟨⟨Z434,Z3500,Z434,Z434⟩,⟨(R u70 Z1100 70),Z4002,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1774,(R u57 Z2505 57)⟩,⟨⟨Z587,Z3654,Z587,Z587⟩,⟨(R Z1295 u58 58),Z4083,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1951 70),Z2759⟩,⟨⟨(R u32 Z755 32),Z3811,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1426 u96 96),(R (R Z2141 u44 44) u58 58),(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3860,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1490,(R (R (R Z2219 u105 105) u108 108) u123 123)⟩,⟨⟨(R u7 Z294 7),Z3352,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z993,Z3950,Z993,Z993⟩,(R u1 Z1656 1),(R u63 Z2392 63)⟩,⟨⟨Z480,Z3559,Z480,Z480⟩,⟨(R u71 Z1150 71),Z4028,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1832,(R u51 Z2607 51)⟩,⟨⟨(R u6 Z648 6),Z3715,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1347 u59 59),Z4120,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z2002 71),Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 (R u121 Z3150 121) 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z3896,Z875,Z875⟩,Z1526,(R u125 Z2305 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3413,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1035,Z3970,Z1035,Z1035⟩,Z1715,(R Z2433 u127 127)⟩,⟨⟨Z516,Z3591,Z516,Z516⟩,⟨Z1202,Z4048,Z1202,Z1202⟩,(R Z1875 u5 5),Z2692⟩,⟨⟨(R u7 Z688 7),Z3749,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u32 Z1381 32),Z4142,(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2042,(R u51 Z2807 51)⟩⟩,⟨⟨⟨Z162,(R u63 Z3231 63),Z162,Z162⟩,⟨(R u51 Z907 51),Z3912,(R u51 Z907 51),(R u51 Z907 51)⟩,(R u63 Z1547 63),Z2343⟩,⟨⟨(R u1 Z386 1),Z3446,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1071 6),Z3988,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1744,(R Z2483 u108 108)⟩,⟨⟨Z554,Z3627,Z554,Z554⟩,⟨Z1270,Z4068,Z1270,Z1270⟩,(R u6 Z1921 6),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z726 71),Z3783,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1403,(R u57 Z2078 57),(R (R Z2853 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3318,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z3932,Z957,Z957⟩,(R u32 Z1593 32),Z2367⟩,⟨⟨Z443,Z3509,Z443,Z443⟩,⟨Z1110,Z4008,Z1110,Z1110⟩,(R Z1796 u115 115),Z2548⟩,⟨⟨(R Z601 u5 5),Z3661,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1312,Z4088,Z1312,Z1312⟩,(R u7 Z1965 7),Z2764⟩,⟨⟨Z772,Z3823,Z772,Z772⟩,Z1430,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,Z3864,Z845,Z845⟩,(R u32 Z1494 32),Z2276⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3375,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z3956,Z1001,Z1001⟩,(R u65 Z1679 65),(R u63 Z2398 63)⟩,⟨⟨Z493,Z3566,Z493,Z493⟩,⟨(R u71 Z1156 71),Z4033,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1846 u108 108),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z656,Z3721,Z656,Z656⟩,⟨Z1365,Z4125,Z1365,Z1365⟩,Z2011,Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3900,Z882,Z882⟩,(R Z1531 u96 96),Z2329⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3424,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1048,Z3974,Z1048,Z1048⟩,Z1721,Z2439⟩,⟨⟨Z526,Z3598,Z526,Z526⟩,⟨(R Z1215 u96 96),Z4053,(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z1883,(R Z2696 u115 115)⟩,⟨⟨(R u7 Z697 7),Z3758,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1385,Z4148,Z1385,Z1385⟩,Z2049,(R u51 Z2813 51)⟩⟩,⟨⟨⟨Z188,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z188,Z188⟩,⟨Z919,Z3918,Z919,Z919⟩,(R u63 Z1553 63),Z2351⟩,⟨⟨(R u65 Z405 65),Z3470,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),Z3994,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u51 Z1749 51),(R Z2487 u108 108)⟩,⟨⟨Z574,Z3635,Z574,Z574⟩,⟨Z1275,Z4073,Z1275,Z1275⟩,Z1926,(R Z2726 u61 61)⟩,⟨⟨(R u71 Z732 71),Z3789,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1410,Z2086,Z2859⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3322,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z974 u52 52),Z3936,(R Z974 u52 52),(R Z974 u52 52)⟩,(R (R u32 Z1609 32) u64 64),Z2372⟩,⟨⟨Z454,Z3515,Z454,Z454⟩,⟨(R u7 Z1120 7),Z4012,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1803,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z613,Z3675,Z613,Z613⟩,⟨(R (R Z1319 u89 89) u122 122),Z4105,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1973 7),Z2768⟩,⟨⟨(R Z790 u96 96),Z3829,(R Z790 u96 96),(R Z790 u96 96)⟩,(R Z1453 u61 61),(R (R Z2168 u105 105) u122 122),Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z856,Z3874,Z856,Z856⟩,Z1500,Z2283⟩,⟨⟨(R u71 Z308 71),Z3382,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1013,Z3960,Z1013,Z1013⟩,Z1696,Z2409⟩,⟨⟨Z500,Z3572,Z500,Z500⟩,⟨(R u32 Z1172 32),Z4038,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R Z1850 u108 108),Z2684⟩,⟨⟨(R u70 Z668 70),Z3735,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1373 u123 123),Z4130,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2022,Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3904,Z892,Z892⟩,(R u32 Z1536 32),Z2334⟩,⟨⟨Z368,Z3433,Z368,Z368⟩,⟨(R Z1055 u69 69),Z3980,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1727,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z530,Z3615,Z530,Z530⟩,⟨(R u57 Z1226 57),Z4058,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1903 u69 69),Z2701⟩,⟨⟨(R u7 Z704 7),Z3762,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1389,Z4158,Z1389,Z1389⟩,Z2060,(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3302,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z947 u115 115),Z3922,(R Z947 u115 115),(R Z947 u115 115)⟩,(R (R Z1583 u96 96) u127 127),Z2356⟩,⟨⟨Z425,Z3488,Z425,Z425⟩,⟨(R u70 Z1093 70),Z3998,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u51 Z1758 51),(R u57 Z2497 57)⟩,⟨⟨(R Z578 u108 108),Z3645,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1291 u58 58),Z4079,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1946 70),Z2755⟩,⟨⟨Z746,Z3803,Z746,Z746⟩,Z1417,Z2126,Z2875⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3328,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z979,Z3942,Z979,Z979⟩,(R (R u32 Z1613 32) u64 64),Z2380⟩,⟨⟨Z463,Z3522,Z463,Z463⟩,⟨(R u7 Z1127 7),Z4018,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1821 u44 44),Z2580⟩,⟨⟨(R Z631 u69 69),Z3696,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1327,Z4110,Z1327,Z1327⟩,(R u7 Z1978 7),Z2777⟩,⟨⟨(R u1 Z800 1),Z3835,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1481,Z2188,Z2909⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464817 ok2464817)
