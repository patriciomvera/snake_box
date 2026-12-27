import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2458691 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 811059) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 136349643374616) (lf 15235080355) (lf 15235080355)) (lf 9224227824150619963546) (lf 14564368537)) (node (node (lf 647199) (lf 3187075) (lf 647199) (lf 647199)) (lf 8560081976655523119240) (lf 35738221944865) (lf 778319)) (node (node (lf 10256524826167014998022) (lf 3309885) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12819226791) (lf 6912860231) (lf 61029942616135)) (node (node (lf 4093878293) (lf 16644087928) (lf 4093878293) (lf 4093878293)) (lf 12819259543) (lf 16040714443) (lf 9224444023324234301610))) (node (node (node (lf 873787397950718084) (lf 2023655) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 125356405981236) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311917) (lf 122610379350219)) (node (node (lf 401425) (lf 3260685) (lf 401425) (lf 401425)) (lf 129205167038635) (lf 141300197728441) (lf 1153043565163249824)) (node (node (lf 3246879172297385738248) (lf 3244363) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 12953460909) (lf 127557845958792) (lf 9076870068535266394278)) (node (node (lf 2214846487) (lf 12886007872) (lf 2214846487) (lf 2214846487)) (lf 66524279119897) (lf 14295916739) (lf 15906726093))) (node (node (node (lf 1237127) (lf 8389492828) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 126456722931776) (lf 56628003266595) (lf 56628003266595)) (lf 106115557138605) (lf 51133398294557)) (node (node (lf 14161191059) (lf 3195163) (lf 14161191059) (lf 14161191059)) (lf 7315234853) (lf 6644359235) (lf 15369789635)) (node (node (lf 6789122479188201341064) (lf 3252619) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1466515) (lf 120410416439491) (lf 16712016103)) (node (node (lf 14966579355) (lf 10201735192) (lf 14966579355) (lf 14966579355)) (lf 106115288703145) (lf 414377900465750036) (lf 7449960551))) (node (node (node (lf 9887797121271134814212) (lf 901182) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31338833174565) (lf 128658162139236) (lf 31338833174565) (lf 31338833174565)) (lf 4362592287) (lf 139103053766861)) (node (node (lf 99516071190675) (lf 3244331) (lf 99516071190675) (lf 99516071190675)) (lf 3288719399) (lf 11953868503918561476612) (lf 486445941139456068)) (node (node (lf 120407194837147) (lf 12080685108) (lf 120407194837147) (lf 120407194837147)) (lf 270246767524872212) (lf 14832738507) (lf 58830516477995)) (node (node (lf 7084274890716363292816) (lf 15436226662) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 34638576115739) (lf 5570617367) (lf 16040960233)))) (node (node (node (node (lf 548883) (lf 2023651) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 105564391079976) (lf 29139809902627) (lf 29139809902627)) (lf 35738222026805) (lf 16711884953)) (node (node (lf 1433745) (lf 3252619) (lf 1433745) (lf 1433745)) (lf 1400875) (lf 292766964886405152) (lf 122610177917086)) (node (node (lf 10671546515) (lf 3309887) (lf 10671546515) (lf 10671546515)) (lf 1450033) (lf 15503843527) (lf 61029808136231)) (node (node (lf 10537361557) (lf 1187847) (lf 10537361557) (lf 10537361557)) (lf 855785096216887446) (lf 1071978770998051014) (lf 68726792478821))) (node (node (node (lf 303109) (lf 1153058410315055288) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 138550545711156) (lf 99517413531813) (lf 99517413531813)) (lf 95507501207548606221221916) (lf 122610245066907)) (node (node (lf 1204243) (lf 3211535) (lf 1204243) (lf 1204243)) (lf 129205167022243) (lf 7121298999747529801888) (lf 1859683)) (node (node (lf 84122774184073) (lf 3195229) (lf 84122774184073) (lf 84122774184073)) (lf 3959857203) (lf 50033081278531) (lf 9076870067985174806694)) (node (node (lf 4228112411) (lf 14630838362) (lf 4228112411) (lf 4228112411)) (lf 66524279021593) (lf 981901281160872082) (lf 130307900350637))) (node (node (node (lf 9740061023700435124228) (lf 141304224768221) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11342766243) (lf 119860995244116) (lf 11342766243) (lf 11342766243)) (lf 139101174472861) (lf 68725718556701)) (node (node (lf 7748434236364146507923) (lf 3211553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11611234469) (lf 13624713411) (lf 15504007331)) (node (node (lf 7969822190145161576584) (lf 1105925) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538930286643) (lf 981897982156300482) (lf 15638241449)) (node (node (lf 8191210140627843104918) (lf 12080783412) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280873) (lf 119311307415701) (lf 7449960495))) (node (node (node (lf 1286277) (lf 7382745150) (lf 1286277) (lf 1286277)) (node (lf 26940786647049) (lf 136354877866086) (lf 26940786647049) (lf 26940786647049)) (lf 12953575611) (lf 14832803997)) (node (node (lf 117110136283283) (lf 3211569) (lf 117110136283283) (lf 117110136283283)) (lf 4228243499) (lf 14295802051) (lf 486445941139210276)) (node (node (lf 102815008776339) (lf 12885991488) (lf 102815008776339) (lf 102815008776339)) (lf 103915996881045) (lf 15906611405) (lf 486447590205374506)) (node (node (lf 3422855203) (lf 16644186232) (lf 3422855203) (lf 3422855203)) (lf 279256166205636634) (lf 48384015122454) (lf 16040927409)))) (node (node (node (node (lf 1335429) (lf 2056403) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 126455112319016) (lf 55528357437477) (lf 55528357437477)) (lf 33539064504365) (lf 51133398278219)) (node (node (lf 1695879) (lf 3326211) (lf 1695879) (lf 1695879)) (lf 58827831861283) (lf 106115691389105) (lf 17248805081)) (node (node (lf 13745439023113) (lf 3227973) (lf 13745439023113) (lf 13745439023113)) (lf 11215908654132681342992) (lf 15637995717) (lf 495453140528185382)) (node (node (lf 12684894365) (lf 10201653272) (lf 12684894365) (lf 12684894365)) (lf 1107989974287171734) (lf 5704933443) (lf 68726792478765))) (node (node (node (lf 1351813) (lf 16980599003) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 125356808634426) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557187757) (lf 8191345281055680184474)) (node (node (lf 5570207763) (lf 3326223) (lf 5570207763) (lf 5570207763)) (lf 3288703019) (lf 9445602264933327044768) (lf 6778806307)) (node (node (lf 119307817394327) (lf 3178861) (lf 119307817394327) (lf 119307817394327)) (lf 3959840787) (lf 12175328513094859710530) (lf 66527500754985)) (node (node (lf 6375858207) (lf 15436144742) (lf 6375858207) (lf 6375858207)) (lf 12416622745) (lf 51132995625029) (lf 15906676941))) (node (node (node (lf 368657) (lf 1153060609606910172) (lf 368657) (lf 368657)) (node (lf 15503532199) (lf 136353669906516) (lf 15503532199) (lf 15503532199)) (lf 9298023808194401697964) (lf 12839492372788570325020)) (node (node (lf 46732801122323) (lf 3227941) (lf 46732801122323) (lf 46732801122323)) (lf 12685025453) (lf 14161633475) (lf 1876069)) (node (node (lf 50031738740763) (lf 1187845) (lf 50031738740763) (lf 50031738740763)) (lf 33538661834773) (lf 5167996997) (lf 16712016041)) (node (node (lf 10625473221738958618640) (lf 12886089792) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1531963) (lf 990910679573217428) (lf 16040943847))) (node (node (node (lf 1679517) (lf 2105597) (lf 1679517) (lf 1679517)) (node (lf 3837174995301750325256) (lf 138555109113976) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 12953575583) (lf 139103053717661)) (node (node (lf 117110136348821) (lf 3227955) (lf 117110136348821) (lf 117110136348821)) (lf 7449600047) (lf 125908377182403) (lf 128108474179749)) (node (node (lf 837756402579759250) (lf 14630821978) (lf 837756402579759250) (lf 837756402579759250)) (lf 828761849185206420) (lf 5302214727) (lf 130307900334251)) (node (node (lf 3422904355) (lf 98966247473176) (lf 3422904355) (lf 3422904355)) (lf 105016045559963) (lf 8120901717) (lf 17248886961)))) (node (node (node (node (lf 1597575) (lf 1728691) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 102266661453876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860061) (lf 423388948615282714)) (node (node (lf 927837191354318982) (lf 3227913) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082665643) (lf 141300197744817) (lf 14832836769)) (node (node (lf 48932092846103) (lf 3227975) (lf 48932092846103) (lf 48932092846103)) (lf 11879702697) (lf 15638143173) (lf 131407143526599)) (node (node (lf 14832607389) (lf 12080701492) (lf 14832607389) (lf 14832607389)) (lf 35737953542169) (lf 679955) (lf 13429720636300764741676))) (node (node (node (lf 188423) (lf 16846119099) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 138550948364346) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 103916399665309) (lf 9224371956382669815962)) (node (node (lf 5570256915) (lf 3277077) (lf 5570256915) (lf 5570256915)) (lf 3288703013) (lf 5033730115) (lf 7181459523)) (node (node (lf 101715631349909) (lf 3342701) (lf 101715631349909) (lf 101715631349909)) (lf 12148170915) (lf 129206509478091) (lf 128108608659625)) (node (node (lf 12819112095) (lf 16644104312) (lf 12819112095) (lf 12819112095)) (lf 16711688377) (lf 51132995510293) (lf 139104127590605))) (node (node (node (lf 630789) (lf 1139548160517701820) (lf 630789) (lf 630789)) (node (lf 15503581351) (lf 128657491050586) (lf 15503581351) (lf 15503581351)) (lf 9298023808193998979228) (lf 14832853149)) (node (node (lf 46732801187861) (lf 3227943) (lf 46732801187861) (lf 46732801187861)) (lf 15906349229) (lf 46734412128323) (lf 59930430971973)) (node (node (lf 10404369013426501156891) (lf 10201636888) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 270246767524986916) (lf 7315497029) (lf 61030211084363)) (node (node (lf 12953329823) (lf 14630920282) (lf 12953329823) (lf 12953329823)) (lf 33539064487979) (lf 6376071239) (lf 16040911023))) (node (node (node (lf 385041) (lf 17249018049) (lf 385041) (lf 385041)) (lf 128105521160359) (lf 1581121) (lf 778331)) (node (node (lf 7822230220957683957892) (lf 3227961) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040468655) (lf 125908377247941) (lf 1044961022799544484)) (node (node (lf 4093878299) (lf 15436128358) (lf 4093878299) (lf 4093878299)) (lf 12819308711) (lf 7449731143) (lf 129207851638955)) (node (node (lf 11476967587) (lf 119856968712216) (lf 11476967587) (lf 11476967587)) (lf 105015911211163) (lf 1777877) (lf 140753462198448))))) (node (node (node (node (node (lf 286725) (lf 679987) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 138548666662936) (lf 15235113123) (lf 15235113123)) (lf 9224218816401005428890) (lf 2040025)) (node (node (lf 647215) (lf 3195139) (lf 647215) (lf 647215)) (lf 8560118005452542083208) (lf 292768064666533936) (lf 778271)) (node (node (lf 87421443301523) (lf 3162431) (lf 87421443301523) (lf 87421443301523)) (lf 16040452263) (lf 12027736546106338197510) (lf 61029942616103)) (node (node (lf 6241361941) (lf 16912449541) (lf 6241361941) (lf 6241361941)) (lf 12819161239) (lf 14966972615) (lf 9224435015574619766954))) (node (node (node (lf 1089541) (lf 2039929) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 126455917625396) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311901) (lf 138003676373211)) (node (node (lf 1187977) (lf 3293453) (lf 1187977) (lf 1187977)) (lf 102816082649251) (lf 106115557105825) (lf 140752388325536)) (node (node (lf 3246879176145877778440) (lf 3293515) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 12953460905) (lf 127557845942408) (lf 8781695141208057757862)) (node (node (lf 4228128799) (lf 14227767303) (lf 4228128799) (lf 4228128799)) (lf 35737953443865) (lf 14295916691) (lf 15906726061))) (node (node (node (lf 1368199) (lf 8389492796) (lf 1368199) (lf 1368199)) (node (lf 10846892702916925472774) (lf 128655746220096) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 106115557138589) (lf 68725718605901)) (node (node (lf 10403111059) (lf 3244315) (lf 10403111059) (lf 10403111059)) (lf 7315365933) (lf 5570650179) (lf 15369789603)) (node (node (lf 7969714099905612644488) (lf 3187075) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824099) (lf 129206509461699) (lf 15638257833)) (node (node (lf 12819095703) (lf 11274616849) (lf 12819095703) (lf 12819095703)) (lf 106115288703129) (lf 414379549934518292) (lf 61030076833871))) (node (node (node (lf 1286289) (lf 770110) (lf 1286289) (lf 1286289)) (node (lf 22542605918217) (lf 136354743648356) (lf 22542605918217) (lf 22542605918217)) (lf 4228341807) (lf 139103053766813)) (node (node (lf 117108257235091) (lf 3260715) (lf 117108257235091) (lf 117108257235091)) (lf 4228259887) (lf 11953940561512599404548) (lf 486445941139456036)) (node (node (lf 102814874558611) (lf 12482723845) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447603) (lf 15906480331) (lf 495455339820105802)) (node (node (lf 1335331) (lf 15704342545) (lf 1335331) (lf 1335331)) (lf 34638576050203) (lf 6375923735) (lf 17248936173)))) (node (node (node (node (lf 548899) (lf 2023635) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 116559507521576) (lf 55528088969251) (lf 55528088969251)) (lf 35738222026797) (lf 1794139)) (node (node (lf 1695889) (lf 3260675) (lf 1695889) (lf 1695889)) (lf 58827026571307) (lf 106115691421873) (lf 14967087321)) (node (node (lf 711652314142883974) (lf 3350935) (lf 711652314142883974) (lf 711652314142883974)) (lf 35737416622121) (lf 127007486173379) (lf 495453140528414790)) (node (node (lf 12684861595) (lf 1105937) (lf 12684861595) (lf 12684861595)) (lf 1107989974287270054) (lf 1728595) (lf 59930565189709))) (node (node (node (lf 565253) (lf 1121531562716496056) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 105565599039546) (lf 125905692598437) (lf 125905692598437)) (lf 95509714830349899919622172) (lf 122610245001371)) (node (node (lf 1543675923) (lf 3244303) (lf 1543675923) (lf 1543675923)) (lf 837765199746654370) (lf 9445602264933595545776) (lf 6913040483)) (node (node (lf 101715094462613) (lf 3277149) (lf 101715094462613) (lf 101715094462613)) (lf 3557187619) (lf 58829979639883) (lf 1908841)) (node (node (lf 6375596059) (lf 15301640199) (lf 6375596059) (lf 6375596059)) (lf 11511308769138242289688) (lf 1744981) (lf 139104127639757))) (node (node (node (lf 11342651529) (lf 139105067049149) (lf 11342651529) (lf 11342651529)) (node (lf 127004935774371) (lf 125358553464916) (lf 127004935774371) (lf 127004935774371)) (lf 139100905971885) (lf 12839352759550854397980)) (node (node (lf 1220629) (lf 3244321) (lf 1220629) (lf 1220629)) (lf 12684992683) (lf 15235326147) (lf 15772442819)) (node (node (lf 7969822190145161560200) (lf 1089543) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339638579237) (lf 1053955576194228418) (lf 16712016101)) (node (node (lf 1318945) (lf 12482723857) (lf 1318945) (lf 1318945)) (lf 106115288604825) (lf 121510330671253) (lf 7449927759))) (node (node (node (lf 1417349) (lf 17249050873) (lf 1417349) (lf 1417349)) (node (lf 2066251531580122365960) (lf 138553901154406) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115691405487) (lf 16980353229)) (node (node (lf 99516339658901) (lf 3309873) (lf 99516339658901) (lf 99516339658901)) (lf 7449468971) (lf 15369543875) (lf 128108474425541)) (node (node (lf 120407194820755) (lf 14227767301) (lf 120407194820755) (lf 120407194820755)) (lf 6936804533563976614036) (lf 1062970472097464516) (lf 495454789460115498)) (node (node (lf 6644080675) (lf 16912449553) (lf 6644080675) (lf 6644080675)) (lf 279256166205571098) (lf 51682952658966) (lf 17248919785)))) (node (node (node (node (lf 1597573) (lf 2056371) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 128654135607336) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504349) (lf 51133398278171)) (node (node (lf 1433759) (lf 3350935) (lf 1433759) (lf 1433759)) (lf 10994520702001000833058) (lf 106115691389089) (lf 14967054497)) (node (node (lf 18143619768329) (lf 3342661) (lf 18143619768329) (lf 18143619768329)) (lf 106114751783085) (lf 13356277897) (lf 495452590436827174)) (node (node (lf 14832378013) (lf 11274616839) (lf 14832378013) (lf 14832378013)) (lf 1107989973884518550) (lf 5704933395) (lf 68726792429645))) (node (node (node (lf 1613957) (lf 16980598971) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 126456320278586) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557187741) (lf 9224371956933029675162)) (node (node (lf 1812127763) (lf 3178773) (lf 1812127763) (lf 1812127763)) (lf 3020251173) (lf 9445602263833815416992) (lf 7181492323)) (node (node (lf 101715094462601) (lf 3195245) (lf 101715094462601) (lf 101715094462601)) (lf 11289668610479358230546) (lf 12175328519692063703115) (lf 66527500738601)) (node (node (lf 3468267126628559306774) (lf 15704342535) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 16711622837) (lf 51132995624981) (lf 15906676909))) (node (node (node (lf 630801) (lf 1153060609606910140) (lf 630801) (lf 630801)) (node (lf 11745419427) (lf 138552693194836) (lf 11745419427) (lf 11745419427)) (lf 9298023808194401697948) (lf 14832853205)) (node (node (lf 29139004497941) (lf 3309861) (lf 29139004497941) (lf 29139004497941)) (lf 15906250925) (lf 15235375299) (lf 59930162520133)) (node (node (lf 50031738707987) (lf 1089553) (lf 50031738707987) (lf 50031738707987)) (lf 29140480991253) (lf 6241755211) (lf 1908905)) (node (node (lf 10625612834976808796176) (lf 14227767313) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 34638710399027) (lf 972894631594852500) (lf 16040943823))) (node (node (node (lf 1679533) (lf 17249050817) (lf 1679533) (lf 1679533)) (lf 3837174995301750308872) (lf 12819325103) (lf 9298154428528259072156)) (node (node (lf 6641530511650192507012) (lf 3277107) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702699) (lf 14295867589) (lf 130307497435301)) (node (node (lf 981871590655615122) (lf 15301640197) (lf 981871590655615122) (lf 981871590655615122)) (lf 846776247694688404) (lf 6375989323) (lf 130307900137643)) (node (node (lf 6644129827) (lf 102264782405656) (lf 6644129827) (lf 6644129827)) (lf 103916399648939) (lf 5973385241) (lf 140753462198504)))) (node (node (node (node (lf 1335443) (lf 1126035161941164210) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 105565196386356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 35738221977645) (lf 423388948615217178)) (node (node (lf 1187857) (lf 3178765) (lf 1187857) (lf 1187857)) (lf 129204361732267) (lf 141300197744801) (lf 17248755873)) (node (node (lf 18143619751945) (lf 3342663) (lf 18143619751945) (lf 18143619751945)) (lf 12953460911) (lf 127557845958852) (lf 127008828350631)) (node (node (lf 8117414157133615939732) (lf 12482723847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023605) (lf 6107586627) (lf 13429788191944845393964))) (node (node (node (lf 319495) (lf 1135045110511911098) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 116561118134336) (lf 1368103) (lf 1368103)) (lf 139100906021045) (lf 1810525)) (node (node (lf 3025491222364862709779) (lf 3227927) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4094042157) (lf 5570601027) (lf 7181459491)) (node (node (lf 101715094446217) (lf 3285391) (lf 101715094446217) (lf 101715094446217)) (lf 12148170899) (lf 120410282221763) (lf 16712016103)) (node (node (lf 14966595743) (lf 16912449543) (lf 14966595743) (lf 14966595743)) (lf 12416524441) (lf 414379549934633028) (lf 139104127590573))) (node (node (node (lf 368669) (lf 1153060608667254972) (lf 368669) (lf 368669)) (node (lf 8486285992611741450374) (lf 136354072559706) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1564735) (lf 121510733455565)) (node (node (lf 83417800140907063963435012) (lf 3309863) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8707709976289488486564) (lf 55530505150531) (lf 59930430971941)) (node (node (lf 10404369013426366930962) (lf 11274616837) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 270246767524986900) (lf 7315628109) (lf 61030211084331)) (node (node (lf 10805813401) (lf 15301640209) (lf 10805813401) (lf 10805813401)) (lf 33539064487963) (lf 6376071191) (lf 131407411994831))) (node (node (node (lf 647185) (lf 17249018049) (lf 647185) (lf 647185)) (lf 101716705222793) (lf 35738356260913) (lf 6376087583)) (node (node (lf 1237015) (lf 3277113) (lf 1237015) (lf 1237015)) (lf 11745452199) (lf 8412670172895966150788) (lf 1062975421309026468)) (node (node (lf 6241361947) (lf 15704342533) (lf 6241361947) (lf 6241361947)) (lf 12819308695) (lf 7449862223) (lf 9224444023324234498250)) (node (node (lf 12013838499) (lf 125354526933016) (lf 12013838499) (lf 12013838499)) (lf 7010609527555859234970) (lf 16711885013) (lf 140753462165680))))) (node (node (node (node (node (lf 286727) (lf 6577340466) (lf 286727) (lf 286727)) (node (lf 8338730055520019054755) (lf 98967321215016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9224227823600260169882) (lf 1777817)) (node (node (lf 9961593105864873607174) (lf 3219847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118009301034123400) (lf 292768064666533920) (lf 14967070927)) (node (node (lf 10268893331) (lf 3244351) (lf 10268893331) (lf 10268893331)) (lf 16040583343) (lf 13893165251) (lf 61029808365639)) (node (node (lf 6241624093) (lf 16912523388) (lf 6241624093) (lf 6241624093)) (lf 16577454247) (lf 16040714439) (lf 9224444022773874507946))) (node (node (node (lf 73733) (lf 1153058410315186392) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 128654940913716) (lf 125905692565667) (lf 125905692565667)) (lf 68723570810925) (lf 122610379350171)) (node (node (lf 1319057) (lf 3326221) (lf 1319057) (lf 1319057)) (lf 129204361715875) (lf 141300197728417) (lf 140752388292768)) (node (node (lf 3246879176145877762056) (lf 3342667) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 7084346957107568115856) (lf 1663051) (lf 9076843046387410583718)) (node (node (lf 6375612447) (lf 14228185172) (lf 6375612447) (lf 6375612447)) (lf 66524816023593) (lf 14698569923) (lf 139104127639781))) (node (node (node (lf 1630343) (lf 8389361724) (lf 1630343) (lf 1630343)) (node (lf 10847144904496058220550) (lf 136352327729216) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 139101174472885) (lf 68725718605853)) (node (node (lf 14161207443) (lf 3277083) (lf 14161207443) (lf 14161207443)) (lf 3984766962290204688420) (lf 3615931174303144902723) (lf 15772475619)) (node (node (lf 7969822190145161576596) (lf 3219847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550824083) (lf 129207314800843) (lf 16712016101)) (node (node (lf 14966579351) (lf 11275477032) (lf 14966579351) (lf 14966579351)) (lf 136902151184565) (lf 119311307530389) (lf 61030076833839))) (node (node (node (lf 1417361) (lf 7382745150) (lf 1417361) (lf 1417361)) (node (lf 26940786663433) (lf 138553766936676) (lf 26940786663433) (lf 26940786663433)) (lf 4228341791) (lf 14832804045)) (node (node (lf 99516339626131) (lf 3309867) (lf 99516339626131) (lf 99516339626131)) (lf 7449485359) (lf 11953940565910645915652) (lf 468429893160960036)) (node (node (lf 120407060603027) (lf 12483338298) (lf 120407060603027) (lf 120407060603027)) (lf 103916265447589) (lf 14832738501) (lf 495455339820105770)) (node (node (lf 2617548835) (lf 15704662122) (lf 2617548835) (lf 2617548835)) (lf 32439015923739) (lf 51682952757318) (lf 16040960177)))) (node (node (node (node (lf 9518817198302440767492) (lf 2023603) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 119858042454056) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026781) (lf 52233044189259)) (node (node (lf 1302663) (lf 3285391) (lf 1302663) (lf 1302663)) (lf 58827831877675) (lf 106115691421857) (lf 17248805085)) (node (node (lf 1253401) (lf 3178821) (lf 1253401) (lf 1253401)) (lf 35737416605737) (lf 1035941177349128326) (lf 495453140528414758)) (node (node (lf 14832345243) (lf 1187975) (lf 14832345243) (lf 14832345243)) (lf 1107989974287270038) (lf 696403) (lf 59930565189677))) (node (node (node (lf 1122437) (lf 1153058409375531192) (lf 1122437) (lf 1122437)) (node (lf 125906229469349) (lf 116560715481146) (lf 125906229469349) (lf 125906229469349)) (lf 95509714816837451367415836) (lf 138003676356763)) (node (node (lf 1812111379) (lf 3260687) (lf 1812111379) (lf 1812111379)) (lf 1053937981860438178) (lf 9445602264933595545760) (lf 7181475939)) (node (node (lf 88520954929289) (lf 3342685) (lf 88520954929289) (lf 88520954929289)) (lf 3557187603) (lf 58829979607107) (lf 66527500755045)) (node (node (lf 4228112407) (lf 15301927012) (lf 4228112407) (lf 4228112407)) (lf 12953526453) (lf 48933972369477) (lf 139104127639725))) (node (node (node (lf 6198790635083801870468) (lf 141304224653533) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745435815) (lf 126458065109076) (lf 11745435815) (lf 11745435815)) (lf 139100905971869) (lf 12839492372788973043740)) (node (node (lf 29138736029715) (lf 3277089) (lf 29138736029715) (lf 29138736029715)) (lf 15906218155) (lf 13624729795) (lf 15772442787)) (node (node (lf 1269787) (lf 1106053) (lf 1269787) (lf 1269787)) (lf 31339638579221) (lf 1053962173398212802) (lf 15638241449)) (node (node (lf 35736342749209) (lf 12483436602) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184537) (lf 990910679573217476) (lf 7449927727))) (node (node (node (lf 1679493) (lf 17249050873) (lf 1679493) (lf 1679493)) (node (lf 3837174995301750325284) (lf 136355146301546) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691405471) (lf 16980353181)) (node (node (lf 117108525703317) (lf 3162419) (lf 117108525703317) (lf 117108525703317)) (lf 4228243495) (lf 117111747289283) (lf 128108474425509)) (node (node (lf 120409073901723) (lf 14228168788) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163571364) (lf 1695823) (lf 131407546245291)) (node (node (lf 2886000675) (lf 16912621692) (lf 2886000675) (lf 2886000675)) (lf 270248416591036442) (lf 51682550005782) (lf 15906709681)))) (node (node (node (node (lf 1204359) (lf 1859795) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 136350717116456) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860085) (lf 52232909905947)) (node (node (lf 1695903) (lf 3178761) (lf 1695903) (lf 1695903)) (lf 10994736874783114616866) (lf 141300197744825) (lf 17248805025)) (node (node (lf 31338296188951) (lf 3162439) (lf 31338296188951) (lf 31338296188951)) (lf 11879702701) (lf 15638143175) (lf 131407277777063)) (node (node (lf 12684861589) (lf 11275395112) (lf 12684861589) (lf 12684861589)) (lf 1515577) (lf 745555) (lf 68726792429613))) (node (node (node (lf 1105927) (lf 16846250203) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 128655343566906) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139101174472891) (lf 9224371956933029609626)) (node (node (lf 3422740499) (lf 3195157) (lf 3422740499) (lf 3422740499)) (lf 4094009387) (lf 1597507) (lf 6913024067)) (node (node (lf 119309428007063) (lf 3244397) (lf 119309428007063) (lf 119309428007063)) (lf 1482931) (lf 113813212455107) (lf 15638257893)) (node (node (lf 10805829787) (lf 15704580202) (lf 10805829787) (lf 10805829787)) (lf 12953526441) (lf 46734814781461) (lf 16980484301))) (node (node (node (lf 237573) (lf 1153060609606779068) (lf 237573) (lf 237573)) (node (lf 127005338427555) (lf 125358956118106) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401632412) (lf 14832853197)) (node (node (lf 46731190542357) (lf 3162407) (lf 46731190542357) (lf 46731190542357)) (lf 12684992677) (lf 8338874188302428700867) (lf 59930162520101)) (node (node (lf 10404224882845128286226) (lf 1187973) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538661720085) (lf 7315497035) (lf 16712016041)) (node (node (lf 106113677910173) (lf 14228267092) (lf 106113677910173) (lf 106113677910173)) (lf 34638710399019) (lf 990909030104334484) (lf 16040943791))) (node (node (node (lf 918828892453732484) (lf 17249050817) (lf 918828892453732484) (lf 918828892453732484)) (lf 97318121824421) (lf 12819325087) (lf 1826911)) (node (node (lf 7822122132367603810436) (lf 3309875) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879702695) (lf 15369609413) (lf 1062977070778040516)) (node (node (lf 1286173) (lf 15301910628) (lf 1286173) (lf 1286173)) (lf 846777897163456660) (lf 7449731147) (lf 131407411962059)) (node (node (lf 3615787041520735256611) (lf 105563317338136) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 103916399648923) (lf 8120901657) (lf 1153052362330144944)))) (node (node (node (node (lf 1597587) (lf 16712130791) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 116560312827956) (lf 95119098552483) (lf 95119098552483)) (lf 35738221977629) (lf 414381199000682522)) (node (node (lf 139273) (lf 3195149) (lf 139273) (lf 139273)) (lf 102815948431523) (lf 106115557171377) (lf 140752388325592)) (node (node (lf 48930482233365) (lf 3162443) (lf 48930482233365) (lf 48930482233365)) (lf 106114751766697) (lf 118760544960648) (lf 131407143297191)) (node (node (lf 1302559) (lf 12483354682) (lf 1302559) (lf 1302559)) (lf 31339638497305) (lf 6107586579) (lf 15906726117))) (node (node (node (lf 581639) (lf 2072701) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 119859653066816) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021037) (lf 51133398294605)) (node (node (lf 10134659219) (lf 3277079) (lf 10134659219) (lf 10134659219)) (lf 7315267629) (lf 6644342851) (lf 15504023779)) (node (node (lf 119309428007061) (lf 3309935) (lf 119309428007061) (lf 119309428007061)) (lf 1532083) (lf 129206375243971) (lf 1908967)) (node (node (lf 10671579287) (lf 16912539772) (lf 10671579287) (lf 10671579287)) (lf 16711622825) (lf 414379549934632980) (lf 9298226494919463764140))) (node (node (node (lf 630813) (lf 7449862207) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 138553095848026) (lf 1384489) (lf 1384489)) (lf 4362592315) (lf 139103053766869)) (node (node (lf 83418980732527781374738436) (lf 3162411) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1433647) (lf 55531042021443) (lf 57731139018789)) (node (node (lf 87421711769747) (lf 11275378728) (lf 87421711769747) (lf 87421711769747)) (lf 252230719546621972) (lf 3984911095072614334532) (lf 59930565173291)) (node (node (lf 12953329821) (lf 15302008932) (lf 12953329821) (lf 12953329821)) (lf 33539064422427) (lf 6376022087) (lf 131407411994799))) (node (node (node (lf 253959) (lf 2105537) (lf 253959) (lf 253959)) (lf 6789194545579406164104) (lf 35738356260897) (lf 6376087631)) (node (node (lf 1677910035) (lf 3178813) (lf 1677910035) (lf 1677910035)) (lf 12819226795) (lf 1630279) (lf 1062977070777794724)) (node (node (lf 2214830101) (lf 15704563818) (lf 2214830101) (lf 2214830101)) (lf 16577454265) (lf 13893198023) (lf 9224444023324234498218)) (node (node (lf 11476983971) (lf 126454038577176) (lf 11476983971) (lf 11476983971)) (lf 9224227824150620029098) (lf 14564368537) (lf 140753327947952))))) (node (node (node (node (node (lf 286739) (lf 2056439) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 102265856147496) (lf 1351717) (lf 1351717)) (lf 1548349) (lf 16711884953)) (node (node (lf 1302673) (lf 3227907) (lf 1302673) (lf 1302673)) (lf 8560118009301034107016) (lf 292768064398032928) (lf 14967070879)) (node (node (lf 10671562903) (lf 3277119) (lf 10671562903) (lf 10671562903)) (lf 8781505959783715651750) (lf 15503777987) (lf 56631493189671)) (node (node (lf 10805813403) (lf 139271) (lf 10805813403) (lf 10805813403)) (lf 16577257623) (lf 16040845519) (lf 1941613))) (node (node (node (lf 172037) (lf 1153058410315186360) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 136351522422836) (lf 125906229436579) (lf 125906229436579)) (lf 68723570810909) (lf 121510733373595)) (node (node (lf 1450129) (lf 3162383) (lf 1450129) (lf 1450129)) (lf 129205167055019) (lf 106115288670369) (lf 140752254075040)) (node (node (lf 88520954929301) (lf 3178845) (lf 88520954929301) (lf 88520954929301)) (lf 1466419) (lf 58829979623499) (lf 9076870068535266164902)) (node (node (lf 2080595991) (lf 14630469639) (lf 2080595991) (lf 2080595991)) (lf 66524816023577) (lf 14698569875) (lf 130307900350669))) (node (node (node (lf 9739988966106397196292) (lf 68726725247036) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 138551351017536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 139101174472877) (lf 68725718556749)) (node (node (lf 14161240211) (lf 3178785) (lf 14161240211) (lf 14161240211)) (lf 11879686315) (lf 13356277955) (lf 15504007363)) (node (node (lf 7969822186296669536392) (lf 57349) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1482805) (lf 129207314768067) (lf 1908965)) (node (node (lf 14966841503) (lf 12080021521) (lf 14966841503) (lf 14966841503)) (lf 101716973658265) (lf 121510330785989) (lf 7449960527))) (node (node (node (lf 1679505) (lf 7382745150) (lf 1679505) (lf 1679505)) (node (lf 57727649128487) (lf 128658296356966) (lf 57727649128487) (lf 57727649128487)) (lf 11732417495893935505438) (lf 16980353237)) (node (node (lf 117108525670547) (lf 3178801) (lf 117108525670547) (lf 117108525670547)) (lf 3154468903) (lf 13758931139) (lf 486444291670442020)) (node (node (lf 120409073885339) (lf 12885426181) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447573) (lf 15906480325) (lf 495455339819909162)) (node (node (lf 2885984291) (lf 16643981329) (lf 2885984291) (lf 2885984291)) (lf 279256166205636650) (lf 51682952757270) (lf 17248936169)))) (node (node (node (node (lf 1204357) (lf 2056419) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 125355600674856) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311931) (lf 52233044189211)) (node (node (lf 1433735) (lf 3293443) (lf 1433735) (lf 1433735)) (lf 58827831894059) (lf 141300197744829) (lf 14967087265)) (node (node (lf 18143619768341) (lf 3195205) (lf 18143619768341) (lf 18143619768341)) (lf 11215841098488869093392) (lf 14564253893) (lf 468430992672604198)) (node (node (lf 10805813397) (lf 10200743943) (lf 10805813397) (lf 10805813397)) (lf 1107986675349635222) (lf 6107603027) (lf 68726792478797))) (node (node (node (lf 1220741) (lf 16980599019) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 119859250413626) (lf 125906229502117) (lf 125906229502117)) (lf 106115557187765) (lf 9224371956933029675210)) (node (node (lf 3422724115) (lf 3293455) (lf 3422724115) (lf 3422724115)) (lf 1417261) (lf 9445602264933595480224) (lf 6778806339)) (node (node (lf 101715631349911) (lf 3318163) (lf 101715631349911) (lf 101715631349911)) (lf 3959840803) (lf 12175256455500821782594) (lf 57731273498665)) (node (node (lf 6375596055) (lf 15435874311) (lf 6375596055) (lf 6375596055)) (lf 12416622761) (lf 48933972369429) (lf 16980484325))) (node (node (node (lf 237585) (lf 141304224522429) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 128657088397396) (lf 127005338443943) (lf 127005338443943)) (lf 7084401006900703232156) (lf 12839492372788972978204)) (node (node (lf 46730922074131) (lf 3178789) (lf 46730922074131) (lf 46730922074131)) (lf 11879686309) (lf 15235342531) (lf 8634112179769926238370)) (node (node (lf 50031738724379) (lf 139269) (lf 50031738724379) (lf 50031738724379)) (lf 33538661834789) (lf 1679437) (lf 2040041)) (node (node (lf 35736342732825) (lf 12885426193) (lf 35736342732825) (lf 35736342732825)) (lf 9150449853405299277976) (lf 8117540287063797563540) (lf 13503516619794991923246))) (node (node (node (lf 1417373) (lf 141304224751809) (lf 1417373) (lf 1417373)) (node (lf 3837174991453258285064) (lf 138554169589866) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 12953575599) (lf 139103053717709)) (node (node (lf 117110136316053) (lf 3195187) (lf 117110136316053) (lf 117110136316053)) (lf 7449468967) (lf 125907840311491) (lf 125909316706469)) (node (node (lf 120409073868947) (lf 14630469637) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571348) (lf 7449747535) (lf 130307900334283)) (node (node (lf 3422871587) (lf 92369177608216) (lf 3422871587) (lf 3422871587)) (lf 279255615845777434) (lf 1777753) (lf 17248919729)))) (node (node (node (node (lf 1335431) (lf 1859763) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 138549740404776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570860077) (lf 423388948615282762)) (node (node (lf 1695919) (lf 3211529) (lf 1695919) (lf 1695919)) (lf 10994736881380318609451) (lf 106115691323553) (lf 17248788697)) (node (node (lf 48930482233367) (lf 3211591) (lf 48930482233367) (lf 48930482233367)) (lf 106114751783081) (lf 14564253833) (lf 128108608413863)) (node (node (lf 14832345237) (lf 12080021511) (lf 14832345237) (lf 14832345237)) (lf 35737953542185) (lf 680003) (lf 13429788191944845590572))) (node (node (node (lf 73735) (lf 16846250171) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 136351925076026) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665325) (lf 9224362949183415074970)) (node (node (lf 3422773267) (lf 3227925) (lf 3422773267) (lf 3422773267)) (lf 7315234859) (lf 4765294659) (lf 6913024035)) (node (node (lf 88520954912905) (lf 3309933) (lf 88520954912905) (lf 88520954912905)) (lf 12550840499) (lf 120410416455883) (lf 15638257893)) (node (node (lf 10805829783) (lf 16643981319) (lf 10805829783) (lf 10805829783)) (lf 12953526425) (lf 48933972254741) (lf 16980484269))) (node (node (node (lf 368645) (lf 9445872513899808129212) (lf 368645) (lf 368645)) (node (lf 15503515811) (lf 126458467762266) (lf 15503515811) (lf 15503515811)) (lf 9298010295745849426076) (lf 16980353243)) (node (node (lf 46732801155093) (lf 3211559) (lf 46732801155093) (lf 46732801155093)) (lf 15906218149) (lf 1613893) (lf 55531981545509)) (node (node (lf 10404368998033204142098) (lf 10200743941) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 2213861519564692815892) (lf 6241755205) (lf 1925227)) (node (node (lf 10805829785) (lf 14630469649) (lf 10805829785) (lf 10805829785)) (lf 34638710399003) (lf 990910679573102740) (lf 16040911055))) (node (node (node (lf 253969) (lf 2105593) (lf 253969) (lf 253969)) (lf 128104984289447) (lf 864796144299262110) (lf 6376087631)) (node (node (lf 7822230218758660702340) (lf 3211577) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819243183) (lf 15369674949) (lf 1062977070778040484)) (node (node (lf 1946378261) (lf 15435874309) (lf 1946378261) (lf 1946378261)) (lf 12819308723) (lf 6375989319) (lf 131407411765419)) (node (node (lf 11208532131) (lf 116558433779736) (lf 11208532131) (lf 11208532131)) (lf 103916399583387) (lf 66526426865689) (lf 130857723297968)))) (node (node (node (node (lf 1597603) (lf 2040055) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 119858847760436) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311925) (lf 423388398255423514)) (node (node (lf 270353) (lf 3244301) (lf 270353) (lf 270353)) (lf 129204227498147) (lf 106115557171361) (lf 122060556402848)) (node (node (lf 3246879176145877778452) (lf 3195211) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 11879686313) (lf 127556637982856) (lf 9076870068535266394310)) (node (node (lf 2214846491) (lf 12885426183) (lf 2214846491) (lf 2214846491)) (lf 66524279119913) (lf 14698586323) (lf 16980484331))) (node (node (node (lf 1122439) (lf 68726792364093) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 125357211287616) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021021) (lf 68725718605909)) (node (node (lf 10403094675) (lf 3162395) (lf 10403094675) (lf 10403094675)) (lf 4094009381) (lf 5033746499) (lf 15772459235)) (node (node (lf 119309428072601) (lf 3342703) (lf 119309428072601) (lf 119309428072601)) (lf 1466531) (lf 129207314784459) (lf 15638257833)) (node (node (lf 12819095707) (lf 10200743953) (lf 12819095707) (lf 12819095707)) (lf 16711622809) (lf 396363501956268052) (lf 1957999))) (node (node (node (lf 630829) (lf 901214) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 126459138850916) (lf 26940786663461) (lf 26940786663461)) (lf 4362592303) (lf 121510733455517)) (node (node (lf 86321931657363) (lf 3195179) (lf 86321931657363) (lf 86321931657363)) (lf 3288719403) (lf 55531042086981) (lf 59930162274341)) (node (node (lf 102815008792731) (lf 12080021509) (lf 102815008792731) (lf 102815008792731)) (lf 270245118056103956) (lf 13758980293) (lf 61030076801099)) (node (node (lf 12953329817) (lf 15435874321) (lf 12953329817) (lf 12953329817)) (lf 34638576115755) (lf 6376022039) (lf 1076488969238724782))) (node (node (node (lf 385055) (lf 3162371) (lf 385055) (lf 385055)) (lf 8560118009301034123428) (lf 35738356162593) (lf 6376087583)) (node (node (lf 2080579607) (lf 3277117) (lf 2080579607) (lf 2080579607)) (lf 16040452267) (lf 6912794691) (lf 1892455)) (node (node (lf 6241394717) (lf 16643981317) (lf 6241394717) (lf 6241394717)) (lf 12416508055) (lf 14966972619) (lf 8781713157805590528170)) (node (node (lf 12013854883) (lf 128653061865496) (lf 12013854883) (lf 12013854883)) (lf 9224227824150620029082) (lf 16711885013) (lf 811091))))))
set_option maxRecDepth 524288 in
private def p2458691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b5e01480271602257c194835c848b091408b8115034e03ec57e847f08fa2b5a593c26b12b52c9621d83fe96470cf41c64ad788b6053402c8055129e00a401380250002251c1b08b1b04d6257c4ad8335075e0e34403882112ee117422f896302aa0ffc45f88c1087622044428983124e22a4422808515ae192a58acb1512bd2c8633c8862963f00a40138b14963b207c0148025163625ac2fd882b0e561d54137895a963700ac0138b12955b20cc4a8802315592c6640f83b30c0620a258bc4f900e92c5620f8360962716342df4b11903e0cd41d9838c95fb045c0d3814d00b2015401580270002218c2ef86790b7e25bc0ab896b0b3e22fc57e8881107220c449389631306192c587c40f10890b8642a88510896113417044ed89da1732586c7bb00e92c2e0fc82ac96130724583c67510bd2c163378850878b0f144134b03906218ca580c335075a0e3257fc73115f700a4012826e95ef253c4a3886310c215ec57b4af992e62bd6116836c91ab1cb446a4acf8cea218a3e1c32309650b863dc8074848b04540d380fb05c22b3c12247038b3e2bea1abc7bf10c1091607d81a7022a045c170824512b62bd4381823b00aa253c000894715de257c194896302aa0d5c460856d110a1f0a57ac0fb034e045408b82e1048a2bd4381c8210e052bd64ad823b01f600a40138af49507141c5414af38eaa209a122c245159f256c11d8055000600044a3845b05da090c46b8885118205541f083d7159e257c19a83af071109164ad823b00aa000c000894715e62be4122897711ae20844428aef1182257c194815495f32bcc0158027100616fc4b58801029a0f7457c880710162bf643186750cf225bc57dc6530c652be602a894f0002251c577895f06520554460888510c222a457bc7cd01092bce014802715e625dc4108af595de0d744af4af392a2008c4468ae912be25cc19a83af15de08b41b8880906da06543a48abc8e071c0c4bb4af1888e01d2577c335075e0e3a576c6b315d71f043854ae195c225ca574c6ab11a92b864a48023045a0db440b833b06721be4275802091ab00ac01486e48cef1aac37242e1847604540d380fb05c223544bf8ae90ada08ec40f8055129e00044a3867712c6055419e88c115c20e4a556c8550806214c336856915592ba640f83570cee258a56ec45d09052356395823b0e621ccc4bb897310421af439087bf11aa2b74573c2ed10c12b961a0833f00412b764a78003128e021412388ab11b3250446c48d58e6225dc410872b04761ccc4b986bd0e4a14241ab896300aa253c001894701061a0412388d51102231c56e845d03a52b8e1dc882695c3221422d87c39152021417788608cef2b4c566895e86af0cf433b839285c30454014802504e6045c0e581a7029a03ec4a8894900aa253c0018001128e0b841ab896302aa0cf446088851152235c04282470ada2b5c3e1896f12f620e433b8405054e026434381c88cef25444a4847508e602621abc2e106ae04344a48951004609740268117034e01544a7802b0052009c00089470cee021445388a91102221446388c102ae1654570847f09020f9c40085bf0dca25ac4b985f911112b8602a894f03a52b7e2f2870910bd19de0d3867715be11fc24083e71002200c1ee4adf834e01544a7800115ae055c45f8881118e074a33bc2e100aa000c0008947048e235c44288c102ae165433b8ad58bca15e442f4acd86522236014802706b922263a383e589ee148a1f1c7a5105e214a1abc1a705ce2b341f1888d06ae0f94381c70310c10f9608a8ad487bb14042f2857b0e150d5e44681a705ce2b341ee83e507c608ec08a80fb00aa253c0148027000600044a38977048e208446b88d9110a222446088ab02ae021433b8ad515ba25fc569835712bd2b76395873312e61af43908adb8f7e21a256ac029004a09ca48cc941123122360d382e7159a0f941f1811700ae01544a780030002251c44681570b2a2b5456b80851152221446f829515b31acc4024ad78b2a19dc28085e491c70eb44714ad585ce253c0018947048e236444488ab010a19dc43148e3888a12ca446c26705ce015c4a78003128e23044628885111a22a446b88e3010a1f0c14a4ad3866a207c1d9838e95a321dc4124acf8052009c1ab47c38006251c12385010d661f0c3854acd80ae0154001800102aa0a4c565c8c5159324ec4714ac7865210541ac4ac58aca01d2561c6ab0dc52aae2b08aaa95830b7c1494abf8972154429784e3123a250c4864abd8df21bdc2b387b300e92ac62c28ab095770aa43c24ab98b7e1b940658ab7840e0dca55ac6ad0f121d8a559c78915012ac6182809889a7134c3648020955f1ab43b54aad859a01d2555c56310a10fd640c83f50c6529fe53f800c95532a6431c4aa7819616f2552c2070df52a8e1ff81c70c652a860b78632953f13743704a9d81a20d6a54dc88300192a1e0068215150d2a662d385a500412a5e3308074952b1df43c282d90ac601d2549c8a9113b0184442889c952322040688a8f90fe0032546c6cb0a8e1e0a545c6cb0d9a0082544c00d150f018443f894311351eb63d687ab00e92a1619b842f07fd2a0e40b880d14ed2a0620f884294ff02144418945115129f6454808494f7132c264877a94f30eec0a44a7784a21c9253ac4f7045a1be2539c4f70b99) (ReplayFast.packedGroup 6 0x2e4e36e85be9723116c4304b8f8b1a2e3606b85bc97170cb4547c881151d2e2622d8407095d2e1e20f8844970b035c1ad4b83810a1f3c457892f12792e0614682910c32185c0a781530a5a149c544486588ba219248ec9431239114e264855f09f51146229806f08a12dfe2cf8632960b21cc5be8af10f6a2c125bec85510a619c45a94af188922bc25bdc7d904aa1c825bcc3b507152dd65ba8b778cd61ee44284b75961a2dc25b9c1dd0cda1a825b8c85110a619b45784b6d955615225b1c56900ea19b43de4b5d8aca13ea5a5c7d90ff52c9e59387b90f762d2a5acc6bd0df12d4659387b70f6a2d2e54b80751677112442a4b2790a2214c2238a978cc62a5a58dc3cb03be052257fc6050d492bee222836e95f3142438f4af78cea2b863df885e95a7064c2b48b3a959b0c8c2554aad89d61be253ac3190ff5241e3fe82f90fe522c619a837091271e1c37a47138096052223fc5f1163511f627b85d687cb25ec3c4897282330b5403a411584760e3a02cc7d10fe5015e02c897680ab03ec08c8ad312fe01541d483a1074e256c4af8967072a015c19a8395101220844bb8b51080e2b8457c405995d225ca02bcaef1602094422d897710fa2d6202acad300b2257c08c80ff022a015c410897700aa253c0148027004a0d7456681251002074c4638881114e240c57b846705da0bc438985e310bd0b860428467115a24ec483405982322b4c07f811500ae259c410897712fe03ec0138025024a21f40e58967075a01544a781d3118e22044538af708b62d74258832312b5015e4068029004e015c4af835d06c22b341f2405792fe20844bb8809100e2544013802500462c6c092896b14ea2ba44b9805900ae260c33382e080b320844bb8025004e049402b88711305015e02c805710850166014802508fa12045b88b6280af2ba44b9805900ae00a4012878711aa256c139847f10c22bdc3e088b10f32224c49c48d59012134e11687490ded0456569897f01fe046407d811512ce00a4013802500462c6c092896b09a6257c1ae8acd064e258c58a8469076a0e4c4ad823b15f62bfc395873312ee25cc12b86bd09ee1be437a82d70461134e4b38055129e00a40128947066a2c041d6845b071e218c430823b0d02074c4638881114e2db4042897705ca094459341158052009c08a835d06c22b3419383e59002101c20f8963130621c4556411582322b4c4bf8b1b12d6045408680fb1292008c4af833511aa25dc1f2845b10c6218433a867912de167c3298b4b103618bc26980e916d717e42e84b4b906220e441a898312c625ec20788430eb60faa1f2c33512a22524011838d07260ebc11d895b009a2bec399872b12e617e41f248d582322b4c4bf8b1b12d6257c19a80ff01f62db4454888511de23545b5845b10c621842ef86790f8220144b7897b0d52167c5a54b6b866a2daa46ac95f066a000c00088010666235422e897310c6218433c87c112de25ec2cf88350d7e206a5accb5916e3218457487c112e625ec5b7c22d0e921afc3ce86f695f32ba457c4b6d866a2bdc22d8b6b87260e3411d83af15fe256a5b4c3c115f91f0e1e087c2963f0cdc217836c9623021444988b095a703ec5888ad29053207c4144b1d882a0fa2569c0fb02322b4c5a485fb163625aa556c83312a200ac0148023155a214c42a818d0f0e15a403a86e70f7625ca569c87b10da259c4c18b1f12be2b4c1d9823b16392d9e40b877c96cb05bc31c4b6384e6256a5a5c83510352d163d880749553111442a41a78f3a1fda08ac115034e053407d8119169625fc554845b168a0ea41d083a712b6257c4b383351602201c4048821150a25dc4b183d716a30e545a8895100462c6c4b58ae912e608b41b68441088601d422284f913061bec5b0c78710852d4658d8b5096bb00a40128335075a2c041c48821047625dc398826e969f13dc37a4aa9829a2d3c4b38b4507520e844ad895f155220845ae897696bf1ed43db818f00e92d7602a894f0002251c43088630f9a1f2c33c8244955325444a48b0115de11bc238824904a20264554897696b71ed43fe4aa99292008c43088630f8219d433c897b12de20d42a28aa896b32544011872b0e5a2b844b984410886122c5abc07516ab1ec43fe4b538f6a2cea5a8ca7512d52d3e0138025074e04925a5c0fb022a04645a28b1190ee2d2c5888966969b1aac3854b238d561c3a588c395103e0434588895f073a2c8a588c81f066a2b4c5888b3f08de209c3aa8b4d0e8225da5a6c94900461bfc12d801b03ee0db41b884430bfe03d25a5c395103e0e8c591caf312b52c562348b228bb70944390411981f600a401385ef0bea176c08c897f169221ec436886312ce260c22d8b1116292d2640f8b38968f1f344304ae18e561cb45704b45804e00940924b43860202625a0c73b10492cfe1d98828967b1f2c42f4b3b8f6e01d259cc74f104929d6395872d0e6225cc53a895a966f1f043894b358cca2cce27985cc917f250c45f4ad790c615ec4304245810a055c4548117928a230208ac1a701f6045408b824515ad2cc619e843507fd2b5e02a894f0002074c4638881114e22fc0aa815715ae2cbe33c8b2d88b6218a595c40706c12b5e2ca894f128e2b5c33c846315aa021256bcad712cd2ca622283ad09592b5e56b882115ee25da57ec3230961)) (q (ReplayFast.packedGroup 6 0x315620283fd03162a52629c8370ef92d163d98b44922b250c48a4c518dc61ba435784e0989f20d43be4c4d84a20e2a625c2570725312631782d903162aac03a43918d7a14243924389872220341c445db9042176a623c68310c52ede3648821176d2a6641c8a98988b11d45584c438ce219bc03a4c418cd619b403a4c3f80e201cc2274c3d838e11da61dc72d0e1d30e61b8836d032a03d261bc471020e0e3261aca35081e290a619c0330df130c611086f69687010c5a14c2f805e00cc2e94c2d8e8a1bf2615c6ab0d5a299a453c943114d30a6264854a984f00bc0ca8b52984b00bc01985d49847278460989ed13ba18ec420873d180d22f60428101115a24ec45e4c2186520d6260fc9e5183b1e244204c1b8f0e21025ebc0a317ad306619e8392982f029c3e881a695a31d04301881d15a1305631d88409827195c0594a999532206a608c65313a92a2e044806512aa26345454c0f97122182606c77908092a2e1018a8b05592f8e1da84b295cb25544c68ae4909f021c031833d109b0d040b848498d7a1a2e19a881a816703e4052806300ce18ec4ec80b317c619cc352884f109221343454be38cce2f8a605c0a3131a022c290852309d214325d0cba113c12d0640e8b4098131d044154c07814e1e1c3c487f70fa227925f1c0f90166029435289d913da2f8c4ee863b10fa27444208845161e1e1c3c48407139a1a2c41b89e4980b092c3904c0388b60e2a5f1c0b317c6019c03186730e8e2ffa5f3c45b08ba2f9a5f1cc03109a212442789d90c761a2e33c85950d1618644318327029a116c1f08be2980702cc07c8c01814a1a925ffc4f70146148a5fec86d10492fd63a38b4e9183006c00f85a88167276433c80b291571d1c3fe48a98d5a1b8a3afc8ab010902ce4ec85950d2e17bc4c4809b0c76185c30c885f10c617942f382f10af206b425f80b3010a22a44a288c1123e1d7c4ea866717ea27b23afcbbb0b7605dc2a881550a620f843af8804978b1cd437a4623978a0e9c1d089d10c46272255cc01d02de2ae25fdc41510892fe607d85e697ef1cf43a389e10d56277207cc0f90116021c329868897eb029c42f88410f7e1e1c3fc4bf381461cac399852309ee27725f8c33d07f92f2627e8bc897df032c26b85d297db084c5614beb95c21fe25f4cb2d07fd2f9e4e68be5867a0ffa5f1c3ff13992f863c386e0971b035c1ae48e38bee2e32345c617100a217c29286a90ebe1efc3bd89e48c4b11744314623814e029447140f98cea18ec04580870c461a2434586570c4a03e44f689d110c62e1c422845b08ba272420389cd17ab0cd41ff46238116021c311868881f31a344ea80f913d22f5431d8be1138217c405380a51776035c4e483ad0966101c222884513d92f862f880a50146050c5efc0cb17752cfe203884481f32f544ea863b014a028c045898d00c625543468b3f17be27040a180f9003a2f84412881d0a1a14825f0c0a30116263403389550e9613ec3a0850d0a392f7e59f89c917bb17cc5c74bdb84260d825ebc4fd0a392f5607d89d50b1a19d45ea8bd713d12f564ea86750d1a2f5407d858d17b627042f985e697b70294051806312aa04141df80f902952f6607d8bd297af17c42f34bd581f62cfc4f48bd38be22f4259fc81f167d2f462c685e6979f1bd44ee4bcd8f7e1fda5e5c58d0b752f263df870a978f169c0b84bc58c0a27025ddc58d0b792ee612b8728976f095c3924bb59062195c42a4bad88ba218255cc54b0c71226e1d684b29103165c54743c98bf20f2243fc0a50116021c43888510d4620c434443c98c0627a41e489c50e66084c4e4820b0422081c4f286ad0bde018c4aa89d50b1a2ef45d6887f176e0dc41b680cb080e16f430289c101ea0ea40548bc513da11145dd89d090ff27941e489c50422082c10989c90c0627a439989d5177a1ab42c68bad040e17bc4c489510136022c033806312aa2f144f683b113822ee431d8bb506e62ae407a84dd003a02a406080bf001a152c43f88811136018432089d9106218da5dccbbd177216f426e8bae976b279410383c9138a084410582131392180c4f487330d5a27542c68bad177a0e545e289ed087627344028331088a274420383b1138217bc053808b01122eec370878710e22ed43fc873d0fbd2eee10582111312254404d84dd0b72003443f8881113601840e78bba978b17bc4ea8bbd0b1a1ab44c489510136018c4aa87890dc2137430289c1175e16f432480611136220443f800d015203d41b9840717652f0e438885a978311742424bbf8b22164c5444bbd8d5a1e2c26f86e097771224134812497731ab437085c30b761e2c2c88bae976f1ab42c68bad0b7e032c1b84bb5814e1e1c3fe4bb38f12210a5d8c3b306e12ebe4c489510136033c06a8a88975b0c9c4024bab9062214254dc83307f90f261e489e1040e029c051825115352ea60e780d3023d220e4a2888295371d0c1404885910a137454d4a93952602125d3c4fd0bd12e962fc89d48793081c4f286ad07921f0405380a30e1a08ec3a982808dbb1dac3b285550a5d17fe069835a8793081c2f780a701461cac39686dd050e27a41e485ff0c1227244ea89c11747035c5894ba18f8227925cfc7c10e192e7614087bf04761c325cdc39b065210241ac4b99913601825cbc0a70e561ff25cac6750d45) (q (ReplayFast.packedGroup 6 0x20bc66a86710cde1eb45b849d993b2006400a80171251336e271800d1225336619488049997332c0aa4cd789ba140a162c78d05893356417885110aa11243d64cd3867e096a668c503001a246a667c4df0b75333635588049997045c53e4cc999920e941cd8a04999328241cf8a1a936310244d84cc785361e02662c5830a41330e1548c54998303c4221836e997f07040b94cbd968a01d427c86fa99770bfc1818204997309543944cb7855231fc3be4cb598fe1dea659c0970afe1e144d682aa99631cf438f454d8afe1532657c5830a192e7e3598b9e995b07040b84cab985632a63c486e0994f1ab43704c33806230ca652c031005e0dc2651c6cd0672206a650c7e70fd61dea64fc5a10d96206a64ec1c50215326e279851c993313a428e4c978d8e1c7a625c36f06ea0ce41194b758ba6065c2e64b518676168c40d4b31858e1df24dcc01b067626e2592c07102e12ae602280430e5126a60fc89a8937b084c56349b981d226d61b8836f05aa08ca4d8c329072e084c1ac49ad8ef60b343c249a9859208c24d2c2111585268643a8b74933b20e455c499990622d42010c96d004126464b48990931b26144c6498b9302262a4a4c97d129125164b08944928725644a1494192f2250249dc975127524ce4ae8932925f2594497492992e224a24cac821189525564198b24929b11a4598409992aa0262491c9551245247e4a9891e807f00b401f4035929600d2485c02312150136016804c808f02740234049813a0122023c037008d012601b80488133253404c40198032026200bc0170131005600a8098804326940104991934200824c6c9bd0041262e4dc8020929326d40104945933200824a1c991004125064d88020927726b40104933932a0082497c99d004124a64d4802092472634010491f93160082047c08f004102360468020808b011401040438086008201fc03f004100d601a802092172524010409181220082020c041004101864858060801b242c0064085925e0212447c92f111d240e4978922914324ec450489192762242445c93b111522b64a088ac910f250444348f9928223e2468c94111a122ee4a088ba916f250445b489992822262476c94511d923d64a2893291e7251449448f1928a247a46fc94511bd22d64a288b4915f250c45748ef9286240a46ec94311b90cce479833291db23bc19948af91da0cca456c8f10665229647a8332810b22bc04248a1915a0212030c8a500c1227e44f806091232284030400d91220032447c88f0019222e445800c910f221c0064abb8d9a20dc55d4c55906e3152569c0a515a52ae62d38ab896a321cc5a84b67906e2d9a61dc6ab18752ea61cc8ba8966f1acc59b4c9590662152622c04518890e4639b839098970cfc6254c939042324a626c821189930de1db8c36964b0cdc5924849904221225f6c72f17d92dee3648b7a96e721d45b94b3190662cc2188c0a106210c3e050830e83a7027c0e941d1813e074206ec02701b9086e014821a842f00a410b421980520862080c0390201090e01d8242848f00ec1234503807a140a271c02b09c52afe0158abe89c300ac27044e580561392023c025008d0126012804881b7009c06d43f590260fd260bc735182d2d760198b5c8a1b011428640f3805e03ca07bc02f01ed03d601780f4864b029c19241e1814a0782026c03f00992b061588ac095630114558410b8082042a11cc0310471096e021825a951b20d454644fb806613ea11bc031046d08ce0188232846b00c411a4231806208c2614c55f1851114e019845299270cf46264c918cf221a21c3c469070d323e0ee84b2991b161c3fd4c8b8a8a1b143ed877a9913012c2904c878096052a3b6c76d0ded321633c885e990713d437e4c8183820ffa569c85315a6215263fc7a10f4601d263ec7ad10a531ee15083fc98f3060c42248a7914e021263bc427108931d6069842706b531ce0c1835a9147018449788a298e319e4637c5950bc931b60cb869e98d707742574c698d56292a441c8830019319e31d862e96cf2d9c1fe4c6589760184270889f12232504488490f928a243a0ffc1ff03fa0ff262ec80f102e1afc36182ad07f93166025852296cb0b241fe4b578f82217a58dc2a907f92a6627586f4870f27544b683b515322024410881f149a29441c3872b0e5a31641918c5d14950e1e58d8a4b076a0e1c1c48249049a2a644108a4d100e202c3a68b570f7e0c8c62d4b57871208ec4d289d50e1a217c38886750cf213f45248b57013207640b681c896af1acc52789a512da31942a28b6500412c6e54c8821149a1aac1da8387071208ec630870c95e7012c58d4387876a27544b6887d070e0c8c3a484b1095606442188b56870f21f454c8387076a26944b68323096212ac0db842f08621d4c142827f009608dc00d810a95330ed454c8a5110f62bca632c6a90d561acc5258a4f09d6150c26a4c638b2a292254cca9918c31efc62fc3230ea6316e43e87fa95330ed419e838b04a229341248a990e561cb41918a4b10be27544b68c5b18bb077443e8b450ff92bd61da833d085e2bd254cc33d071608ec4d2896d10be19e4524870d0d522a6262dc9d512da19d433c8a4910fa12b4219843100ea19543514c59949a27544b6872b0e5a1cc45258a0b064612a42198431168a01d462bc4f50de9) (ReplayFast.packedGroup 6 0x362e6c5835c9c930f9c159c1e705660a52723c1eb043139160d582eb14f9390e2fc8a509c83032c7164e3f97f61054421855b073e36cc232846319d619f46bb8d949c7b18145004e3b88c611946928dad1aee18fc6744e398c92191c6754e378c7e2fea71ac5f11bad38ce31d8bfa9c63077c3504e2f8b1a282a716c59f0ca61742715c17f03a52ed67158bb514b138ae4178cd510aa195c4b84e298f822182713c66d10a9386e43d86031b11335666a866d1c35389601b803b13562c36109826e8f731ee45864e239ac2084c4ed4e2193ee38760ef83b70959385670a86bf0f4a00c401986fa980338746004e1f805e00cc4b686670bad387605280f90d4d386e66a8c7d088e310263ec82f18f938363338e0c9c3300f401c85e8964f20c45934e178c3e185c0a9814f0c7a2a22548ca911731385641783e308922682701c39f13ee380c0ef8a4b076e34f420384ac9c27298c708c21306b9383e23c83290bf2199c6788e071c12084c69e835d080e032c706c8551c1720442e84e0994c225d44ee8b709c0f13dc53986bd0e6e2d6467e880b03ee1c82702c39f072e2912701ca4f1b922932700c0d70b7d37fe2fc8dfd8ca6167c5394dfb8e161ffc2f24df9883221126fbc911113d37d617282ef04e137ce16088429be31d1c35f8b4e9bdf1e444214ded8d6e08f43864dc98d8a20bc3d287371b921df26f5c809053e1df2677c73719dd35661ae85c3040e35626f4c58f0b75379e06585d49bcb0b8c1384db58b3e19742e84d87905e36d20f9c1f31b0d378e1ce8b849bc31d3c4154ddf8b2e17926eec02700520d7a6edc795113937662ca88049baf16342f24dd582120e32604c3bf0c1230226e9c341067e264267cc39d0bfe33e444e4dd1995a18da6e7c57d0a9536f66de862e9b9b1e7437a4dcb8df626a43c14dc993521bda6e3c5a70682206a6e2c7350d7a1ebc37b4dc394da1ab45314dc1867e1b3440d4dbf8c32154c30f4ced8f8e33b26dec1c10c6d130607e88830b2e201426085e49b7714943bd4db9831202fc0794db3865236ca676c2130e6633b26dbc6b10d5e156c544424586520d6c1f483e701a206ac1224db58f4a21626d9c41318e536c62ad889c9b5f08241ae45ff8652104c2ff4dad873e35426d5c41710860adc1f34da988ca118c53e4da78f2a26926d2c3e707d60cc40ab4da39392005400c8017128936861f4860f10c5367e27b8b589b3b1aac39786e49b37045c0ab4d9997f6210c2ad8cf91b2e05ec1f44d978c9622444954d958ab6192c4968cf900c1364e00b89329b23005c4c54ae399ba03723a2c74515c5363e19087fc9b1b1f045344d8b819617426c4c3b91051361e3ae8294804b009c01280550241361627b86fc9b071d1c37b4d81984233e46bfc209151135f627885cc9af71a042f34ad58d022b526bcc681167935de1cf8329082a2fec4218d25184235441ad855b041203442d98b99113e221c40288bf11ba1ae40ab829507d9136645384d914f934c6418865d10a221542cf8d31189135d626f8a929ae71ab45124d7181aa04926b7c0d5019e13665cc84d9110535b64788a7c910b35ac40286e5065e22126b5c6b10d5e220a6b4c5570b7d164e2c688048b2316442c988829acf1afc37b4d6583fa0aaa6b1c0d901a22e6444f8a8f113208f4023826e9ac3027405082729abf0b94177826c897b12f44024d5d8b7a170c68f84df1731356e2c980d10b7913662c884d90b75356626b86fa9aaf162c4024acb82ae2b2c14a4d5584762e7a6a9c6cd053e313a6a8c3290826353e06c835a9a9b06ec2574d4b803200540214d498eca15543b54d418d7a1e746a04d478d7e1ea437d4d4589ee17526a1c6bd1a831cd437b4d3f8d5a1e2c3b24d1384261aac5f687cd1a2533b635687c919d934de69b88310cba2154203885107a2218c22e8d3b1a7a1ebc2cf865d184a27744cc4d3d8426308269dc8310cba215442882d90b3e30944e8844f1892062c0ca86370baa15fc3cf8c289a73084c3744d3188922bc455585670c6e34c42ea4d378cba167c61289c5189219d4431845d13322822122c2eb04893126418885510a231243194d359152293a699c57f185134c605f8cac9a5f1cdc5ac4d2b8cfe19f468386bb110634ac53e4ce98b1e16ec30c861710c6217c0a885510aea33a2696c7d10e3d34ae2318d298f922182693c4d70b7d34961cf8cf9865233e2691c35d1a431ffc2da86e49a131dec68488569a3f16442c98a8e9a3b035c4f74d1b8c4a286a68ccd07100a345e2ce88869a1314946844d1584261aac5f68b3d1a271b9453e855911392fbe1ae80cb0ba22fbc31d87ff0c3134464b489d1148620bc42988550ce21eb2687c79b00c224e2686c46510c5342e4ef89af1525342631d861a97df1b945f7835c9a0f1ae4682c59b1009340e19486b3100a16742cd8d010e1a1f143af8887052208240fa4d01847e08f453f4cff8d7e1e745fa4cfd8df21bd416b823099f71ebc3f94cf9882233de107835883cb09cc13881e5048d33d65c083e699e71d1437b4ae3903e2b8a678c97913c229045b88a669237246c2814cef8d7a2d3a676c6e314fa1e2c44e4ceb88ca33a62318a9299cf205c1c64ce5930227a45b88a6c99c71cec41342c58422102c186828d058933860a98a8899bf27fc4e0895916e1337645b889e96e3)))) (q (q (ReplayFast.packedGroup 6 0x17fc194888d1a4a119442f898504261ccc374835d1ac2389426b80cb19da175452749859356276c7268a548adf21c43d7885b0cce195c059896d164e372224fc45d08b60ca424f856f130227a45388a4510e2212c578866b0f6a2612425c8711c3a280406b839d1c2627a4684456f88ba116c19483d1073e15bc2038b851096291c501887d16db077c1db84b105a2115c0cc86a690970ca41cf8407170a34f422e884b10e2300451f897513f6111c0ef8c410d4d212e4388c0106520e7c2038b8508ba0f443d78e0f0cd6195c0cc884b1c9628f4227858f05960b54706880514861aa46a387830efa16042648b6c9c972bc4016802f12b2077c1db814a9c1f1ebc4388329073e101c22e8851106220bc7078a3d1486163c7064e0f90e21ebc4c2c69d0d4e19d42518bea8adf0e7c22e845b065215bc69e8b851a6e21c44c28bef947e38744fd498590e23004194839f170a117422d87af07c6216c5f7858f130a290c706c80506b21acc1038d43148126164388c011a1115be1cf845d08c6116c2098411110a15bc5328d370bee356431d89849c1333ac6d485570b2216fa6acc5f7171d261622d845d1a6e035c194835d0412081c523887d13da26147018d4314d63564703c85f1ad319d434e4d59930627ac4dd83290f821f2c5378ceb1b521afc2c88d691ab1380e43e8d15168915be231845d082222142b74d1583ba1a9a442c39f06521b441098733111a0d7471280d11a42221440288d711d21ac43558bb48adf21c4600845d09ca15bc51f8975133224d633c8a548adf0e7c43887af10a6203c42d863b07c60f5c208841308ba116c194888d0ade2fbc2c7867d0c3a34244e7899f126a290a684c74710e21ebc429880f10b630cc681cd8f18812fbe32b8871147a25c44fc8c4103be0c84257456f8bee035c6ac44e5873e21c41eb841108261174194888d10be139431d86570b3a29543d7856e8b3b163c30c456f947a25c46e444e590aa216c418882f0f5e295453089ab13b6163c3e38dbf19d5127e22e845b09ca26044f48a7114a229144388667160a204440988070ba215bc22486a7093e077c1c680bd01e515be438885b0ade2d4a272c45d073e139433a859d14a627544b68a3b10e22dcc5a98bef1a7a292c4d08b2710961a725f7ca53080e104c20883d5164e292c5afc87108ba28ec4b689d512d6268c4e9885d133233545248a4f0cfa34fc6754b2790e2117451d896d13aa25ac4d189d308ca38545938a4f1492216c33e8c4106421ff439587351a0629322cec675073e167469e8b5f0cf2392a5afc8710cce1a722cec39f08ba116c194840716be084c1ae80cb0b3a0ca41ae80cb1c5a19e452e4b5f880e19d45af89ed14ca344469b4b5f90e2199c70f859d18021a845af885a89cb0e7c22e832907a213944a9809b13d6274c4e788710cce2c14698881113ae2fbc69e8d1497df0e7c194840707ae216c3d789db04261ccc5f744e5873e117422d84e51a7a342452989d512da28ec52588710f5e38546e4844708922bc462089a11026201c353869d093e128c1c58b550ff21c5418185870fbd3726438885b1882362e1908bea9a130e7c69e845d08b60ca41e88d091a2a291c43e8d8b1406077c1db84b105a2115c33486a69b170e7c69e8a6513da34460868d109a2b21c43338e1f1802345440885d101960d6a68ac851160a1ebc51f4d09873e34f422e845b1a2a34dc3338d089a6f291c501887d1c393456086839f1a7a0ca41ad80cb0b3a27b45328d11809a222242bc3210ff116764388e0c898317d42ca85e70bca13042bc8da889cb0ca4203859d10ae1392684c87110aa387c600885b10221ebc5a985d101da27ea49ac52719d5215e1cf888c8b3b252c4c489bb134621c4333885510b620445a985d10adf063c35344e588b6117420384e519e2217c1eb841108260e7c194856f10ae36a467588b51b7e16742cd80dd1b5e220a42bc7bf073e1f2c3e385750c3e186c2c5863b126a084c6c5456f88b6117420384e519e2215c2b74cf194a627dc51d88711c3915be208846308ba1194209885f080e0e7c2ae856f19da34da2b7cb11127e217c3e7856f0e623454725485790be1efc22e845b0f961f1c203832910ae294c51d88711c05215e1cf855d126a084c42b835c926b24d44388d1119e2381c70444e590be0f541eb84110826118c232832909ca34246d48ceb162224fc6df87ff0b3a166c441820903ea34043e785270ed2156c30d4d0990be1efc1eb840708ba1f2c3e385750c3e186c2c5863b1b92032c2e88a53149a293c438882f0f3e1b146844dc9880e0e7c194835d0426383c5298a4d149e37245254e0f926a0e7c4388e0f1a2139362fa85950bca187c30c85790aa633aa69bce4b10e2216c69b87af14a9392e52e8dfd14c9215e0658856976b091c188826c926b29ac7038a648adf21c46008bb51a2113962088413080e0e7c22e846308ca0ca42fa84e51b52228446681d30ade032c42b8a5313aa25b451d89991491215e2ae8e2d0ba229743cbc8110c9b21c442a456f86ba047c10484c089cb17d442f87c70ade15d42bc85eb0bca03f42c5859709ca294c5248a4f10e2195c418879f10ad13961cf864d09ca0d7406585d10abb199c3298a5c89cb08241098887151e24d444f890d0f2e13942ae464d8c7619344938a8f0412) (q (ReplayFast.packedGroup 6 0x20963a78603104939362fd8c2e9c9719e44944e438be60efc4ac4e3f866a258271ec70f01fe340271dc0d91c6f137c710c4dd151138762bf8636915308544544cd1900a17a42f3832d065612dc2bb8cd09c271ea43d380749c1f03bc1b74e0d80e201bc3de4e09880e0dca701c74f0a45379e27f850114fd3776225844d00e92b16429885108961134562411990a6214437b8199023137262c685f31c0136b6263850c9b2b0ffc16584049b1306d434f42e785ce07b41494d77845a1bda2b7c6a9102a15bc3704d698846073c2444d598dc6351e40083589a7706ec0f04d358aa21382543c20d150d34b63628d2c9a571094681c795108533c6358832b1009337e01e889d162d2dce20a835a96db0f0c58f4b498d8e1b244a44b178aee06c453e4985819a0cb41ad474590f21d124b8c5d10ba6066458b4889873a0ca4444897101ae384443e8c0114ca25d443188610cea1efc34e8b7318822d4c42b497190fa30044b88a5314a225b452587330426261443188610cea1efc34e8cdf0ff125c643e88630cea1a7433c855c911321f460087471112148c26b803309ea25c45388a5301ae17dc2e188630c7635a24b8c87d0f5e2bc4681885a825325c420a812916922db467886051a6933c66788a63073a26f2678c5ef082a344469289731356276c71f8e3b19e234225b6c3d1107a114443e8b6d1a5638f269bc01700320102695c4150652378c7214b6d88c611945b68d3b1a1318142fc89f696db1054421878706523774692839f170a17e43a387f313a6268c3df8e3f10bd2d265a483d112e220f4094845110fa105422d8d0916da34d2684cb4907a225c441e812908a234dc6954b4992e22d24094414b83be052a5a4c3d1107a2d242284bef8cfa2cf2094c971082a0ca40948bef1bc6117422d8d0908c6119469dc60517f618fc19484151bba263c4df8d7697df04a44b8841508ba116c69d8d3717de34446844bef947e21f45f74d3b8252117422d8d3b1a8e3426522887d1a11351e4b8845d08c611946a38e3712ce267c4e78d769a8f25c45a4c87d180210545fd88430c761e1c35381df009a2d2269dc12912e234de20a84c18652378a094c971098204a269aca0113f634461cf8d3c99e310541ce85f91a69130622e84c10bf228ea260c45b10fa13042fc8e2089831054194839d0bf229444e989a312d6349471f8bfb108617fc563885f1b2a08242604b618fa21c82094c971082a117422d8b611c0a28ec69e8a3f19e227d44448e3309ee29cc2eb880b103204ec094838c99e3117420a8d3d147e28ec4e88d1096c321f44b8841508ba116c5b08d2b17de33c469e4d2b92e2105422d839d1a6a38cc6954d359a7a292a695c87d18021a7435381dd03b219d4676839d021a105419489bd06b6032c71685d70ba213a440a88110b461a2464e893b0b0e15fc4ca8cb519d3297c5ab8a6096c321f422d8b6119d23882684ce1d140133c61ca839f095a077c5004ced805e00cc2eb4ce98e8e21f46008889005a013467481df0ffa1a9c19086690cca01d25a4c87d18021d1c29086a70ffa1fcc5a4858503b20c6c190801704612d8643e8c01021a01341ce8971082a2b1c1038b6099d321f46008b450cd2380a5b0c87d0e8e14845b08b499a861ff43f986f70636161435f87de92e3139424f49358bf636222b7c4d70b99139630188771691127e194849f09ca101c2b78a71073e17e45298b850c0a280a2b7c40708ba0ca42b7898113d22914578893512e1339639e87f2964f1ab4402497194a2378c71e49358f6a27a44c0887107a217f46728b051a6228044078a5b073a19e45ab8a69109634f4531484b89f22f122b7c40706520e7c69e835b1096035c2b7860513f515be1cf8329080e17bc1ad884b01ae11742b7860513e915be3d7839f0652101c1ad80d11b5a0d64104888d1a4a21c42318465088e15bc428863b0cae02cc620894b12a625c4674867d09b115be103856e9097101c1cf832906b208244468d3d10e211741e8884b147e292c4d5897513b627742fe8d3113f6295449a8b26909711744258407073e0ca41ac820710e21ebc2b78850910b19f442f484b8cce19ac32b80b312da2bc451d456f8f5e203c6c144e58bde1174231845b065213944dd89eb130629c469b839f1a4a17fc2fc8a5301ae2e14442835d07aa29941048d591c1215bc1038d431af229aa2b7c7870f3a33b453744e588ba116c19484e5148a17e44258a5089cb13942b74ced8f8e217c2b9876689cb11742f78d251b5a0e7c194888d10e2116c272863b0d32195c33680b31ab633b451e8969139e267c2c78ce918fa20146958a4299db195c059863b10e212bc1908c4112e238742c788e312b11396231845d1a4a22146d6839f06522234438845b10aa216c418882f0f5e295453089ab13b627745f7858f01ae2e1440285bd09ca1aec33e8e08930b1e1c3cf8d348adf21c422e83d10ade25a44e88a3b0bfa2df43338d3b13ea2044417885b0f0e1ebc4c2456f90e2116c2b786670d32195c059896d095e337e1908c408adf15bc438845d08b6215442d8811106220bc3c3898519e22fbc2fe8cdf16bf084c39988a8930b0e7c194888d130a34f41ac89ab13b6295449a8209164f130442f4985873e17fc692832907ae0f544c2893504261ccc3748b5f06ba135c6f34985873e) (ReplayFast.packedGroup 6 0x10ec1b9411d92a6252c011870f0e1a15e453e889d09be3674370820b0ab616442dd811d0b813ae631f884499bb337406d4eb78b1e18fc2de4eb590ee2d0267bc41b19ed3ace20d835905730ae424140bb81a202ea758c2a708093abe17d877c9d5b107c2414d7f841e35fa6a7c41d1a9d36de4a9894b00462f2c3748db70dc93aae2fc8cec9d53220c58b4b85883e2e12740c6091d013a9e43c88289d4b101c751c63b10893a863e388a69ceb00cc018872b0e6239d274fc90d112a011c06b84e09d3b21cc4294e9b8f2634e474cc55710813a5e05681549d2b17d42f44e93806600c4748c7490df9393e4b680d70bee393a747c033005e1974746c59f0ba93a2e02481249d13035c2fb89530046238c2df81850aae3a1e2158e85912223fa737c58f1cdd3a0e36b8804959b21cc5664e1f801e004c00880210bfa387a740c3cd029539fe0098011001e00842fd8e1e9cfb1e4c32388409cf712e429746a189261a8273cc59f184939de44888ff085139d65ac89789ce701240904b7381ae2dca738c141005e00c422283729cdb10bc1fe4e6b8e86176a72ec3a1170939462f8898a9c9f004c008800f0c76195c4948e4b8b1e16f2722c5f1177538fe619848502fe05f45dd4c33830a06045dd4c2f896e140a554c87510a92a7620a8842829700bc016814a8c1f107c54e41418282003c00880130c1e1b4e438898c8d2f085420d83588c1f050440c8033005e004c008800f0c1e008461786970ba9183e369814110fa25a430780130022003c1938e5112a6252c011845d081e2eb45878dab15ae0fa41f3848502fe191c44e8e448da7050443e896900260044007886308ba3942307c0130022003c727898b073638fa2dac54501310d8e153877c828316d41b1896900260044007881712a600cc01180310da605044ba86f90df61d2439a87870f3a1ebc499894112fa26345cf86b30f821d8c42188410842217c11f8aeb10c2108c2a98cde828305041b18969002600440078395064e0cd419e894512ca183c20489b112da25745c283bb12b11b4e0098011001e393c4c588170e5630cc4ba872d0e6625e42ed895c8b6b0d8c4b480130022003c3df8bad1ca10d8e7258141072a004c008800f064e206440b8953129600cc011803106c630944b68aa9131a39cc37d89750b6a25741e083cb128a250c69580d718ea0d74738820d0c8e35722dac975002600440078e4f13160e5419387330b6a20145df8e5d0c92191c35886af072a0c9c4a9894b004620fc3ca86d50da62e641ac85bf151e258406783c312b12efe73588408b6b004c008800f1c9e262c39983271cea210442287950f262efc36f85b51cd92efe3ff89531296008c2e186e503022efa73ac7ff12a6252c01186470c9216c437086e50f2a2efe1058bbe9ce7004c008800f064e205c4a9894b0066008c0188e7312ea1be43ce872b0e921cd44be893312822e7c35987c10e1608fc11e880510c2217c2c88b169ce7004c008800f1c9e262c4c683950f0e210c42081850c8e0c9c73889330e663972738c39512a6252c00980110046003c1e083cb128a250c69580d717320d741068d1f1cdf201436b85be9cbb0c9c71f8d3904262d7e2dc835c95530d8c0098011001e393c4c5814110262aa442889450f0e1ebc3cf897512fa0ed45af893286c70d8c725c0130022003c727898b103200cc01785ef0ba617c44b643638c76004c008800f064e392c4b68e5d12ea0d8c4c688410b1a39aa736c35d1c7d39ae40286d30b750d8e0098011001e05041ca8e4b12da204c1938e6b10a6101c1b18945076e2e144a14e6b8c7639744ba83270f3e25f4734c6ad0b25397640b80330026004400780310df61e1c3d788411319392e0098011001e392c333898c9c9718ec0098011001e205c019803110821e1c37d89750f12252472e8e691c96217a734c813102e1efc42e877b0a4a18ec0098011001e194c49485950c2d39760098011001e218c725c6531c9505060098011001e2064019802f066a25140a080210baa18ec72e898d17f6394272ec0110026003c0a08e5d0041183e0098011001e39440098011001e00cc01788190baa18ec20488451cba26320a0c0130022003c727898b0c1e0cd44a28141073e399e4ae8e5b8ea639620a0c1410ea600440078013066a25141938817006600c44998e5b080e0d6410989750df61e1c732c7af1086263272dc011001e004c19a8945028224cc1938e5b1286035c1ae82130e8e25d272dc60f0022003c0098335128a396c0a089331cc60c9c40b894b0066008c01883090fda1bec4ba821306ba09cc06b80d11a4220146b58897008d0506008800f00260cd44a2860f064e205c017802d186625d472c893304260d641ae840701ae25640ef84ad07020502731c1df0965396601680311cb1396e0098011001e393c4c58817005a00c43958c3312ea1ccc72d460f802600440078335128a25a430784091ca139863998e5f84261b8a307c0130022003c19a894512d2004c008800f1c9e262c19e89650be211740098011001e393c4c5839b064e254c4a5802306b60d646a883e707d221844318ad7090603440f382b905d606ac122860f09b1397640c8033005e199c2ea4e5b92ba396619182869caf1e7437d4e558e420bd41924e538d5e1ac45474e51867a24ba727c80d10ee))) (q (ReplayFast.packedGroup 6 0x9b43df83090ff1209e008800f0026050413b8ca5128a20844a0857112ea1d544de811508f2254c4a5823f104e1c247498860904f004c0078011104225044a9894b004617a42f585970d061664680436b8026003c008894104760dac5cf897c84ef045472d80130022003c13b893286d7399412d4277822a30b408a87550ae225d40a080130022003c13b892f08d22c541c5823b104e262c399836b128a084c136830910fa042c0ec84b086d705040178031085e0daa413c6031d4d09de13b857112ea1d544de849f9d86258213bc1150eaa15c44ba802d00260044007898d1ce2251413b88271d5e250c4c08965065239644998213093e22241ae85f901ae25b24c0c0130022003c08a8277104e262c7578b15129a06f4727427784ee1d3c4c04277822a21d43aa8eaf0ae225d4008800f002639c44a281411c9e11c40ec838b095a12c4203843504ee259469e89329c9f004c0078011128615c44ba81151ce225143aa8e4f0bf225b4085858d01ae2c542df896506523a0c1ae4e4f822a004c007801112863b0443a8011001e004c73889450d3a199c7274ec18cea2cb40a0800f02160e32757cc2d022939e674780209ccb0c0c757414b8bfa052a719c0130022003c63389291d1e39e4719898c98cf1654760495d88b638a2414c3090fed113e4a58023065a0cac547411580d601a47668ec3089e319c766896512d2004400780131d86251420483290ae225d4762896d0eaa050408a8829071a0e2c4d8835b12ba035c1268ed512b120a64b289690022003c0098ec3128a10247328829131615c44ba8755005a00c422d8d1112ba0a1c76cc3090905045673280130022003c414898b1d8a25b4019802d0a3e13f428489410b1a045276bc47508e60262766cec512da004c008800f1052262c2c68ecd18ce39940a08ed709fa17a408a80fb12f20e341c782590a1211d404c4ed7806600b428f41158ae225d40a085e9187603ec08a4c678022003c0098031028200bc1b589451cca3b144b68033005a202c40388210b1a147c29184fd0a1a32bc30285e50afa250c33c8b8f18ce24a2766c0130022003c0a0806b00d23b344108ca51282116476b87bf0f8225243cf88711cca1fca76bc57112ea004c008800f1052262c355872d1cca00cc016870b09fa147a766c4071d9a39944388ed70f3e00cc01680130a3e1fcc2c287d10a193b5e008800f002615e44a2857112ea20a44c58e65006600b4018897d0d5a3b5c3c38e6112ba0a0c128851f0476250427e8c3a9daf21c4762896d0eaa20cc732896902823b5c1c6845b09060c243fe4ed790e2004c008800f1dae24a432b88509daf03ec2c78ec09d9b0504017803100d601a41b884589ccb050401780311d9a399276ac10701313b4e3df8c4e9da316cc40280af03d222ba766c7551d8a25b44b48ecd0ea62572767c9531296008c2df85c31006347c2ad8d4f17313b36395857112ea254c4a580130022008c00782130e7a25045f68d9d09be1374765832d06562a3c4438e9f06c2106c20e889e9d3f15c44ba84dd09be084c4a9894b0046035c74f8d63057a09ca765c57112ea084c4a9894b00460d7467b80d71ac53b26302851c905321dc30188289d8b004c007801112d23b144c68011001e004c7618945170e18ec7554ec788c22a4a762c0130022003c0a08033005e3a3c33389290baa16544058e81071a03ec760c6790bcd3a06007801300223a3c59789289ceb2e1c4c647558022003c00983951cea260476189450eaa24cc1cb839d13223a044ac47559cea26043aa8ec0904f21bc4134ec1872a3b02761c14119493b0640f8877104d39d61ca8141005e004c008800f006239d44c88c2d12860e847324e75872a050401780311ce93af62c685e89ceb0e6c732c37112c130b6302814a97fb18bc2c3877a8e97068c0d288628e8b0c0412d45718e8a15c44c0874b103e2ec63018bfc8e9715c43a589808e8b003c0088013131a15c44c08bb1128a00cc0188745185a25a43c38a80976305040178031176115c62b88979006200cc6974e5780d2003c3148cbe95d70edc0ef84a88ae315c44b480130022003c0a08033005e00c457586fb0f0e1ebc4c688431502101c1b9896095d71afc4be88150d5215c44b480130022003c73289331cea05044a9894b006600bc01180311cae25841b984070f82218442f8aeb175a118422f8577125e229c2bc898d108621143c8878f0c762e642ea864912d9395e35f897d0d5215c44b480130022003c73289331cea254c4a580230f82218442f8aeb173e11842ee857709fe340468cc32d100915c60098011001e39944998e75006600c475e89451cae37b476086a90d7e1c2c386897d0ae21d1c37e45718026004400787870f5e26344208843082a1d8c21284270ae212fc68c4ec1806600c43a386f89a33154c68c4e579d86395c7604ec38d7e3b063e0897c9d7f101c21a8c2112c93af60a0802f00620eb41b84e9390be06c41704e65802600440078e6513220ed43a48e589d2317d44a14e658026003c0088141005e00c4732840706e6251420f898d0f5e3a4a732c033006239943c38e909a33254c4a58023113e2e6446e891d05ce1dac2978887065a3462732c0130022003c7328e929d7725840a0802f0062382272bc0330062395a5cac1cb172915e60a0802f0062) (q (ReplayFast.packedGroup 6 0x4408a802d075e251413b8969077a262c1dd8943023a25b42b889750eaa097406b82630b52353c5c2872d0d56254c4a58023041a35743698ecf0dc11b4e2b8897512a6008c26f8891125639bc32745a981ae15c44ba89530046200c2df84df09ba113c44a8b990092073c09244db92a6252c0118b99113a2a3c44b80fd1ce5098e20d821506c104760098011001e045401683af128a09dc4b48eab0067004c008800f0c76199c73a402d84ee25a408a80130022003c01683b3128a00cc01085fb1cfe3092019c013001e045401683bf006616ac08e402d8066162c0098011001e136c4a18263005a179226dc0130022003c13b8969022a0ec436989451ade0082131c0130022003c4c5803304ee25a408a8141005e00c408683cf06e6101c13181cd039e136c016c4fd005a17e44b6811d823a16a226dc0330b1615c44ba80130022003c499872f0d560f74405827712d21d540a089531296008c61d85e9047608fc07d80fd14fa0e4c680845b09060c3412f889d09b63672131c033028200bc018811504ee04341e78373080e15c44ba80130022003c4c5880b0b1625a43aa848508b6098c61d85e9047603ec1c942638ae225d40098011001e1d540198141005e00c408a8277021a0f3c1b9840712d212140d884890b1624cc39786ab07ba13f42f18123005a09942fc870d1b6e25b2019c27712d204540098011001e22244948263004239340198945079e35be70f85fd184b2634676863b170d00ce0098011001e0504019802f00620dcc2ea84070c76199c422898c84c715c44ba85950026004400789330e5e09dc4b486ab022a1d544a9894b00461b4c4a18d750426084410589610766262c1ee8c2504c630ec38684ff1ade2eec75b86410c7a263444e8b990af229f4547896505e20bac6fb833107cd35be2b889750e5e254c4a58023019e379c18582f104e2046c24342638ae225d4105821112a6252c011823f04c629f44538e5b01aa35bc31e889c9aeb15c44ba80130022003c4998d9d09ba137c39786ab0da6250c2ca827712d21d544a9894b00460f746128ddb0e1a399c6ba8d5f177629f4320889c9bb715c44ba8c250b2a004c008800f12661cbc35583dd12a6252c0118d0101fa319a612c0ff184935d606780d504de09b40888d75184b19ec5e846d38ae225d40098011001e24cc397827712d21aac08a87550da522262b889750026004400789330e5e09dc4b486ab022a1d54612896d023a1b4e1df83b11316251473082131c66393c6ce411d8b1a15c44ba860b0026004400789330e5e09dc4b486ab022a1d544a18e590766262c1ee8e651bb61c343df811d01fe03f43e6888904162b0c137826d0f0e04441848d751776192436987f8823b15c44ba875504ee25a40098011001e24cc39781151cb20ecc4c5860b1286376c73386ab0e1a39942c683dd17a21a0c6db81cf0f9a0472733c30d042209b26dbc57112ea004c008800f12661cbc13b89690eaa254c4a58023023e048c06a80cf1aea121c13682f10416379a6bac57112ea254c4a58023061a0c2c1348d751b6d376e732858d0ae225d40098011001e24cc39786ab07ba09dc4b48755047e08f44448bd11bb607340d8812304ca121a6edc23f047a22242c6857112ea1cbc4a9894b004629f46f388f3019e2eec2df8e5b023e137c13181cf0c9e376c561488992a6252c01188889ccb16342b889750026004400789330e5e1aac1ee89531296008c2f48c3b0e1603fc07e823f1a0229f426e84c511e21b842aa87590a6500b6019802d0a39396e2b889750b1a16fc26e872f0d56254c4a580230242049407f80fd039e3404137827104220c2c08e4e598eaa09dc4b480130022003c49989451286035c7194c258ca63092727c55909ba3a7c2278eca9c6715c44ba821317da36741b0835d058610746524df788123aea69ec4231a2719144224ca58ae225d44a980230ab230b626e844f1731260633f88628bbf15c44ba80130022003c4de8789125e20dc4a442778ae225d40098011001e04541d68945076e250c4a9894b0046177c431885f05e209dc494859518ce33c42f2888981fe209e07e8de684ef15c44ba80130022003c08a83b9131611e41d68945076e250c1da893304261aac3aa8e611af2177c6ce855912a6008c13b882701fe1d2c2f58bd1023e13fc27080d31bed177e0098011001e04541dc83ad0eaa0ed41db894308f21a0433c8683125209de2b8897500260044007898b0d5625144998e6104261cb44a9894b04ee209c2ef870d10c208fc17048278ae225d40098011001e0b0c6958361131a035c73c45df92a6252c3e68a7d11ea1f042b88975042636742ac80231a261e6c1b5c42701a60d8213bc0130022003c4c5857112ea1cb4499894512a6252c01181290bfe34946898860822b15c44ba814100260044007811504ee20846528941128a1aac1b5845b08d225941948863100a16342ef8e3300410dae08a887d0026003c0088277104225040a08ca5128a201c08a875506d62634733857112ea084c5f687871d7e214a1b5c013001e004413b8821128215c44ba881f13161cb40a08ca5128a201c40481151cb624cc5f688270f0e03ec1b58388904f09dc009800f002220844a0857112ea207c4c58d79028232944a2875517da209c3c3857112ea084c355872d0e1a) (ReplayFast.packedGroup 6 0x21ec49a402d8046004c008800f005a394401185ef005e00c640f8de0805f00b47218022805b003c008801300460084017802d12d100be0098011001e21f449a898b0bea25641db814a805b008c2f7800f00260044010803319d9008e2b88975002600440078755022a00bc4ac83bf07620eec1db898b128a24cc4b482130e66008c4be86ad1cc21e243c6898d1c3e15c44ba86e504ee348406c8ca51009008e0078013002215c44ba8115005e25641d88945077624cc10983b712d20efc4c58b9b125e00b44bc88210d8a008c1bc8ed70fb614243944023801e004c008857112ea04540178959076225141dd893304260edc4b483bf13161d545cd892f106e00b44bc803100d2008c3c38c8b00da01ac04c406d906e1b143ee836280d700bc4ac8013001e004408a83b712d20efc4c5857112ea0eec49983b1128a084c5cd892f020e05b40eb81c8804715c44ba87330426254c4a580130022008c0078a810dc61ba44c688010d621abc7478cf706b20d744b6841d09be2a42034c00f002600442b88975022a00bc4ac83b1128a0eec4998213076e25a41df898b173624bc41b802d12f21b140a0806900da01ac1ff8173012a15243e8877b0f0e1e7c540898c80d7003c00980111252101c33c857112ea004c008800f022a00bc4ac83bf13160ec44a283bb12661d541098359100239843c3880306c202bc49483b712d22e6c4978837005a25e43628953129601b4431885f08c2117c3df877b0a4a152430b861f0ada060c6654031801e004c008857112ea04540178959076225141dd893304260edc4b483bf13161d545cd892f106e00b44bc86c5028201a40368675006232fc1ff885f080e1efc1ac88011cc21e1c3bd857f0a9100c633a80130022003c08a802f12b20efc4c5857112ea0ec44a283bb1266084c1db89690eaa1ccc5cd892f005a25e4410814100d601a4018840708b20d841ac8e8f100225b473086e517b2036465283930476399a018c8370d8a20840a083ff1cae206a017c11501a625841d689690062073c0e6802f0af225946fb811d0eaa004c008800f0766262c2b88975075e24cc399802d12a6252c011845d15ae218424182e5162229f449f87cf113a2ef408a80d312c20eb44b4802f0af225940098011001e008474789290b6b19e43124031822a034c4b083ad12d200bc2bc89651bee1d545e0402f81a625840a0802f006238240078011002626342b8897517662524421802d12f21b1408a80d312c20ebc1d6882100d61e1c3e8873d1caa00b44bc85a98e7a1fda08ec0130022003c08a80d312c215c44ba83ad12d204744c6844f8f2a0ee62108842823b004c008800f022a034c4b083af12660eb44b4830d0eaa15e44b28df715b9034e0098011001e047401080d30772113c4b443b98ae225d410a802d12f2208408a87550026004400783b9076a262c49987331a4a24bc2d48d2b131916a6234814100d2003c7478435129a05cc0de81b5072608ec136830910e612ba069c0d3089f003c0098011023a0084086844f131a00b44bc8821028216a42da8e81072516d600780110026043408e844f131a11e41a3802d12f204541288e7f079d16a6007801300220474010810d089e263407d800f002600447478c671251136e0de810a889f11e41a3802d12f20454540857112ea004c008800f0f0e1e244a487d10d8a39ac36287d1104201ac1e7873b0e4209641ebc3250fed034e0078013002215c44ba802d12f2208408a87551296008c4c883b9076a262c49987330426034c1b0835918422004401892f0dc61b943c383d71766252436287d10e7a1c8411d8cd1022209ba1ebc0110026003c4c8898d086a136a069c75500260044007811513220ee44c5857112ea0ed449987330426047401089530046113c1ae80d3019a0f5c3ff86e30dca156463243d780260044007811513220ee44c5857112ea0ed449987330b520f5c3c38805001e0044009898d080e15c44ba86ad129220bc74e43d7801e004c008898d1d1e24a42b889750426254c4a580231a721b8c35886af111e221c480889f0856155c2a8861d07ae2c822d4c7550026004400781150772262c2b88975076a24cc3998213005a25e44a9894b004626f449784690b521b8c35886af1d362a222d4c00f002600442b88975137a24bc20381410f0e20fc3c485df12920ffc1fe87d10d8a0534153877b0a4a1874494816d0b69113e203875500260044007811513220ee44c5857112ea0ed44998733042600b44bc88210282254c011880110060ca437186e5125e1e1c2ac846909b620fc3c485df084e25241ff83fd17321f44362814d054e113c25c861d196224a4284816d0131136e0088013001e26444c688331d3904762b88975022a1d540098011001e035c08e899107720ed44c589330e66084c1ae83611002200c19486e30b7a0b0c41f8e88823b035c2b889750eaa098c06b858d0b7e035c2b889750eaa0474109802d12f2208423c8115068e043412e83cf09be13743a0835d12a6004c0088023001e200c22785bd173219245d8898c84ef15c44ba895300460d741b08803083a16fc26f8c2c823b1d5406b857112ea16a41ae8d4f041a2c4c26f84dd09b500b608a87550ae225d40098011001e09dc4b4802d04ba0eec1d78943128a04744b680d704c616a41ae800f0026))))) (q (q (q (ReplayFast.packedGroup 6 0x2e844ee89e10cea217c3df872d10c62cf43e089e50ee2387634887f88ee3116c40b880f0d52262404d89510f0e1dc442088430dc21b8c2038185057e155c1fe8ceb13992e8633a885f0d7a1afc5d04e138b1e18fc42086170eb2217a704cae51bfb02644f44df780ca019c36286bd0f7936d631f884095cb180c43b8ae497ff1f7c3fb4bf3899613ea59cc16f0c6d2b964048b38909f18cc4ec40998132278457285f10bea27544e08c0117fe2774611884f0e562fcc4e280a7014609441dd828497ff1cdc5ff4daf865636ba6d6c88b066535f62d08d7c9817135c37a472790121c9a5ebc82110352b9604c89e10e7a02645eb8c23181627744f080a70146148429184fd098e135c2f285eb0ffe03ec42f88630f7e116c4108ae5072609444e287330dc21e1c3fb4c0b814a19d434f4bd781322784051873717fe148429189d509fa135c2c680a50bca19d4573c69f0c7616ea04cc0a315ce02646d68bd713aa16342f284fd0e8e14825ebc6ff0e8e302a04cc0a5010e022c2f889d5013227746fe868901661a7a573cae70dfe028c045872b17cd2b9e0438089011619e44ec80a50cea1a7c32989d50b1a17c432b89ed0c761a043418989013625442dd84d717ae16f4420884503021564161889d14fa1f3457387109b5b277404cc0991801213e0458087014a1a7c34485f10bea27544e0859f10fa213c4e48a8b81de1742427c9d10116021c052869f0d12167c05380a30736213c4f68db50b9a032c07184d709d2248c1ee8207042627143a1824b05010f76372880106b9026643e89d110e227b404c872d0dfe2624051809b12a2022c31d80b310822c3c32987870f1227344ea89e5107217c42c685bd0b760f7426b87bf1bee147204cc87113da35e443e8a8b139227444c480a50136021c045869f0cea1a24431885f08c2117422f87bf0f82229c4e689e510721bfc051808b01322f9e2908dad0a45026639686ab0dfe1b444c480a30136254404580670ea61fac4e283a51b4e2f9c6fb851d09ae29ec37286e109f61e4c2cf85d11732032c07789c11ad217d404c4df78a1a133c6f0c4cd0ef52f9e39686ab041608f43728c3b09ae2f5a545c87d109e21c44f6484f868e2744052808700ca018c045883d083e2a045c38bb308b21e1c31d89e50d3e19d4344885f10c620d43df845b08ba2f9c4e6884f0c560ff40b78a8b0ef52c2e23483ad00de377c0c4818f150a0fec254883705e62c2c1b64ddf875a0dba6eec3230fe9376e21d833707f936de1c78745071935d600e80f49adf20dc15487829a6f0dc41b681951a6d35ae19b836d1abb10dc21c80749a970ce4361837106da1bdc37c81950ace34de16c80749a63201c40683ff080a066416580749a4337ec2f285eb0f961ffc2cb85991c7907ae160835300c22e6440289390daa07ac3cc86b9151d345e026851e99db1b0c37d4cd58ad2066403a459b8b36345a668c62f0c6220e40da818702e1332e30b859d10c615d40d480ad02ee0bc4450875f14fa23144438d6b02aa330e1978804997f32dc419866d152a25e421e8852997b187c30b81a902f6332a65bc83310aa214421f89788f5b20bc3d6844d10a932d62fc869c91df1054212846711de2e62652c87318ff0c8c3fe4c7d90c22b5c3a582e514f931964228dab10860f9c1f48ad7090a120c2ad889d05be067c53e4c5590fa1a9a624c02b00521ba2621c8210e421c7c28382570089310603089390f3130e636a8d46985b167c70e8b7e984b031464e49439382005c00c801512852f6640c880b07160e3c0e1810a97830dc406089a0958b12dc6ef400f801e2b125d8c00f1bb92e560078d368f73003c3dc4b7d801e384a5b8c00f18f92d8e0078b708233003c08c4971801e25c25a9c00f18912d160078d4a9683003c6984b05801e32f2578c00f196d2b760078cc2811f003c0474ad3801e32d2046c00f0119010600780408123003c0484043801e010a022c00f00892ae60078ab8957b003c6214a97801e2d1254ac00f18812a460078c54950f003c63f49a1801e30e24ccc00f16f925f60078b6292f3003c5a94975801e2c124b6c00f134125a60078af092cb003c4cc4961801e2a5a4acc00f157901d6007807492a7003c54a47ad801e1eb24a5c5f914e524d62af85489113062c0b848278cce1d5643888508e830b24155473b90260dba369c3ad001e248c439844500860104369832306421cec620885a8e77003c5a987af0466312c1b6819710262152369c00f10e6111425986d315a62d4c409818f06dd1b4e4298813100e0e3a2efc6c510421ca2035c00f00d515e6341846110cd15c626f84dd150d127e40080af10be2184385870d096e07bc1768ea887bb2104422885f10c2060416185bb0ab2228c49b8799177e0d440d88801015e0f4c385870d0aee07bc1768085114909de1ee84ff029714cc26240338d5601a401981410295069639e851e80b31cf402c40339586269401941a181fe1a0c2f3414b9a0229f413682bd1139050611f8d5f0e1904763e6870c822b03fc2f381a5023d034e2f38b95023d026612f82690e1e1c34092812105ca0684413406b90ea3352034c2110067082c544402d876a11a46494023841a0cac1ae4013876a0e22008c6031681003e0098011001e008c016896100660ecc1d88e91131500ce016849e805f) (q (ReplayFast.packedGroup 6 0x21844f087c905ca1efc39e89e50906310c41a840f0b4e2a844e64579938217cc2c6806513da068443e89d10af2056c323864900c62624053809b0112021c4a8808b121e227421088430c460af43ca87910582120c4ee89e508be1d1c60b875f0fee27843df88930e6227146bb8da31247035c1b04893900216344c489510e161c3427f81ef09c6221c05785be8ddb0ed46264579938217cc2c68ad5138201944f68b851392163440280870112022c0ad863f13b2191c324863b00c6026c4a880990d222fdc37689cd0af2108444e887f10c2218c3df8683109e278462185a702de20e4319487f9312026c22f846114f915e65fb806513da27042f9815b0c8e19242c680631312029c04d89511086188c3fb87bf10c215e422f875f14fa22743ca879113ba27946bb8c170dea27144f084d70e6237b435a85bf019e221a376c98901362544207845d18c906ce113837282b71bb42c689c10be601944f680630136254443e89d10b7a033c06a85bb108a210458784d70ab20b0c3c38891113a23140ad81b3109e278439e8c07179d213e4c4809b1af229f43b8c45f168d06ce07f86830e9611840d946ed8cf216344e085f30ee227744c4809b12a21bb23b8c06513da27042f986790b1a018c3a38e1313ca16ec3ce8c0a8edf135c44946ed8b7a16ec42f84dd1995188e3c38065108627b21e4c40f108509f607a837281f31084241406590e20192033c5470c5d0196600806713d2188c07c87af00c903e60528c130d46022c04386891062215433a80f91392111421d89d10c4a273207cc9dd18022e942c680a518261a8c33a8c010bde179c04580870d1220c442a84070b1a17bc4c4809b12a218144e080fd01ae2e3c2df8361004613742b88213110605fc44b8e8a81471ce453b40678c063002032cc131756304c05286a3010e022c34440639c1209f44f086c500ca27741e4806701f22fcc03189ed0d52029c05186ed0dc61cac28f871910e21fea376c06313da304c3c3887e899f0dc405e89a084fb022c37f827d00ca03e40338bf30146147403289dd15ca27a4396806313da304c407887110a21e1c3cf83c9158509f6267850c84f30cc440241f5857a120a0f5c39304f20e3207cc5f91c1102ce2fc85cc80cb018c4f686bd0d7e1d1c053808901161ebc5ff406380ca1b0c360892300c603e4059880f102a019c04586bf0a9618e405f899d139a18ec40b80a7108a21045fd8b0f080e1e1c4e489d106e621f437687fc80cb2b944f480630ee21dbc4ea863b0b1a27844ee872d00ce07d42dd8bf30146022c60e89e50d96143428e86051382238c4e485bd019607ac40b8065108a210420386df06e609f411947718dfe1af4611476f80c6194c05944a182de100a0fac0b30be23042031c0a50ee2018c34f41eb8d861b3460f89dc80c71dc440a880f0112021c04580670bde07ac35f86c10d86152c491862f13b2018c4e081f513aa038c6a241f58b2a1b04361892301521afc4f286bd13c2026c4a8863f0b7a2b645e58eb91082156461983510f223372031c0870112022c40788150ee2019c0f586bf0d82152c31789d90b2a1af44f086c31246019415689e50bde20f440b806303ea275456c84f70baa02fc0748da306522734202840308d211620fac58f0c7e2b944f486bd13c2205c35480a70b7a032c06b89c90b763ae44208559080e0b0c3c383730dda08b43fb89c50f7e1cc46f6870b096e2eba0f5c5ef107a02240438065011627745cb8df70d8a1b3436589e1124602a40fa83950942368c11b876f0bf2275473e8d2b109e035c695884f01b216344c4809b12a207ac26e857104fa358c4e241eb81b21aa44c4809b12a21b840f586e4909f16344c4809b12a2008c5dd85bf0c92191c71047758c8621023b7c9dd1bee1b144f0883d172e1aa405380a309ae1b8437285190f0e084c4e28b9d0fed12862f78df7107a2e5c2fc86cb0d9a248c4ee86c513c2213c0fa8771107a205c40a880f014e0224043806500c6022c03389d517e62f241198373080e3ae44ec862f13721dbc3ba845509421fe25e4c84f0ee220f440b8089010e0194031808b078209f41038373080e11544dc8eb913b126e640a880f154109f635480a701461b8c3c389b883eb277436289e10d961b3449188170d52029c05181f504fa213c1b882070dc61b943c384d713731d4c28f8bc90fed213e3b88815101e0224043808b019602fc074863313aa3adc4ec427d8ee2205c40a880f0112021c04589b9136a275406580bf1d6e213a0fac9dd15ca27a436289e10d961b3449180a90eae205c40a88090d52022404380650116368c11b827d0f261e5470f89c504b60e7c4de82130dca050426b829703ea13744ea85d5017a0e3a0fac9510136227c4c481f5047a221a14bc42718f20d820fac9890136254444f8b99110e2374195829703e9387e05380a30ea60a1a13ec6c513c21b2c366892301521dc440a880f0d52262405380a30136022404389510116210437186e117da085410684d70aae271413e823b0e1e12dc5478b990c9219144ea89d90baa02fc3194df7907a2e5c4ee86a913ca0f245d0c7890dc52e5e4ee8ae513d2029c05180670e561cb44f08df70fee1c6428f85f917e51dc641e86a91c122e844ee87710d8a37dc4f283c90f121b8c3488b968ee32b9405389e91c12) (ReplayFast.packedGroup 6 0xb4c1924ef991a2227a77bc335075e313277ac19103c13bce203836e9de30cd41d78ede9ddf01d427c85cc9343268407a806f04653bb6390825915f13bae2fe8e570ba13ba611383709c7b1a1c71e4ee78faa3b9618c87f684071e043bd820305553a863e48ea09dc717c475e4ee181d60dba76fc25110420e3a76ec63f0c393b6e03a8ed78fe21fac16d4ed58886110403a4ead9d5a18ca767c59f16fe3ab631781670a7e01d26d8c41f1d5a12145408b87057a31f40bf8db09d9b20dc21e8c7a9d970ebc19a8d369d8b27fc1d38a429a771a9c69d869c9d872f6412480429d83088437c4ebf843e0db275dc85510a21ed45d84eaf844e1bea755c415065236845fd42a5854a005a754c473002d3a7e219843100e93a5e39b8af89d2710fc748c43d00e93a3e2938a92997f21c465f4e8b88d20e2a5c1c86115ae2e0a0fac2c303e90ae615f82b89d131f4c3ea80149d0b3a1436586cd12653a1641a8e710f060bfc3e98d929d073a0c507873114bd3a0e3968733142133565328733142d018e0318cd49a63018c6984d3780c634da6b5c0631ad5345e0318d16997f018c65f4cb780c632da6a5c0631a9501ae031806a801f018c0074bb180c62ec23dcc0630f712df60318b7c96e3018c5b84b6380c62d8a70ac0631c290466031811892e3018c4b84b5380c62d4a5a0c06316812c160318b0495e3018c5784add80c62b72569c06315a5005e0318016802b018c00a401980c6006255ec06315792a5e0318a96988b018c6224a9580c62a52548c06315212a1e0318a86984f018c613499980c626624bec06312f925e6031897892eb018c4ba496d80c625b24b4c06312d12596031896492c3018c4b0495980c62562026c06300992ac60318ab080eb018c03a495380c6254a740c2c31ced0856396821515860b0c1ac4e7f8e7a1f5c28487229cfb1aac39686e09cf3018c32f865b00e92e863568ba09ceb0b5411b4e7385ae0dca6c8c06300323642738c8350ef535de031822d1aee1be42b38d369cdf20244058b749abb018c6ae4e6585aa066422a4e5b85b20b5c1ba4c4b81d60f0c62548b5916a232272cc7e30d45364e03180191b2532e60318821071e1c9465c87209903071c6404e5780c6199433480749cab1e0c3bd82ff055539460318017002a00644974e4f8ef61e0436682fd05551eb603187ad10a12dd603184f714e61bd437c8b750ad20b5c03a4e4d8dea1bf429186c3009608c2721c57d099a15222a1c01f0a860ab271ec0630a7e01d432c81610c6538e61a28343128933760de8cdc9c67063c0f04e218e6e1c8270fc1670805385e150877c9c270bdc3fb4cab8ea632aa704c5f90d3d37f60ef86a49bef187430b81ab1d2d379e3a987fc9bb70c84259427b80c609ec0264103820602326d3c2c7064935be03181dd150e1fe26b2c24d16f102de05b81549ac709643904d358f8228920f8c1f10529342e3418863035a17b2654c6ad1951340e2b0854a9a0328c41098a0699ef18e4317818d02e133760618170972b018c00a8b9499a7065422c4ccb80c6005c00c8015131932e60e18ab09967012c1434cab80960a1264ac303168b018c5a24c8b808601041c948ef883e23ba094c347025131e63ab8caa91531e34454472780c6062403a47238e4e1c8a632c58f1c2d23be21388ee825309740944069805201a22b8c0290ae1310e01e8de6984700ec6804b7386522dca60fc9771a15305e1cb8cf690971ec442549a58e5e2692609c587196530463978da6962f00f458b4c098d9232e2603c8331bb530063668d6e97ff20d46454bf7897234d20f9c2b703e52f3e17d8d648e8307e43a04b498d8a2d225e4c063002e005400c8940975f018c00b80150032264257ccaf91755136e06184da9757018c00a8019002e2ae25d2c1c507252e7650a825114d12d0e0318b42968b005c5a24b97886a32525c7c01b044e26825c2c3351342133c00d8db6968f07dc37c4ae5903e206a53bc67516590f1e07783c706e10aee15f82bb04d927b60fc823293d310ec42c442d9d0a10b24f2c2a90ef92786242848905c60c3a4eec01b03ee26824eac91309c127463e6886105da21fa4e6c4171a0527261e183351c1d271600e80f29383207c60449b9857a0b0c244499d85760c3a4c4c3b106d925462308862912708cc1b6487f8d561c32427c7890d5a2ecc3718407040e0db2311c1f704650266143828503ee08da044c79f10a1018e311808900c627542fc80988edf05fc242462380c627542fc8c008af3218c04dc1ad0bcd018e03186050135127e21180a78c922112052c42110860af4244409b9bfa018c30388771801021e1df882a80cb0e34669838880c7021c2c689c10be601944f68989014e029404d895100c61a8c33a886310be1efc17887f90ff61e1c395873d17ee1d4c3a389e1138a27744028ad50dc6369c5f688410342179c1058e39010a03f44524063810e16344e085f300ca018c4f6415b88b60d5a031c63b1312029c04d89510b7a16ec42080630f0e27843fe87f90e562fdc3df849f1009018e37f80630c76308c42085bb0e6e1dba045c1fd0809021e043808990ee27a2043c9c1010e0e9c43e89d0810f27042f9858d15aa01944f689c10be621f44e880870112022c0ad863f13b218ec2c680631312026c04c81a10d2215e443f884f14fa))) (q (ReplayFast.packedGroup 6 0xcd47a743f1876222c217bc2f7106a056c1f88621198e071c329856516ba2fcc00f8c1300310fc617b883502b6194c1f84f5b838606fc046834101913d6620a840f14350fc62298b5d003a16941f84f3b94622c3c51f4f01860a3c0217bc15b0ca60bda1f8c3f10c710bde0ad845316ba00742d283f105ee20c453b86389d9f0c847b347459796292a17bc45b159e135c0ad84530a222d7417b874f0c76124c22d873d06ae162400c884108e2116c4228861186a1e2479c42f78e9e056c26b863b05ee124e5298a71060316342f885ba85ef114c0ad8b5d0b4a00741f88639100e15945f983050a220c0439482f705fa135c22d872b0c763cec103865900ea2cfc16d43f1831a06fc0b8415b8e8e056a1c2cd5d06e5056e53b8f590e8a124c41a838509ae019c5508ecf16fe24ec15083f102b6313c3548cb50e561b941038ed69eb31d14249845b08a60d5c41a8e710efe20541fc86369e8720d43178631102a0fe43c147458e8e1d12727c59f1e8618ca3a2c38509261d147ac859f106a14642e88f4914ee2dfa3a2c83508a63d6c6638b250e8a18bc609858717e601cc7274b2588a620d459280190c6e13ec40a80731ca9331e1828cc71c9d3dce27a807489271d1c2494f7190722a847b4862e9edf00542bf8b399072169c59c46a18be2008224ac4950d41255e19a84cf071d009601289569edb146434f4f2b865210241f4449b948638a452044938926167c24d8839070a3c6c0b78f2b1ed330a4264809089373da453b849a9a03340450c449b8a32126a69acd3514453cc65378f3114d53dae1d689b49ed3124c7ac847714ee3da27acc0951eb13da6249859f012e024c61486311e873d24616c5190ba118b653787c114d5124e249862d10e230b2794c23505b530b641c88508c5b0e14249845b159e20e422984d70e562a8431785a5131a252449d873d18f1124e1c28c2d0c5a124a57dc33515f5124e2298f5b08b611dc2498b250e8a2b3c317449388a618dc40588190b4a169c02080430a32124c1c747458b4a169c048462d985a144422983851e52146431681bf0e892c9600c8015164a13ea3a2c80708ee204c39e87530e8a3d0c2c487e70d393d0e5ca87df1e860e3a7b3c8730ff13d964448858985b30b41c28f649e9302fc7a44f659eca114c7954f658b4a169c0474493892a124c3534c2d901e14441808305100e1ca417b845b185a3d747b0c72b09ae20c43a98f2590c23ce47a38dd1947228a452389b1142d30b618088310126114c1c2845b08de374403880730dd630b4403881302e2337405f8aef04660dca6e8c81108a613ec00e8519159e334434f46eb80e201cc22a4385870a1bac7ac80171e4a20e46e88f609ec7088c16d4f619e4a0e1437588390b3e30a47954f25870a1bac7ac8f25002d3d660e381bf16fe18c441a8c289e4b3c9436688351ebd3c9637580930a32006c1c28c2914ee3c927abc1dd00e93c962cf8f570c6137463668f5e8dd71d1c37542a385460812375c6eb070a135c229851114ee30041a1883908b618c4317816d07f22054405801716860c141028c09040e374276dce2914c137463958f3a8dd7007c00d8edb101e205437584fb08a601c46e8862e9db70e1428c8edb0de23d6461488351ebe3c9400b4f5f860a0bf43be4f5988b63d64567863102c2005c5a182fd040a2064409862e9db7007c27d84531eb601c400d81711db53d7643e87f89eb33d647adc1c7037e18c631888110c693d6600b8b431eb20bf440982049eb3006c00b8b4302e20bf431b881904093d5e7a485d09eab21f465a4f53867e3d3c078822300e93d260c48170963b0ca458e4385870a025c04a8f490afe146423b849b8d3a126c34f4f51949e1acc5264f4988b61a147a44f4f9daa3d361d6836c9e9716345164f498a220d5c2c44f2988a63b6e22d8c2d985a2b3c31a4c2d90222b3c318438590720d0c7948c2d0b3e0fe476d86c30de20e127a3cc2b1e8b1b9463c8a250426284a76dca771db53d0e24a84910ff13b6e7948839185a0fc40b383f90b3e116c26b872b0c5e14dc2a285190e7a1a7476d82071e753d063c48e609e7f3cf46648f3f14de38a45354f3f90c23cec79c802918f2278c4d98a431b62289279eca6d1c5229a279dcc2b10c21b9479c4d8d9b1a29b279cca610f82297a794c74714ee3ca279bca6d16ae29a2794c45302b63ca279aca1114be3cce10986e49e631f044334c2b985629843598a5e870b08141c2881a9e5f2d5c5354f2d84920812795ca770c5d3ca628885889e4f10fc03a4f258d0e06e434f4e338ca632d42fc887d1c5a38cc34f4e1f80ea14fc5694781866e20e43be87a1150e357470f477f8f02203c3bf4f2380e201cc22b4af1906e2bc26fec87d1bf9389e396887e80cf20d42d280669543169c550496d90ea389c4b647c5847e1f143864f218aca1a9a78fc46f09613c7622587b710a53c6e2cf8c2d185218da770c0751daa3b8278cc7491aed3c5e2fc8f0e9e2b08a41ba4f138d7a1ce43904ce1829e338274bc6bd1d2d3c4608283ce9e1f1af439b8b749e1b0edc1c44f0b91d62782541c74315053c2608383889e0f325439240a38d7a028a782c46907fd3c0e65c86ec9e030bdc3fc4d71839e35c277fc47116860cd41d6846f172a0e3a3eec7dd0fb62e5277ec7d70fb22e5277dc7fb0fe6) (q (ReplayFast.packedGroup 6 0x3b463a985a709ae1cac4a2893b1e6624ca5b2c47f12d518a67e58819102a20e41ff81ff0c520a8c34e87e71f051b3e15484048117019441c815b066e022c36785650b9639e46ae8b6507091b3e28c86ce984b28fc3c48a428de313e41c246cf811601940ad873d0b3e174407480f1066e20e42798d5d00ea0ff4150829d12923dc44a082538cea2d5a045c0651072056c045856516ba35745ea816f0de1022e28c874f0e7a022a0f1c017054632ec17a87f881173f2427d854f00ca20e44f4815b1ed22ce419b834709ae1cac7e587531da2078c0458809102a1b3c31782010d0a3c941c983b11f8d078e6158b39040e1b940f1408b8e56135c032834702b63da441c89e916723f2427d854f1f961d4c76880710a223f2c41c8b39066e1cac0f1808b0c5e1a14129894918f22632129c01704a60a8a045cb39066e202c7b38c8b10720cdc7d68629011630927d6cfcb107218d434e83f70fce08147c18fac83c730ac4b989db14be292c507893b14c22c4c79c81e310be164c34180af0f8a310c5764ed187a23004742898b0042250449d890b123e263435583010be2163437286490b7e08447688b989f9705b4343863096db17c45264b1394c6292c2f88b1285470a8c00b427d866e10bc5b6827c9f9301940ad8f6916721bc63788337107213d46ae8bd502ce3d9a7b4c3371072157c2298d5d0de20ff45ea838502de1c9c150829d1ed13f1e7d4810a9e3709641c540658e9e0192744c59f1d123c6c6148f49812a3d227e2ca5f142229044d88a229f8713f45764fc1860228b27dfc30114753ef64228f5914322e1c5154f899eb23e2450c4fbb820e2e527dccc230e1d01963a380649f6f1a1434e412b871604ac1c94fb58bfa2a2a7d9c17f09113ebe4318faf1f193ec65a28b9507113ebe3e08faa8187030c0204fad84a62d127d5ca3308ba29027d4c1c5037a18c25fec83517f93e9e0768eea97fb15145fe4fa58082010c0094fa3866a0ebc1b64fa185a2115a7cfc8350a8a1a143174f819032202c1c98b451f02010a7cecf9d14a217cc5004f9d8be217d44fb4f9987da0fa417482949f13107c5154f819032202c129839282cb01bc0b2808f0555085e77c8216981316fc0c185ba95732eac6048ab89ec302f40204307849a0c1a7abc77b05fe1e0a788cae1189d393e5298a291746280a0b5c16b01192fae114836c909b1604614406597d620d40328f89054b21c4044406597d620d403288150b3e2d7427d845300e639c43c18ca11caa1f4c15286871e7501967c08065109a14646e9c1d918a92c9620a83ec909b2fac41a884d0f7e1f543e98017164a2c1c727484d97d61464032884d09e621f462a88571ead362636682a5189d213641a84fb08a601cc3bd877f0d9a3d8415540659f021d4c032429b906a36f429f829b0d0e2dfa14dc16102d63e6403a412787260e2c788804080cb2fac28c815b109a13cc2e88065024e1efc3f38b071e7504e651b8bad1489049e3438f9c80cb2fac41a85190e7a374c0ad884d0ba23a242a284f31c9e19d47cf8fa10536114440486cd0ef2362411a80751dae0b6c3538d3b062a049c09c80649f3f1f547288625175d0a6e6278fa1054a3e8c14d8f9f19953e8e03a82ab01ce023a7d0c0f101d201d46a989910c4a24ba744c62f1b1618da426c83509f6114c03880730c5e18dc0e08cad109a337400d8e891caa1dfc4048bcf07253e7e00a8d931ca236446d1893b1eb234427cec8350c66393c39380bf1f33354c0464dd3866a0cfc1a08dd3128a2634499893b125e103c688898a9b1301c427d85d101da03c407383cf1e492fae0ad84d70e562fac40588111032167c2d38b5d09f6114c28c873d0eaa3622612c81910160e4c1c583b1184936260388d890cea1a1c3428f989f37042c1c94f25871a0e2c02082531729362631a8d8902e12fae5f588311f121d526c5c1c11e912fae0ad872b1e4a146439e8f810cea2fac2798f9b10fa31540ee8d8b00e93e6e26b8f9697d7135c7c086870d0a30a433a84fb17d63e6c31b4f8583be31525f5c0710cea3e147cb887d06362faa7cdc813100e3e667cb887d18aa2fac253831b172a0e327cbc8631f1a38cc63c8f2e9f271f647b0c31b1eb907ae403881303d53c967c08f2510fa3cee28c869c9e4b056c7c08f250c5e3cec2294f259f021cac26b85190e7a1d4c34f8c2b1ec22b947928f8d1c661b9463c8f931a0138ce518845d147d2b962e880e9151633445728e329ec31d4c39e872b100e204c27d845300e218c466e81b507260e340f0823b07623d847c68b9f142228cc0948a229f2b28e47c9c45d148d3e4651b8a451f1f117479e4f8d946a11745214f8b842628a27c4c65d16b93e1e18d87f89f0b00540b84f7d803608ca79dc62f1c9e2b9604a8c2885ef3cec4228c1d1869056e17b8f7d0996056c2d2883915c93e0e342858895cb0cf45724f818aca194c27d4f7f866e3dfa0adcf7d09d2056a7a7c33d17ad0fe6150878282b7056c39e82f71efa13242d288390c76135c53b863907f22a3422d8f4e9efb056c3298f7c9eff0d0c11a4385866e0e127bec15b0e8e2d727a7cf3d06023d3a7bdc1c317293de651b8bfb144d3dde32c80749eeb16345294f4f9e9e293a7b3c37306da0ec407a4f4f9c522932663c19703320dca609c3af11610bde3a382f68c43) (ReplayFast.packedGroup 6 0x28fc5048d11143504ce3a3872b19923f1c559849b099604cc41c8e331a022e82265c327067a2b6417b84cb0b6228b2099c7470e5633247e38ab30936116c6158ed1181a2e7c576823b09fa0e2c1c983cf02663b22768c80b1da13f1e6158a61148628945098a4f16363d1420f82131f8316e41b04ed19da22ace5118a411566297a768c7c1173e2bb442f82ed0cea06c45b285dd100a07bc768863b0c5e149455a89db14420cb46214ed19082211460e878f13b623bc5104c0d8e8e1cac26b8065181a3b443f5863b0cea3cea7dfceff07193b2e76586eb1f453ede1d283a713dd3ebe51987c11469361e7d7822f12c2361a7d7c2d50f4a1afc1138bb10a7e39527d6ca2d175a28ea7cdc7af0cae1d527cbc0fd18853e4608280409f171ad43854aa5953a2b1c3c38aa49da7105454e87871da526460468991011e0eb47d84f3f8b3e03c479f4ed387ce21841448ed29f07105419483e69eff0e7c1d489f09bcb08fc6f24f77839e2a4a7b6c59f0ca63ed27b5c41708320f546a48cea9ed33a7c7824be988061dcc31b881917d13d96756863110321dcc20142cd88620b341fe4f05867a3c12754c4751d5112861a284a09ebf27a411789609e8f3d7c0e38e909e7f39e42ea4f358c7614943174f3385120ff2788ce710d45129634e84a50d3d3c361e18ee09daf0d144c54e91802a3642742c7d5054e313a738c6551eed35962a287d31ce133462348f0c854711ac1514cbb8ca61732656c4251bdd32a63e6870a9917331c7b34b3997aa100c17e82ac826b215c03a412f87160e4c1e78135025e1a7a24dccc90936218469a8b391c52277c4d789771b6229aa59cc9e3136625ec6d88a6e928b0b5422c45198b4a00640b68638862b1cf4032415b86022932032c0650cae1d3c39584d70e8e25140ad883500ca18ec2b284fb062a1d4c59c8813003e007428c86591bfa3e7407a8f6b19512ce641c88351671056e0328565128a1d1c27d85a5062a19642298639003a14645f9863b09ae056c0b881b50d4a328443e8b3996723e420adc0650aca25143a38bf308a60c5432c807507f2146431d815b09ae1cac3a98c8b1d3e37f4190887d1f3a12ac1d68ca989263d1c3a24c8b928a01942b287470ea62fcc22984fb0cb201d41fc801d0c76056c26b872b181a357419b83fd05923d9a606c493181a3da2640ca45083e289a606cfbf1e8e2e1c5104bfd908a124a59cc4931f822c3c7df4b1b944a2e1c5214307870a0cdc1648306928b194c03249339d3e0a843bc823506423a7c16d468d9d3e100218ac0650aca196403a868d1266222418a8af70ff1250669a885e926701942b286530e8e13ea444c6850d0e00623bbc3fd05e612aa151c31b095d078e41a81e280cb0194151801d099216946688f6c899738cc6548f948547019426485a5003a0a8c26588310c6e36f47b244cb80ca0a8c2658813100e20d433a801d02b61a1434380190a321cf41fb86870d0a21f418d8c550ff2077c64a8f9a8a23201c4098d648997056c03282a30992132c0f184eb0b4a18dc00e8cad030e36f4444867509ae1cac288873d1f2d144643e8685095e0c6c00c43f79f5e217a151c06509ce0a8a1faca1d0426282a151c065107213242d2863702ce0a8c7488858860f35741fe42a380ca1324265883903c616946de863705461cf40b383f507ee13ac18384e71ab90c1e39584d70fe21f9c0ad86751e7e1a14183801887eb056c2888839066e0ff427383f500e914463a984eb003e08d427380751dae0fd614c868500310a8e39e80650992169441c86371b7a059c0ad82a3066e139c03a8d5d07fa0a64163829b00310a8e03284c91072132c0f184eb0cea135c39587531e7d0a6e2c387f883c716946de8bfd1eae0062045cb57142501963a787530546056c032851107ea0fcc3a3873d03c6022c14d43f39072300431586ce85370a6c404881707e62ce464543f3902e20e43158c0c8537135c4a08453128218ac33a883907e61014153877712660a6c7b742a38a22019441c815b0ef21d4c151477986862c6a151c74707ea144403288390116056c26b872b05461aa440b83fd07fe32043bc816f1d0a2514799893a85471cf43a383f50a220194045815b0cea20e426b82a30c560ffc1a2893287e70fcc7884941907218dc1fb87828d9f0d0c36743f58ea61d1c045851100ca20e40f18ead054218cc0b6862f0a8a1cf40ad84d707ea0ff45b38f7f1e690fd641c8aa107ea0b5449986cd15ba32ec00b4933928a24ec4a089331ee3084c6ce4f358fd20b6a288c7530a221cf43a3808b0e5619d426b8ed19856217c6748d350dca084c703ca110f82284a288c73d00ca381c1a1874703c620e4045815b09ae1cac31786331da214643a9845302da059c14e83fd087a0b54218869f03c23cfc79a823b0a2220247b84f3f985633a47a286290dc93cd66158f3f10ba1c3479a8a229ee3206c2e8820102553da65368a7118f2298a768c8390c5e18cc2af816700e9381e39e81e300ca3dc433a8d33167225045ab894885472b84738425586861b241518255002d144614e820483c7019465f859f0e8e1464229881500ca20e40f18e7119421efc70341e382b601943a3873d0b3e13ec039808b0ea608e428c80710a22114c6158ed11f96078a314cf8b142d078e40c88150c52116443e8fb703c5)))) (q (q (ReplayFast.packedGroup 6 0x17432384d88cbb2174386870b047e13fc55940f38e8e1cac61580f30cba2984572895500ca2f862cf85f91975019639584d717c201924aaca1314ce29846158e8d12ca290c3128a3510c60cdc21d845b180e25540b3816f1ece27b616489ec9d1b293c53789e3136625ec59e886310be1f3460888ed191635265e985f10b2616340d680b50bca02146218909065e119a645c49f1d8d2b9632e8a670e8e29840798c2b19162b9269fc1f513492b96537867514261cac69f859f15c934fe4e88c1112f626cc4f18a4f11da34044bd89b313c621743858d198aee33a2680cad719d31a0c2f88a7d113a23fe3248c33108923b626f87930dc1197607987470e5623b45088a5f19d223fc535865d10c523fe4bb89af13be0d1c5d08c79183a2ecc1088557030a224447f8b9910be218c3e38ea119d611842144ce994be1cac3058ce914d6322e418865710e23aea32ec9651062116c7d583350876301c4aa816f02ce25e44f489610cba0b246454ce992ee26bc4ef8ba118f230745d982bf0aae06140308b99124a2a2455a86831d412a262b98e7a91db03cc3a3872b0f822a24476885f19d2259450487c1175a32fc5034ce99386256c6748a168997213c40c8813099533a65d08c79183a2ecc57689d11c520afc2ab818519bd23b63e08c2b19d20e94680896510be273c1a388ec9a030e545ab8d0113d60cd44274d01868e30ac476c60b15d22e7c4768aec99d31f041a3860b1c4e217c5748aed19d2259447689cf175a32fc4e548ed9c5215dc11e823f0f822c5c69f88df175a1774476880499d338a45768ae90f82389c11e823f10be0d1c68c8ce90b3e340423c8ec91a7f06c42bb823f0076021448484670bba35244024d018cea182c68089cf13d62eb42658839139534062bb8b1711be17744028d0111db23b402f82931a7d346671481b10aee2ba411e823f0f822ef468c84791d1a3b264f58335075a213a746c1b10aee08f411f803b162e02142c88909100a119c6a4c33107be308c25f8aae9a33116c01d83470c16346453e809f0142273c4f58489066a2eb43c4840713961d9441c8f329a3300ec2c8880511da34061e883d317663e52476c8f111be23b2674c7c114a6274c63c8c1d0aae2fda544c7c101e61d1c615872b0c16276c5078a8912ca33a457687c51c5215dc22d8b171c6623c460382890ed6352425f852e95131d1c50787c101e61cac544859f10be19d4572c5f90ca61a7c57285cc9717217c5a9c675163721f4589c1df15fd2a2652589ab13b625cc3e08c2b10be2bb43e28ded1c522c5c0d8890f0b2220146218a4b14ca00240578e45162604be32384e281e71d1c615872b01e620f409789e3136625ec5308a67144a284c7308213073e1e1c18a86e51512156452784dd042a290c4398b1b055e34944b08a35165710d442d4b1b873e1e6c4988937114603646d78b8b06b90856109839f0dca1374730855902822c0c3e5803308c22c6a019c39f114e24c43cd805b042a0cb40194b1b83ea1e6c4988937114e228c3a5841d09092c0e109839f0dca13740a08ab39bda1c2c386885f10c215dc0d88b171846164468c412f8e8e03cc09789651f8a32fc5194a8990621974746885901962caa099c1b5030e0782097c0f312ca1f0407987470e56217c33a812f0b3e19745a98b030fd60c542e68e8d0c0236e2097cb9f1c520bb43e0885f15da15dc01d8cc91856182c0978ae90266271c5028a1b143a2c5c6f6845d177a237c4788591100a23b647680090a5e1d8c3b5878d05cd04ce17681b10aee00ec45481331386282c4538085177a2e6446d80d90046090a099c8a905da15dc71181291cc2084c09943d985ce1daa097cc2b156503ce3a3872b025e11e407989bb13d629ac5328a6f142e18b4514885f1c4e08fc5448aec81e704bc23c874718561cac1ec85ab1636278c5308a67144a284c7308213073e1e1c3c983151e8a26f40a08a3517ee1efc2cf887d0bf2194c6e98c551eba32d42e781dd03be0c6c7b780f2981b194c65a4bf790be1c2c4308b17096e243c2704b1b98562c6c2d58c2b0c161f046068f4517422ba460e8bb3156a155c15f818517ee2434489891d00c201ec73d4c0d8f82276c4d58a0f1442217c57687c5151338a42bb81b102520b821eccc2b07b2278c4d9897b14c228945098a4f073e398410987950f263d1426e859306560cb414b8a8887b330ac1ec8b1b9422288c7a08a5e87b330ac3e08b1b10722acc3c48f45174230745d9876507ea34041ec85b115b12c6e3e08c2b15661e247a28ba1183a2ecc1fa84070eca16c41448805064e0d3c1ec8a1908d20ff2559c7c112e6276c5078a211496164c2c685f110be0cb456a8683173e2bb427f8c228937084c5d0412f8e8e30ac395860b093604bc4f58a6b14ca29bc7ca8a47142e3cbc3168a29173e2bb431483d108be22a4730857702672c5c372878b11be23c425b82e70a5e2aba097c72b0e8e126c664812f13c626cc4bd8a6114ce290c5128a13163627442308d2b1d36107c1098361030622746bc8a7c825f04cc39587470936116c55987c1173e2bb442f823b09fa19d46068813100e20e417b863b025d303633a81368997307479a8ab4826f167c38185f90ca632d434f87eb036a061c18a81e10a3a04dc2e741338e561d1c6648fc715661f040998bad1eb2) (q (ReplayFast.packedGroup 6 0xcf403284071aba210c4228a231872084c7e086e480bf03cc05d805e854b00546c9421580ca3b34793405f80661d1c079805f149629945078141042a28fc43e81411356276c4b9885f167a218c3df87cd092619640ee8c550bde16346a487050bc908564d589db0eae0e94312885f14621f2c3e6849f10c6116c230833d14fa229c47a88c700ca101c6ae8843108a28843238799041e26e41b080d703a1019641a860e80bf00cc0328a1714161aac395805f1386264c4ad885f0f961f3432e405f9416270c4c9895b0be2163456a844f13a2017c43141018c9237e2032c6ab006603cc0a08065072a0e941cf83a90c560854343868502020a944e74215828208545ec89c68c5728ec50e89f71a1221f476a81df18aa12cc1908e7082030404152c87d10be218c3df845b092619640ee8c550962181418d89428203267c5d785f10b1a2b5416e8bd1100a218c0d68100842b0504355872b0e8a2fdc42f82150f7e2acc51d4215967a218c5e9858d035a2014080c75f016a22ec080406581e61d1c0a086ab006620d43958ae90e8a0a9410a806510be2cf443187110f7e294c51d8159182221f4249817519d628b40b38f6889272a1c09a4215813a02844e982710be2163456f40658c4a2fdc355874515d220d40328a53145a05646088d7910be218c3df845b08c229f419e889d02ea2a1c03a82a11b2a18ac3bf406588f21aac3a28ae90eae218c10a8c1100c90a963a380f3028200cc15284930e4e28ec5708ab28e4f1cac388cbf70d561d145748b3d0cbb3524431460f87fe0ff40b38954854b0504395865d0549124e395862517ee1aac3a28ae9028220d42498a53145a0564608885f167a218c3df845b08c229f419e889d02ea2a1c03a8d531b2a0a840b78a8d0041124e23c872b0d561d1457481410eae124c60880651a7d124e3958141042b11e45fb86ab0e8a2ba43ab8b3d10c6017c032c727042a28a202fc159191500ce07980bb00be03cc0198a1100ca29aa177cd5f10c20b8c176826c80cb19d40ad8a41074a01920adc14110fa2acc3df87e90fa61f544308bc908b607642578ea50d4505063d083150e210196395844f149a127c4bb89af13be1a0434185f10b1a019444e8ce91192245c185845f090e21840e882ef04e2046c08985bf19ae3b8a032ca4d09be191c0ad403380be03cc0198a171416270c35586750e56019438881410e5627440ac89c31326256c2278ae48283282443e8ab3150a1efc157860f10c100ce3a3805f0d5619d4079872b00ca00cc3888bd902822fdc6038a470e4e0e942494c0790fa3b5455987e90fa61f546658bfd83b2226a5fbc23f0f9a21fa393c83508b63e5419b8d5d07fa1de41ff82a104661c9c1b944938d561d145748d3f0d02294c24986830be238fc549449394a6137c2498b038ab61b820a0c72b160605025ecc65d074a0ea44e78b1b137d19763958d61040e0cd432e8621139d1976050809f0cba121a581c1590e56274460886ab0e8a2ba4572c60f1a012ace43e8a850f46215a542c07503ba3c424aac2a100e91c463d0853f0caa15aa32ec0a1013e116c41a845d0912272c20383fd0ef20ffc150816f1ce2019c48f414182b227446088ae90d5619d40a0865d074a0ea451d89f71a1237f232ec8610f7e2b5c4e987450d0629f444e8175150e098451d887d10ae39c432e426188461dbc422414193a61aac3a28ae910ba06c443f8ded0e1615dc58b8085121e13fc62185dd121213844028d9d066209840a0846682b31e4c74c8e7c8283274c6088ae919be13842118d9d17fa097c7d940338e561aac3a28ae90eae0a940ac8a2914a618a41cf8b031cc2050437287cb0ab21374341803282b31cac35587450e2205623a2c03d00761c3a388cc110c1e2b5c35588ed13a22ba4674460f8d5623b44e88ae910ba21fc385803b1a310a964e3839f1c45056639589d115d21aac33a8835143a268c1fa89d3073e39844de8e9b0dca1e1c5168bf70f7e21746d88a3b10fa3d7442b83091ce23c441368ead1542077c253823b17b1017e3a380f314be283c02f80bb906a195c152405f94ca02ec0ac86a90c1e1adc35a87ff0d0635e402f460f906a0b743e6886108b6118c22f8a31147e0cdc2178a8516160eb40b68a871aca3ec202fca4b1356276c4b986750ebe22842f8860f1222221c466805b00be138c2df80cf13f607443028dfd147e0e9405241598cea05641d283a9147e2c6c4fd41598e5625cc4ed89ab1496056443087cd15ae19d430782af1ce203e451f887d1e223cec0ee8a870cbb01d429f856a81f30c3407c460f949626ac4ed89730be233a4323874509b31564420415990ba06c46f6870d0e1608fc58b890f0b2217c462184ff100a02bc5dd812f825e16fa05dca6514961cac51084d90e56029c35b86b510021ffc354839f1356276c4b986750c16197442e8129036235e4307823f05c63794388826d041e178c05d88951732011c3238bdc817722fc54781590175029e21380a68cbb0e7c4d589db12e620d46d888611da628fc3df8a3110fa0cf42348a9105423c440ee8e1e8c1f1adc35a8801025206c4042875f1212221c307846689b3292c1cf89ab13b625cc3ab860b0cba218456b87cd0d0617c42c685930ebe2c44195832d124a1364443805f084a083c13b8fc1108913662f8868319d2) (ReplayFast.packedGroup 6 0x2a9a753c87d06361e743ea87f4920f21dc3a78906879b0f343048ea699670c741158cb29daf18146444ed38b1a3362768c0d90b79312e2218c4a9d77163c76e41e38a8e078a5dcc82117711eb641787ac961710e45854b7790e23c7454a8eba92db21d44b68b7712d131f60508c7c98a331246284d65875a35923bbc46b0eed2ce619b8b38989701bc6254aa18e5a274234ac6951541361e41a8d8697ef1cbc5fb4519907214624c8c09113210c1e03983069d13172c7444e1f906a387a3e2c6b30f893ab641b8eac9c7b20d471e4ecf90fa1fca0f1c6cb03c50fe641b83f89d9b208478d416582ce0592764c7b71d9d2c961948b24811320bc0444bb98d922ee2710c6bd1c4136be1cf8dae96170cd45854af18d9a2bc2546c8731519304e3618c128a2311bc2884ec790623e6a544c55115111de641b87788d9f20dc3674afb875a2bea051c82101453b0e19c8ee88a87025c2a149e9906627a273dc5511cf5212e35e884a9c2b21d470a4e39866e38e249ac4c91269018e16c806299670f2c6594ea5813e02842444d678f4a359a74cc7af10a1348e3ce8d229d1b02b47cc4e859856201273cc22d1f4522062cc88809a97089c6a546078aca1bd2043c81f0c0e021a731c2cf0ff939467ab87410f05364e3fe87fb0f461f7a6c8c2d500e9062605f818901e936263978ba0954f0c9c4018aa706dd34fe69f8a02971f0ce45c74d6f9ec226d26a4c2cf05a20dca31ac83500e201cc29f86551a9218d2680c0151a01359619a8eff1e49357e3e08a4e9aa70b3c16a84ae98271eec11286fa959708b460942df831601d20cfc483090a0b7c0cf8aca9607155c5814d4d94421aac5114d499ce238f4317495383b61a7a22ac9530596115269fca5317ba28a2691c6bf1ac9346e6d184151ca134661cf89bc9a1317c45294d01802e006449d4ce98f1a269266bc1dd0d4532ee406836e96832e5c5a045718d562b0c2b886e0996f28641d089f29917218c122cad70489309e3558c26985b08a43104c27840e1b8a603c63b1f690d4e1a986e497fb292c2fb89fa97d30184496864e97c316942d38ec297b30aa41024bd18d9a08125e3c39b13e12e26613885095d30ed4234838895cb02c406e42799a3e09e4547415b8f42056a56fc34308052b7622d88689567071c6a642fd85fa0ffa550c31b0faa35ba31ac62f178e18d2546c7b7088e216a542ce9f08d612ba4c5cd231009259600d80f480671d4c019496188120e6c241493382fe278245dc7950dc6222615f88428fdb346c50c47e1867a11a4388ce9f00c919761a985be80bf1e8c02f462b886e08a419b836c899734ac5cc43f390fa1f0a14fc3cb1cc5056e29f8c008177065c03a406788b6101202fc437063e0a8411482da8067017c03387b712c21e7c3f58033196e222202fc03307e600cc05d874700ce1f843f687eb0f0e298c5348a870f42017c51b8625148a285453481dd0c56110c44d405f82ea285433a805f14e2294433a8a3713ce25fc5598a451822056c14f40bb80660fcc01980670fd61e1c50a874714c629a43d18a870f4202ec32e862a81771d1c5348a63142a02ec0b3872b1ce2132c3888a27117629c2265c839066e35745f440bb8cea059c41c8e711e2206447b240678066019c05d84cb111328dc7c789651489132e65f8066817702ec033c03300ce0fce79b874714c629c45368789142a29a439583f3148a132c315cbed144d132e33a8a6914da1f041d684ca87e729b453487c1175a28dc3a3872b07a20fca249c0d5023d0fce5348a6314da1f045388c110d56279c4db86810d063cf422f8a7d11be0fcc6f6829287e71e243b240678926019a0a0c6cd06862b72033c0670e8e00cc534862b1266289c50a8863028204a451b414182823a7c42f88630f7e116c7ae8ab307e6019418d88891dad24ce3a38033142a298c5138a7114d21cac45dca451c0a30445288a710d56279c4db897f11da2cf43f4462b8cea289c41a8a1514c6050445d887d15662a143df87d30c5628dc09488608c5718ac49948bb94a2289c53886ab13ce26dc4bf872b148a381434088ed18221fa66d8872788be322a033c31517c2019a307c7cb0a021c2a033c0330e8e298c534860f00cd18ae235846d1d21183e43e860f0d0e1a1474887d51f0d183e0a08ed510fa2a1455983210fa61f545fe8e9080cf2854522860f00ce189451b44a188ea11cc7484067906a05046ae85cf00ce1a1c3428e911e8e0a9c36686cb0942262a307c14114e2294433a8c1113ce25fc0338a37053e19240adc647113a11744f389b715ae21843e6815a853f2c3c51b4067906a35742e78337053e2a840338f431316151436682a91d0a100c0b68d90853f20d473882a1151a1284201898b0c4e3002079c29f1ec500ce07980330c1e1e8c3f58a871cf218aa388c83502ce10cc782465d9cf2167c79f80f1185918ae2fc86a7031e38b2307c4930065173e19b8d5d00c9124e18a8be0836b1e8429f84f30cb615aa0adc68314f904de04f80a1090d017e2cf88350bf2194c3818cb50d3e3e7c03387eb0fce21f40c381b5062a04dc0f08d890b9e038c022403381e61d1c019805f1422297c05d814114d629343958493148221f40ad87870fda1f8443188431ade2e220adc87d02b61a1c342885f17921efc7c34493874a1894519886308b6))) (q (ReplayFast.packedGroup 6 0xd5c3914c0d8ea6148211bc01700320054022803f168a416411b8fa50e861c8c49487bf10be19d4191887d034a30343fe856709f508de01f832310fa1d4c14282811b260f0411b50598e9a0c8c82c4fa5802e006400a8b2108b63e9282cc019002e005401f8b45076a0a1282bcb910725415659089d89943005c00c8015008a00fc55bc603156d31e633380888d43005400b80190bde1a84022803f156f1d3c2904a8b8cce1742350ce91002e006400a86a10bde415482b8e91006617bc00b8019002a011401f851d151617d44a14a8b926a135c4ec8bc920b22adc545881510221a2400c8017002a1d1c49d8cb5204232846658c7912912ade26b85ef002e006400a803f172a18ec33385cb0ea6332c0a182a503be2ebc2ca8747127621143558407083e20146d18d9d064e2ada545c4d70bde006400b80151516368c3a3875312763dc415250598e56415e2f7801700320054022803f0a41415600b8019002a011401f873d0a41414e3a385f91cdd385e00c833d002a005c35f89d9106e2e545a28b2110be116c3df83890726385c3ce877b126a15246e686fb00e21d240b9823106ca0ffa70bc80710121ea470b5051997e24ba200c5970d7220121fdc40110260fea827c6650d3d3d6e19a8d7689930134291437786f20ddc22d8b9b08120ca410383e706b60a240658f5b0d9208120f0cbe7012a331434e86a50326078218ac06303321b2c37d86f70aca132418a80750ce60b2c4178782a077168427885d500c61bea81cc73317410d462c78eb9108216ec16181810ab22e6444880611172244c49c904f01b60d4481c903b1009413e00480af177e138a81cc5bb0ab2356c81c8a8e9d7700240568ebb0b3a41362b98530881b17ec716440b881a102a825c2570e41412673f8b94817b26d405e89a0a08f28c451c8bb31469411652a8a5d0f122962631c58d18c5410e523863f14752d2e7e48b4aa083141c64b4cd39b2a334c1ff4b7f90722dfa14ec34305392fae5f58074a07f08bc03a503d9066214c428843d152940ee72986b90f3140e6678832b0f3240de35d8804a06b13cc2eb502f9f1e152a7bbc483090a0c2c7bb431d850a0a0c18e82369e871af42ed80a3156311c45584c898a0e13ac28f41058c0a0412579c48d160104160828af2985b30b403a41058ea6041218bc5050a39041608386050796012c6448317172a1414082902e862f0f2c02583171e8540ce284851ea063025c0498317050a2d0c2544f159daa3c5403a502f808240b610f8249050540ae409880f189a094465c502987420cb4066835ca04f2e8410688a90d5a30745d98b03069e109c402889f0b36365a5e2c6bd178940961038e510d521b92811c5870d4939565178a9d143d2df635f8b7d0df608bc1138e550ac201d2810c87119692d0643a86571681407e1498768a03b17c451d4b318f462cc43fa501b85a60b642575019845e1bda577cb95168a2bba80bc647113940563c78791113d252600c8015002e2522809ca09075227d27f8c1d1090d33de00a8d0319ee00547f8854aa0231ecc3fb500f8d7a1cd438f500d82ae079c1f6500b82ae0fb2804c6c913690b2616482ac9fcf0cd47f3500784a23c4a7f3c1071fcd3af601e80391d79401601e80391dc5102e205889c95df368c57782a4917b00e445e5003895612c474f8ed505b2064422b5001949e292c5d98a529fff282c7fec4091a213fee3568cd89fb71d0c7ed47ef86121222179c7ef05e61df2127c24f00960a027fcc3bb00963d12711c9c71c46270a7fbc04b17cd3fd65328d9d142d39ce0318e729fe729945a68a6a9d831d347604f638e6e1af47b1471387961c4a7f8c0710a7602340b84ced844e33b27f7c2890ecd3fb653786ad14c93fae28384d49fd31d0c13f4fe787620e32718c5fd1c613f9636182250ded3f8e18f828705ae1fda7d0c4ad1f4212c27f0ca651452398450b4dd185ee37445324fdf94da298c3c48a709fbb141c28d4fdb849e1c8a7ecc337070a10dc16484029faf136c1c94dd59baa02322b7c56f0c7630727e2cfc514653f567c784cd1f3526864d089b49fa709643914f25812602341a28f2496f72dec00b4fd1858e0ab27e7c7871a853f362c185870e3d3c9679284049f930be417a872085f70bec17f87209f8f0a843d1877c802321ec0084fc18e3a1fda14ec29d08053ec67cd8b4315621c82021c043008a1c927cfc5810afa2ee2783cf0715713e6e3928c950e3d3e3e2c0857d0e3d1c463888ead80e619547564f8b8d661d92635cc6b152d3e1e19282c705a20ff27b7c2d7046d2a1640588391a6218ca189c31315093da635f82a116fa1e0a7b3ce711d593d963a584849ec71be416b86f49ebf084c4c54f5981ae0d7a6afcd5f14993d5e4bd89b313c62a4a7a3c9731356276c5494f4586323d0e126828485fb0bf42014f3f8ffa1fcc17c83249e7b1e2451245af8b5e0d6a681c6391a0618ca3c0c47308ea2d141c7415b866e20e436682a91e7a1e043e9801702da100c0ad8d5c9e7b1f5415387809e6f01bc117895898af1ec462b4f35866e35746b5836f045e03ac03a4f3390721afc3d28f5f1e5f1bec18a86f69e4f117c7144f259b2a0ab278ec4ff1f153c6e27f84e09e2335ec2814ee990c6217c76ec45b0f7e05021dfc3bf006318240184dcd8d7e3732553c805167e) (q (ReplayFast.packedGroup 6 0xfe5d68861125e116c19e88210725008600c8017002a04545d78021007e41444c6403f822a2ebc010845f08c2006400b8015123e00d422e80650d0229f447888df19423a4457782a50e6200fc6428f1d1bda05944a486b30dba0a4c15b83b882cb32847488019002a005c010845b172a04545d7845d125e242c01a8aef054a1cc401f8ded1e3a117c230891f00ca1a0453e88830b3223d433a8c8512523e043ab8f671d5a0abc2e78da3170e2a0408e855b199a1e62032c85f007f006400a8017004204545d7845d125e117c2308ca11d221a8448f80350f961f0442e8a7d129223c401f89d91c2e319c2ca893b0d56201405a905120b60564665403f968a006400a80170042116c5ca8115175e1174497833d072620243e089490f7e201c7e38a9115de3e1c1c48f81194200fc70f807102ca173c10a806519a634c45428637079e06443b98e1d0285008600c8015002e328437f8045007e21840b88b21125200cc0da87050b26416401041b58dfe328400a801700323a44431886115ae05c4590892900661f3448f80350d0629f4022803f121641645f380210c0a164c77189430d6e1ad407e888282e3005c00c8015036a00846508e9115de0a9408a886102e21c2440188010f9a1efc56b88631c521bfc022891f007e242c01a8b210d063b8c4948a7d016a00cc4788c230a3e3bec26b88710602131466586470a6506d66508019002a005c37f8045007e06d20b8cca10032005400b86ff008a00fc0b88021036b2c842ee417199423a444008aef054a1cc408a8baf074a1a843878019002a005c43087cd15ae218c71489490dfe011448f803f121600d471f8b2109fe1a0c494811d14fa00cc41a8da30a3e2ddc26b8ccb060203e480b412f864e0e4a08ac12f002e006400a811500d62632097c019002a005c097892f19423a4457782a50e6225243e087c510be06d4714412f99423a4457782a50e62005400c8017022a26343698da3073e0ca40978949025238a2097c87516c63854010893b0d563d7a08ac47915de328437f8019002e00540b88021022a322c19a89911aca0eb422d88091016201c43088631c521efc33a8949164224a443e80330c6a2cc478682ab13421e746274115822a218471487bf129220dc4318675172a00645a2801508d230647c088091f8e3d9c82a4115802e006400a817100421a846508e9115de0a9423c891f12162e545a2845b025e217c3e6899119a2368c4a18f7f01ae36bc5e9858d022a3e5c6eb412f90ba04bc0dac1b107a211e400c8017002a247c01a846712121a04042412f8d4232847488aef054a1cc46f6845b036a244400b8019002a05c40108479121600d45fb823f0e1a1ffc35a8991110e368c068812f1ab506d600b8019002a05c40108ca11d222bbc152873108f2247c4858b95168a06d46d1839f014e322c1e887031a36217c0d88d99047e0b8c386826d0ffe33441078943113e191c4714d99920a119a68dcca11d22005c00c801502e20084381891f006a1f2c3e6885d0ebe06b45e94c8b99423a446d180a715de0a941cf8019002e005448f8035125e346c0948eab191621820dac479002e006400a891f006a06d43f0c019002e005422d89908e07006400b8015123e00d40dac86110c62b5c3e686830ebd05c60da86a119423a4457782a50e6211e400c8017002a247c4858035172a2d143f08fa51af205c42348cd11322250c6d181a1023a201435590531a010476400832b065a221c611811d0ebd05c600c8015002e3e94403880d0b5624bc0b88da3065236620b8c4790032005c00a83ad1322330422d817110c62c8433a87031251366600c8015002e24bc6508e9115de0a9448f890b1b46346c1cf8d989f4b006400a8017036a16ac6508e9115de0a9448f890b172a2d146b28da3073e3e944008c19125e346c6ccc1291d56366260cc46918313e964028cd9064e24bc23483928fc306d400c8015002e328437f86a1008a00fc27f85e50cf21776494803320b106d62cc85970bba218c22d8ca115de0a947d2894908f2006400b80151322368c2ca8129125224bc0da87e08bbb32847488aef054a1cc400c8017002a247c48586830ffe35e42ee8fb8a0b317e42904fa595de0a946508e910e622d5c2ee8aec9b971e9435f8dca9db318742aa884095df08dc5d7825d0d42006400b8015123e242c01a8b95168a3b646658fa515de116c22e846108be24bc19e838907260e541dd83af1042250c6d18bc9170e107c5408d79130a156c4538a7d11ce23c482d892700b64162493c9270ab62e6432582c11245416e2ca8679197a179425f853095df006400b8015006a242c48f8ca11d2208dc5d78ed919964174431867520b611dc5779054a0bb0e6c6d84aef9f4a252412e8da315de017c4058f66a0b73b646658237175e006400b8015123e242c01a8b95168a0e241ca83af1b62368a7d2d05b1c523e945e4505b9db2332c11b8baf04ba006400b8015123e242c01a8b95168a116c22e846108be24bc19e838907260e541dd83af1042250c6d18bc9083e2a046bc878f0f22229c5cc88e720b3073c4f04ed9846e2ebc00c8017002a41441ab8ed8a0a311748284ed999423a4411b8baf1f4a2f247148949105e1e7c5bb8da30736415443886570066216c3fa84071db13e9600b8019002a01145a2873f1b27) (ReplayFast.packedGroup 6 0x6c0b9410b8036042a70bc9f713f23ae45014e018bee380223ec0ed0cd211f270ac0ed0cd217f423e4a79809629e20c3c191030e26326edcdb51439371e113820496a32d4464f808c9b8320d44108dc71b820232577ce71106a2bba6e5cd4b01ca0dba6decf891085368e2c685f115a9249e323841f0fd2229c4dc88c7124e07421a2c3430689367e2758fdc999b077c6664d99802a1f6c57c4d778ffe21042d886e0832715a425684ab03260b4c03a42019012205c1c782011b6d0fc607783f09ae705445494d6581f6319a6abc07f01021f3a69bc1c71f6134c629987229a3709443914c9d82be10125c4c52b1d1d03d67be80f495170e341c58c9d0036096a4ccc699189521ae3358968826304c41c448259332199c5c48a8a903f21ac40f88249a0b025404987de9a03281c1948a0494eb28f422e8a2e8193032404649038a6629d400a41099ae62882020c109008101160228850852715cc14988e51206021433f8a8899ef077c43e84b298af1d1c62b4cf38f823212671ca130f12283a66bc4f10df506362b480630319328650283a119920e5443e8ca0999b181434f4ca193de077c60e8c8b194217f472b8321096612c40318471002a0a6c3524ca193de077c6458c4b1942282a625cc4b152932864f781df1916328425684b308b60c847388b21141932864f78c8b00c6328422d848b06ae3d72650c407142e27bc0ef84b105a239c475c8a0c991718147c24c4b888e376a60ec31b1e3d30360ef8873078611143e184b318960c844bc8a9517812fae0ef86050d4d2f5e35b880503de1c3a5e1c66717852f263628bd6978311145d5c87510b51eae3d58baa96fb13bc03a47ad859e0c9219dc3390676023200bc8711e7d003e00b882f0f4a1eb41f1800f03322df2072c0e5011921ee0c4836e878b21ec1e24baf8d7e1e746794bab905e1afc3d283e310a2066403a82d519e51eae41787ab10a22aac2b28dca868b0d140464b958b06071400a437786520e546ab837696ff094439f8c4d1dbe070c65c8efd0d92094439f8e7f002a0c647f48f6f0fed2dc61dd8f0896c3229c5a4c8e713c12d163f386a703761a7257ec7d30faa0052577ce3d1b792b8e131835d00460d84196841d1c6d2b7e0dc81b707252ae640e8ce295370cdc2014a858efa16043c14923883e248a4ecc8151aba0d9c2e885650ba511de41b84731d610b3604a809708ed06361ff82cd031a01d2073c0e7011926b621a8a9a9343194c5bf49918d7a2d6437b85671a6d263641b82a915bd25263e6846310c1250e43e8cd69277313c721877e925f1ad468249298b461684046881509ee3b0248fc50709d2146a3f0c7370fc1242e72b8eee921306dc34f47e19f3a17bc3f08f0e91fb1bdc37a822f09f201d23f1c0f10cd217423f0c5a30b4202341138d9e84670b5c119408f8e72023a3ddc81917811dce62489728e2320341b645a788da00522d2c5a70b4a0232047c6bd1aed010e02180910ace15a438883c1011e1c4e125821f0e7e0c8c13f471181d2168c2ea408f808602442b38563011d1c0e4108eff1ded023e04686c70b423faa046c08d011d02461e08cc11daa2faa021c817101a0ce419d8743008613a43a1880d06760ce440b804310321c0c04887430646203419d8339102e010c40c83c11daa141c7f5871f1faa1f8c3884091902625d2047c091011e0052388c4b30372400a381c5631fd51b4e3d087f28d433a7c23684ae8c6b077c30287128bbb2084128873f087d14ce3ec87d7002913162848cb0892b29f4588889d127e05643e7443f8d8a2d8221dc8110b9a1744279842981e201d21d9ca410e622822178c60500963032155c7af09a50a965a58efa84fb0834003802306b20604571421590be0bc4431411987962bf208ac74d169d0196419903d0f7219b421f8854808b159408c403f905e21543368b70806b159c2e6402187660dba00cc9ed06d9005e19b843b1066214c42a83e30f721eec0c68cc7044e2ce200ac0211792005c00c8015008a2e545a2803f19423a440328ccb00422f2457782a5006a04544a481b51a0220840108bc90d7a005c00c8015008a1cd478341b58e66126a0b2c6470f1e210208ac115175e2e545a28c1902ca217c33a886108b604545d78019002e0054405880d190a1c444944035822a2ebc0108bc9002e006400a8da31c72085443088630f7e19d45908929006a25240da8b49175506d641c842f1012202c7b38ead036a01bc4d685cf0efa100c31382d7163e09f42fc8494806b0194665821510c600845e488610f7e1a0c00b8019002a01145a287230e5604541e88aef054a247c01a8ea111fa1cd449d8bb3183a2e840c28211085108563f08da2836b0a847b3411599422bbc1528019002e0054497811508b604a44c88da2822b006400a801700422f24022886110c61efc33a8679125204544108ab8822b00845e48019002e203c40a86c519ed019608a8baf00ca01ac4a4417186ba0d640c082c31d0d01960328aef054a328400a8019002e04545d786d31b462184094892f106610d40b8896d1a0105c657782a519423a4400a8019002e1b4c6d186ad1cc21e1c74e4065802a006400b8021179201145a2806482cb1efc00a8019002e00845e48045168a177a08ac015168a005c00c8b9500422f24022803f807e01963df873d0e45)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120c18585a888a7116c1bc8d92837720f439e8bb701d20ef4410838d08b6071c0df8b21208a16944308d030f7e203c658413d8e7a2edc0748377027a03841d889b4827b0ef409e873d176e03a41bb882103760e341c983b704b2005430281d70a4204ec7c4883d1ba218ec34f8687038241140648eb901ee3e120ddcf8108a504f60748821027a1e041c6413d8e7a2edc074882103760e4c12c801502d2168c40880c9027a04ec29041bb86f211d4698410f81d20ef441e83770062338c39e88210f0e043c4e08fdf03760ec41db8b1908a626541c982590e3a00543fb8325058e0b4438d816907f51c6e612841f0e361e24483cd1114691c6e61289ab12e6276c7198db088a7181439e878719e611d40eb81c70d3e18ec7de41bb81d218141de873d10420e341c78f8104ae1c6c5a18d3703ae11d434f81450c7603847de410f86ee01347be80e90f0e20f408784531fbe241c30188771d6a005470181bb1e4213ea229c67509fa0ef441e88210bea218c2f2845b0b2a0e4c82282590d0e0052087c377009a3df427e80e9077a20f4018873d10421e1c2298fdf17521fcc3fb887d061230940878f850bf22fcc22d8995071a0e4c1e78259011a35241924bf39642121c82281cb0ca61a7a087c5f50b1a17a471a8e9d01fe1a0426c85a908be121c241810f107e16f25d4c3bd10421efc38e905688a7180c43b8eb517e50ef641e83770e7a20843c383bd09fa14242838ba91efa01342298fdf120e180c43b8eb5172a2fce7018b5d0d39114e07d85f50bd217ac33a8452975320840838b7b1f21114e39e883d0b1a16547c290450bf2194c34f81b716f63d8471643bd86ee1cf44108bb7077a041c020804d192e1efc41e873d156e41640d28fdf1f0a114c26b8301190a18ec7d49044877b1cf45db837710421e1c2998cb10e46325c12c8f91009a339428f87f710fa0c94039905917e50dde1bb883d0f7e1e1c709819d1aca0ed461283bd1fbe0ebc58c83bb1efa17d45c3855b10c2217c22d845f0d023ab42d480fb17510dde41e87871c2635941da8c25075e2c6420f83bd1fbe05cc12888211cd61aa436486c700820e4c23a8377208d384e1288e7f0e7a00542998ee49acb094473f81730e7a313476f81c319e700542998e129997297c3c48a66954f0c8472b487990fa14cc3f945a98b5229843ca8f568b531e443c48f4680630e5443c803119e60cd45538821186e14cc2d48b011d9a0e2c00a82571f221b1c26245a9954e21e40188cf3066a208461b85330f0e16a46724c0789161fe22d4c03119e62a9c4108879066a30dc2998787093216a2553cccb1faa3e5c7ef8c2b19e60d1c018847910f22a9c7c28b65200a16346d18579180e20fc61983011f4a156453089db14be3ce47408f6b1c51301e7d88844954f332c7ea8f971fbe0e5443c803119e62a9c19a83f11c1e101c2208c070c46167c1c78d6520893f561ca88790062332c6798f971fbe0cd42f785f11f0a383c0778fbf88823b542798fb99cae175a553c33510162a9c7078407180f301c4224aa798563e142f8858d154e3ec631d8c8a9f4b1e243ca89e31526299a2bcc6830af13e5e01883cd10f133ce66588790062338c6798b189f0b293c3c48a4a999700c443c8a17199628a4679c39f079a3f7a665c03110fa0e5443c8031079a3f7c5378cf31f0a041c66581df18393e167c08cd51e7a20845358d5507113e06237847100293cf619a8fbe99e721e401883cd19e6161c5894cf394de1e1c67287f3006629ac6799044806321e41ca8f3d142e00c45234f3d90f20e546718f3d006228fa79ecce310f20e543c48a4300630e940188fde90f321e46718f7d0746309443c8f7d19c60ea470dce1b1fbd2c6679e8a2090f3285c50183a91fbe0e7451483a3148e21e458c4f7d93fe1e244fd4f7790fa3b5425684ab03ba3dbe190807499cf20246734bb585de2ed263cc87118f13d9e65c838a9ebf1ce40194f43876e33da4a8c67f12a13c960ef887d02313c7e20f8eb896bf0c8480d87fc8daf1b5c5af4e3b9c8a16ec6ad8e3a9e1b2e1c51c4b7592522dd26e0c6c51b813c263df8c849e0f07342434eff8386042a75ac5fb1d69328e651808c9dfb07dc1184efb81f617b26a5cf5b1596352c777c6c101193b06106898b19e13aee0ef83b709613ac65818cce9d5b09444108173072515ee2bd82e5114d3aae2c786190c2e3aec0aa80810a6108de191875318be1ff43cf87af0f6e25e44be894303ba161c55984af060a08da74ec6491d2303542de44d98c8e13641804e8f893e05945cc87271d4221825a4c17f16912a4e0ac8aa11525311e2308c469d0f117c4304e718e723d0c376435186a23ada71ec32d01a20d724c5c7ff1006262a71cc4e90b99387e36386c91ec1371e06580e11f3a3ada6bec04102ba03226b7c5fd0ba235f40714d5187463dda122cd510489049e07481269507208c0944923867635ba17cc39912450bce17c82f28b4705a479245a18672371a23bc66720410d0619e847682e72a0c07440f78b4205ca074c33f01ed0236074808c82c7058c046415d82ba02320b4c1690119037e06f808c81c7038c04640e181c202320b7c16f0119031e063808c8183030404641738b46023205fc0bf011903de1a0808c818b031404640a98152023200ec01d02e5006e00d80f69c3b) (ReplayFast.packedGroup 6 0x277c4ed81e301d239c26dcc4b50d5e1ad407489db1ce2277a6c0c6d51c8d2b2631f8a9d104601e403b804f082a0ca41cf812906b63e0c58e80d10b66055c40288c5159207ca436c4f70bf2174c2eb88150c7621b437d4cf9873a1054194835b0196378c4c289bd0bfe33e46c088c9134626ac03e8039073a048c27b81d30bf212f66dc8b86897712ec25e4b6390ea2d8a6f9c31b10fa077c67b84b100c63c026f3c3b10311374639f80329b8f0cd47a64915857e085c5cc8069122a03f478885e89b7318ec2eb4d938e6e00ca6b6c6b11985346e448889f118a221c25c8df69a0720847668fbb071933ce07185d295d73e045754ce3803e1b345b04ba98f1e2ea266bc2d5032a01d21e2c81d0789334e27a8522926b1afc4178d670f4a394437a893509ea13ac04b874116c132ae41b8345103530963388c13864a01cc49d4ba3844a01d2301c0ef0c0521b63c38846801f21b400749d9866e1b344ec808d06e52d863be87830b0215225a4c3fd08ea2c66239801494ff025c049868881ff03fc07e8a7e957b243c2714aa38f7e41024d0c6c70d9202324b8cb1509b63c12442c4fd18e121de3e8877c909b1374372482d905a0bf431986370afe0052416c16d154520a62128df31a8d1ee640c85cc8f57117c694474f92a2229c75088848cf736e466946038c0608bc4b885d306de13c419d460386e2180c1ba45cf81ba001c746415b9072167c2e7815b0a7e1e8432d863703c605ba338c2fb1b4e1fda010c3350041180e40b903b067516a655e844b0b5117ee3618eee8b5319c455e87b9045e16a41b9881719ae0cea2d4cabd045e19c43dc85cb0df6304c77745198d92206a1f2c645113d0f661828f7a877f076400a43778c7e2c3a007c00f0f5509ee4fc80d71491078643b85fb1059043e41e81bb1fbe043c1df8f7c821f20f40dd8fdf10ee130c41e81bb1fbe043c08687870e9e180c3fe882d04f607821a8c5950cf603fc2f342c78c7e0d420ddc4c3184a208c28c810f185620f40dd872b00661d4c307904519c6254469e8ba28377130c6128519021e30ac3c3883d0376338c0188e83058e183c5d184610e96218424387bf10510b1e08781bb1d0620f401884c3184a146461587870846127c4228f850c7619140bf85f9208a167c1bb845d058e20e424483090fee1efc42f870b0cea13f4317884d0a3506ee2618c2503760e9c6798f7c86ef130c6128519107a38a41308ec519e600c20ddc519098630943b8810f18560f940dd83770e5a29844ed8f390f2238a45ab8bad08c226845cc85a919be23742b983d9166d26862618c250a320ddc3968a6116ae19d47148e33107a108c24f88451f0a18ec32285f90d3e41144d08cab02650dde12e8519098630943b8810f185606ec3a2860f06ee118458c85a91efa016c0278423039e2d821bbc519098630943b883e5037604dc13081f5113a16a4474874b06ed2c661dd825d1632130c612810f1856146430787450ee20f940dd841f170e3a9482e84610b52229c02d8b4899e7130c612839507362c6658c8ccb809640b43028ed70a46131c0708f91028d32ae025852309d213cc1dd8ccb01da038c03a8249063e32aa665ced70096043c64381db00ea3f8c7fc8c778b0a1f7a5f9c83f0b752ee62308f64956f0ec470744c3907a05e470d43bd81c6051a0bcc787021e21f441e8781077a013426186751046217c3df8f5d0fe6215c18d8033208a05e47c28e570bf21a9c6e981dd002a01d42c18c9a8f0321f41918de6898721f441184790a32043c6158787107a130c6718e830e8a183c3c0832110ae1ff43df803310be2184386904517e608fc5d1804f0c8a37e417047818986043c741883d185614643078ce3077a3df443e88230f0e1e047c285f7156e2e8c5f9885f02f22ee25f9c8230f0e06c433f8861177341143df80330fe52ea63c88b571c52337c5764ba3821e30ac28c874507ca06ec2d48fa50f8a298255bc7811f0a163474e47819cae32d238dc3ad1eed186e3228c768a33043c66544c3864621f43c38de6877b21f4589878710fa077c33a83bd1f0a17f442f87bf0d4e215c72b445390fa077c33a8b2d02310ef658d8675107a0ef482281798b1e18fc0dd885f10c608542ce8617035215d40bc85a8877b19d443e8823021e1e1c01986870d0a005418d8ae10fe90dde187848682f3013c322884502f2186c30c84c30aea1d6429889b31ad90b1e51a8789146106ee3c9878f14c104f639f8d1a821f20843c3873d06ee043c04a80970fae13142848bb9192e1fdc43c883d184a205c407803119c6311c38d832505a20b1c7c3840308b605bc5909044821f0ddc0878507027a2adc4e0804c827b20f428388210e7a1b1c7cd8fdf027a3df430281bb0a36247c26b8c291f0a0c0431d863f1f9641120ddc5070e7a181428d891f09ae3e1418087810c76374a09ec83d0a0e208439e8c970fb21efc3638f9b077a0ddc0868c85009a4114430885f08b619d40d2905909ae30a47c285191b921e045808b18821f1cf4087813d0a663f4c00a413d86ee04f40268f7d107a1cf40dd8b19156e3f7c2fa81a520b2135c5d18f8483771cf45db80e9077a20f456881bb075a114c3c081690b4620e48228811019202346e38f848f03067441e83770062338c38dc2f70ab620fc612883d208e189422e868104c2)) (q (ReplayFast.packedGroup 6 0x21f41a3839503fa3282002c329005e03340148415108a2a742ad8751100a162c16088a311ca0d6c2d98d9707ca184c00289a3111a3e620f9c0cd153a0b0420a88450ab600a401783291a322a0c1cf8b1d06b636cc62082b70b6607ca1f2c0cd153a0b0420a88450ab600a4017859b07c900ce43e88f70e8a13944db856d012a0334014802f082a2a7442287870ab60b040198a5b0c8a33ac4de8a6d18822bf410987f9064628523a2c56d019a00a4272802f082a2a74422855b058200cc47c85ab0e8a263c4fc88e10c8a310444f82130b351d160668a9d05821054422855b0e5600a4272802f06520e8463a8d971b4211940948ceb08c61d443a289930e7e307a47cc0cd153a0b0420a88450ab600a4017883d0652385c1d08e5d18ea268c5248ceb1b4100ce3c38d9300662ffc08748f790fa03341038415153a21143c3863b0ffa1fcc19087d30b0e043c4a188b39ee61bf22e7c0f71dd5132e302814486bf077c0f18cf683fb0c8c7c08baf0f01078e3fe87fb191a018c72c40cd865210541af8027184200bc54e88450ab6060c06686d103c607f44488c41118a22e426583a1100a1d741f383ed035202b42e7815689970ca427281e3005e10544228a9d0ab60d7c01380cd0da2060c0fe8c4113be1e1c45984cb1402035c6778a50916713940178415108a2a742ad832906be009c06686d1030607f4620878718420e5422e83971c5228546b28a688997043420a8845153a156c194835f004e060c01781fd113a23dc06686d11882078c61083ab056f2a742728329100a04a43ae8f8283fb0ca420a835f108a060c54e8c2109ca0adc6d583ed035202b40fe863f1eb2055c46188f90996117445944cb865210541af884503062a7415b83ed015a36ac0d481fd0c7e055c08b8f590b561e4415780cd18420e54017883d068e0e7c5cd8ca10e92132c4ff8e1713ea348c5f08ea715de0052265c45b07a23c947c6899f0bba36a46bc8faa83fb0ca420a835f153a0adc1f6814d1b56116c3c881e3019a1e1c0658c21072a0d1c265839f17360e844028ca10d5207f44fb8f251475300e43e8eba83fb1d240fe86f70dea088427880e901923e4402089ff13ea2fee57e8ece899713942658a50916704a41d544cb953a1e1c06684e50f2237c453641e3819a0ca420a835f108a060c54e87871842139401785b30162078c3c882b71b560fb40d4861302ae230c45b80dd07420e745368a5114b6285435f8dd1169d078e05885b30b16060c31d855b0196009c44888b901ba0e846a28a50819b0ca420a835f108a060c54e855b004e3084272802f021e03342d980b103c603741d0839d136e298c50a8d2b0bba29a40f983e919d61f2c6428d9683e7184c6cb41e3882a211454e855b005e0ca445988b9117e224415b8dab07da11943098156819b0ca420a835f108a060c54e855b004e3084272802f100a078c1d080cd136e298c72984ca83c70ca44028a9d021e1d5c20a835f108a060c2ad802718421394017834703c6298c4d58c41073e0adc6d58ca10bba0fb452f80ad0d6e1ad4445888f118a22e447281f30b9f3ae406e41e3882a21140c18a9d0ab6009c01783291a5633c444888a3118a22e447285cf1f3218fc0f141fd902a202c40c80f7044207f479641e3814e10544228a9d065216cc068880502ae06a40f141f388c611940f9900a83c73e0c58e81e303e5166e20a88450c8a2a742ad802f0652166c5fd42b385663e0a5fdc751100923860178415153a211432288e12029223654e85ab0f2210545d988450c76156c0178329111a2b1c1ad8db31b2e032c80a8d070ba223442f785fd11c2001401b898f19f20862470c55b005e105419488e10b362012470c6bb0f2223825d7c4ab1e46400a4efcad914d126f6272897f136e00bc7c18b1d051e053c6b948e19a0e1d74470459b8c26166c0f38b2491c333841f6475185823be46c0440d9f9a34da0fec28903fa300c1f341e380fe055a0f0c9f703c20e7450541e1882a0ca41ad8ac7068e26f468e83f4822b2e1c22e8b1d02f62a042ad8329100a184c325402f805e273c4ef89d3022a279c20a8329150211743c381e313861d4420680cb06b60e540f0440d964210344eb41e388ba01ec03c807700a6013c02889b1072e276c5638207175e350c7ab8e29183d00be4ef89d3022a00bc4f34115882a0ca45fd80cb06b60e844df839b139e014c027807900f6014403b81151e8e0d7c1068207072a34644e1882313be274c4c3894f153a21145d9878703761b5431d88050646078c4eb86130b3623847cc41e383c63744071824904fd2fee029804f00f201ec0288077022a3d1c68c89c313be274c5fd839507360e844e789bf03be17f46434bfb97f6275c029804f00f201ec0288077022a3d1c1948ac71bb21b5454e4bfb93be274c20a859f108a18ec5b54aa581960d7c1038f2f0dfa203c35f8e88822b277c4e981151bfe275a08ac595153a0ca440286a913be274c3c3811513be274c27b8aa4822b0e7c08a89c293bf2fec4ef8ac989ca279a4efc58d1592270c19484150c7e2a743c3882313ae18ec40289df01a20d7c10386d513b63d7c37e85f11a4d277e1948805153a275c03c8077009e277c46188e102ae07cc59249df865220144e18787130e253c02888d11b022e6c4e78db9110e1aec35b8cf113c6) (q (ReplayFast.packedGroup 6 0x1d745ac89eb09d60d1401789ca8b530cd401043cd804216a4010860913ce0e5c4e7871b10de0f344f5471b804218244f38395157118261cf85a9866a271a010c05100a601dc03c807b009e18247a38ad113ce1ccc01082070e3616a240ec5f70cce274a38dc71b13d6182456889e70042081c028805300ee01e403d804f1e8e1ccc6b083a50752273c60689be8e370144029807700f201ec02786091e8e2b444f387330042081c0078ba11ead1826410860900422b4435e87370e4a32c43df81f713ce315c38d47a59aa608c238dc85f0cf2275c2d2881b1072272c4308bad08b62a0c4e7871b138d182641086090f4a00842fc8f0f0b3e03dc4eb81f71e1238823d2c9d30b1a17c435e802118ae141c27e8207014202743d289c7045e089c03a80e5105609ac2f4823b01f62072415c395074a0dbc22189ce903b141c71087bf0a66057464280c90b4a275a3d2c58d0be213f40108207014202741cf826b0bd208ec07d8e210f7e415a010c05100f6014c03c804f00ee003c7ab8021138e2b444f387a513d606d44ed8021138e1e944f586bd0e6a25646a18b590f0e13dc4e9802f13962a044218841139e101c31d863f13ae20e40b3894307fe20b4342880b1a6d1e9601089c715a2279c3aec39f00a201ec0298079009e01dc6e28f4704261ccc6b043cd8ea2273c1ce83cc8ea3107c1cb8ea480430084304cad113cd0f1604e809f07520492010c05100a601dc03c807b009e1d447a3800f078a27ac01086091eae2ecc203836d0196027404f8395024a0ec44df47518042032c304809d013e1af439a8991072a256409280eb137d0f163a880210196182404e809f024a26fc1e289888ea30e541d2836d088a273a010c751137e0ea401047518e52273c1d28ea5080e0ec41ba472987860dc2304c609072a184c1b846098c260086007802113d60dcc1e2c407088a04de75289ce8043014403d805300f2013c03b8f5706e6101c5d988431f9e276a007c8210e7a1d4400783c50d8a008469684fd066a31c44eb8835103616943e8904a804317bc4f383350042184c2fa89bf010f0f0c7df8e0e80431ca44f3400f8e7a003c3a889eb0d8a00844f3808713b61e746e68d4309ae089c2758bf513a60c0431f89d70b4a3702043c9cf0042279c399875c804320744e7873d0c121d4440e89cf0e7a003c4f586c51d4a04dc203840f08b6272c3bc8335106e2d44010808703122f523a8c7a5138e01ec03c807700a6013c0288d411e8e1d4411d8213014202741358397073e0e744e789e7079b0f344df47518e7a1d423d2c73d0d8a09744d487a5046a08e40fb807305ae1f4449d87228e8b1e743a28dcc8f4b09744d4873d1b9a1bcc39e87458d8a1f443be8c4f0efe201c2af8e431a5916a64e3839f1ac1003e3a289db0d8a1cf43d286f509ae097400789e7105621b44f4863b0b520c044e9486d9ace24d47998d869057097439e874513b61b143d28d67105e26a443b4609872a0e8c4158609137d1f7641087208e8b1cf440f89e70e661d1443989cf0ebb0e9439e80a1013a09c411d8751904210fa3a2c7d10f3e1fca165c2cb15291ca62f889d28c2717d42f889d301de26fa2d9c6c50e521f741c7459b90c2217c0d8868107ca29f464289d687cb32144d343ab8c5a3fca15bc5d509ae4092159c6bf2031086619a8dde83fb07640f9cafd1eb906a61e18cf682af0f0458f41198d7e1e746c98b4e822b0454322864311450456422884108461e4c45140cd8bf2202c59a40b980ea395c599407f90fa1d1c27b87fd0642393203eca970f663e9a019c5f918a90016002825d00fe029c03e4005806610540028845068e33240f9874480ff00cc20a84e5000a211454e8787019a0ca41e8825d00fa05ec6d9864507d22c941d0839b147a079c4fa8a3b133e37442fe81fd056e38ca03ec005153a1054422855b019a0b04014802f065222443a888c5100a01fc232845d133e0f9403e8007201901fe20a8845019a3e0c58e81e70c2601f2019c4e5000a2a7420a88450ab603341608029005e0ca44db8a4508ba3e0c58e81e702f6228c4488b99126e24ac01988051a3e0452019c2c10daa1d743cc400589ca00144db8033019a00a40178415153a2114160855b00fe02e47c181e70232084c620875d019a00a454e8415108a156c160802f17320ca447088051a3e365a08cca9d082a21142ad80cd058200a4017889f09ca26dc19487510b3601f440240b9819a00a454e8415108a156c160802f0066001403f889111f622e4272810d08f20ca4094875107560d6c40285b315c901fe20a883d06520d1c1e8817502f636cc1f4839510fa077c22d8fa0800b00cc20a8329068e2114002817b1b6607cc1f48ca108b63c9203ec0cd153a0b0420a88450ab600bc01488a311ca227c4688891118a0ca410c8bb31f3202e40ab807f03520aca002c0cd00522a7420a88450ab60b040178891118a2e640198329068e21f40ef81f30ea200144028ca10232116c7c18b1d03ce02e43098d9702ae01f468f42b7954a38b20fec2c100522ecc36a8f99100a23942cc8597111d00ce27282b7140200cc2728415019a081c1098a630652378c528839d06b6032c436403389ca0adc019883d068e0f4450a887d076a07f2446c7bf18b50ade0198415107a0f4442281f3056e1d166d98004856f) (ReplayFast.packedGroup 6 0x1bce11b89af02e614f44db85e3006e00e401e8ead1dbe116c1ca83bb131e17d459089a70bf2194c2f581230cea072c34f4635846e26bc3a1825110421c945db87230d8e1efc31a8b911d5918d611b89af008214ca309c321152918264108c370be714cc77645e3934614f480289b68a7b08dc4d78eb5046e26bc4d18ebd0be627044c7447d8df21bf440b86c30d822a5c072837280a70f040298749045a3b541e3c7b1190508de11b89a70b2a00e401e86790bd90f1626b8dcc846f13944db8039007a08dc77189a2846f13944db803b007a37fc61d89aa83f70cd405541f3902a1b0c3608cf283d70cd41288ef7075e3bc465c8e1f06dd063615482a102d2057c29e8074826f111442941198c8e333a007c00f159102860ee8032813f303c421409d991a1a7203dc66518a901e60eb86a680ef24a453940538e9a08b41b68817155a0cea028c781046e1ed44b4404f82c601d2010c807101a21d421a903d031a2152007c00f139e02844e381fb1d4a10244e58021197e27aa007c051009e02844e381fb001e270c04e809f00a626fc09280cb01ae274c49484f70bf2174a029c04f001e270c0ef83b50c0a1d3431a804b190e32cc0838cd300ea06540cb9031002a33146664051809e003c4e185ef0bea17c44df89d308fa24a43a68cb31215013e05089c700f601e403b8053009e01447a38119067a272c00289eb00d63d5c3568cd90b2a16344eb8b4113a5046608c8137001e270c79283c6826f0464028805300ee01e403d804f1e8e02844e384691f02272c09b8c1f0d56001466c89eb03d61a142ca89d683d721f42f78dfd0d3a20744df41378142003c4e183b516fd046608c80a1138e11a44e5800513d621d400789c3076a0c8c09b87b512f225a46474137801e1e044e14119801e270c1da813713d621f408c41378142271c0fd800f13860ed404e809f1e4a2b344df8969024a048c3da80d701f632944e981eb12e9046600789c3064612ac258840703b2210c3c381f30375028600789c3075e04644df80a1066a003c4e183af03f6027404f812501960dbc0fd800f13860ebc20383c5026d0f361d7874d1a95028605083c78bea26fa050c335001e02844e140ab82b602aa0fdc39503f626fc1d083a7138e273c1e2c3c7001e270c1e289eb09860f322e7c7d70e05130e43e832310c2116c5b48f77095607642038afd1086130c2d4c74916a90f360078c5f13850f1e0078c6113850f1643e8323005e1114114889b06bf2a540ee897917810d560b98e7083f70e5408c89c70736273c411800f138601ec03c807700a6013c028832310fa3c9467b845b08d23e0420389cb06be0ca43a4873f1ba23d1c60f89d70d5633641f4861510c5056e1e3821f01ed046600789c30ea6003c66589c2815703bc1e382291dd502862f8861313a60f1c10f82290b9d004607484e90f71003e03b807900a201ec027805301423d5c27289e700220ea44df83a5139e01dc03c805100f6013c029800f183e2d4c5ab40a189ca279c00883a9137e0e944e7806b13d618140ef8c550c7621f41ca80a108b62cfc25640a189ca279c00883a9137e0e944e7887d10c619d458940118232273c00889eb00ee01e4028807b009e014c0078c1f09ca279c3988ea5081e272c01089c70156027c050848710ba116c0fd89bf0f82278c04e82710e1217d471a8c7113a6056c4eb411983f626fc03b807900a201ec0278053001e307c27289e70e62358410385f5078a032c08c83ad1161046603b807900a201ec0278053001e307c27289e70e62028404e827101561c240fd89bf0bea31c44eb83c50f82278c12e89c71c46035c08c89d2846b0cf474541fb83f6218c33a809f0142121c11a41fb80ee01e4028807b009e014c0078c1f0142027427289e70e6200444f5827101561c2411d8d61040e116c42e81fb139e0edc71a838913a603ec2f6859513ae194c64540ab80ee01e4028807b009e014c0078c1f0142027427289e70e6200444f5827104763584103886110be19d405589bf03f608d658d89ce83f7116c22e8ea50042272c20389c7066e0ec4388838a815701dc03c805100f6013c029800f183e13944f38731002227ac78e885f01420274138823d1ac2261c04f894f0bea0f1409180ab0bc62a3c3858aed119e24c4355879904360d54421401180ee01e4028807b009e014c0078c1f0022271c5bb8cbf105e272c7ab87c103f62eb44e741fb80a201ec0298079009e01dc00889c709ca279c0078c1f0e6200bc1038d6080ff116c648402f866a11147a6401180ee01e4028807b009e014c0078c1f09ca279c398825d014202741a382711c460d1c03b807900a201ec0278053001e307c7638cbf13ae272c008859518e21c1c66c4011997e272c76389d70f5e13944f385ef0bea26fc2da85f1139e01fc4e9400f8b52271c00889cf001e279c40f875113d5003e2d489c70022273c1e6800f0eba00ba007c5a9138e00444e783cd001e00be4f58021883e3a92007c5a904ba00840fd800f0e6a205c67e86f3102621c4022400f8b52271c010805100f6014c03c804f00ee003c7ab825d046900462d489c70042014403d805300f2013c03b800f1eae097400889e7005e08d67a381b513d61d740fd8234805f16a400889e70042205c12e8735005e07ec67e84eb01d100be2d489c70042)))) (q (q (ReplayFast.packedGroup 6 0xe94577887114ba113c62384d9093e24c44858727087622444308899008e37d2577c6050d4a1a74096863b0a3a2bae26b8bca95cb1d4c66543d394ba139452d8a3d03be292457f860518aa318c33a863b1b4617c42bc8bbf10c6085442283d305c12b8e41b807306420a846718f2894fb1b0c35e8a7c95a32d5c52c4acd866e39b2564c6ed11b2090a55cc1d70206050a559c7350e892ab62bd83e4955325a45d54aa58f6a216a49ac28f051a24d2549c1b709510cfe030891282f30cfc0bc478593da1e124f1c9e30a612a3e48e83e494fb1b047c882008a330ce428c4a73866a2ada4f5c08d0ba127a636289e88c0703bc3018ec301ed27a63ed878493cf1114554466f8cde1ed4279856a82b720640ad49e391e21bca4e0c4f913810dfe074837f0191277e0379011059e25624edc4fd201d275e81f862093a7205475780f6939f1d1c6c249cb8d9a1e0a4e3c6c10d8603824e1c821200d0f1e11683af078e35aa4e0c7b10df926fe2fa89fc937b17d44fd49bb9aba0bf24dbc557135d26ce15f89af830a1ca24d5c10f1081269e23a8d9493472ecc531499f85522f424cdc7910f1e0f924cbc44f093e0f924c9c7030dd90d9e1b48367050d264638d88c4931f31a452649898df20f924c3c63507c9253e33a8cb4822b202c72b803500e9003e0078114922b003c6204037806e003c48a4947806e003c68d42c7806e003c16340ff806e003c07f493b801e2ea23a7c037001e1d3a49bc00f006e38ea493c00f006e249a49ac00f006e2e222bdc00f006e15ea170c037001e0b82498c00f006e2a4a485c037001e3a3a149c037001e0a4a205c00f081509f6007827c91f7003c01b8d7e91f3003c01b8ae2892b00dc0078494823b003c01b811c91ef003c01b905c91df003c01b905a91c300dc0078e3691a300dc0078d50919f003c01b902682e3003c0b84217801e085a45ec00f2029229e00788bc910300dc44048a3806e336a450c00f1a1d09e601b8278913f003c5f44571801e00dc2b8489d801e39da3f4c037001e1fa2393c037001e1c9a448c00f006e2e0a447c037001e3382445c00f006e36c2443c0371ca5220e01b800f1d4121de0078e80885b003c216486f806e003c65e486d801e23ba416c00f006e3482415c03718f901a601b800f00d1208e0078b16903b00dc0078c64901b003c62147b9801e337a2c8c0370b211d7e01b8d1e848b003c01b82448ebb00dc0078da88ea3003c01b8cea8e53003c6cb400d806e003238dc03711151c2601b88828e0f003c01b8cf48e0700dc44346f9806e2a3a379c037001e29f2376c037001e1d7a31ac00f006e229a2f5c037001e2c422f1c037001e2282042c037001e02122d9c00f112114f600788a280c3003c030443b801e227a214c00f11390f960078b988723003c6114355806e003c5c0431d8b0e1a22138c0371b5909ae50a8a6314d2362453642378c0a345a0bcc38f1dfe0e2a090ce5708522daa082ce570bf210ea043ca371c6a28b201ec965007735d47b040399c8a294a01bc039006e0e5429e89b70e0e26ec1f2899f046e26bc41083350076263c1d489930e860d54381825103d626ac04a8509080e16cc5d989b2807700e419a85e307ca267c30080ef010d00e601b839507ca267c29e89b7046e26bc4cb839f0742264c4c78743009605cc1aa82510dda1c2418e40378a7a26dc38389bb07ca267c2f18237135e00ec01b8039007a17e4082899302421af467784f70e6e39bc78787870df2162c07b82070bd207dc13585f50722210c184898f080e2baa090c10513260f944cf85e30a7a26dc01d803713561bcc399899704de09c4103830902f217ac0908819131e03bc39441798e0e26ec1f2899f0a7a26dc11b89af02f21cf43e88c5a8bd704144c986f3132e1c1c4dd85e30242263c60a8fb4824304144c989ab006e00ec29e89b70e6609bc108800f0a7a26dc38389bb0bc616ac01b8039128e17d470c812302421ffc2ca817d10822c0c6cb41058bc617e41f2899f0a7a26dc01b8039007a1c6c4cb81050782263c31a87e30bea17ac09181210cea072c065904f1e291c8e55986a48e371c1c4dd83e5133e08dc4d78005005a266a388c33b1b951c1e38383e5133e178c11b89af12da204478b470787ca267c43a85e30cce2e5c4cd8707132e0ca45a089a716c626cc4d586ad1bb11c1e38389930bc6199c1f2899f046e26bc0218bc08e0f0f944cf89ab0a7a26dc01d80370e661c1c4c783a90e22265c222826f040e371a388c53d136e0ea44d58733007600dc58647078bc6199c2fe83e5133e21d40ef86a68de726ac29e89b70e66389231ac53d136e00e401e858b1d290f9629e89b70c6a264c1d28237135e20842f1803700720f9438386f3131e38642ca8121134e032c2fc8e2c8e0f178c11b89af0d7a17e439b84f71bfe1be44d38f090bc608dc4d78f0f1c4207dc07b43e58a7a26dc31a8993074a08dc4d788210bc617bc2fa898f07ca1efc37986bd0e6e3c3c27b8e21168e03da379c5e30a7a26dc01d803713561ccc712826f132e081c1f843e58a7a26dc2fa898f074a178c37989ab0e6638941f28f6d132d1bce2f18dff07c918d611b89af04a21d0c0b986350a12141c3798707131e0eec6818f910e131b2465c47078a7a26dc2f18037007200f41d385f50bf231c40908e41134d) (q (ReplayFast.packedGroup 6 0x279e2728a5b0e621ccc52b84c914a9272e19183c10955130e1e084c29393101c42187871eb9157e3c984288abb1cac62d435f83ba2a1a167c1891e0904de52e802f14ba157c43a8445026e204c403835f10b6157454a82cf0452088c60683ad017a3b243fe838f0e2a36da1afc2d70abe04dc4038c0d06be1c5e1198623075a05e209bc87500d604dc4f382d712f90d7e22283f304520d7a2afc02f045e2a543d78bc0894b04546318fb1167e04545248c7d1f6216f40658218822b0eb419a8cc1141a1294707821906da013408a8f5313ae01d40468233059e17e42748f5d0a3a2ac47bb41158bf219941d683351982139452d84ed03ee07e41138a550e66213c52c81790cca01cc4058807022a17342af89ca894b27240268ed50882395c2fc84ed003e0eb427980cd1936148c25281790e2e32ba4e4c4411cae3b541e9c0ef0bfa40d2096cc69025a29241e98a3d072a139452d807b13f20ea450685f9006b0cd4048866500f621f462a869d03b200d424684ed0492042c1c444ed81ee13b41404035866a024419184ab06da3e0410f829b01ee00d203dc1df0bfa01ec76a89c887a7139452d83a5074e28340fd89f8825b31a42728a5b18f20f4c52a812d0752014c506412d93f231e463e839503be16ac645812d0c762f7c2654c7d89ca20f62f88a5a87a731e42728a5b07a60ea45068c69072a317c261c7bf09850f4e63c883d0b5627e423c887d07a531e6634839509ca296c51e83a5074e283463acae513f131ae355860f126131a66348a1e88a7114c58d4c6989ca296c1cd8a3d073e28341d089f91e4a31962348005145d313e1918cf698873cdc79f4c41960626ba5bac1811139234e3a686bf16e922e6473830e907f139452d839b145e0ca4204835b08f229d43418483090a3cac0be882b015a366a36dc625145d1b562728a5b0e661cb450685dd14ad09de25184a706e9086e2728a5b10860b044b785b311720f9448e8787107a163410d8c410da21e2436d86d50b7e411440281e9015e1be406d827714ae1f4439e87f310fa20fc51e421b858214f44698915043607a435d8592988325bc42182c10dbe14f448a88d3043607a481b4c238d6e1c0a60fc72d14a92fce36f8bf281b716fc60480da981f2b5426c898697b30d0c5ec4bff87f60ffc40385c4969f14cc74b49298a6638822e2c2fb0559132678b84f71ec613242fc8fb8899324a439b86bd169e171427b8a9701da13221c1c38319712fa6410845b08e211bc43087bf1d2d27ae3e887f69213071448440e781ee17342e884f301ce01d2140c0f713d5093e0258281049e092c00a80e315711f0e19184ab0f8637740dc853297a31aac5918ca915912ed63218ed883e72a5c0f94ae7866a2f220f9c60103e529a654b8856802f1ebc6e28735045e005a19fcfb7202500060048001067d27164e286430c7e25ac21449c592de292432384288347120c0d1848891d3136c1fd45898742035c5c6902906c20cac37c842507c914565438afd0fe6215c28a80750a7216223a2c6bd0e8a1f4433848d781f20c34210845f162e1222443c72707ca10a4430857b11923fc242cc4231f65207e0ef83b1085e11a443e84ac872f0e5c337c4e514d10e5e12e8e830cde297c1a384791f8a0e5c65f8a6a872f156c1cb821312ee107c3ca83591a8e0d84195832d0dca060c470843b149a22dc44380dc8cdf18ec52f866f04260e5c6a38e61150229a440f8a6a8cdf297c203841f081229ac519881f106629a47308c2b0f3e21622a6c5f910e2199c353847718f22a3457381dd138a01d42a6866e910f17e45e88a5f042616ac1d089771a563a6c1de836b205210a403083e5110e235c47489130dca13840058bb497a32f4408687471b0a2f863a384f70bf22ebc291822b00992f4654b87b31c2a2ebe3a384f70bf2395c03b84c8907f17dc1d38c471b462f2c31a8727107e0854430857b090518f6293863d0c2d2eae7648a94853f0c8c14f4ba990fa1d241918c6b1bb9022e0458a10974f043c5404b99906e3da25cbc95117de18d25c4ca2501ae27fa5c1c7031241278e33c86ab105a2fdc30781a10c2e13fc4f14b818d921b1c070900880cf0a9c0334b6980e63cfa5b1c77d1b4e1fe20a4c1d7020e052238dc14f01b61c6c45c433f867e138a5acc14d1e092d1e056817702a919fe20c875085231d8c3b2852b0a5a0a3c148880506620f7c38488690cfe1bca146c52d0a4e0a344c44b4182d20ffa59ac4df0c7a2f2a599c951042a1bca4cfc249133d2c5e58b81d0964b220c1f24b1d910e1b9258bc5e311992c4e27086e486732b2c6db41b3867206ca303c7b10c0d036603a8ed5032e1cea068c0d101b22622588c3b502e609447814b0d8cf218944f9400d90020cac19686e5001a27520f9c4f703e62fd2577c39f1c212b9e7058974902b20542e849278a7a23aa25ec5090a410ef620f83611a8e032c37284d709790a1602583bb124e01d429184e9050a09247c883bc850b0a0c1678284924f13cc29148998776321a2f3cc47093e16342f88ad5170e23dc540845f124d04b652484e514b603ec63185f1025a28343a98ba71dad04b62728a5b149217c463180fb0c0a179c52a8bd30bd21d1c33a84fd0a36148426b812d15cd179e63180fb09ca296c3998a4912de043477184fd1af6179c33a8b1b147a) (ReplayFast.packedGroup 6 0x3e8c1b98a0d009a03c408a851d09fa2d343878ca90c1e097c24a84611e0d045641b84e909e6276408a434f8da225bc52c89ab17422ecc58189b2863b29240d38111147a132452a84770e7a297418e85dd14b241145d98a81080e07ac50f431d834e292423b8a5d0e7a17e448f81111042132452a8a3d141a279c227831d0fa21b14696843f1ac6095c07b834f07e71e1c61287f6869f0f246558a2e863b139452d8a5512de29640dd89ab176626dc65341a7822228f433a8af7069e069c52b83f314aa1cf42728a7f14ee113c3128c47042a28bc19e8821086a29242fc891f063a160c5ca8015132a0e4c1c68ead0382111c07b837e888f038c04683ce863b208452a873d09ca296c18e8d2d196229640dd856e886b139452d896f0b1a17c424f8c0e87e7139452d84c9149238d427e8821201d069e0888a3d14fe29dc57b86750c4a311c5ab8b3d145e085452c833d07e620dc12e8f87086a29543a381a6886b139452d8675069e044451e8b3d188e08541f987310c4a28bc57b8a7716ae29640a0863510be04b44b78159089e265c24a8a49084617e4422863b0502287c10983bc850303dc71c828087e717ac496808511d60fcc50f8a0d0ea60d3c0968111147a139452d867512de0ebc57289f90c4a28bc1e38a55089e0c3c6b4893087e728341a7812d022228f42728a5b0cea25bc20f85e7149217e41f98a5511a62b421f9c84502b2113c325830f10b10d7e1ca83a507360e9c5068c75143d0d3e52e8111147a19d465f86da863b139452d87330e5a283409e8a56860b283408884e514b61cac399873114aa295c3d78dc51cc63cfa155cb77101e0aaa13dc5991009086e1db833d1a0504564aa8b60822304542728a5b0222287c4b7887d04361e1c1828a5d06be18ec13d86a31286076418e8a87152e14cc52c8a551856210c3718a5702b222a473e89af069e16c440243058fca21f43da897912d219b40ee84af0d460c140e3858700290d7e60d821a863b086c08a84e514b607740ec8a970a662ac213dcaf70229086e13d863b043629743c0887d0222287c0028a2f06be0c7472b8321086221043fe874715c6043a1afc1150f7e2e2a18eca4909ca296c4fc8c6311c509ee1af8a5707e621f45f5821b14ba1e04506811504f600cc65a81d9063909ee4fc8111143e09ec2728a5b149217dc0888a1f073e04543df896f18c63c7472280d30c8e192407e88fb0b110d7e43e81150f7e0d7a1f9c87d0f02283408a87bf09ca296c3988a5706bf14cc0ec8b070d45086e0888a1f0f02283443e821b10b62fac203843513f2153451784c11491086e3c08a0d10fa18ec3338a951492111c19087fd0e561d1c52a8111143e084c2728a5b073e262c4718f4313f1080619185a8822b044450f81150402297410d835f17520fcc52c879d0d7e00145178779106e2d9c3bd89a9009e0ffc1a28a7b0df512663a387f287e70fcc24c8a57022a086c1af8ba9141a080452e8111143e11e42728a5b000a126e39887c50d66183c7148b5703620b8224cc35f10fa1cd43f944918af2220c379885f10c20ba409143f38402297443e835f152e07743c38111143e210431d86a70d4632b42f78675042a2d5c52b84c917d62d3c4fc435f94aa0fcc10d820114ba04b443e81150222287c4b78c5f141a084c002849b145e296441b87791d3634ac1af8491095e0c2413684990f0e35643718d391082200436b89ae893308ec3bc883716ce0cf4782804f0ef6202436580c30725124662f887d022a07740ec8a87002a1fe442b8ce5094e01d412d853915a6202440b838a86bf21f418d82a306be3d721f9c4e514b61ccc248421b880e086c3c383f28923317c50643f38402210c52e421b880e080452e812d10fa044450f896f0fe61fe43958323141a21140028a2f1d3e210c2a7874714aa084c6958c3906c20a5c37285b90e5108061008a550f5e1d1c7674201840221f408a84e514b6044450f8bab10b61e1c3cf897914b2077435684af06463984506420190fa139452d8111143e101c21a8969145e1ed43fc83231a2228320e9c87d031a25a433587b50d46128c3fc418d90fa2eac42d894312f1013e15382a1031a005429c8543009d048e3b287670d72154c2b98a8f0a5d04560e98a5d022a04447ae87870245074e08a845b1eba2eac4bc8acf128504de23585a6824711a472a411594ee125c24884990222287c35286a31332319452e411190fa04dc088832309863d743fd89c90e7e272c1f98a5708b607747148a8714b104462728a5b026e04b42ae8a0d022a129452489f9009a31f410d8a5717be295463181a11b4623fc3a38123022216fc26b851f1b9a3f0c52c41118196044410c8ee31daa13f466984f5046d048e1d6847917d218d446381d30246049407d80cb0402086462b8ed497d31f346f2886097bf086c52b8137022a292463e84a513f228346088bf7169f29242728a5b12de318c0d088ff181d086e09b8115149231f425289f9141a139452d812d0aba0d1c23c896f0dfe173c52a8c630342368c47f84d9006e0bbc5d08c0f11222734170403792de086c1058bf3006e1abc54f45cf8d7a0eb45f48c571eed15761d6887d09ca296c395855d141a1cc43998a5714aa1af44108c5716962d3c2388f768abb139452d83230aba173c52b8053183d2ac652a872d14ad))) (q (ReplayFast.packedGroup 6 0x198633080368d0f1a1c01b46858d0a00da32cc659006d195e32b80368cab195401b46538ca600da2a2c545006d14de29b80368a8f151c01b453f8a7e00da2d2c5a5006d167e2cf8036906320c401b4839907200da41ac835006d251e013894684fb18fc7554003800609f23a2c79d0e891f0e1e087c291f300ac47c46f18de2129a33fc4170cfd00d61e08034850b18041424039807221fa304c73d0c11123e2478c0694ab17dc74e482590e2209231ecfe110fd06ae0d588d2817317e405c43838b1e18f21c0c3810705146e3968ac281a3009c06843c78e8e0f1a11bc0e91af903fe11b851a80ab015407f4a5187622b92524c6c51b31291643a8c4a91c300ac47042178052085a51ec60518b1267e0398fd8914700ac451433986760ce21a1c343133d086e7c0821a897b1cf425e4a378e862c42517c33d1691289e1d68f3c943f1f5c672419380c6064a50ac7371b3d014643a8050941b20846b144c58fae1312500c3af1eb527e61e08f1493cf1cdc64449e58bf2326a189c073062526fe41b8fc6886b20dc21a49bd937a1d9a3d4c9bf0cdd0ace3d482b28b431b0c2d049dda03a22ba4ecccb7094d2756684887e93932d9446949c79d8a221a4e2ccd510fd26de65088d688ff11fc46949a394360e844fa8cc9072a052602586050292268a4d9c533132d268e128804b134518c63188036934705cc3a18edf1e8a412231cc639006d2666124838892fb1d4c7fc804b02923b5c43880150b0a160c3f98cfb1fc61a743cf897c932f1cfc12888211e26176c4c5c81716fd2626514887f0736291a4bfc66f16ae221a272c4e51b19111e2728446810f1394043426b89ca09aa4b7c4e51b8504e627281388fc313943f0495589ca3f7a250c4e5094125162728c80927f13947ce493589ca3de2093c4e5024d243e2728b9c91f71394702412989ca04a21e7c4e5079d235e2728a1491a713944bf48af89ca2912443c4e514d921fe2728a70907f1394528483d89ca289a3e2c4e514011d9e2728a628de328cc61d8a30835700ac180896a816f185c30e81ab016d1bbe2728a71147229947fe8a168db71d4c7fb46d58ea6012c3028be68d4b1a744a185148d2f30ac3b28a1314c23984512460389ca29c44d18a6c8bcf0d145a045b18bd624fa2d4c5f70b7616f406a88e08b4f094441081730d7a3d9a2cdca2b1e1a28622c4c765126a1d8a2b7c81717010b260fc82c88ad301844ea455d8ad215843bf454d8d9a2f622a1c6cd04722f6229cc33d106e2f22293c9a9128a0fea104c2090e11130e5f78b32894f139451b44a58a5a149c4c4449587361a5a240c335071e27746db44358d9a279213dc80d065a09ea1dec55911410ac612181ed00161b7208bc45d1056120408b8429056236921afc5fb0dde1bc219cc6c30d7a20244e38f9107620ce21a9cabd0de5036e21d88e1116e036a1a7cd6d09ba09e2162c32d0e05097e17682e082831e44444412d8f22105c4214111844e34ba07cc3ad066a0e2a03bc1ad03622f4a01bc03714b20b1408884e514b601dc51e896f1b46311c027c90b084237ba01bc111006e29543ce86bf058a04b42728077147a296c4b7804f09a6179c50f404f89ca296c162812d022200dc52a831d14ae2834398825f147a1dc403b849f12de03e422d8461009e1efc6f685f10b1a13646d18f1d086a166c46b890f0e12138c06785be809f20dc19e803714aa1e7435f877d0ef6050402783ff09ca296c162812d022200dc52a86bf00ee28f44b785e7143e315c6ae40f9858a04b4088803714aa0c7452b8a3d0ee201dc07c8c470869097e1628111147a01dc24f812d0b5628bc53a840f04bd0c763ce88210e6a17743a241bb8e82350a01bc2c50222139452d8077147a25bc24f844f1b46311c0dd890b14ae29642ee80368377311c498403789ca296c5068733058a0c74088812d00ee163408c8a3d093e06ec4b786ff188e113c6d18435042a0bbc01b8886863b139441e80768377139403b8a5b0be2044451e82c5083e1b4409684e514b601dc4b78b8710861924323879503760f9436a8c391d820c163af8805065a2384171c3530b7d0b1652e82c50222139452d835f14790b1608882c5197e29d2162c11110e221843df8863147a0b143b887c905ca295c52c8483105e1e7c362840716ee216c50f8a951f8e20fa162c111147a01dc2728a5b0be238fc4388c4710c21efc56b896f0c6a0b8c5bb8cbf101e20bc5178a590f82295c7358a0d060a005c52a82c5177a0f92171c111147a218c50f8cbf107d097e2428843090621140fa89c51055069e2fe83b10c05045672b80e781ee38e40734077863a295c52485f9022a29543a384f70a46069c4f38a0d00ee012c72b8be10f6636120d3c74709ee373452c85f91f86146a08ac1a7149211dc52e812d09ca296c088831d14ae17e451e896f0e5a1aac1a78115108621143ca87930c761ca4130817f10b20b8c307846114ea11743768085122223ac4f083bd0426097c50f887f1dba0a021dec3bd0dca1384004800b114a12ea08ac11109ca069c524847714ba296c18e8a570e5a1aac1a78a3d12de101c20784230842107c5178a1f188221043c3879307ca018448981150dca1384004800b115e12ea08ac33d156e27e43ab84e514b6069c23b8a5d022204b439686ab0bf228f44b7820706da) (q (ReplayFast.packedGroup 6 0x8bc2508839070a0db46f38d94831b234c33c88450846266c061c2150e9d007641f858d0c76006c457801d110d0086335883f0b1a18ec00d88af110e255400ec657152a19e430c8617029a1d64434845b08ba129c19e88331b29006e3ec820110fa007435181990f0e21f400e885b12aa077c00d84a70042125c455402183be07742d58021107a0eb419a836d13ae089c10c8d751ec2339c62b402183be1f1443e885b10fe10543c084c111ad00760cc820110fa1e1c1568657152a19b41908ad10b0207640ef87c5031a14cc30384ab072a0ed41d688d7107a035c3a3876704260d741938329094e25344d680211182007414c825b01863062303c7bf00fd16061568a950642195c2c7819910fa221c257889b08d23e0441e84a70c2619bc2b2c6b319b10ab631d819910fa1e1c4aa82ad0c261cd443c8f8103b212b41db83ad0f8a2f7441e45218caa196403a42ad92aa16ac100887d0f0e1d1c24c8b1b0ffa0c6c49f87df0f0e1e0431d858515d603fa0e9c5210b0a2f9a0ccc20110fa1e1c3038199055a1a8c4aa84a312d22d6c0e98f3b0b0215aa0ccc7870c0e06642b2874710d625522b2c87d0ffa1fcc19183210b0a01d42b280fe8c2721f43c387d717561fcc39a89548c0f080444387870c261aa44b786b30cde25b40cc87351a86181c6c8496d8e6a21f455888788c271f642c686128fb320fc3ec866b8cce19aa3ecc83f04023d52347c1d90a6519ae0f989548c2708043c38613107a111476a89550cd60ab643e82ac8cd721f42b28bc50e8e2d543f9831b0fbd184e1008cd9094e2c6c3e2801b0c762f72100c87d0f0e08044aa896f0c2619ac43e885b152a1a3c5d583210b0e3e04257466b92d219ac42846139066129c418887d0b2a1f647c0860b03b22ca430947d99066129c2c38bab1782184e66c883c893b25b4407887d0e8e315c3fe8613155108063a3878710fa1724100849d002a0c6c3fe45c98b0e1fca24ec87d1a0a1262100c87d0d7a21e4410840d03b20714580899504021e9437b420184a2004a05fc87d0401006e3c38a5912aa006c74f80bf1012315a05fc87d017e1d2463f40bf9d3e21f405f831b0e8e2d5205fc87d017e0ab635184a3055902fe74f8469067a21f405f849d162a2a2c0e2873510f102fe5aa87f905361cd43ef401b8f0e29644aa80bf08d20cf400d83fd055a0c8c190831b135231746c1401b8f0e29644aa801b055b21f4455401b900e1e1c52c8955017e11a419e832306420c6c00d8231055a350c1fd825b1fad006e57181dd0636203c05f846915ca00540af83fb03360b2400d86fb0b921f62572c87d1286161c24c4ae38642203c62b8074817f11a419e887d075a10bc5858b1f095a12ac1b7822f044e076418d82ad159a0fec41c801d017d2b4e32a86591ede2b4643e87fc957b21f455bc687156307643514a8f8d0a1a8a53fc83902da1a1c1ff88190c650fa635c83e885470a8c00a4a7b8e9221f419181d916aa1a8253cc0ad0b811d6e0b08630899b13346e743e98d7603420a8c8310cae21420a7c3e907ce05440a7875b051e0f94434867d0c691f6643e83211cae3454582440598ae3cdc77042fb868a20e400a8b7b05f6101239cc7390fb23b9253ac7490ff907e66a187351fca07e45bd807502be0fea120c6b3173e183c12082b08deb1b0c61844f18d8213c437a435f8e920d7a331c7271c510d7e11684d306be1bf2330c6630cc129c65d684a6880b05bc20247778a4a18ba0ffc46907fa08d43bb84ab03fe3f42330c66100e929b654d82fd0591298e37988f10d5a2abc36e800b097e2bb459b872f15912976441886094b321cc59548539062214c428866112d1295e4098850939f0e743e249a388ba221c714866e932f18bc6c58036925334cc6148f490c65226641e839511f6265c46b47b389fe375a0f5c6c90d8e0cd41d88f911dbe07aa2d3c87f1c6a294a2b7c10f079107ce2b78e1503e515be5f08baf0f66273a239c42108510efe1da83230a220efc258444d968624a20f5c6bd0add070e39e8335049e20841c7838b1cfe0dec0e186bd0d8e387c00a892306de11cc6b281eb0f6a1baa127c8210d92095c7b341eb875e17742d38d651cb601d43de844d03d5087645785ef13ba17d44fa804b0a4613cc10e807503b603b444c421d85e21424025891f063e093c16b821d0fee038c55c853292fb20c45bb40079992268c5208a1b074227d452b88fb072a1d4c02582f10c0a2f9c2c28505195e25f47f18a47000e29641428e5712a529664ee8dd71475001e2b689f505e215f42c2860500961d4c291867914b2277451d8a5b0b1a01d400384f50e5a28fa52dc1db0cb21a7a52cc605050a194c4a940078cf21a0c4fa860514ae00145158aed0bd220e452180fb000e29e435481db15a5209641885fd0b3e2092003c70f19522b2400388a694af13f417847c38ca61732001c32b000502de40180b68e8b1cd43a246d78e7e1f0a1c0c8010dad0dee1bd838086731b0419c468980de2e62305c60b0d1120ee305883a8ce7182c33948c18c16387200ec60b003918de30588c08a93182c2a440378c6e00da317c62f006d18ce319803682d705ac01b416f82de00da2a0c541006d196e32d80368cbf197c01b46638cc600da313c627006d05860b0803682cf059c01b416d82da00da29dc53b006d) (ReplayFast.packedGroup 6 0x18c20dbc5a5036d0b1619582c48eab0834372474d89fa2f4238accf10e2a21ba38ec009097e21ba38ac52d0e1111de29f803708a311440b68afc831f17cc2e64143831e20942fe88710cce11dc35381db03ae25e43058bc3012e050a0c7c8710cce17e40c746f58cf21fb2003c007074e2f1a365cb0d13e91a6623a81c887370e6c003418f9a761a9c0c781910f2e1742335c5f30ba9189e1d7902a87bf0cc41ef8aaf0a5a14ac4c94613830e28bc662869e8c0f3e7c4f445f3806e34cc3194589932e24a42e6454190061872133c54104cd13b62768074820b2ddc0828b7710222f0c3db87b5024105e664f8ca306e5056e40580f702b609240bc458799162a9c75d409b8362026a2c0c25702f115ce03980b886ab200c1f08618851b1d5c00e88d30ec60a343b242ff907e163c3ab801d11a621a423287650b1219041aa42db85b619bc39e82ff094e2a543db865710e21ff43f983210f7e058445742ff952a1edc438903c85b7195c37f87c105b632fc4578161094d0b6e3378757003a0b6c17f897904a6250a17fc05111ae2f0424e883d17da1d9a16dc66f0a1e014402688710f821d5c00e8657152a21ac5d583210f6e1ff424e872b0ece15cc34c85810fbe0bfc61382da8b031d9c3ab801d0b0a147426b8ca68ae701fc257450f9916077c1db8a4489e316cc49542df9062214442a82d90c5e18cc55582de89df151431744d3803e2bc455d80710a91131e35f86cd1125130632a85211daa0c843d181fd0965125e3b487650f8e14ba13fc75304fd0cee19d8ebf0119116641a853f0f0511460b3844715e205ba223c8350a8e1b2c3bd43fb8d9230121fcc2a107f204dc313868c8747151409b42218442092c2a6435d906e15143448c0105910c6674f85e685a31b143ed82d085af20d43bd89bf0a7e01d2143c6e10dd21ac415f82168133012c3a9809905ae0a1a181cb831cf50bd6025874d0c0a321c6628c6c85a315143bd42c98a421694156c54504cf1a14317422582ce00da100c6530b3e252a0dec347073e26da041c4ff0df101be31d8e4b0cad019604186b30aee15cc5768b370ed60b9c0f6840f08ba090c1d182670905007603788870f0e006c00e813100ca22bc0f9883f0cde38a4230845f10fe234c0de899b1af218d20dec49f10fd06de41c816f0c650636269874718850196457887100ca214425384e51062058622e8c908263007400d878712aa21c442d8131012e05840a1c5870285058604a88710d461a743028ef4826301bc3c3801b12aa21c400e885b02621f7c0a1c7f90fe60b443a98324826325543c3801d0036024c438885b1e02050c3fc83030261050e4388f010126216c17a81318262182c43881b6827f20443aa406f803604fc4aa887f0d7a1cd418c81611e6e08944a2806f01ee169475c883e80df1e1c00d813f12aa1cd418c86bd06ba058479b822b10fe050c04982c9012a235c41e88fb040e01bc517820080df1e1c00d801d027e255439a83190d7a0d740b0806f1e6e08ac11288af10fe02545e28c29037a235c41e88fb040e221c0c68201958e129a0dec0950d7a208427880e90082206c0de8201019218c4223883b09420e32100c16b02d220ea0dec68703821034293883a82c304fc4aa81f30f0e04fc4aa801b0d7a1cd418c835d087a2f14410801d02c220640de871d15be143c156840d0d3d06f641f813f12aa1cd443f8bb7040105863c3801b027e255435e873506320d7404a88af10fe050c04982c9087a2f146148821003a221c0de80a30e4a2edc77e8849031a20ec343863102c22df40b5418d907e20e431f818c837b025461488210e3a131c074881b089611d40de83fa889720ec343863102c233740df8392887b1af439a835d012639ac1eb435d8a6639ac50687ad0fed0c6609f8fcf12a906f60de8392828704fc4aa87870286350a156c8210e3a0e4c0e3c50f1211050e09f895503721e1c00d813f12aa00740a182d503e620fc43f80930592071c42482270403169431f8200838f02542288459067a128464e4143978a0b5439a86bd104206e404a8c29028613bc263807501461c940c58efd1aba20ec343863082870b545e281b91026204439a86bd18ae335c03a8191046e089c5db86f5049e143c28983cf1212050a0dcc7350d7a053e41085f2827f00743c3887110b604fc41f8827029e04162258104829f1e1c09f883f104e20c400d801d10e2216c65f88af094e117420381f3107a0ca444388d30ece1e2c3c6814e827f00743c38871027e163c0dbc83110a104fe00e878710e2216c09f843d05aa112c2538dc5107a25bc66c413f8f0e00744388a57104204fc3fc87fd0a661c5456f86a3038e2e9209fc787003621c400e885b055a04fc18c8015036e071c0e28eac836f1a8c0db81b91d5904fe3c3801b10e21cf479f41318d461a7477a813f02610ab604b87d70ff21fcc168873f064900763c3801d055a21c450f82ad0cae006c45784e50cf22194193ccbf094d0ab600e801b0f0e255415680970fae1af439a89c30fee277c19242ad910e19bc43f878f0f22006c4aa801d0ada22bc46981f30cc620fa14cc3b11e6909e639a8e631a850806443801b115e063443f4199998609e2010c07300de19ca00ec66b0042007443f863b003622bc443818d0caa14845c38845161e20f42038335094e))))) (q (q (q (ReplayFast.packedGroup 6 0x28845258a310b1e17dc165413f80a20b6c49f8733028600fc2958a1d1432163c5de8b271ada0cc42d4864107ca1ab433c8351110604fa034c67900d22c82295c73302861ab410980790dca1b8c516878b065217fc683856885ff0bfc4434445802e0eb4017844510e6014407c84ab0642188a17fc66f09ca1acc17f405180a2005a1efc3df144910f60ec8471096110b600b88731062214c3db89790cc22cea205c137095d0fe62fc85228003000445143e98d7e0fe42a2868887cf133411243df874227fa1c1c9f70742287218ac35105c10b7e277863302da005216dcf7f136d0b2e194867919b2100416f8d2507061aec40e8429111e14ac3b0875d07dd0ae6479880106623ac438484dd0f2e0c02155c58d143905460a88d5b13210a964978c2310090a3619a83af011d05462c7815084f31efc4ed4211971a035c5c94161885a14f478541438d5a1e340a141518b7a2d1c2ce414384221b8a058c823010a298c46f88f111b60b9c67482b0808b1e3415c86e2807f00ac013802907ba257a00bc045115e005c01f8767197e20bc5bb883d094e11743cf88711362235c18a82aa802f01144578cbf094e005c2728161110e139416d801d12fa20f433786b308ba21a479587630cea05342928630802f011465f84a7110e02c400b8045115e050c41f858f08ba0b6c43886791ff61d9c3d78dc510b60b5456d843c802f011441e8b770c4e32fc05884a7110e0b6c438801710b62ec439e8b68802f2ddc313880f002e25bc0a1883f1042221c438897902ea163c402832f06620a3439e87bf054902c602284a7008a21c444382db10623a644b7897d107a050c769883e80df201432e86e6808b011405885f100dd0226426811c80df0114058803f105e2ddc0a88cbf00de28fc5208a2b14361aac769406f808a054465f80b1007e20bc5bb87570556254413c877117de1bcc46f806f08ba1bd419484091c922e6a037c58f105e2ddc4388a31143202246788b3500dd09e67d58a331446224443082e512c1067e05a88ee82a30b2c02240b1807e20bc5bb8757028628ec50e839b149605444c78cbf145a11741948409173633643128f2b057202c20a8c143007e292c4178b77143a28ec13c85dd1ffe28b201fc79f10e200fc0a840b187ce0d6c10680b10c2a05dc0cf42e38b5e2012043c32d11c20b8a03cc2130b1e1ab4593832b065a22a437282df11c1011643880870f5e05440228cbf0815011665f87af10e2050c6e287350d7a2f1400b8045102620c4460807907be28ec5218a2b14362f1426b82070cf2163c66c85bf18420e0c20883e887bf1cd443887af0d7a2f140228831028632fc00b8dc5102623041ef858f09ae16ec31d885b05aa3c2421e43df945a287422e840909060c243fa87bf1f5904fe4028d6d10d2118c23283de810f32fc09f8087081719e41fb42df8b1e190476841919a6a3212037c63b152a01bc2dd82af09ba034209fccbf010e21c432b897d112620c41fb867505be169409f864d003e25e40c581910c622a3c2a5412f9ada2b5c43086ad0f92220c40286ed0de60cc4381840b09ba120c6048ca7057a0f92043c7db197e050c043812f1476290c51f8a1b14560f862c78ffa825f1f6c65f86ff07c204bc6648b211c66117438a8a18825f20841288b2108b63e3471986ad0cf22f4c2c980fb025d0f860a18826810f1f6c65f814316ee189c04389671476290c51f8a2b13ba282433c883300d3119423187330d5a163c593832f06620f8430f859d1b7e0f7c3ac852d0c8201a4371483396ee050c51d880f104219e42c7886910a21792043c7db028632fc5bb880f104220cc22e8679010e217c428c4fd0f7e32c2419cb210fb5189e39f86268fb732fc4be81430fb628ec5218a3f143628ac1948e688fb732fc42a87db1065045e08b84828fb725f46648657106221c4428864d0f0e101c3ed8e3308ba240c50c47db8fb6240c1228a309207240c35689071425240e7308d010b251f6e5108a2512be2864502858d0e661f6a42ac73f10a920ce4be88710286292c5168a1d081218946888fad0cea282c3df88328e2b117c230858f0e2a17c433c8ad50b62217a38ac6ad0e2a1ccc1098e610f1a1e2c76086e509ba034447c47158d5a117c2c7895b0b2619e41968da30e2a2cca460c395000e332476f810713650f8e7848e6a862b19e443487bf0ea61fca01fc82f16ee1e7c4388143197e1afc1f18851007e30fc18a8a94859720bc3cf87d10d8a1df401fc87101120b2c01f489b8f7e1262449cc3f15490c5616a8a850f060c542a442ab90e2195c04442798d8a1f443cf882f10e201b44df8a9510b63a4c369873f16c5005e155801680f31ebc43885ef127e126413c8533152a01e2435ca4f0d5a292a42ac8711062195c42a885112f2064454786a30d0e240a432c16d0d0e18ca419c73f0cae0b7c40583fb0b49209e2da8a2c848b0914431424389ea090a12fc1b104bd2096243899d090920662c688610af2097a121c53f0ad507be0f782428e3b17ac38e891a848b09145d647ed89ba264a3edc6ad10c620143418681065e0cc43708bad09ba1f244c947d987ca227c061c67901851f3e26e85f1065a0b1447086ed00ee38fa3e3c2c50b251ed634380148f5b11d42f347979812193a2d8c5b10f9d1e3e3208e908ecb0ffc75486851f3e) (q (ReplayFast.packedGroup 6 0x17c42c68a65100a0cb41958579000a28c40538a5f1af2035c4718e0109b23adc31d88a3096a12dc5628f1d19521c3c33a8f391e8e08ec56481b7055e09742a1404980f2012408c8605005e0224082872b1d061cb402582f10db6148c0e98cc50a0a13ec62f8b5d0ace290434f87f7083e072c3f741198736114c0de41059d82015c69583e1020a1aac2f881ac820b18145088753009613646d181d30fd2317c5204089802e012403c8089072a26240de8c4f1916018c3c04089802e00bc53586ab0e5a3dd44ea804900f23b04402860f0af2022412e874d05e1022600b86ab1306285c3148088809301e4017893f0092046439689fd074216341088dc91a56041208cc0a700ae34ac08c83a113fa16346bc85791261046669580a71d8206b43ff88010d5604645df813f13f906b669580a711da0c141f24049802e24fc4c18a031eea29ac1d080d70e5a1aac4028e4506560cb4727860f0342137408e82c50e12232c37688970ee20124715812480f3288401780791445027e43e87810646317c3c38a870f7e2bf40ea809e80f3005c514895f055617c46bc88ff0af224c43ca88890a3500be00b8079107e1cf42c6887f005e20840d686c50fa20b2c6968a0d0a0e2be40748c37128a3ae20d6c01700f220f4017887f003a25bc66c84a7035a06d64a28842835b21f464583b7043611a40c98a1e80f301e450e81b5149600bc08683fd0bba005c5298a1d14160fd43998005145a3a6c177801714a634ac3e886c512d6208416584c51962165433c861b1642134c27e85070bda10ec0d6886d015222dc06e8bda87fb005c5298a4b10d6043c7308149141501e62f8807887c31ccc1098ec11a56029c74d8e3d07ca238458e43818af2303a03cc07910421f4436282cb110a32c2165c821106a1f44362873d196210fc283825701d216945e440798be201e20dac381073501e603c810f059600bc08681b512e629842c684d91086109421382c71b4610a41f28491135506d603c82cb005e05240878843083e26ac31d8c8b148606d45044079802e0b2c0178a6f1fda3dd400b807913120e060a081bc80f301e40a4c3bb029101e600b8a651306271450b862900f23984593878b0f1a0cac49b86e5113e16e40c28bda859717c401782ab002e28a45128a2112be368c4d585790c76322c50d844f121504fe09f83e483c310cc20541c9906a21f43e886c50e7a316c3698b31063601d429081dd12862a3c3da413f81ae008c3af85bf070204fa017c017005e0724457887f0ece20f441f87c5083e0e6406b8a81003a17745ed88d68393005c49f8007004a07242ee83cf07c20b2c5258a5303c20ff2165c1c907c224fc00385dd059600141e7802507fb1f4436288210e7a32c421f8a0d0a0e095c52480e900820e3422d847511ee28aa165c017059629921f0c0170fa21b142ee893f000e00944108a291436288450e89f105562814227849f188e368c26c8c0f0e7a32c439382dd087e141c59088d11492095c41a84070f5a3e220e4c01703920d3c51d8a53083e40021a7c327069e34ac0878a8113ea290c6e4858d0d5a04fa1a7c017127e001c193802514de3fb45018f75148e34fc7278da3100a035c678826309be1f3c3ec845f1c7d0c9e00b8a3f174e2992165c017127e280c3148a471c9e035c47c41c9802e24fc00380251452286c5108a25143a057622780a1988e368c485402f802e208449f887d005e21fc41e883f0f8a035c0a080a10d8a1f442628cb10e7a3e04283843f141a1fcc12b8a49150e01040ae81d903923adc343414190fa0c8c1da843d1365028600b896f107e16343e280d710fe21f449f804d0e7a02843fd87f306420c6c3de8cd90ace129c819833d08d2005475b806e814321f449f853308e2076405086870d462d7c29040a181ae3ada037c83902da2af46ca8520805f00bc2ee82db0fa21b1443e88210e7a1314658843f141a1fec3f98f810a0e08ec12b8a4906121e1c543815d008207640e4868700de05046da8a4b0142282a0a0c01714ca285c050c733042609b2037c0171bb628a2017c01708f20144017806f1496282c527886b1e82294a037c01700a201bc5378a6114262e240878e6110022bba037c01700a224fc050806f12e629944fd84d90b1a210c52a8a9d1b6a101c2128a3115aa0f9419e846910720ff46e481a1157e220c7f7406f802e24fc3568e61142e38bc421842500de27bc09fc805020b2954195832d11c1028600b873d10fa24fc3c3810f143e3e4c3fe8a65138a285c00a832100f21a1c0ec806b8a421a8a017c017145228840848a25143a0aac087802e80a31cf443e832304a228dc1da8c5f087a1c64698402f802e28a44f8895f140a295426c884320721ccc0a083e5113a0d3c6534017802e00bc3d7849c805f01ac08280a1002e2f045468b77100e30340288717005d02863368b77100e204c00b8c0d00a2111457d83ad1f0225946ba892317561f5c6db406b80d6005c33380a1002e25d44088667151a21d442d844901710286050897880d7005c035813e83fb07f4257413f827e25bc216883f107a163c66c8326827f10b409f850f002d04fe028813f141e284c50586ad0b1e201465f8d00827f014416d8cbf027e29845278a25146a27fc1098329171904fe65f813f13ee27c44fd83e113e504fe65f813f12e6) (ReplayFast.packedGroup 6 0x1e4c3ca86ff000a186c01f853d08520f9447588c9117e049c20f888b12a2117c379867d10be15d40bb89e103a226140aa85950c3d05de1098bdb06b22d1c401861e824f1e543c9861b0876244429e88eb11b6091c504405d802e096c02c80010b56260c4e28a170c52291c37783d100ba049c0bb405d80ba15642ad85550dca0f743ff86b10d5e37dc30e88c3015a1c0a093c0171042291c50b89c50f0e0abc3c681f51cce08e4537845b0476153436287d1106e177c6f0812682ef005c4a88983035a075420e8c3917b60d6437280af02ee05f4401832b0a82121430c84b908be19f44c941d5802e25444c188a107ca220c743874e835b005c4c181d5035909ae3ca861b0f2614f4475843b1222236c123425b846a0002123c21305de0c44136824700161ac458942358f0e084643e873d01a2363c72b42078e7a0fe20eac183030a0d820d6c4f10ca10426019868f18bd01665108059035a1ccc50281d5021107961448a2e8213005c51485dd021e042451282511cfe286c4af80010b56210c20384211f1220e44d58a2f135e0a242a9876883ab05244f885950cf217d4590845b17f23ab20d6c01700b2286c510895f1452113c0d6825d0bba2894084810f13562e845d98b03030a0f9410b891d001607a40f38805092e18443b441ad802e0164510895f145200042d581ad1082210c7c481d50b3e041441c86a91e9d075600b81851452281450d844f12be190c007842911b6225c37f8595164219e422f847b1666079456a85f5008d06b600b8a2900b200043c3810f0fa206b42cf8835088e03a45e441b58e7a19c20d6c7d10d8a208439e867118a61bd202cc02f002e28a400080590233210431d80d0820b06143718b03057e1ca2068c73d0bf2322c6e9804d0a6612f462d80998636005202cc01710fa28a43c38059021d02062c782a4805f0ed44c58a368007005c0168a388003041406880030bde00043b3802f0cde1aac41e834b010222bc47d839911ae1f143a9804b0a46135c37381190ece19dc3374081800220f40688003107e00bc04c80170652129c234887d069a0d2c401839510fe235c1ce87c517d62c6c0ef8df3032612b40408e9f09ae15840d68c0104d506b612d823519a220244058b9509aa3e4204cc099127d03460688001005e000c3b3866f0d5620fc0d685ad100906b600b80d1005e000c00087670cde1aac41f883d10fe06b47b888d701322514171409981321e020d6c93f0005034600b8001005e19bc3b3800301a21cbc46b872b107a17bc43f8119127e012c0e98c5f0369051e43e84690f02317c19183b516f2064c21e809d19290466337872f11ae1cac19484a70bde1e1c00e8837127e012c17883bb0db6074c282857d086a3f8c3bd8f9105922cbc67340d1802e20f433786ab10fe034408c893f028e2a0445741478652129c2348f251cbe235a08cc01706560cb441f85b710fe1e5436f88e1084e0d82068c83d0cde1aac49f86e50cde1aac103821311ae1d4c02582f107760a0c27e823b0e1d0206645863b0b81000e01780010cde20fc41e87670006034400b866f0d5620fc43f88d310060ca4195832d06960d341a481190e561cbc46b81470f2a1b9c26e82c5120a248475b84d7010222bc1cc8a3d0f89020600b82af0a42235c43f8c5f157a2bf444387bf08f21e5455a8f8b1cf62a24145808108ce21a20a3c0170cde1aac43f81470db216fa0a3c8470c9223843734119802e0d2c196832b0d5620fc43f86e5023223843ca85708233005c053887e8007000c082c001005e04143b3409986460f2c04c4105907e19bc068c6ab0b25000e00b80010ece20f443f8d2b000220f4017866f0ece20fc001872f002e21fc41f80a7065a0cac40188d70ece20fc47085bf100620fc06580d70f8a181402582f10776051c27e80fb0bd1000e41e8767002e163433786ab000621fa043caed173e38a4176880c80073b044028d2b014e021a000c001149600bc526898f143a041400b8a5312d604640ac8d2b035a200c06883e50bea000c44041ad8e5a183c08c8805065a005c3968a5319e20014516896b119e293c41b8aa11a56056449f813f035a2e1c420884514761e1c20384511e0906b64b5863b0e5226bc0c18c8b17b628ec623880d17a104fe6788aa11a56056400286790c362c841f2893110de1be425f8d0a8233005c529872d12d60564695811910060344044c5970b32022208cc01714a625ac03c4105943a04641c140d1884e31cc422408980c20f9448986f909c21d5203cc72d1542183c695880519e215e4196880d126217a45e888a704260e7c1b5404982ce2a1c2284001802e00bc03c804901123a0c3958a6514be25cc2f88001021a181402582f10db6074c291857d198a141462f8b5d09f6001416383270c62159c2288a308003005c2c68a6513f60e8452a84d91b92034435a86b70001034600b8a65000a28c44fd8dc90be2163406b85bd0c7e18ec26c880506560cb445184b5096e2b142f4867501f606dc1248ae9069e28fc1a1820705f1022600b8a6514be25cc2c685f1014e022435a86b7020a27ec08c84d910520184068891309c616fa082c0a70b1a0e8470084d9000320a40004089802e163453285f10af2001452f8d7912e6022408287710f9a206438641058b1a2014196832b04f6229c7714089802e))) (q (ReplayFast.packedGroup 6 0x344a04fc9cd0e5a1aac307815912621d444c04079804601e404f800c80f3008c0878011185600042d580790e5a210402b8ac31606210c15f89af0e5a183c09f819080f300341918023002200042d589771446299c0598679042a01e2059c10f119e34ac4d588430e5626bc62d85530f7e2ad203ccc2b0b2a01e2056cc850e56223203cc10f000a33c44028d2b1356186c196864301c5008e00b801114d61aac3968a29001a097400089d100f202b400b8a470eae28a44c180230d561cb430789d1188e02ca011c0170d561cb44c1832b041a008c24a835915861b940c083bc81671cb4355827b17a102b600b825d14d61cb435589d100f2022609386530bf2317c6e98afc80f3005c53589830c5a29bc1d5885f10c206c441188f10c1e1bb446c8c85048209ea006c00d01a204ec0088e8300ae000405680b302b21aac30789d11a5616ac0be821302ee17bc14b86ab011201e20becd2b1412311c5c389310c6a22e442c41778426367426b813f0b3e1f0a059ca4114220e5c5c340ad9d06015c00280ad0d56183c0598a07027e05da059ce8300ae02b4355860f0426367426b8e8300ae04fc329859f016504fe3558595100a0cb409f40ad88f200142d58a11146605dc13580ac8277034400680111d0600046a68a23027605f20c7cb971a7a0f920beca19106e183c5508a051822257c0be8a1b188e24c40ba842304c22a1c422845b0c76191419e859f08a211dc6ca807482fb183c50c81771642116c43e84790b0e0b844f885f506a105de43e859f0ca6016465a80330d0a1a5400a4171862a2c8209dc3d1001a00445118a051d0630440ac8d4d12be03443ab80010b5604ec50d8fbd1f121bd422e876f0e5104ee502813b1b3a135c43e8a0512be17e40a589f1009a17d428e84fd18e220b4329894e8277183c608820b10fa2a840ac895f027620140a589f10bea068406e89310dbe1064421414b90fa2c6c53b8586827716542cb85990ca61c2465a875d159d037640183310af220342f586f318e224940a5870881a3003400880010b56037406840e387ca129446e901e81bb043c6158e831cc2256c4678a1281a3043c0088a23144a281469a8e2710be1a5c11f823d1cfa26944218ab510c20f54149403f9636322c2c38e571f021e8c190829a801b005c0088a6b0d56285c5148e83000218f406880170eae29ac50b86291b3a1564355860f13a228a42d5800d148e311c2f589390f36106c18689b904c6037408d8272801b005c5148a1714d618a46ce85590eae00fc51c8837130611e40b88469002e29ac50b8d9d002e21f426b89830b5617e42c3800d009a280c25a84b70a3a17d4638850d195e167c32984ee807f005c4c1803f1a4a2282068c01714d61aac4e889830c5a0eac42f88611bda06c413d409b8bf21cf406882111cae0b6416987fb0a660764391403f88263442008c011007e026c07180008233194c2cf869f026618cc318880f100e20d47c78c290b99038e39f85f9123e194c2cf882104a2177407480e3023214cc7358589102904663438adf0d3d038e00b82511cfe1cfc2fc891f01d21774410880f1cd617342998c290895026e00085dd0e7e17e448f859f0ca60164299883910420fec0b7818e80db005c5238a391f2a0ca42048bad0c4a25845dc82e50af6239c759830e80b320e44324011802e026c01f80590022299451f8a81002e04645324011813600fc000806d0232194c2cf873d0bf2247c00880e3059620846de88390be605b40b785330d92412a08cc787021e20d4084c6c50fa21df439e8ce50fee0bcc6d3406d802e0004329859f00b2271450b8629148e1bbc41c81090c7a356437488011fda101c26b8aef00da032c54385d702ce066c34986328213005c52380590dde20e40008653002e1e1c52386ef0c52000419e810880db20e43e882d1088e01b421a87b5036d042600b8821138a038c26b86e50d523fb43e881b50ef9038e39e85f9123e081c2eb804d0276093c071409b813600fc00086530211026e000803f0ca6034201fc059007e026c08c85dd064d049e7848c5e8137049c01f805902321cfc695861b02ee2a044208967043a190c0be8595190a2c8404d8b2482fb1cfc37f81771502087409e41778bba043a09ec5950cf2321456a8579042a16c2093c03f0232005c2ca8679190a2c843df845b1f2a208419e8251027a0e4c27e8efa823300bc01f405d8bce005201fc059000200fc02e8119002e29945408a3e81bb016c107830d182e0d84244832d03a222d406e4119802e0464532405d802e299408787d10d8a1e1c0008005146220dc3be8235104206d201fc059000200fc02e81270e561ccc0bb8a81141105de0688e5706423c2462d41278dfe16ac420863b150202b40688a08815b21043228c490c8634ac21d89110a7a23ac46d8a81048d017600b803f00b200042d58983138a285c314863d0dd21ffc4008fed0d5a1ac43578aef1ab20604093805d148e125421d891118a1017600b8a1708f202b402e41278aae154433c8616815b005c4e28a1700020abc20882bb047228e411d854d01ee14e202ec0170302260c29e83e511ca240437c842b015a2a0c1f7886105d60a5201fc059000216ac12d805d021e00fc3958733104234b428380e912b6282441087d10d8a1e1c002888b140e116c0da8a90807f) (q (ReplayFast.packedGroup 6 0x138c35c876a81170b5c12283d108f2003401781e1061e1b44188893f0116075414b817d04c6087406b87310d6600e440282471b5e0cb478e85571145022e0068245005e0784188804d05ae24fc3a383d108f20c3c43e86d1022a022c3988daf093627fc2c684d91776372431d84d701a6147c07e84fd114638d478e86751136250c54b408b861e022c7038e2f14261a0c34088610b7e1acc1708abf05d21daa188c87d1636077c64586850d0e14841898014861f282c24d8a4e805f20e435f879d00920d7409b802f0d9e2bf42d280590caa0fa429041e18e92078432c8a9715a5091612280d1907a034425342e390fa1d24191843d04bd0b667c48843057a257c50e8a231436286415588ff0ee2117416c424585ae0b8c187820d041e06b409d824108120912187cf89057a257c50e8a2314362864155845d0be20984421894905b307d41c042bd800a068e7c48a2b1466258c51684d905b235e442186490fd20b0415e80a505f2068c3b88b1685c70034171820d03420a5c09d806b0aca0872171c87d001a1d1c171895f143a288c50c82ab0be223fc2bc8949181e0abc0968521144a2adc12f42e3800a21f423c806b1f5e0b8c43080bf06461e041da845b052901ae43e87470d7e1e7412f86f703b21a1c2388d5300d50b8e0028a33140e126c51a42d783e600320f0c32310fa29d454b81dd151e0782168c87d151e3e04258425f8f3a2fea0a3c99b0eea0f9209acab31352350208ac0d71712039e24d89ee80bb18fc5ee82c6805f012436788370efa1dec16b8447054e1514219805c804338a45ab825f173d003607380210e56003441e8211000200bc4578005094e0b142fc88210d8a1f4421f89bf04ae0452017c001005e21f404d410b992a042a073c001001a00843b3866f0e5e235c395883d0422034425380cd128a0b8c1088945115e20f446b85f901a2129c168830501cd033619e85f910fa1e0419183b508d2051c0668294804304d40068211107a00844578005094e0c3c5408787003a20dc084430f801a0084108883d115e04d42ee82c5803a2a0209ac00d0042234c1088767107a22bc4a28005026a19bc2538001058a19e454088450c8a004426142d19d460842073ca81058a0cf441b878701ce025423a890905a2175c27484f30a92300407b81690191039e3a9878715fa10d43fb831f01cd0c163a9804b0db60a146628952858b167c3298066826b00341088945003a210a019c5f90066374c6458cb503ba01343058583150e326409a410b86460ed47c08ebb04fe0e24255843d021639d2010c00d107a1d9c10888d3000216ac01088cf110d0ab62348bf0842720d41564021800221f4010809b0fa221f4191873f0ff500860068767107a19bc010821317da235a109c00d107a21f406884a703fb0c8c3c08a8703ba10cc5f140d1800a0842010c00d0ece19bc41e821100021e1c3ca879301a219e42ca8021106e0c3c3c088d7042607f41ac840716b218620fec21111a611a40fe8305058a186c21d41fd90fa395c190843103f90c3e2ca82110f261e543c3866f0d56234c31d864508761e0418282c510090c1625a813590fa17e465a80331ba6322c65781dd15fa01344f28134804319e410888d3094e008442f864516421f2c3a840d1801a084441e80010ca6034400284a6804324d41084017802e0082177c01710750bae00b867285cb005c2d342e3802e180a16cc0170b350b4e00b852685a3005c33d42bf802e0eaa01cc017007100c600b80308577005c73242a5802e410a14bc0171ee90a5600b90028527005c7f6428b802e3fd2141c0171a7d09ee00b89d484db005c22a426b802e3b2a131c0170c59096e00b8f30848f005c7274241802e3e5211fc0170dd508f600b89c48473005c7064235802e260a10ec01714dd084600b887e841f005c523420d802e28a20eac017140506b600b8a528343005c535419b802e115a0c0c01714c905f600b8a168277005c51c40118f2a157a006c00d144204ec008832682ef167c32988350c5d004600b8757001a04ec51f8a650022297c5108973000216ac02dcb871502156c00288f71af2311c3b886f30c6a23c447988f5118e1e6402d89b90582192c0e890290bea23ba09dc017001a299451080050276165433c801114be000442f87cb0f9a2c8422d887d08f2161c17089bd0af104fe42f88410c1a1d8a09dc00d0022288400080170ca621f453280051462034479c8127929e217a068c8390b3e012406883a3006d034641b807900923a7c34683ff05420d1403a85470cbe00da03cc8390cb61e8423b402380923c12007c5450c710036011800d0022000403c800f0e5a015c396825d0b5603442cf865301c6286c00288cf1456290c033c83900b2012431980370cea1a142a38863002a0d1403340e38e5a27440ac86ab1176038c3a5846104c2249c41240e38e5a1aac30789d118d6021421188eb12662112068c72d0d56183c4e881591176063c09f8a1a801f01e401180111446290420f8977000216ac0028bb31a562a045c38a3314ce1e1c3c9863b106e003c2cf872900b2012423b817515fa18cc16b80750d0a205c58c8d94801f00445118a4112ee34ac54087930c3616cc462800f127a10ec214841f18722ecc00286790b2a201419682c510be355c0aa8b330a52187a059c09f0832) (ReplayFast.packedGroup 6 0x1564210891481071cc44f7407780de006c0068077041a288c0c8808280ef21f403783d1003600343a381f301a208d40d081ad04f619e403b879d04be1e0424c819d02fa1efc3988dfb1bda3c7427e815101fe18ec26b8c8b048d01de006867903e609ec0d6858f034208d4131821d01ae05f43988ad918e2140427f811d00ee21a206bc87d017e1e041918e9f152e0774257845b04b5034600681f300de006c06b80d1032311b40068a7b03b21d1c43e83d102523ae46da84070f0e12bc24c83211a0a20dc3bc85e7046213ac37e412983e621f423c830f0cf21e74570849881af07cc04180d192ee035c52640838e8e097c0f9887d010636d43c3889b1909020e23c83d1070e0c3a037c0d1034608340c88083041e10240378095003600340f981290359068e041801b1f12068c00681f31d7228720d1c0050323020c50c813b001a07cc0d140838036020c4af820d1446286416b8a1d01a718fc26c8b211af219fc422408380de006c006819103e600140ec827b035a020c31d8bbb17ba032c0ea8605163607140dd40838e8e06b4645808301a60752094c3291cba2c840ea81290c0a1b6c0be41bb876e05120c8c13b12c60b5c51680d78be20172037c0d1003600343a381f300de0834041825f01d901be00d800d03e601bc31d86d101ae288c50c8a1d0cf2136459083011c6a118c23281159af213fc1a940d7801a07cc00d82bd03e61d1c12f808280fb21044228419129224ea037c00d0da207cc06b806f041a286450d8f8900f901be06b800d03e6006c037893f05b203b61208b2080df181400681f3057a01bc09d40d7801a07cc3a3801b04be0644041c083065200140d081ad043a1acc2c940839f5e3212037c7470342083c120840912c2121418481cb0d3e19d45ab821d00db1e7457e87f68037003400d806d010620e403780d7012a05b419e84a11b2a1484076408381a201b6006801b00da020c06b816d0d0e0254006806f10721324076863b0caa19642908283108a2a5c203829d0b4a18e408a804d0212279c2a541158e6a0c7c11589eb18521bf2076c16d0d0e20e439a86bd00b218c440585a509a2315c817879d0442042206bc0830a661cd435e811501ae03b208ac80b098a0452076c53310721cd435e81bb009a279c62b813513be01d40b3822501da18ca0ddc533107206ec00a87391fb61e7454b87b107cd06ee41c8e7f0d0a099c12581b68107020c0eb816d0d0e20e43028a150d3e0d144d38520822b202c5bd85a481af277c29040838a6620e439a86bd0c0a285406b80831016315c4ef81350a4201d452d822501db1a142a540838d7a131404140d78a66270a037c0d708da0cf403740d790fa1cd429980d703ba03b206bc87d0e6a14cc06b80ed952e1fca06bc87d0cb210cc54782a2814f21f405f8e9f053d020e39a86bd089a0bea036c01b001a1b44036820d1432020c50d8f89099201f622e820d12be287426c85f11086098403e81f51229020e50c800d00ca289404189f10bea132403ec20d025a257c50e82ab09b201f2041c0a7001901f66d188ff0af2303c3a88d2880db006c37f800d01ae020c11a820f0276090403684090c4a2eb4623832912c21214185857b10562244463807d03aa10046108985041101f6086807d03a2353c0d640838036035c7c4800d09920014165808280fb212c2cf86530bfa01f42e88d431ade03b45d1408392c628b451580831469035e006887d0e6a1af441084c5169600540ec86870d4619642908a971b1d029e43e8b1b19161a1c32c85210a6629a2032c73515661e7475381ba803700341228065042220f400d88af058a0cf441c86bf0f3a01241ae82df094200546ca86cf0a42169402c401b85ae0194337883d048a003401784e5107e00bc443801b0da20c443e2858d0d662b646e48bdd0ec60cac19685570972228a045c8410ec618ec3bb4065848a0b5c006806512be28741068a23055617c447f85790116286c3b88c0f055e108429088430f2207d4512845b00920454033408b94460f4423c802f144a078424d8a0480cb09141e882d7001a022c06b806512ee06845338a41149a107c041c4d910861e446d1872711ed01960328235041e06b410e8d790d66164c195832d0ee2311c043880d010a1cc459b88db03dd019636882e90106107c23f80a715022e1c3b88bb90ab60b843e08cad16ae24ec45e899b0cc614f42d9873111b2237447588cd00ca07444f042e1922a0b846d180a5021a2c5a041c96713ba290c26c86b30f8235e42c9832b065a029c656881907ca020c59b42e992d628ec527841f15022e1c6568d790ee2311c2ad80850e5223ac0c1817f06b62784195832d0e62021a170c9ff122a0b0417c40d78116091441c800d0d7e1e74024835d05be005406b8977034229045c3863b11ee016422d81158d9e169206bc00d048a022c16b80d704f600343ce835d0d7e01243a381151816091a06bc6d10eae1e741ae82e110721afc16f80490e8e045406b42e192d6016c51d42df8faa0d8a06bc79d06ba005434380d6822b0d0400a868703ae041c34c40d7809220e423f80d711ee2e1c22d863b0d9e169416f40d793ea034e1e28dc88117091416b800d0da200bc04589770342299c526858d09b217c46d180a7195a15e41f28061181e220c489886105d20c444fe8dc9157e)))) (q (q (ReplayFast.packedGroup 6 0x2fc18d809d1eee01d47c086851285027641a887d0a4214fc1018ab715f9012e01f8a31009600042fc8679075a0cd4660897310be02743df8f39150e21f442b8e570065012e01f8a3114be167c32989491af200142f5892d018e012a066c5f90069031e22d80c71db5012e00085ab075a03347bb88411086153c20c864a807f00041d6804b01ae25dc01f8a4d09b217c42c68ad5139a04043a883811642218c43082dd0f9219d4533887d09821a74351894303b2145400a403f80020eb419a8cc101d200fc741809102b615ca01fc001075a0cd4427813d14ce00fc3d440e980020eb419a8cc10b3e03a47418573012103a600083ad066a213c53380df8002167c32982131f020eb419a8cc1150e3ddc00088350b3e196c29f8997056e0dc206bc72d00ae012c06b80010e5a1aac45d8159016602ec08783ad017e21f4191831b0642130406f8101000a31aa06fc0b3106a1cb40ac86ab117602ec3c487870c1e2a84505800512621bcc0ba841911be01d4422853f02f615ac10184d70f7e2d3442f8ded0bb203747cc40d78e5a015c05981590176043c2cf8653018e0336000810f0b3e194c10983ad017e3ddc18d853f002a1a1c0bb40c7906a116c7c088630cea13ba025c001075a0cd451989630d561cb442788bb146a2a8430780c71e9628b42f8804a818f00041d6833508f23304543807b13e617d40b8859f106a194c1098f811eee14fc2b5899709ae40941b840c581123ae45ba8eb68183103c58782610c8e27343128bad17722ab424140bf800221f41d6843d0f0e043c57e87f881771cb435588bb1082210c73e8419135e13741f28d770331029e0008229043e395c276409d814e103c58783c908ba120c24286450c8607d404e40a78002029c0598035147d029e000803514810276214882a811728cc4b180e3146102261a3800080ef10c463d406f8caa1e9c12140658cea022a02ecb910325016e2328980809723fc1c0401ba09a09f2003c05904260052002c6831a19000600280070dfe000400d883d115e226447d83990f7e14cc46b890f0f8a2dc423a8a70803700140008007118205cc6644001800e00140a089b700023dfc4e7883c8003001c0a0887d00ba026c0004007800a0e54003883d00361f141ce839911ae22bc191804b017e1d243c0887d152e0a540ee8f8103c612ca025c0070036000441e80050f8a0e64457887d073a235c19188d304220e540448c5f0f0217e43a980cd110e276419484150096027431d86530326165433c845b0e0d012e002839510fa0c8c21e810a8037001c41e8005003623ec46b804b000e20f4002801b11f6030446b401b800a0e5400d805b14fa001c337883d03e620fc2c68065094e01bc2b2888680df1d1c3028c8b03e6077c12f806b020e005c0a28c570175019602d81f3000e01dc188405b800e000443e8587163600fc22d867509ca21a2003c005072a016c51180a705b6001c191887d00de0014053800710fa0b6c02d8a23000201945ab80891449029e00280a71992012c00280a71992030600085fd0ea60a143348304814f043402d820d12be029c0f98a1d0be20b1c5a9805b10be01ac69a40a790fa000405386750cf2194c71840a780b600044a0803f90fa00fa02dc005074206f41cd801b13fa00140de839b003621f4191839500b601be17180bf07be38a422d82950f01016e00281bd073621f4000805b00cb19d433c86531969016e630885e803721f41918f25053e077c7c081e30e9200042fe90230d4e018c7ae400d952e22ca002c05b00360034032800500de029c1e7804d067a1cd412788210d7a053c4f384751ba9029e35e83e280df0014032805b00de0032051cc8504f231c2037c73500de0cf441086bd098a18143a28a15029e041c23a89950726340c2d1816910220dfc06f82d312b101be35e85db01460eec6228c92800b019416b801b00de24fc37a800501d901be00d82d700ca016c0a4800d0c0a285407488210e8a0bbc39a86bd103618dc06080c5018e33f40dc81d71572051428987250e3e0de43df8b0880cb003402d887d00ba06e40ec8141009a279c0748065026a11c404a88210e6a1af462b86a11d3e0c8403a815f17fe095c0fc87e51c410196006805b0282017402689e701d20b5c410801b00ca0bbc00687350d7a24fc40d863719fa135c06b80a700de129a06bc93f048d029e0028a1d0c7e0c02037c83d0f8a2dcc41f405d90fa077c1db8c1d00ba02542388107087a12b42658321032a086c0cd405d90421cd435e8533002a1f7480782570a161fcc7c88a9701be132a002c00512c60174516405b8036003402d8211107a01bc45781f31e3e20fa037c05b00de006c00682d700ef084441f863f107a01dc5ee87c480ef1d1c43e8c8b1636077c05380d708da070408a8d0500ee1fca08ac46d0e8e1e7441b86cf0f4a1bf427a84eb0631035e58d8c8b0e8e19e443e825f0c1613942e4886908b601de1db819280b701dc00d800d0da207cc02d820d1446286c50e863f0cf2136459083011c6a117c230811480b707cc02d82350342083c0d68679164235e4172885f08be118427f87050f8e1bb202dc1f301ae016c78f8a4c80b707cc06b86d11e3e035c4b58c850f82016a025c7470c0a1b54178804b077616146698fe300ea076c17a40d792ce277402e8a3a81a3) (q (ReplayFast.packedGroup 6 0x53c0858bad099a031a092c06901ba00ca034c0d700d2090459080d700d2090409d8033024a06b413d8297041e311c0c0823501d2032411e821d05263ac4097412580d202ec019406981ae04940c0813b0066049c0d68235013a014410e806902f9049e0d68181046a072410e829304f60a5c2c9832f1b460014028823d05721d7469486f2824b00cc04dc87d0135048e2c6838082430004410868a823b06244fc411980021cdc35e8821022a169412b82271c421db42d0411780020cd41d78743189a3bc41bd8e1f1de6210a08ac001106a2b9a084c0010b4a087c3dd41019042160204bc0010d7a3cda049c0970126182a07bc73d0d8a1f4408489eb100e34b40da8fc9182503b60008e5707a601d206bc00101ae00cc39e882101d202ec076893f009a040435e87451e6e315c4f3814f098a01d42a58093064a042c2ca80f710821e1c5e287f709ae1efc2dd8fac82171484343875a8203035c01980bb01da24fc080810f05ee210c07b8c35108606144e4810b0792105c51d80050b1a303c10a87c9051e048a085ca2b145a05745184101817603a4410873d0d8a1f446968a0d019203dc1f9884081ef0a9431f882681930004410873d087e095c362814f1a5a141c02080e9066a20d42d2868702d6042431980c9032e2a1a076c00100660cd4410873d03d618141d880e5829e093c0eb8fe7020e116c0a280e10a0e0d5c64b40bb800203a419a88210e7a17e405d80e5009a081c82c84bd01da0bbc0798e570b8e172c6a48e7310361c643fb40f3800217e419a88210e7a012c364825716f62b7c484869f081a2652076c5f90e7a194c08c804b0d0e2dea074c00104a20ebc0e140e580021cf42fc891f066a2084362843f029e095c02580f7011a08dc72b8a871a9227aa05dc00109920cd439e81490175037e39e853310f2316c11c831b064201d400a85672065026e000809b00861e0206bc03301ae03762e7800081af21f4028809b013a043c421840700021cf419a83ad049e022c41080bd06da289c1198a1e81a7000451a8a0714621ccc42740c78f7e403a05dc0ef0762093c4da409d80021cf419a83ad049e20843628d2d098a053c2838041144d022e000833503d61822040c1ad0b1e2b6203ecf190001016e16389f6806700cc02d80c701d900ce02d80c7048200cc0d08e2900da0872037c30d058209ca02dc06f018e016c7d58b2080b701bc06380330102027403e805b0066031c0378081013a034c03ec0011456259c52182a500fa1cc45048b3f1cf1016e22e808b07922c3c5f78e2900b625240fa855b1ead02760f98032810301bc06380330da21d5c05d808101a61174207808b1d720f24587896b0139034e0378963145a18fc2c78845108210842118bef12a21dc40c785e3176a15644628a7902a90206515896714760a942c788451082105c20c8915176a2fbc02d894902a60f6c04086ec817733fc019406f81a6031c0378977146629047d58a4d081e1364242808b000a045a037c06f0e621cac06980c7006601b406b800100da08b41d78a511cf22b2c50087bb04d61bf42038189101e211431d85f280df034c0638033139201b406980c700661b4405d83f71af21f043598aed173e38a43418fad1e3a176417685eb02ca23fc492893b0a5e1d8a036c0010e8e1afc41a879d00de3734159818d0dee13ac03a822701ca16941648237002a0bcc03640d79412281c7038bac81773e3451a8a4312f602ea069c2010065031e019807180020eb40298747006a0134063807108861c447bb84eb1f02141428f40c78002014c01a804d0e8e21f454b89d7093222ac27a831b0a3e373463b4099800221f419a83ad19822a5c4eb84f90cca274c67685d50ad617ec04685350df63e041b484ad0956076404c403f807e01ae000887d075a01c40ee86591eee2a3c7c0403f8002014c01a804d00d61d1c43e8a9713ae22ac24c865509ea0c6c28f856b0afa1f7a01ac001075a1d1c19a8339080900ce019803f046a068409d8181041e1aac3128bad01da19d43df8263006a000441a859f0ca605dc2a3853f02422dac3d18ca31bd60232060c0011f6a012c2fc80b90d9a03cc69d8be70fce09b201fc033007e297c51f8a3112e638cc05dcb0f01160f24714809d83ea156c48a403f806600fc4bb8a3314823eac58780c1011627341e48b210f261ca201fc0330d561cb402b88bb154200fc04e800518d604040458a3a813b28ac7a58a2d093e311c2f88c0e807f0004019872d0d56183c55088bb00ae056401f80b30b3e02ec3c480050de631ac46f8419108a18ec0c1817b02fe3ed404589f50bea047c07e809d100617847cc83ed03da2c8a04ec6ab100a35b40f8880d07d61c2c42e85e481171174130403f800216ac019872d0d56183c55088bb00ae0564515808b188e063c3768c6b0b3e244421188450c76060c42c817f1f6a27cc2fa812504d209943728f1b0de100ce01f818103421aac09d8235006600d60d6829704f620146b6872d0d56183c19885791d62252404387ed01b900ce000803f03020684355813b013a165433c8b21190a17e44028263006a0d5443e863b0065027601f81810ca60684396887d01be098c093404b800217e4140403f80020eb401f8a5f146225cc0258a4b01a617c42c6810112920e041578417025a14844218a610f0e) (ReplayFast.packedGroup 6 0x9ec14b87710d562b542bc86350dda3ac44028895008e00e409d8c67016a229a01cc08904f606b411a8039179602bc26e8391115a07a4137413b83421dc437988f311be00141e8863b0c9e019c0c2817f043a098c2448ded1582298a09ac0ed000904b609680bf000a04140768e8301b6043409781ab026a0b1c4228b211476292c526842108c2108c6354135825e3a0c4ee8b6d035621044228423058625443b88c6b031e1364525412f8c7e0a94321896b1416292c5268c110ee2063a076c00107e229cc16a843901d904b600280ef017e036c0828127800a049c42289ab080e012407c83410b4a003a093ce8300ae001431d8067021e210c0c281030c8e049c072cc2b147e297c530842101c9049e0448e83021e210c6158057000a0f443718d770dc222ec74284dd113a10ec0f4891904e202d46d18c471dc631ac28140f78f0e03dc087411d94161ccc5254105820a0002033c0f90b4a019a082c73d104207ac0a784751fcd03be000883901de167c3008fb50ba6197c32d84e900ea0e14111816f133d040e3b98a4b10d6041201bc00110720cdc02f804901f214842d28037000e14fc4dd40f980020124154898d0d9a35743d0845881cb183c331400f8002001441c804917aa116c23a8863002a19d400740e18c7611da06dc001103e001205cca4d0e5a292a04fc1fb0001025600088350426151432c8655023a18e2020c00103be3ddc03a83d901d6132a019c00101c2040c0a240118e260002002c03300220014074833f000207ac19a8821072a1cf430280e48023001406e800500660e5402880110033040402680011042027406f809508e2289c7bb804109ce141c0d240118116001600c8033072a027c19f80930172014c0198395067e001453e810d1392036c1d280111415036e01989c9072a0cfc0028a7d021a28ec008c2c700021d1c3028c5700da3cdc1fb80750cea296a002c03300222724002401194220e945204005806635e400283a5188e1dc45038a0b141e1bcc1e488ff002100166bc8a2b147e28ec4e68949000a056447f8986817317c44ee83a51415024e000833501de29cc1f885fd034e26d411f82d5057607dc77580751016167c0ed838b0d3e024c61e409f80020064019809f041e0e9c52881d4813f000419a801900660e5404f80bf012202e4395872d016601f473c8b6f045a2b2c404823f099e255c0ca807519ce093418f9011059a1f7a05cc001066a00cc1ca80b900fa2dbc1168809138e35544ab40b9939224fc01980b9074e28ac51f8a3b139a001406d40b9939224fc4f989f513f627dc4e680b881b723fc63540bf94a2000205cc8ff188e31aa055ca3b0bee27d204fc001066a006401980ab079a024404f872d016727ec1d38a3e813f00040198019066a02ac04883cd013e015c36583a7145602cc51f409f80660e54329808c812327f41d38a40811b00040ad85f905021f8c124821f01720c7c13f4053841e0e940be403595fa2a1c3fc4019800200640d08033006a07541d4817d00a60604355872d064604ec11a839510fa10f43c08c5f0f0e1efc57e821d019a06b42fb829705221aac03dc08d0d022a7c03d408d8d56179428084ff00f72014370876306620cbc1814035803204ec0198395000204340d08235006a0604355807b1636322c08a81ad04f60a5c33a863b0f6602244028e450b3a0cc4197871a803300cc0488019009a02fc1ca80711d06007c49f805700b60ea45088a0f0166281a00fc0010bf2007c72b866508823ddc31082191f02088c2e583170119007e000887d196a012c00f8caf13ca3b547a98218803302fc04880188063322c0ef887d15fe307421e8cf7002a018c14d4019800201ec64580351d06077c43e8aff0cea00cc06d809f000201ec00b887d072a077c60e83350f0e00c4092856101f212b42388afd00321dfa07cc0010916217c3df82030efe201c5e780f8824b000403d8017066a3b547bb82eb01b2131c7c080eb150a27b41ba40db965a300a05fc03301220e5408a8071023224fc06980bf141e0ea44fd40d380020454035833510fa0c6c19080ad0a4201d43518abd0946005429b887b0c6102fe00080891d06046402b833510fa00cc1ca80bf087a2104421863b030a101c09284ab1aee191c22d846f1f02218405686a51856034c70388bb100a35b41d4833101b5046600086530b3e17e402585cd0ba213cc7a94115800221f40ef8c1d015a1a8c32a85211daa0c840d440ad8d0a1ed2048c0910002014c19180bf019a02b404f40cd819a0002048c033072a024402ec87d18be1e043df805d0002317c3df8781024e042443e81150ac604b44e58f810d0a0464403862e825b0c8c1688127021221f4246885f0cea18bc4038119077d04560358114812300cc1ca8090824f000419181df189e0b4432a8ed4824b015c4c7810482330004035832305a2045429b8631031233745798218822b30b4000409f80ae21046da8645145a292c04f8a4c8123000419a80910cb6056c191875309e617542e6811506d20d9c13f85170492023429d84d5101e265a08ac00102b60cd4048865b09e6175419d853b132e203c403851109aa14145138f811526005206bc7471531031e3e987f680d3167c08a403381ae04941208b2101ae04941078069006604ec39a80970d7a315c03a88210232))) (q (ReplayFast.packedGroup 6 0xf92003c037021e00e402b893f0ee626ac42181030c8e061400283d10022010c005833f021e210c21089ab0c8e06143b9800700c202845304061908610841f2891d0852245c01c804d000a20e420386ff1aee01843568ca709ae13740d284970a120792030c03913fe284c0918da308be0c2c43084871bea044c08d8ee3185e16fa005ca09147e002c5214057806e043c01c8043108218ec02680070bf212f407940538b3e20e441081210436087c363816f0cd5010e00880e9000d00de00386ff00721d5c01b893f027a001c00286c50fa226fc0294037800a001c01c8029006e013436287d1137e395c2fc804b097a134a01bc5dd000d00a6002803700b5004601c800507a211e4014893f0086043c4d588430ee606140088057018a190c5258a4f0016282a02bc0390052010c008804d000e26ac31d8abd01bd004601c8007127e043c42189ab030a1dcc002815b08f20f4439f8141070e004406286471072074415781c5031205b40b781cb0a661b1c64b85c50e42142c5a18218808700e40038029127e1bfc00287570d8a1f444df813d00a500a604d8006803705b439e8e7f1a620954283816e8017050c0e84009800a056c021887d0445001e003800b1856043c004813f00c2210442186e30c861914210802907ca01dc0618a668013001c23c800b1856043c00283d11086015c4d586430c8a0722003c01b000e00240934065800a0f441878a4c8013001441c800b1856043c1e885ab0b3e006c4208843030a015c030842100ca1b843718b03087614f4488815704161384004819b09750196615810f14be298479c806516ad018651f80571856043c00283d11082210c45d8b03030a074200dc0051072001c00d400b8eae001c01c8061127e019c2ca800b00f225ac4fb8a4b149a282c23c8159025e278a03cc039127e00141e8800b13ee292c4c78a4d0c1e27440b84067800a012641b804900ce01e4290409580722ff203cc169054207b2030c005106e001c02d8039009a05cc03c8841108a1e1c20380611cae0a8451784030fa605343bf85250b2a187203cc005106e001c01c804d0c7617e4112806105521e8454381a7030e184c3f586a680ef254463540618bf2089421a8afd168a074a02dc83702e6167c03c8049034e07b41ff89ed02fe0df40bc402b800a20dc00dc15b055a27b4103400b8b1e18fc00283d1018a21142dd8423084200ac75b88410ab201842d98925118a37dc25c801a800f002c615810f000e029c12e80391086015c4d580b7030a01dc31f86470842018449280e500b61b8426e86e3138e125c0f381e080b7001c005810f0072029c49f884304ba015c05b80771356191c07280e3188e013a005c007014e015c3ab825d016e00dc01c893f00ae00141e882430b2a18fc75b8eb9048e016c24f84210b7621040678559128e245403085b300162f5c5df8925118a09f42bb8094816f00e44fb8a3b1496092452640958a6202da003c0a7000a11e41c3800700ef30ac087800507a2210c02b89ab0c92191c0e44007800a065c41b8039014e24fc1c3814108f205cc0628109000e02b42908095026e01da062c63f018a21020e4c1d111760ad452f8a611e723e2a0cbc83708d60a9c10c40c58b1e18fc00283d1108a16ec161802b0ab203120abc841108606142d588bb04821b8c21d81e11222002c27040a7800a04ec0e482448027001441b800502e605040cb815702b600e42348f0509b6004c13a84ab09521a6c053413f9856298479c813e84930e9c071424780721ea409e42459cae0232121c039000a0f444fa8a3f14822fbc4e885f502e100de01b80048373116c0dc41518cb6197c0dd815100e905860b988390b3e206a044c08902c10006146800084830224143423f898e000211cca6d000108de676800084670d7c0004231898200020bcc179000107ae0f58000845f2d44000422d89020002115cb6f000108a613b8000844f272c000422585020002111c6d7000104460888000811f023c0004221903e000210fc9a10001086e28c800081b303640004219959a000210bc219000106ce0d98000841b0f1c000415782ae0002104c47d0001081e6e3800084030acc00041fb8bf600020fccf77000107de3f1800083e323f400041ed95360002021c043000107a63f0800083c71cec00040bd817a00020f0c089042d07766a4800083b739cc00041d9933e00020e8c0891139072e65d800080bf017c00041c98c5600020e2cb390001070e18380008383331c00041bd916200020ddc385000106e677b8000836b2e3c00041ab811221da0d4cb850001069e6ae80008347133c000419d961600020cdc089114906660448332832f3304000419595ea00020c8c8490001063e46a8000831b0eb400040f181e20002075c0eb0001060e19a800082ff0db4000417b86e600020bbc375000105d61b7800082e70cdc0004169886e00020aec4390001056e217800082ab0da4000415386ca00020a8c22f000105261138000828b08b400041418782000209dc3af000104d61d88000825b0f0c000410d809e16342bc404f949a299c2c68ad5009d036e00088370f3a1afc16f82b307ad02be50587311499014e29080668073001401c804780020ce462b8298807304b409a80db030202fc029817d047a06b406d820f021a00141e881050342) (q (ReplayFast.packedGroup 6 0x2a5c0f8400f809601140078007005e00b405c8039004a002408788430b1a368c2bc804f0e5a298451f84211215013e025802f008a003c003802d0172002401c858d0af200940278a40801300e40128007000a1d5c024863f058e37a475c8db50012156436c82c31229012e0168007012a1cb45b64045800e3a0c002815b08d221f41134023800a20dc011402f800e060439681a0805b001c0538e82801f001c01c80b30e5a0242003c02d001e00bc0038037904200e40ea81ad0bee00140518036805b003c003802f005a098c642800f000e00bc010820f035a00e40ea81a1005a087471484610ee21acc307808511b62d5c576882311e213f45cf82630bee08d4158829704ba37b43a3808701fe033c693402d804200141158049005332143df874701b5008601c800502b606340ce8023042e06d46ba88071ec22c52007c007007200140b9800f072a0084014808f00760cfa014c021001e001c01c80290122001c1ca800502e600e419f8145034601f41158ce712ba271a014c395007206d4002817302b606540ba819d004635d44038f61045900860078395000e00e40028173005a0cfc0ce815b152e05d40fd8bf4801f008402f8045005200e4003800f03d20094368804b1a7a00460328011149d012e0258a3a80cb030c0a3899b077100ee002815b007220840c6819d042e06d401d8b1480bf0084007800700521cd404b800502b61af401c8173031a11a410b81b503122ffa022c00f000e001401bc73510721af40b981910b4a052412b8bb712b2006c3ee815d188a0ffa014c007001e0c740078005106e00da010c00f0992001a008c63f1d7236d40688de8801f003c01480110be211fc2d5800507a20084022810d0f56127c3598e290c1e118402f4045893e00e42f8847f0b56001c36889ff14ce1dc46bc858d09b215e41c086350842029448688430f0e07d422d8045142601bc08d81130b7e3b8c27f84e2808b00e40028173028a04ec0c781a3071900865208a431af20082007c757005217c423f8045093e003c31f8eb91b6a091c5f789511bd20b0c3b886350ab20f92007c0070f3a001441b86bf05be03e42d2800f080e069c0708844808b00a42f88011000e0114036405f8c6a1bcc4cd88411086191c239404b8b5600e40558044805300440038039000a05cc014802f149a25ac51d8d5f1ea2293c3b88b9f15da35e46238c851e3a1d1c106823b09fa17ac0268a0b0a3e24941c884eb0dba02a414486c302920812017c1f3000d00b60a287490466270454b80f1037500a60088007005a1afc3ce8039000a29344fb8a3b127e1dc46bc8049000a20dc1e88c851642319c2ca86790f7e03f46dd886e802311e40038005032a00bc00880290bee16ac0228839004700140ad8039059e085a008c02f000a056c23c8007106e004401180458072009400283d10c7e163c75c82c7108237a452a8559035500be002800708f20654017809900c9010e0a885d4805f001c002819507a200b45268129005d00b667f8006805300e400283d113fa039c4ff4011807233fc49f40098b1e17dc3c74007800e060400481ad005208745de8235008a05f40a18011005a0f92008c04b000e00441078029043a1eac44186350d02217a016c039008a0134003817d008600a41498009035a0754008820f074e17dc0c0800502e635c40e780d5023e03ec39e8297005a38fc604830904d2116c26b86e3104206943c38fc10725012e0038011188e083a022c043000e00441078009035a00e40ea8029043a1eac0c08bbd05260e9c2fb8235000a0f4412e81b915ae218c022804b0c6a239c1f281cf1049012e11a81cd035e124c0444043800e00441078009035a00e40ea8029043a1eac0c08bbd052617dc11a800507a2068415f8263173e183c5ab8e29104606c446f8043028637b43dc82e70b2203545318aaf0c1a16f2021c00700120044107802905260684307821d0f562d5c71481b1010a236c15f882311e22e7c13181ef01020ac2016c1cf18661222014c757000e00240d6803903aa17dc0028049027a001c00481ad00720754008820f030217dc0028049166a163c4a887570d56274430785eb100a249400283d11642067c6334011802200e4004800502e600a4410818d162a040405e4029805a0012008c00502b6002401c887d031a11a40ce801103f2089c40381e300e603d40d4401390fa07f2008c00502b6010c2348226801300e400381d50012083c00980290dfe00141e889510b2a19e42fa8b2118de2b5410a871c801300a40048010802700a400980050ca6014a014c0130052001c1318c84803f01340c6801e8053001c0d08013052608740c0800507a2098c42f8e2713a20afc3078e29036202c2009c00b0052001c3ab81810072075400283d103421aac009820f13a2183c4a886f30bc623c4025817d0b2a19e42fa8b2118ce201405a819911de21bc10585510515012e014800500be395c015c6791dd2012a009c0130055018641c81730ec9015e41c817305fa02b431940438072001478282ad031a06244f68176806f00140ad8039104206344b84011904200e4002815b031a081c2348b1513da23a2005c00502e620dc3628039104208bc15482570202181c2a68153145d001e0088037021e015c4218773135606140038643054a18fc2108a4f0186) (ReplayFast.packedGroup 6 0x30002001400e800a800b001c002831d00110006001800500121cd404b86bd18ae01d400388af0002208418e814f098a042c00884cd185201340d2400780120374002c007000a000c00680090262177407b400d801a001e003800b800a000c0058db5107d00360018009013a04c2003c0030016003c457883f188e004c4438767001a29740028007089e127c0b283e4801b000c002800708b6002c00788af001220fc0068013002e129c41c801d110e1d9c22788431356059439384070c7615b45178be514fe27b400d82590029005e2b780048027003c06480088023000c004873d03061814410813503d60414127814f094e075c0198aa31759003e004818d022a014400c400b8026003c00881730016002439e80e90bf2013425e85230cf203cc72b85cb10be07740ed8bcc8027004400488210b3e20e403481610436014c10f86c70cb6197c0b781d900e9004600780bb0011003e04d8008801b03a4004400b81da027c00581350125002e045800980060024005800f001a19e44bf822b0051003e001800b094e00342da88ae801b01c4004400b80060024005800d009213941068047001e2e440d3883917ca059c0c481c300e9003e3a387b10caa13d4021823701fe32bc0db400d801600243a384f7004a00b2005c003094e002c457800d00da0022005c03f0013000c002866f0ece1aac00488af001e002c41f801111ae1cbc60888ed17de00140038727164100460078c85000600143b38009001e002c41f863f115e19bc35587cb017e24fc638870111da2c8442087950025002e00786790022002c64287bf0056395c0b487a305422cbc5b3400f800619bc004800f115e00440248887188e35e400b8f270de5005e0018005107e005c4d58005000e191c3248428802f001400188af089e1d9a007c003002220e4004866f01de003c02d888704a6194c2cf863302663822009c0070e4e0012008c003001222bc253845d1642000c0088017009a235c00488af094e00343b38835002620fc2cf8653042617e45f381f7150e34ec3f880c0802f000c00888d700121d9c09a8093107e004e0028003115e129c5878003000a001c337872f0d5623b43b88c110c9210a431286830d021bca008c0030012004405f8013115e129c00686250cea000c3a980170a4204e43d1831f1799005e3a9813b0212060c41a82130c5e18cc2a3818909b6005c00a824d1dce0e3c543818b0395005e09d81bf133205aa009c005000620fc4578377094d00460018009115e129c2da800f8ca604ec046400d8006268a004c003001221f40078011001a19e400b84e5003e056c0c6819d0026201c0f1803d1629007e0ad812d03be2b74256401790fa20dc009c15b031a11a411082ad1e0a12ac25689ed031208a2008c00302b621f4009822709ca01fa007c0030012129c006800f11ae19e400f8011000619e433787670e5e20fc2c787c5127e1ecc00b85e50a0200846338ded00a900862318866802f000c33786790ece1ecc2c786ab0f961f34402832f00aa319a008c18d10fa2fac0188b1b002e004200fc00305fd00460c6818300222bf43e987e5186e041c23880411012201c1c48561179e1e0a008c18d030621f40088a870f42064c03180eb01b23e0411f81770afe1e12008c87d031a077c60e8183024a15742b08741179e080c40381bd02fe123c095400f8006002400684a710fa05041918679087a317c57e82fe801b03340a5801e8017000c4bf400982320024024883902b605cc43e818d1e0a04540ff8189039500260038003094e046441f866f0ece1aac0c681150012221c00e84e50016235c397893f0b1a01ea005c18d00b900260c6806b10fa08c455e80d30069001e00188d2800b0844001c009001a000c00880368007000c0068009000e03a411e4003801a000c264803a800700140068009000e0f44001823c80130024006800b0076001418e80070e56025c35e817318ae053c0d3807508ea057c5ff8149176e04444ca81c1038d002e0088009801e001c004810f0016047442189ab080e18ec31f800d000e1cac00280210d9201840b6814e80430034003872b000a169402c8057029e1b1c0b7400b801e00e4004810f009a00342fc84bd182a03ca004c00f000e00e4005893f023a008419f80088043008c005c00b0019003e022800e80231324006400f801a003c0878116801f1774006c00f000e001400681a10e6208340be400d804200bc00786d1000e012c05783b3001a163c31f804f00be16f442280270846004202fc007015e00e45b685f70105013e003872b000a20dc35f82010f3a315c06b82df0dee0c940d380750292031c0b1801508ea2f92006c021000e012c01780af0072003c00281731072013c033800d127e017c420817b03661e1c11c804302dd003600281a70caa003202fc0070e5600e40028173019606242e1823909ae0822027c0051072001c057800f02e618ec024804f001a05ec0d9823902ce05bc54b8042801b00e402680070e5600140d38169001a1ec4669814900863cfc34881b6809f00e40028839127e0124003872b02e6032c0c4804f00ae08e42c58d270411013e0aa800c80970114007400d800e1cac002816902ba0032022c20d00090086007802f0041010e36080d6805f07cc007402d8b3e010a012c0f103f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458691 : (runProg 6 (evenMask 217) (s2458691,get4 s2458691 0) p2458691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h43 h58 h59 h61 h63 h64 h91 h100 h107 h112 h120 h122 h127 h188 h191
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u104 := (R u120 (R u112 (R u100 Z2054 100) 112) 120)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458691 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2927 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z834 65),Z4029,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1478,(R u100 Z2264 100)⟩,⟨⟨(R u7 Z296 7),Z3318,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1000,Z1601,(R u63 (R u43 Z2399 43) 63)⟩,⟨⟨(R Z495 u27 27),Z3603,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u71 Z1153 71),(R u43 Z1763 43),Z2600⟩,⟨⟨(R u6 Z650 6),Z3934,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1360 91),(R u71 Z2000 71),Z2750⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 (R u91 Z3040 91) 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z4056,Z875,Z875⟩,Z1496,Z2304⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3376,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1039,Z1626,(R u112 Z2484 112)⟩,⟨⟨(R Z551 u140 140),Z3665,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u120 Z1204 120),(R (R u100 Z1850 100) u104 104),Z2642⟩,⟨⟨(R u7 Z691 7),Z3954,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1391,(R u121 Z2098 121),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,Z4096,Z911,Z911⟩,Z1518,Z2336⟩,⟨⟨(R u65 Z403 65),Z3443,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u6 Z1076 6),(R u1 Z1656 1),(R u121 Z2522 121)⟩,⟨⟨Z574,Z3854,Z574,Z574⟩,(R u121 (R u91 Z1258 91) 121),Z1889,(R u100 Z2681 100)⟩,⟨⟨(R u71 Z727 71),Z3980,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1412,(R (R Z2142 u58 58) u170 170),(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z953,Z4148,Z953,Z953⟩,(R u63 Z1544 63),Z2363⟩,⟨⟨Z450,Z3521,Z450,Z450⟩,(R u7 Z1116 7),(R Z1715 u36 36),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z610,Z3908,Z610,Z610⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1940 70),Z2719⟩,⟨⟨Z786,Z4004,Z786,Z786⟩,Z1440,(R u43 Z2185 43),(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2936 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z4035,Z847,Z847⟩,Z1482,(R u100 Z2269 100)⟩,⟨⟨(R u71 Z302 71),Z3322,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1004,(R (R Z1613 u64 64) u160 160),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨(R u91 Z512 91),Z3611,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1163,(R u100 Z1778 100),Z2613⟩,⟨⟨(R u70 Z664 70),Z3940,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1369 91),(R Z2005 u104 104),Z2758⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3101 u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z4061,Z882,Z882⟩,Z1502,Z2315⟩,⟨⟨Z368,Z3384,Z368,Z368⟩,Z1048,Z1634,Z2488⟩,⟨⟨Z555,Z3743,Z555,Z555⟩,(R u57 Z1223 57),Z1863,Z2646⟩,⟨⟨(R u7 Z700 7),Z3962,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1395,(R Z2112 u107 107),Z2786⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3187,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u91 Z926 91),Z4114,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1523,Z2348⟩,⟨⟨Z417,Z3470,Z417,Z417⟩,(R u70 Z1089 70),(R u65 Z1673 65),(R u121 Z2529 121)⟩,⟨⟨Z578,Z3896,Z578,Z578⟩,Z1270,(R Z1900 u69 69),(R u120 Z2686 120)⟩,⟨⟨Z735,Z3984,Z735,Z735⟩,Z1416,Z2158,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z963,Z4155,Z963,Z963⟩,(R u91 Z1561 91),(R u112 Z2368 112)⟩,⟨⟨Z457,Z3546,Z457,Z457⟩,(R u7 Z1124 7),(R u100 Z1721 100),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z618,Z3914,Z618,Z618⟩,Z1312,(R u70 Z1951 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u1 Z800 1),Z4010,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R u43 Z2194 43) u59 59) u171 171),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2940 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z4042,Z858,Z858⟩,Z1486,Z2281⟩,⟨⟨(R u71 Z310 71),Z3327,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1022,Z1618,(R u112 Z2467 112)⟩,⟨⟨Z529,Z3635,Z529,Z529⟩,(R Z1187 u56 56),(R u100 Z1828 100),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u70 Z673 70),Z3944,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1373 91),(R u57 Z2072 57),Z2762⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z3137 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z892,Z4083,Z892,Z892⟩,Z1509,Z2324⟩,⟨⟨(R u1 Z377 1),Z3390,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1060 6),Z1638,(R u57 Z2497 57)⟩,⟨⟨Z560,Z3810,Z560,Z560⟩,(R u57 Z1235 57),(R Z1875 u5 5),Z2656⟩,⟨⟨(R u7 Z706 7),Z3968,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u91 Z1404 91),Z2122,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3205 u122 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z933 91),Z4120,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1529,(R Z2355 u48 48)⟩,⟨⟨Z431,Z3491,Z431,Z431⟩,(R u70 Z1097 70),(R u65 Z1684 65),Z2541⟩,⟨⟨Z596,Z3900,Z596,Z596⟩,Z1275,(R u6 Z1912 6),(R u120 Z2691 120)⟩,⟨⟨(R Z761 u48 48),Z3990,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1428,(R Z2166 u122 122),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 (R u112 Z3304 112) 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z976 u148 148),Z4165,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u91 Z1566 91),Z2374⟩,⟨⟨Z466,Z3557,Z466,Z466⟩,(R u7 Z1130 7),Z1727,Z2583⟩,⟨⟨(R Z627 u69 69),Z3922,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1319 u122 122),(R u7 Z1971 7),Z2733⟩,⟨⟨(R u1 Z809 1),Z4016,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1457,(R u43 Z2226 43),(R u120 Z2903 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z2944 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z4049,Z868,Z868⟩,Z1491,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3353,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1032,Z1622,(R u112 Z2474 112)⟩,⟨⟨Z537,Z3645,Z537,Z537⟩,(R u120 Z1196 120),(R u100 Z1839 100),Z2632⟩,⟨⟨(R u70 Z679 70),Z3948,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1387,(R u57 (R u43 Z2080 43) 57),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z3150 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z4088,Z897,Z897⟩,Z1513,Z2328⟩,⟨⟨(R u1 Z386 1),Z3417,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1069 6),(R u1 Z1647 1),(R u57 Z2505 57)⟩,⟨⟨Z565,Z3817,Z565,Z565⟩,(R u121 Z1251 121),Z1881,Z2677⟩,⟨⟨(R u71 Z720 71),Z3974,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u91 Z1408 91),Z2135,Z2796⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z3209 u122 122),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u91 Z942 91),Z4135,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1533,(R u112 Z2359 112)⟩,⟨⟨Z440,Z3501,Z440,Z440⟩,(R u70 Z1103 70),Z1698,Z2553⟩,⟨⟨(R Z604 u5 5),Z3904,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1924 6),Z2703⟩,⟨⟨(R u112 Z775 112),Z3998,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1433,(R u43 Z2175 43),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 Z3308 120),(R u7 Z286 7),(R u7 Z286 7)⟩,Z986,Z1587,(R u63 (R u43 Z2394 43) 63)⟩,⟨⟨Z472,Z3583,Z472,Z472⟩,(R u71 Z1146 71),Z1736,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z641 6),Z3928,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1353 91),(R u7 Z1977 7),Z2745⟩,⟨⟨(R u65 Z824 65),Z4023,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1468,(R u112 (R u100 Z2260 100) 112),(R u120 (R Z2909 u104 104) 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2928 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z837 65),Z4030,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1479,(R u112 (R u100 Z2266 100) 112)⟩,⟨⟨(R u7 Z297 7),Z3319,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1001,(R (R Z1609 u64 64) u160 160),(R u63 (R u43 Z2401 43) 63)⟩,⟨⟨Z501,Z3606,Z501,Z501⟩,(R u71 Z1155 71),(R Z1769 u36 36),Z2601⟩,⟨⟨(R u6 Z651 6),Z3935,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1365 91),(R u71 Z2002 71),Z2751⟩⟩,⟨⟨⟨Z35,Z3052,Z35,Z35⟩,⟨Z876,Z4057,Z876,Z876⟩,Z1497,Z2305⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3378,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1041,Z1627,(R u112 (R Z2485 u104 104) 112)⟩,⟨⟨(R Z552 u140 140),Z3668,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u120 Z1207 120),(R (R u100 Z1851 100) u104 104),Z2643⟩,⟨⟨(R u7 Z694 7),Z3957,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1392,(R u121 Z2100 121),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z919 u27 27),Z4097,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1519,Z2337⟩,⟨⟨(R u65 Z405 65),Z3445,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1077 6),(R u1 Z1658 1),(R u121 Z2523 121)⟩,⟨⟨Z575,Z3866,Z575,Z575⟩,(R u121 Z1260 121),Z1890,(R u100 Z2683 100)⟩,⟨⟨(R u71 Z729 71),Z3981,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1413,(R (R Z2143 u58 58) u170 170),Z2818⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z954,Z4150,Z954,Z954⟩,(R u63 Z1549 63),Z2365⟩,⟨⟨Z451,Z3522,Z451,Z451⟩,(R u7 Z1118 7),(R Z1716 u36 36),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z612,Z3911,Z612,Z612⟩,Z1296,(R u70 Z1941 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z792,Z4005,Z792,Z792⟩,Z1442,(R u43 Z2188 43),(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2937 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,Z4037,Z849,Z849⟩,Z1483,Z2276⟩,⟨⟨(R u71 Z303 71),Z3323,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1008,Z1615,(R u112 Z2462 112)⟩,⟨⟨(R Z522 u107 107),Z3613,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1168,Z1784,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u70 Z667 70),Z3941,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1370 91),Z2064,Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3102 u122 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z884,Z4077,Z884,Z884⟩,Z1505,Z2317⟩,⟨⟨(R u1 Z370 1),Z3385,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1051 u69 69),Z1635,(R u57 Z2490 57)⟩,⟨⟨Z556,Z3746,Z556,Z556⟩,(R u57 Z1225 57),Z1866,Z2647⟩,⟨⟨(R u7 Z701 7),Z3965,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1400 u27 27),Z2117,Z2787⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3194,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z928,Z4116,Z928,Z928⟩,Z1525,(R Z2351 u48 48)⟩,⟨⟨Z421,Z3471,Z421,Z421⟩,(R u70 Z1091 70),(R u65 Z1676 65),(R u121 Z2531 121)⟩,⟨⟨Z579,Z3897,Z579,Z579⟩,Z1271,(R Z1901 u69 69),(R u100 Z2687 100)⟩,⟨⟨Z739,Z3987,Z739,Z739⟩,Z1418,Z2161,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z3301 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z972 u148 148),Z4156,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1562,(R u112 Z2369 112)⟩,⟨⟨Z459,Z3550,Z459,Z459⟩,(R u7 Z1126 7),(R u100 Z1722 100),Z2570⟩,⟨⟨Z619,Z3917,Z619,Z619⟩,Z1316,(R Z1952 u104 104),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u1 Z802 1),Z4011,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R u43 Z2195 43) u59 59) u171 171),(R u120 Z2896 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2941 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z4043,Z860,Z860⟩,Z1487,Z2283⟩,⟨⟨(R u71 Z311 71),Z3328,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1025 u5 5),Z1619,(R u112 Z2468 112)⟩,⟨⟨Z532,Z3641,Z532,Z532⟩,Z1191,(R u100 Z1829 100),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u70 Z674 70),Z3945,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1374 91),(R u57 Z2074 57),Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z3138 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z894,Z4084,Z894,Z894⟩,Z1510,Z2325⟩,⟨⟨(R u1 Z379 1),Z3412,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1063 6),Z1639,(R u57 Z2499 57)⟩,⟨⟨Z561,Z3811,Z561,Z561⟩,(R Z1237 u27 27),(R Z1876 u5 5),Z2662⟩,⟨⟨(R Z709 u143 143),Z3969,(R Z709 u143 143),(R Z709 u143 143)⟩,(R u91 Z1405 91),Z2124,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3206 u122 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u91 Z935 91),Z4121,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1530,(R u112 Z2356 112)⟩,⟨⟨Z433,Z3495,Z433,Z433⟩,(R u70 Z1099 70),(R u65 Z1685 65),Z2547⟩,⟨⟨Z599,Z3901,Z599,Z599⟩,Z1277,(R u6 Z1914 6),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R Z763 u48 48),Z3993,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1429,(R Z2167 u122 122),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z3305 120),(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z977 u148 148),(R u91 Z1571 91),Z2380⟩,⟨⟨Z468,Z3559,Z468,Z468⟩,(R u71 Z1139 71),(R u100 Z1730 100),Z2586⟩,⟨⟨(R Z628 u69 69),Z3925,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1320 u122 122),(R u7 Z1973 7),Z2736⟩,⟨⟨(R u1 Z811 1),Z4018,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1459,(R u43 Z2227 43),(R u120 (R Z2906 u104 104) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u121 Z2945 121) u122 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z870,Z4050,Z870,Z870⟩,Z1492,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z315,Z3372,Z315,Z315⟩,Z1034,Z1623,(R u112 Z2480 112)⟩,⟨⟨Z538,Z3651,Z538,Z538⟩,(R u120 Z1198 120),(R (R u100 Z1846 100) u104 104),Z2636⟩,⟨⟨Z682,Z3951,Z682,Z682⟩,Z1388,(R u57 Z2081 57),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3155 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z4091,Z898,Z898⟩,Z1514,Z2329⟩,⟨⟨(R Z391 u137 137),Z3425,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1071 6),(R u1 Z1649 1),(R u57 Z2506 57)⟩,⟨⟨Z567,Z3823,Z567,Z567⟩,(R u121 Z1252 121),Z1883,(R u120 Z2678 120)⟩,⟨⟨(R u71 Z721 71),Z3975,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u91 Z1409 91),(R (R Z2138 u58 58) u170 170),Z2797⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3210 u122 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z947,Z4137,Z947,Z947⟩,Z1534,Z2360⟩,⟨⟨Z442,Z3505,Z442,Z442⟩,Z1105,Z1699,Z2554⟩,⟨⟨(R Z605 u5 5),Z3905,(R Z605 u5 5),(R Z605 u5 5)⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1925 6),Z2704⟩,⟨⟨(R u112 Z778 112),Z4001,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1434,(R u43 Z2177 43),Z2844⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u112 Z3309 112),(R u7 Z287 7),(R u7 Z287 7)⟩,Z994,Z1589,(R u43 Z2395 43)⟩,⟨⟨Z474,Z3585,Z474,Z474⟩,(R u71 Z1148 71),Z1744,(R Z2592 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3929,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1354 91),(R u7 Z1978 7),Z2747⟩,⟨⟨(R u65 Z826 65),Z4025,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1475,(R u112 Z2261 112),(R u120 (R Z2910 u104 104) 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z840,Z4032,Z840,Z840⟩,Z1480,(R u112 (R u100 Z2267 100) 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3320,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1002,(R (R Z1610 u64 64) u160 160),(R u112 Z2410 112)⟩,⟨⟨(R u91 Z503 91),Z3609,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u71 Z1156 71),(R u100 Z1773 100),Z2606⟩,⟨⟨(R u6 Z653 6),Z3936,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1366 91),(R u71 Z2003 71),Z2752⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3099 u122 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,Z4058,Z878,Z878⟩,Z1499,Z2306⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3380,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1043,Z1629,(R u112 (R Z2486 u104 104) 112)⟩,⟨⟨(R Z553 u140 140),Z3670,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1210,Z1852,Z2644⟩,⟨⟨(R u7 Z695 7),Z3958,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1393,(R u121 Z2107 121),Z2784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z922 u27 27),Z4099,(R Z922 u27 27),(R Z922 u27 27)⟩,Z1520,Z2339⟩,⟨⟨(R u65 Z409 65),Z3446,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1079 u150 150),(R Z1661 u161 161),(R u121 Z2525 121)⟩,⟨⟨Z576,Z3868,Z576,Z576⟩,(R u121 Z1261 121),Z1892,(R u120 Z2684 120)⟩,⟨⟨(R u71 Z730 71),Z3982,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1414,Z2147,Z2819⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z957,Z4151,Z957,Z957⟩,(R u63 Z1550 63),(R u112 Z2366 112)⟩,⟨⟨Z453,Z3524,Z453,Z453⟩,(R u7 Z1120 7),(R Z1717 u36 36),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z613,Z3912,Z613,Z613⟩,Z1306,(R u70 Z1949 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u1 Z795 1),Z4006,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1445,(R (R (R u43 Z2191 43) u59 59) u171 171),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z2938 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z4039,Z854,Z854⟩,Z1484,Z2278⟩,⟨⟨(R u71 Z308 71),Z3324,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1013,Z1616,(R u112 Z2464 112)⟩,⟨⟨Z527,Z3632,Z527,Z527⟩,Z1174,(R Z1798 u107 107),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u70 Z668 70),Z3942,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1371 91),(R u57 (R u43 Z2067 43) 57),Z2760⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3104 u122 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,Z4079,Z886,Z886⟩,Z1506,Z2318⟩,⟨⟨(R u1 Z373 1),Z3386,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1053 u69 69),Z1636,(R u57 Z2493 57)⟩,⟨⟨Z558,Z3749,Z558,Z558⟩,(R u57 Z1226 57),Z1869,Z2649⟩,⟨⟨(R u7 Z703 7),Z3966,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1402 91),Z2119,Z2788⟩⟩,⟨⟨⟨Z188,Z3198,Z188,Z188⟩,⟨(R u91 Z929 91),Z4117,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1526,(R Z2352 u48 48)⟩,⟨⟨Z424,Z3472,Z424,Z424⟩,(R u70 Z1093 70),(R u65 Z1679 65),(R u121 Z2532 121)⟩,⟨⟨Z580,Z3898,Z580,Z580⟩,Z1272,(R Z1904 u69 69),(R u100 Z2689 100)⟩,⟨⟨Z745,Z3988,Z745,Z745⟩,Z1420,(R Z2164 u122 122),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u112 Z3302 112),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z973 u148 148),Z4159,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1563,(R u112 Z2371 112)⟩,⟨⟨Z460,Z3553,Z460,Z460⟩,(R u7 Z1127 7),Z1724,Z2571⟩,⟨⟨Z622,Z3918,Z622,Z622⟩,(R Z1317 u122 122),Z1958,Z2730⟩,⟨⟨(R u1 Z804 1),Z4012,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R u43 Z2196 43) u59 59) u171 171),(R u120 Z2898 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2942 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z4045,Z863,Z863⟩,Z1488,Z2289⟩,⟨⟨(R u71 Z312 71),Z3351,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1027 u5 5),Z1620,(R u112 Z2471 112)⟩,⟨⟨Z533,Z3642,Z533,Z533⟩,(R u120 Z1193 120),(R u100 Z1833 100),Z2627⟩,⟨⟨(R u70 Z676 70),Z3946,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1375,(R u57 (R u43 Z2076 43) 57),Z2771⟩⟩,⟨⟨⟨Z88,(R u121 Z3148 121),Z88,Z88⟩,⟨Z895,Z4085,Z895,Z895⟩,Z1511,Z2326⟩,⟨⟨(R u1 Z382 1),Z3413,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1065 6),Z1640,(R u57 Z2502 57)⟩,⟨⟨Z563,Z3813,Z563,Z563⟩,(R u121 (R u91 Z1246 91) 121),Z1879,(R u120 Z2674 120)⟩,⟨⟨(R u71 Z714 71),Z3970,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u91 Z1406 91),Z2126,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3207 u122 122),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z937,Z4133,Z937,Z937⟩,Z1531,(R u112 Z2357 112)⟩,⟨⟨Z434,Z3498,Z434,Z434⟩,(R u70 Z1100 70),Z1687,Z2548⟩,⟨⟨(R Z601 u5 5),Z3902,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1286,(R u6 Z1915 6),(R u100 Z2693 100)⟩,⟨⟨Z768,Z3994,Z768,Z768⟩,Z1430,(R Z2168 u122 122),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u112 Z3306 112),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z978,(R u91 Z1572 91),Z2382⟩,⟨⟨Z469,Z3560,Z469,Z469⟩,(R u71 Z1142 71),(R u100 Z1731 100),(R Z2588 u122 122)⟩,⟨⟨Z633,Z3926,Z633,Z633⟩,(R Z1321 u122 122),(R u7 Z1974 7),Z2738⟩,⟨⟨(R Z814 u145 145),Z4019,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1460,(R u43 Z2233 43),(R u120 Z2907 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z3027 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,Z4052,Z872,Z872⟩,Z1493,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3373,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1035,Z1624,(R u112 (R Z2482 u104 104) 112)⟩,⟨⟨Z540,Z3661,Z540,Z540⟩,Z1200,(R (R u100 Z1847 100) u104 104),Z2639⟩,⟨⟨Z686,Z3952,Z686,Z686⟩,Z1389,(R u57 Z2083 57),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3158,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,Z4093,Z902,Z902⟩,Z1516,Z2334⟩,⟨⟨(R u65 Z396 65),Z3427,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1073 6),(R u1 Z1650 1),(R u121 Z2516 121)⟩,⟨⟨Z569,Z3824,Z569,Z569⟩,(R u121 (R u91 Z1255 91) 121),Z1884,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u71 Z723 71),Z3976,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u91 Z1410 91),(R (R Z2140 u58 58) u170 170),Z2804⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u63 Z3231 63),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z4138,Z951,Z951⟩,(R u63 Z1538 63),Z2361⟩,⟨⟨Z443,Z3517,Z443,Z443⟩,Z1110,Z1701,Z2557⟩,⟨⟨Z607,Z3906,Z607,Z607⟩,(R (R Z1293 u58 58) u154 154),(R Z1926 u166 166),Z2707⟩,⟨⟨(R u112 Z781 112),Z4002,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1436,(R u43 Z2181 43),Z2845⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u120 (R u112 Z3310 112) 120),(R u7 Z292 7),(R u7 Z292 7)⟩,Z998,Z1590,(R u63 Z2396 63)⟩,⟨⟨(R u43 Z478 43),Z3598,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u71 Z1150 71),Z1746,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3930,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1355 91),(R u71 Z1997 71),Z2748⟩,⟨⟨(R u65 Z830 65),Z4026,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1476,(R u112 Z2262 112),(R u120 (R Z2911 u104 104) 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2935 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z4034,Z845,Z845⟩,Z1481,(R u112 Z2268 112)⟩,⟨⟨(R u71 Z301 71),Z3321,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1003,(R (R Z1612 u64 64) u160 160),(R u112 Z2412 112)⟩,⟨⟨(R u91 Z506 91),Z3610,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1158,(R u100 Z1775 100),Z2610⟩,⟨⟨(R u70 Z661 70),Z3939,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1368 91),(R u71 Z2004 71),Z2753⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3100 u122 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z880,Z4060,Z880,Z880⟩,Z1500,Z2311⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3382,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1045,Z1630,(R u112 (R Z2487 u104 104) 112)⟩,⟨⟨Z554,Z3742,Z554,Z554⟩,Z1216,Z1860,Z2645⟩,⟨⟨(R u7 Z697 7),Z3961,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1394,(R u121 Z2109 121),Z2785⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z3183 u58 58) u61 61) u190 190),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z924 u27 27),Z4100,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1522,Z2346⟩,⟨⟨(R u65 Z412 65),Z3469,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u70 Z1086 70),(R u65 Z1670 65),(R u121 Z2528 121)⟩,⟨⟨Z577,Z3895,Z577,Z577⟩,Z1269,Z1895,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u71 Z732 71),Z3983,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1415,Z2148,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z958,Z4153,Z958,Z958⟩,(R Z1555 u27 27),(R u112 Z2367 112)⟩,⟨⟨Z454,Z3545,Z454,Z454⟩,(R u7 Z1122 7),(R u100 Z1720 100),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z616,Z3913,Z616,Z616⟩,Z1307,(R u70 Z1950 70),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u1 Z798 1),Z4009,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R u43 Z2193 43) u59 59) u171 171),(R u120 Z2890 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2939 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z4041,Z856,Z856⟩,Z1485,Z2280⟩,⟨⟨(R u71 Z309 71),Z3325,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1019,Z1617,(R u112 Z2465 112)⟩,⟨⟨Z528,Z3633,Z528,Z528⟩,(R Z1186 u56 56),(R u100 Z1827 100),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u70 Z670 70),Z3943,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1372 91),(R u57 Z2070 57),Z2761⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z3136 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,Z4081,Z889,Z889⟩,Z1508,Z2323⟩,⟨⟨(R u1 Z376 1),Z3388,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1057,Z1637,(R u57 Z2496 57)⟩,⟨⟨Z559,Z3756,Z559,Z559⟩,(R u57 Z1234 57),(R Z1874 u5 5),Z2651⟩,⟨⟨(R u7 Z704 7),Z3967,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u91 Z1403 91),Z2121,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3200,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z4118,Z931,Z931⟩,Z1528,(R Z2353 u48 48)⟩,⟨⟨Z425,Z3488,Z425,Z425⟩,(R u70 Z1095 70),(R u65 Z1682 65),Z2537⟩,⟨⟨Z590,Z3899,Z590,Z590⟩,Z1274,Z1905,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z751,Z3989,Z751,Z751⟩,Z1427,Z2165,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3303,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z975 u148 148),Z4160,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u91 Z1565 91),Z2372⟩,⟨⟨Z463,Z3555,Z463,Z463⟩,(R u7 Z1129 7),Z1725,Z2577⟩,⟨⟨Z625,Z3921,Z625,Z625⟩,(R Z1318 u122 122),(R u7 Z1968 7),Z2732⟩,⟨⟨(R u1 Z806 1),Z4015,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1454 u61 61) u157 157),Z2223,(R u120 Z2900 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z2943 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z4046,Z866,Z866⟩,Z1490,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u71 Z313 71),Z3352,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1028 u5 5),Z1621,(R u112 Z2473 112)⟩,⟨⟨Z534,Z3644,Z534,Z534⟩,Z1194,(R u100 Z1834 100),Z2630⟩,⟨⟨(R u70 Z677 70),Z3947,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1386,(R u57 (R u43 Z2078 43) 57),(R Z2775 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z3149 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z4087,Z896,Z896⟩,Z1512,Z2327⟩,⟨⟨(R u1 Z385 1),Z3415,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u6 Z1067 6),(R u1 Z1644 1),(R u57 Z2503 57)⟩,⟨⟨Z564,Z3816,Z564,Z564⟩,(R u121 Z1249 121),Z1880,(R u100 Z2676 100)⟩,⟨⟨(R u71 Z717 71),Z3973,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1407 91),Z2132,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3208,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u91 Z939 91),Z4134,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1532,(R u112 Z2358 112)⟩,⟨⟨Z437,Z3500,Z437,Z437⟩,(R u70 Z1102 70),Z1693,Z2551⟩,⟨⟨(R Z602 u5 5),Z3903,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1290 u154 154),(R u6 Z1923 6),Z2700⟩,⟨⟨(R u112 Z772 112),Z3997,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1431,(R Z2169 u122 122),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 (R u112 Z3307 112) 120),(R u7 Z285 7),(R u7 Z285 7)⟩,Z984,(R Z1584 u127 127),(R u43 Z2393 43)⟩,⟨⟨Z471,Z3582,Z471,Z471⟩,(R u71 Z1144 71),(R u100 Z1733 100),(R Z2589 u122 122)⟩,⟨⟨(R u6 Z638 6),Z3927,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1349 91),(R u7 Z1976 7),Z2742⟩,⟨⟨(R u65 Z821 65),Z4021,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1462,Z2239,(R u120 (R Z2908 u104 104) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 (R u91 Z3029 91) 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z4054,Z873,Z873⟩,Z1494,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3375,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1037,Z1625,(R u112 (R Z2483 u104 104) 112)⟩,⟨⟨(R Z550 u140 140),Z3663,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u120 Z1202 120),(R (R u100 Z1848 100) u104 104),Z2641⟩,⟨⟨(R u7 Z688 7),Z3953,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1390,(R u121 Z2096 121),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3178,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z905,Z4095,Z905,Z905⟩,Z1517,Z2335⟩,⟨⟨(R u65 Z399 65),Z3441,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1074 6),(R u1 Z1653 1),(R u121 Z2519 121)⟩,⟨⟨Z572,Z3825,Z572,Z572⟩,(R u121 (R u91 Z1257 91) 121),Z1886,(R u120 Z2680 120)⟩,⟨⟨(R u71 Z726 71),Z3979,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u91 Z1411 91),(R (R Z2141 u58 58) u170 170),Z2806⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z4147,Z952,Z952⟩,(R u63 Z1543 63),Z2362⟩,⟨⟨Z448,Z3519,Z448,Z448⟩,(R u7 Z1113 7),Z1710,Z2560⟩,⟨⟨Z609,Z3907,Z609,Z609⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1938 70),Z2712⟩,⟨⟨(R u112 Z784 112),Z4003,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1439,(R u43 Z2183 43),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3317,(R u7 Z295 7),(R u7 Z295 7)⟩,Z999,Z1595,(R u63 Z2398 63)⟩,⟨⟨(R u43 Z481 43),Z3602,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u71 Z1152 71),(R u43 Z1760 43),Z2594⟩,⟨⟨(R u6 Z648 6),Z3933,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1356 91),(R u71 Z1999 71),Z2749⟩,⟨⟨(R u65 Z832 65),Z4027,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1477,(R u100 Z2263 100),(R u57 Z2926 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458691 ok2458691)
