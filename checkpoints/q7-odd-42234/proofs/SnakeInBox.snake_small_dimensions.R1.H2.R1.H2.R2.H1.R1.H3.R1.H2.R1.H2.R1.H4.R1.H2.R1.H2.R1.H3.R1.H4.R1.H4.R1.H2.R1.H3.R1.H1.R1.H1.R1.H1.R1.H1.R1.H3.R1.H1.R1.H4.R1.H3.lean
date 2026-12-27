import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2472616 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3547567) (lf 548869) (lf 548869)) (node (lf 15906218155) (lf 136354743648356) (lf 15906218155) (lf 15906218155)) (lf 1663051) (lf 68727060930661)) (node (node (lf 46732801155093) (lf 3424627) (lf 46732801155093) (lf 46732801155093)) (lf 11363464596172608782356) (lf 5839151123) (lf 140203773452463)) (node (node (lf 14832345243) (lf 12214255633) (lf 14832345243) (lf 14832345243)) (lf 94905178124558541550665754) (lf 139103053766813) (lf 139104127525053)) (node (node (lf 56628540153895) (lf 131953475846196) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866551) (lf 1062977070777794724) (lf 3293455))) (node (node (node (lf 237585) (lf 3211601) (lf 237585) (lf 237585)) (node (lf 7449468967) (lf 139654620758136) (lf 7449468967) (lf 7449468967)) (lf 6241755205) (lf 139104127639757)) (node (node (lf 47832447049751) (lf 3506557) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579666835947542) (lf 120960574849172) (lf 141303419363565)) (node (node (lf 6375858207) (lf 15704342545) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 140202699612367) (lf 141304358887615)) (node (node (lf 1384489) (lf 116560715481146) (lf 1384489) (lf 1384489)) (lf 17248526497) (lf 15638257893) (lf 3195173))) (node (node (node (lf 385041) (lf 3514795) (lf 385041) (lf 385041)) (lf 11215841098488869093392) (lf 5436465223) (lf 62129856929895)) (node (node (lf 101715094462613) (lf 1785861) (lf 101715094462613) (lf 101715094462613)) (lf 66524279136281) (lf 8120885333) (lf 1007699)) (node (node (lf 10805813401) (lf 14630977560) (lf 10805813401) (lf 10805813401)) (lf 139100906021045) (lf 6913040483) (lf 17249050865)) (node (node (lf 8560081976655523119240) (lf 128657088397396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1613893) (lf 16175145129) (lf 3260715))) (node (node (node (lf 401425) (lf 3441003) (lf 401425) (lf 401425)) (lf 3557187603) (lf 16040714439) (lf 110621361578709332567638062)) (node (node (lf 102265185861787) (lf 14362001415) (lf 102265185861787) (lf 102265185861787)) (lf 12416622761) (lf 120960977551514) (lf 140754200363192)) (node (node (lf 55528894341157) (lf 125355600674856) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705567) (lf 1603340847750594628) (lf 3547567)) (node (node (lf 129205167055019) (lf 15436824678) (lf 129205167055019) (lf 129205167055019)) (lf 14430101703) (lf 131407411765419) (lf 3424567)))) (node (node (node (node (lf 1161964988953313284) (lf 3293509) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 15906218149) (lf 131956831289446) (lf 15906218149) (lf 15906218149)) (lf 120410416455883) (lf 68727060930605)) (node (node (lf 99516339658901) (lf 3408249) (lf 99516339658901) (lf 99516339658901)) (lf 103915996881045) (lf 5704933445) (lf 9372026984762365821102)) (node (node (lf 12684861589) (lf 14227767313) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 1135028616763637916) (lf 1153060608667254972)) (node (node (lf 10847144912193109417990) (lf 102266795671606) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 140200551833759) (lf 1612349146651181094) (lf 3227925))) (node (node (node (lf 368669) (lf 3277139) (lf 368669) (lf 368669)) (lf 12819243183) (lf 13758980293) (lf 132507057823917)) (node (node (lf 118209782161559) (lf 3408255) (lf 118209782161559) (lf 118209782161559)) (lf 105015642841239) (lf 5839052823) (lf 132507192074417)) (node (node (lf 14966595743) (lf 16643981329) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 1144036915530088654) (lf 140754603065534)) (node (node (lf 31339370061861) (lf 125356808634426) (lf 31339370061861) (lf 31339370061861)) (lf 1153025970829459616) (lf 132506789404841) (lf 3211559))) (node (node (node (lf 647215) (lf 3375461) (lf 647215) (lf 647215)) (lf 11879702701) (lf 6375989323) (lf 69826572574823)) (node (node (lf 101715631349909) (lf 15704342533) (lf 101715631349909) (lf 101715631349909)) (lf 66524279021593) (lf 8120885273) (lf 679987)) (node (node (lf 1466533) (lf 128653061865496) (lf 1466533) (lf 1466533)) (lf 12685058205) (lf 6913024067) (lf 3187075)) (node (node (lf 1400875) (lf 139652204838996) (lf 1400875) (lf 1400875)) (lf 11953868503918561476612) (lf 61030211084331) (lf 3244337))) (node (node (node (lf 1450129) (lf 3162479) (lf 1450129) (lf 1450129)) (lf 12282405043) (lf 62128917192783) (lf 132507192090799)) (node (node (lf 2214830107) (lf 15435874311) (lf 2214830107) (lf 2214830107)) (lf 136901614280873) (lf 68725987057749) (lf 8523833451)) (node (node (lf 12148088997) (lf 136350717116456) (lf 12148088997) (lf 12148088997)) (lf 11732696719070832476190) (lf 1603340847750348836) (lf 3227913)) (node (node (lf 3020251173) (lf 16913219708) (lf 3020251173) (lf 3020251173)) (lf 126458200178887) (lf 1062978719843958954) (lf 3359035)))) (node (node (node (node (lf 565253) (lf 3227975) (lf 565253) (lf 565253)) (node (lf 3288719403) (lf 131957099724906) (lf 3288719403) (lf 3288719403)) (lf 128656686547147) (lf 110016824881924623630434348)) (node (node (lf 98966516727957) (lf 3506553) (lf 98966516727957) (lf 98966516727957)) (lf 846776247694688404) (lf 6241820741) (lf 62129856946257)) (node (node (lf 1302559) (lf 1785873) (lf 1302559) (lf 1302559)) (lf 103916399583387) (lf 69825498701903) (lf 69827243532351)) (node (node (lf 100617059377319) (lf 12214599734) (lf 100617059377319) (lf 100617059377319)) (lf 17248542909) (lf 131407277777095) (lf 3490073))) (node (node (node (lf 1286289) (lf 3195229) (lf 1286289) (lf 1286289)) (lf 16040452267) (lf 14832771277) (lf 139104127590573)) (node (node (lf 117659959279767) (lf 1187845) (lf 117659959279767) (lf 117659959279767)) (lf 855785096552431766) (lf 12617996332616565440534) (lf 141303419347121)) (node (node (lf 12819095703) (lf 17046683665) (lf 12819095703) (lf 12819095703)) (lf 11658617006051033448476) (lf 1144036915261587614) (lf 141304359002361)) (node (node (lf 10920724719606218145800) (lf 136351925076026) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 4765294659) (lf 136905372803301) (lf 3375401))) (node (node (node (lf 1695889) (lf 3539301) (lf 1695889) (lf 1695889)) (lf 11879686313) (lf 14027448523) (lf 69826572574767)) (node (node (lf 828750302635278472) (lf 17046683653) (lf 828750302635278472) (lf 828750302635278472)) (lf 101717107974297) (lf 8120967193) (lf 2039929)) (node (node (lf 1859751) (lf 139648178307096) (lf 1859751) (lf 1859751)) (lf 139100905971885) (lf 15772459235) (lf 3260675)) (node (node (lf 1342130966160048171) (lf 126458199326806) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 15369674949) (lf 109412288176133265261609002) (lf 3375413))) (node (node (node (lf 5570207763) (lf 3342703) (lf 5570207763) (lf 5570207763)) (lf 1499315) (lf 14027448525) (lf 140203907735759)) (node (node (lf 2214830101) (lf 16912449543) (lf 2214830101) (lf 2214830101)) (lf 16711622809) (lf 68725718556749) (lf 68726792364093)) (node (node (lf 15369412773) (lf 102266661453876) (lf 15369412773) (lf 15369412773)) (lf 17114325179) (lf 130307766132933) (lf 3244301)) (node (node (lf 4094042157) (lf 15704342624) (lf 4094042157) (lf 4094042157)) (lf 15638077637) (lf 68727060930667) (lf 3178813)))) (node (node (node (node (lf 581639) (lf 3244363) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 136355548954736) (lf 3154468903) (lf 3154468903)) (lf 7315497035) (lf 132507057873069)) (node (node (lf 30238247673875) (lf 3391869) (lf 30238247673875) (lf 30238247673875)) (lf 34638441930775) (lf 121510330671253) (lf 13577312605488510795824)) (node (node (lf 4228112411) (lf 15301640209) (lf 4228112411) (lf 4228112411)) (lf 855787295844221082) (lf 12913153249393488019486) (lf 1720444884831944766)) (node (node (lf 15503581351) (lf 131953610063926) (lf 15503581351) (lf 15503581351)) (lf 17248542897) (lf 1071984270166769830) (lf 3277083))) (node (node (node (lf 1679517) (lf 3318163) (lf 1679517) (lf 1679517)) (lf 8781505959783715651750) (lf 15906611405) (lf 9298240007368015970476)) (node (node (lf 2214797333) (lf 12214255621) (lf 2214797333) (lf 2214797333)) (lf 31339772813337) (lf 14430027926) (lf 9445818464107209818288)) (node (node (lf 1318945) (lf 100065759117336) (lf 1318945) (lf 1318945)) (lf 12685107357) (lf 6510321745) (lf 17249067257)) (node (node (lf 128105521160357) (lf 14631469140) (lf 128105521160357) (lf 128105521160357)) (lf 5033746499) (lf 136904835899561) (lf 3522857))) (node (node (node (lf 113261375897744) (lf 3457383) (lf 113261375897744) (lf 113261375897744)) (lf 8855234388183685070992) (lf 13893198023) (lf 69826438324271)) (node (node (lf 1270031589472165906) (lf 12080021511) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 16711622839) (lf 122610245001371) (lf 140754200363192)) (node (node (lf 1351717) (lf 116559507521576) (lf 1351717) (lf 1351717)) (lf 34638576148527) (lf 1925347) (lf 3350935)) (node (node (lf 15772000427) (lf 138552827412566) (lf 15772000427) (lf 15772000427)) (lf 56630687883331) (lf 109412288176132714901618730) (lf 3506485))) (node (node (node (lf 1220629) (lf 3457393) (lf 1220629) (lf 1220629)) (lf 33538661834789) (lf 5839167571) (lf 131407411994799)) (node (node (lf 6241624093) (lf 11274616849) (lf 6241624093) (lf 6241624093)) (lf 34638710399019) (lf 121510733455565) (lf 14020088513050138345532)) (node (node (lf 125906229502117) (lf 12080382004) (lf 125906229502117) (lf 125906229502117)) (lf 17114325167) (lf 1062977070778040516) (lf 3162383)) (node (node (lf 7315365933) (lf 17046683744) (lf 7315365933) (lf 7315365933)) (lf 1044949476048404616) (lf 59930565189709) (lf 3211583))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 155655) (lf 155655)) (node (lf 11879686309) (lf 138553766936676) (lf 11879686309) (lf 11879686309)) (lf 58829040083011) (lf 62129722662989)) (node (node (lf 46732801187861) (lf 3473779) (lf 46732801187861) (lf 46732801187861)) (lf 11363446580124630417428) (lf 12470386349580669698066) (lf 9372026984762366017742)) (node (node (lf 10805813397) (lf 12215001142) (lf 10805813397) (lf 10805813397)) (lf 94905178124558541550600218) (lf 139103053717709) (lf 140754468831452)) (node (node (lf 56628540203047) (lf 136351522422836) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866543) (lf 1892455) (lf 3326223))) (node (node (node (lf 368657) (lf 3342673) (lf 368657) (lf 368657)) (node (lf 7449600047) (lf 139654889193596) (lf 7449600047) (lf 7449600047)) (lf 7315497029) (lf 139104127639725)) (node (node (lf 84023517438318590189256710) (lf 3539325) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11437233557518980268054) (lf 120960574849172) (lf 132507192107217)) (node (node (lf 10805829787) (lf 15704662122) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 140202699612319) (lf 141304358756543)) (node (node (lf 26940786663461) (lf 117660227125306) (lf 26940786663461) (lf 26940786663461)) (lf 17248428193) (lf 128108608659625) (lf 3227941))) (node (node (node (lf 647185) (lf 3195235) (lf 647185) (lf 647185)) (lf 11216124826914795126800) (lf 6376005711) (lf 69826572574827)) (node (node (lf 88520954929289) (lf 786437) (lf 88520954929289) (lf 88520954929289)) (lf 31339638497305) (lf 5839167513) (lf 1007667)) (node (node (lf 725166411895472272) (lf 10201333784) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100906021037) (lf 7181475939) (lf 17249018097)) (node (node (lf 8560118005452542083208) (lf 131955623329876) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530505150531) (lf 16712016041) (lf 3309867))) (node (node (node (lf 663569) (lf 3457387) (lf 663569) (lf 663569)) (lf 3959873587) (lf 16040845519) (lf 132507192090855)) (node (node (lf 119857371906203) (lf 1785863) (lf 119857371906203) (lf 119857371906203)) (lf 12416622745) (lf 122060489179290) (lf 8523849851)) (node (node (lf 10773132750418941878276) (lf 126455112319016) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 69823216672815) (lf 1603340847750594596) (lf 3383707)) (node (node (lf 15772115115) (lf 15705260138) (lf 15772115115) (lf 15772115115)) (lf 15503843527) (lf 1071986469458690250) (lf 3473719)))) (node (node (node (node (lf 73733) (lf 3342661) (lf 73733) (lf 73733)) (node (lf 15906349229) (lf 136354877866086) (lf 15906349229) (lf 15906349229)) (lf 129207314784459) (lf 68726792429645)) (node (node (lf 117108525703317) (lf 3424633) (lf 117108525703317) (lf 117108525703317)) (lf 846777897163571364) (lf 5704933397) (lf 9372026984762097385646)) (node (node (lf 14832345237) (lf 14228267092) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 1135028616360984732) (lf 139104060407996)) (node (node (lf 11745435815) (lf 116560447045686) (lf 11745435815) (lf 11745435815)) (lf 9371806279240076607646) (lf 1612345298024710182) (lf 3277077))) (node (node (node (lf 630813) (lf 3424597) (lf 630813) (lf 630813)) (lf 16040468655) (lf 14832738507) (lf 139104396091597)) (node (node (lf 118209782210711) (lf 3441023) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552530086) (lf 52232641470535) (lf 141303419347177)) (node (node (lf 10671579287) (lf 16644186232) (lf 10671579287) (lf 10671579287)) (lf 68723570860061) (lf 1004422578034032798) (lf 140754602934462)) (node (node (lf 10920724719606218145828) (lf 126456320278586) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1153025970829394080) (lf 16712016103) (lf 3227943))) (node (node (node (lf 9961593105864873607174) (lf 3391845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702697) (lf 6375989319) (lf 62129856897103)) (node (node (lf 720660063086346376) (lf 16107044869) (lf 720660063086346376) (lf 720660063086346376)) (lf 11511308765289750265880) (lf 8120967253) (lf 1666398938913718322)) (node (node (lf 1859749) (lf 131951596797976) (lf 1859749) (lf 1859749)) (lf 16980091061) (lf 7181459523) (lf 3195139)) (node (node (lf 58827831877675) (lf 14631485526) (lf 58827831877675) (lf 58827831877675)) (lf 11953940561512599404548) (lf 59930565173291) (lf 3260721))) (node (node (node (lf 1712273) (lf 3211631) (lf 1712273) (lf 1712273)) (lf 12550840499) (lf 62128917192781) (lf 140203907735783)) (node (node (lf 1946378261) (lf 15704342535) (lf 1946378261) (lf 1946378261)) (lf 136901614280857) (lf 53332555767837) (lf 8523833403)) (node (node (lf 15369314469) (lf 138549740404776) (lf 15369314469) (lf 15369314469)) (lf 12819325111) (lf 130307766132963) (lf 3260681)) (node (node (lf 4094009387) (lf 17047437438) (lf 4094009387) (lf 4094009387)) (lf 15637995717) (lf 1071985919098699946) (lf 3391803)))) (node (node (node (node (lf 73735) (lf 3342663) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 136355146301546) (lf 3288719399) (lf 3288719399)) (lf 1679437) (lf 132507057873125)) (node (node (lf 116558702772373) (lf 3187075) (lf 116558702772373) (lf 116558702772373)) (lf 846777897163456660) (lf 6241820693) (lf 1657386792662171728)) (node (node (lf 4228128799) (lf 1786001) (lf 4228128799) (lf 4228128799)) (lf 105015911276715) (lf 69825498701855) (lf 69826438225983)) (node (node (lf 127005338443943) (lf 125356540198966) (lf 127005338443943) (lf 127005338443943)) (lf 12819308721) (lf 1071984270166999238) (lf 3162395))) (node (node (node (lf 1417361) (lf 3277149) (lf 1417361) (lf 1417361)) (lf 12819226791) (lf 15906513101) (lf 9298240007368016167116)) (node (node (lf 1253401) (lf 10200743941) (lf 1253401) (lf 1253401)) (lf 855784546461073558) (lf 122609976533143) (lf 9445818464107210014928)) (node (node (lf 14966579351) (lf 17046839422) (lf 14966579351) (lf 14966579351)) (lf 11658900734477227884572) (lf 6510338141) (lf 141304359002353)) (node (node (lf 10920724719606218129416) (lf 138550948364346) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5033730115) (lf 16175145189) (lf 3408169))) (node (node (node (lf 1433759) (lf 3359079) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 14027448519) (lf 69826438324327)) (node (node (lf 828750302635262088) (lf 1187847) (lf 828750302635262088) (lf 828750302635262088)) (lf 136901614297269) (lf 122610379350219) (lf 25233924152)) (node (node (lf 1466539) (lf 98967321215016) (lf 1466539) (lf 1466539)) (lf 139100905971869) (lf 1876195) (lf 3285391)) (node (node (lf 102816082665643) (lf 128657222615126) (lf 102816082665643) (lf 102816082665643)) (lf 125908377247941) (lf 109411845445267746617638954) (lf 3391797))) (node (node (node (lf 1812127763) (lf 3375473) (lf 1812127763) (lf 1812127763)) (lf 1532083) (lf 16174948559) (lf 140203907735727)) (node (node (lf 4093911069) (lf 17046683655) (lf 4093911069) (lf 4093911069)) (lf 136901614182553) (lf 68725718556701) (lf 1711436586065690716)) (node (node (lf 99517413531813) (lf 116560312827956) (lf 99517413531813) (lf 99517413531813)) (lf 12819292335) (lf 130307766132901) (lf 3260685)) (node (node (lf 7315267629) (lf 16107044960) (lf 7315267629) (lf 7315267629)) (lf 15637979273) (lf 62129722712141) (lf 3195197)))) (node (node (node (node (lf 9739988966106397196292) (lf 3293515) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243499) (lf 138554572243056) (lf 4228243499) (lf 4228243499)) (lf 5436448837) (lf 139104127639781)) (node (node (lf 30238650343447) (lf 3416479) (lf 30238650343447) (lf 30238650343447)) (lf 34638307680295) (lf 14765695172) (lf 1657386792661942320)) (node (node (lf 6375596059) (lf 15302008932) (lf 6375596059) (lf 6375596059)) (lf 855787295844155546) (lf 122610245099727) (lf 1720444884026638398)) (node (node (lf 15503646887) (lf 136351656640566) (lf 15503646887) (lf 15503646887)) (lf 17248542881) (lf 1071983720075411622) (lf 3211553))) (node (node (node (lf 1679533) (lf 3375457) (lf 1679533) (lf 1679533)) (lf 1450033) (lf 8707854109071898132676) (lf 9298226494919463764140)) (node (node (lf 84626873552489231146975240) (lf 12482723845) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 66524279136309) (lf 122060220711062) (lf 9445818464106941382832)) (node (node (lf 10625473221738958618640) (lf 102264782405656) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 16980091067) (lf 6510321697) (lf 17249067249)) (node (node (lf 128104447385737) (lf 14227865684) (lf 128104447385737) (lf 128104447385737)) (lf 5570617411) (lf 15638241449) (lf 3162411))) (node (node (node (lf 1187857) (lf 3539303) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 14966972619) (lf 69826438291535)) (node (node (lf 120407194837147) (lf 12214255623) (lf 120407194837147) (lf 120407194837147)) (lf 101717107875993) (lf 122060556427466) (lf 17181909176)) (node (node (lf 29140078370853) (lf 117659019165736) (lf 29140078370853) (lf 29140078370853)) (lf 34638576148511) (lf 1876069) (lf 3416479)) (node (node (lf 129205167038635) (lf 139652339056726) (lf 129205167038635) (lf 129205167038635)) (lf 56630687948871) (lf 131407546245323) (lf 3522869))) (node (node (node (lf 29138736029715) (lf 3482023) (lf 29138736029715) (lf 29138736029715)) (lf 33538930286629) (lf 5704933443) (lf 140203773485263)) (node (node (lf 10805813403) (lf 11275477032) (lf 10805813403) (lf 10805813403)) (lf 33539064487979) (lf 139103053766869) (lf 14020088513050138345532)) (node (node (lf 1368103) (lf 125356405981236) (lf 1368103) (lf 1368103)) (lf 17114325151) (lf 1062977070778040484) (lf 3211535)) (node (node (lf 11879686315) (lf 126459138850916) (lf 11879686315) (lf 11879686315)) (lf 127556637982856) (lf 59930565189677) (lf 3277119))))) (node (node (node (node (node (lf 548871) (lf 3195205) (lf 548871) (lf 548871)) (node (lf 15906250925) (lf 139653278580836) (lf 15906250925) (lf 15906250925)) (lf 58829174300739) (lf 62129722662957)) (node (node (lf 83417800140907063963435012) (lf 3252619) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363464594523139899412) (lf 1744981) (lf 9372026984762366017710)) (node (node (lf 12684894365) (lf 12482723857) (lf 12684894365) (lf 12684894365)) (lf 94905178115550791936065562) (lf 139103053717661) (lf 140754468831420)) (node (node (lf 10846928735012546469894) (lf 138550545711156) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 140200551866527) (lf 61029808365607) (lf 3178773))) (node (node (node (lf 630801) (lf 3162451) (lf 630801) (lf 630801)) (lf 11879702699) (lf 7315628109) (lf 139104396091621)) (node (node (lf 100615985504407) (lf 3359103) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579666835849238) (lf 1761367) (lf 132507192107185)) (node (node (lf 10805829783) (lf 16107044881) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 140202699579599) (lf 140203773386943)) (node (node (lf 31338833174565) (lf 14631256122) (lf 31338833174565) (lf 31338833174565)) (lf 855787295642878112) (lf 136905372803303) (lf 3309861))) (node (node (node (lf 385055) (lf 3309923) (lf 385055) (lf 385055)) (lf 11216124826914660876304) (lf 7449747535) (lf 62129856929871)) (node (node (lf 101715094462601) (lf 15301640197) (lf 101715094462601) (lf 101715094462601)) (lf 66524279119913) (lf 8120967255) (lf 811091)) (node (node (lf 1368229) (lf 125354526933016) (lf 1368229) (lf 1368229)) (lf 139100906021021) (lf 6778806339) (lf 1157564759124410608)) (node (node (lf 8560118009301034123400) (lf 136353669906516) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042021443) (lf 9150666052579048063144) (lf 3178801))) (node (node (node (lf 1187977) (lf 3309933) (lf 1187977) (lf 1187977)) (lf 3691405331) (lf 8781650092566125297862) (lf 140203907735787)) (node (node (lf 119859250954395) (lf 786439) (lf 119859250954395) (lf 119859250954395)) (lf 16711622837) (lf 1810525) (lf 8389615723)) (node (node (lf 10773348923201055662084) (lf 128654135607336) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 69823216672799) (lf 1603336999258325028) (lf 3178761)) (node (node (lf 1417261) (lf 16107913328) (lf 1417261) (lf 1417261)) (lf 15503909063) (lf 1071986469458690218) (lf 3522871)))) (node (node (node (node (lf 172037) (lf 3162439) (lf 172037) (lf 172037)) (node (lf 8707709976289488486564) (lf 138553901154406) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129207314800843) (lf 68726792429613)) (node (node (lf 117110136316053) (lf 3449251) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163571348) (lf 51132995624981) (lf 9372022478413690945710)) (node (node (lf 14832607389) (lf 14362001425) (lf 14832607389) (lf 14832607389)) (lf 103916399648939) (lf 1826911) (lf 1153060608667254972)) (node (node (lf 12282306727) (lf 117659958689846) (lf 12282306727) (lf 12282306727)) (lf 12819341497) (lf 1612349146650951718) (lf 3211543))) (node (node (node (lf 630829) (lf 3408215) (lf 630829) (lf 630829)) (lf 11745452199) (lf 15906480331) (lf 139104396091565)) (node (node (lf 100066162573463) (lf 3473791) (lf 100066162573463) (lf 100066162573463)) (lf 855785096552530070) (lf 47834326425623) (lf 132507057856689)) (node (node (lf 12819095707) (lf 16912449553) (lf 12819095707) (lf 12819095707)) (lf 68723570810925) (lf 1144036915530088606) (lf 1153061708313116862)) (node (node (lf 10920688686960707141640) (lf 128655343566906) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1153025970560958624) (lf 136904835915945) (lf 3309863))) (node (node (node (lf 1302673) (lf 3424613) (lf 1302673) (lf 1302673)) (lf 132503030849705) (lf 7449731143) (lf 62129856897071)) (node (node (lf 828750302635278484) (lf 16643981317) (lf 828750302635278484) (lf 828750302635278484)) (lf 12416639157) (lf 6510256153) (lf 1859763)) (node (node (lf 1400999) (lf 136349643374616) (lf 1400999) (lf 1400999)) (lf 16980091053) (lf 13060772241828668530754) (lf 3219847)) (node (node (lf 58827831894059) (lf 14362083414) (lf 58827831894059) (lf 58827831894059)) (lf 14295867589) (lf 61030076801067) (lf 3309873))) (node (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (lf 1482931) (lf 12396644407632502292496) (lf 132507192058063)) (node (node (lf 4093878299) (lf 16107044871) (lf 4093878299) (lf 4093878299)) (lf 12416524441) (lf 68725987057741) (lf 8255266875)) (node (node (lf 12148121765) (lf 139649252048936) (lf 12148121765) (lf 12148121765)) (lf 12819325103) (lf 128108474425541) (lf 3178765)) (node (node (lf 7315234859) (lf 15301640288) (lf 7315234859) (lf 7315234859)) (lf 13356277897) (lf 1941613) (lf 3440955)))) (node (node (node (node (lf 188423) (lf 3162443) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 138554169589866) (lf 4228259887) (lf 4228259887)) (lf 5167996997) (lf 139104396091627)) (node (node (lf 116560313417877) (lf 3219847) (lf 116560313417877) (lf 116560313417877)) (lf 1499191) (lf 5704818709) (lf 1657386792662171696)) (node (node (lf 6375612447) (lf 786449) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 69825364418639) (lf 1720444884832075870)) (node (node (lf 127005875314855) (lf 126456051843126) (lf 127005875314855) (lf 127005875314855)) (lf 17248542905) (lf 1071984270166999206) (lf 3195163))) (node (node (node (lf 1679505) (lf 3342685) (lf 1679505) (lf 1679505)) (lf 16040452263) (lf 14832738501) (lf 9298240007368016167084)) (node (node (lf 13745439023113) (lf 11274616837) (lf 13745439023113) (lf 13745439023113)) (lf 1515577) (lf 14899929286) (lf 9445818464107210014896)) (node (node (lf 14966841503) (lf 92369177608216) (lf 14966841503) (lf 14966841503)) (lf 12685107381) (lf 53332690051153) (lf 17249067261)) (node (node (lf 128105521160359) (lf 139650460008506) (lf 128105521160359) (lf 128105521160359)) (lf 5570601027) (lf 132506789388457) (lf 3424553))) (node (node (node (lf 1695903) (lf 3408231) (lf 1695903) (lf 1695903)) (lf 16174686381) (lf 14966989007) (lf 61030076833839)) (node (node (lf 1269787) (lf 10200743943) (lf 1269787) (lf 1269787)) (lf 12416639145) (lf 122610379350171) (lf 141303956185273)) (node (node (lf 1859755) (lf 100066832859176) (lf 1859755) (lf 1859755)) (lf 9298010295745849426076) (lf 15772475619) (lf 3293443)) (node (node (lf 129204361732267) (lf 131955757547606) (lf 129204361732267) (lf 129204361732267)) (lf 125358554316997) (lf 109412288176133265261412394) (lf 3424565))) (node (node (node (lf 5570224147) (lf 3408241) (lf 5570224147) (lf 5570224147)) (lf 1482805) (lf 16174948557) (lf 140203773485287)) (node (node (lf 4093878293) (lf 10200743953) (lf 4093878293) (lf 4093878293)) (lf 9150418326558640242840) (lf 12839366271999003951132) (lf 1711436586065690684)) (node (node (lf 125905692598437) (lf 117659824472116) (lf 125905692598437) (lf 125905692598437)) (lf 12819292319) (lf 128108474179749) (lf 3293453)) (node (node (lf 4094009381) (lf 16643981408) (lf 4094009381) (lf 4094009381)) (lf 127557309087940) (lf 62129722712109) (lf 3277117)))) (node (node (node (node (lf 11342651529) (lf 3342667) (lf 11342651529) (lf 11342651529)) (node (lf 7449468971) (lf 139654083887216) (lf 7449468971) (lf 7449468971)) (lf 6241787981) (lf 130307900350669)) (node (node (lf 47832447000599) (lf 3441021) (lf 47832447000599) (lf 47832447000599)) (lf 34638307581975) (lf 14765695124) (lf 1657386792527724592)) (node (node (lf 4228112407) (lf 15435874321) (lf 4228112407) (lf 4228112407)) (lf 846779546229620890) (lf 140202699612375) (lf 14093884496544365527102)) (node (node (lf 127005875364007) (lf 138550679928886) (lf 127005875364007) (lf 127005875364007)) (lf 17248526521) (lf 132506789404901) (lf 3277089))) (node (node (node (lf 112161730035856) (lf 3440993) (lf 112161730035856) (lf 112161730035856)) (lf 62125695688745) (lf 1695823) (lf 9298240007367613317292)) (node (node (lf 88520954929301) (lf 14227767301) (lf 88520954929301) (lf 88520954929301)) (lf 31339772715033) (lf 122060220711062) (lf 9445818463007429755056)) (node (node (lf 10805829789) (lf 116558433779736) (lf 10805829789) (lf 10805829789)) (lf 103916399665325) (lf 12986944728738600452128) (lf 141304224751857)) (node (node (lf 6789194545579406164104) (lf 125358553464916) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644359235) (lf 16712081641) (lf 3195179))) (node (node (node (lf 139273) (lf 3359083) (lf 139273) (lf 139273)) (lf 3691421747) (lf 16040714443) (lf 69826438291503)) (node (node (lf 120409073885339) (lf 12482723847) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297257) (lf 122060556427418) (lf 16712007864)) (node (node (lf 55528357437477) (lf 14631108648) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705591) (lf 59930162520101) (lf 3449251)) (node (node (lf 12550791339) (lf 1785952) (lf 12550791339) (lf 12550791339)) (lf 12027664488512300269574) (lf 131407546245291) (lf 3359031))) (node (node (node (lf 46732801122323) (lf 3359091) (lf 46732801122323) (lf 46732801122323)) (lf 33538930286613) (lf 5704933395) (lf 140203773485231)) (node (node (lf 10537361557) (lf 12080021521) (lf 10537361557) (lf 10537361557)) (lf 34638576115755) (lf 121510733455517) (lf 1711436585126035516)) (node (node (lf 30239724216359) (lf 126455917625396) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309487) (lf 1044961022799544484) (lf 3244303)) (node (node (lf 11611234469) (lf 128658162139236) (lf 11611234469) (lf 11611234469)) (lf 127557309087880) (lf 68726792478797) (lf 3309887))))) (node (node (node (node (node (lf 548883) (lf 3227973) (lf 548883) (lf 548883)) (node (lf 12684992677) (lf 128658296356966) (lf 12684992677) (lf 12684992677)) (lf 1486230763086635074) (lf 68727060930637)) (node (node (lf 83418980732527781374738436) (lf 3375481) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11363464596172608667668) (lf 6241820755) (lf 8855513644349823500462)) (node (node (lf 14832378013) (lf 12483436602) (lf 14832378013) (lf 14832378013)) (lf 94905178124557991190806554) (lf 995415378645057692) (lf 140754468700348)) (node (node (lf 10847144907794660253702) (lf 139650057355316) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 140200551833775) (lf 1612349146651181126) (lf 3195157))) (node (node (node (lf 368645) (lf 3227987) (lf 368645) (lf 368645)) (lf 11879702695) (lf 14027432139) (lf 132507057823949)) (node (node (lf 118208171548823) (lf 3383707) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579116744491030) (lf 6376054855) (lf 141303419363561)) (node (node (lf 12819112095) (lf 16107315312) (lf 12819112095) (lf 12819112095)) (lf 68723570860085) (lf 140202699579551) (lf 140754603065566)) (node (node (lf 31339370061863) (lf 12483035194) (lf 31339370061863) (lf 31339370061863)) (lf 1153025970829459632) (lf 16175145191) (lf 3162407))) (node (node (node (lf 647199) (lf 3342691) (lf 647199) (lf 647199)) (lf 97318524526761) (lf 5302214727) (lf 62129856929839)) (node (node (lf 88520954912905) (lf 15435874309) (lf 88520954912905) (lf 88520954912905)) (lf 66524279119897) (lf 6510272537) (lf 811059)) (node (node (lf 1400997) (lf 126454038577176) (lf 1400997) (lf 1400997)) (lf 12685058221) (lf 7181492323) (lf 3162371)) (node (node (lf 8560118009301034107016) (lf 138552693194836) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042086981) (lf 1925227) (lf 3211569))) (node (node (node (lf 1319057) (lf 3342701) (lf 1319057) (lf 1319057)) (lf 3959840787) (lf 1712209) (lf 132507192090831)) (node (node (lf 1286173) (lf 15301640199) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 53332555767885) (lf 8389615675)) (node (node (lf 11611218085) (lf 131952670539816) (lf 11611218085) (lf 11611218085)) (lf 11732412989545260630046) (lf 13134568224772871192612) (lf 3211529)) (node (node (lf 3288703019) (lf 16644784248) (lf 3288703019) (lf 3288703019)) (lf 127008023109831) (lf 1071986469458493610) (lf 3211577)))) (node (node (node (node (lf 303109) (lf 3211591) (lf 303109) (lf 303109)) (node (lf 1433647) (lf 139653412798566) (lf 1433647) (lf 1433647)) (lf 119860593524939) (lf 110016382146554406048989228)) (node (node (lf 117110136348821) (lf 3473785) (lf 117110136348821) (lf 117110136348821)) (lf 828761849185206420) (lf 46734814781461) (lf 1974385)) (node (node (lf 8117414157133615939732) (lf 14362484822) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648923) (lf 69825498701911) (lf 2089087)) (node (node (lf 15503532199) (lf 14631223350) (lf 15503532199) (lf 15503532199)) (lf 12819341489) (lf 13208364209366475784230) (lf 3227927))) (node (node (node (lf 9887797121271134814212) (lf 3424599) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226795) (lf 14027432133) (lf 139104127590605)) (node (node (lf 117658348617879) (lf 3506559) (lf 117658348617879) (lf 117658348617879)) (lf 828762948696850582) (lf 52232641372183) (lf 141303419347153)) (node (node (lf 14966579355) (lf 16912621692) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 1144036915530023070) (lf 140203706269886)) (node (node (lf 10920724715757726105608) (lf 131953878499386) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1153024871049330848) (lf 15638257833) (lf 3326247))) (node (node (node (lf 1433745) (lf 3457381) (lf 1433745) (lf 1433745)) (lf 16174686383) (lf 7449862223) (lf 69826572574799)) (node (node (lf 828746454143238280) (lf 16912449541) (lf 828746454143238280) (lf 828746454143238280)) (lf 101717107974313) (lf 8120868889) (lf 1851570)) (node (node (lf 1466535) (lf 138548666662936) (lf 1466535) (lf 1466535)) (lf 16980091037) (lf 15504023779) (lf 3227907)) (node (node (lf 1342104577880981547) (lf 125358687682646) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 15369609413) (lf 109412288176133265261609034) (lf 3326257))) (node (node (node (lf 1812111379) (lf 3309935) (lf 1812111379) (lf 1812111379)) (lf 12550856883) (lf 12396716465226540220432) (lf 132507192058031)) (node (node (lf 6241361947) (lf 16643981319) (lf 6241361947) (lf 6241361947)) (lf 16711622825) (lf 68725987057693) (lf 2072701)) (node (node (lf 15369347237) (lf 100067638165556) (lf 15369347237) (lf 15369347237)) (lf 12819325087) (lf 128108474425509) (lf 3195149)) (node (node (lf 3288703013) (lf 15435874400) (lf 3288703013) (lf 3288703013)) (lf 15637995657) (lf 62129722712165) (lf 3522875)))) (node (node (node (node (lf 319495) (lf 3195211) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 139653681234026) (lf 7449485359) (lf 7449485359)) (lf 6241755211) (lf 132507057873101)) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (lf 34638441930791) (lf 12544200348022960848916) (lf 13577312605488510795824)) (node (node (lf 2080595991) (lf 1187936) (lf 2080595991) (lf 2080595991)) (lf 855787295844221098) (lf 69825364418591) (lf 1720444884832075838)) (node (node (lf 12282355879) (lf 128655075131446) (lf 12282355879) (lf 12282355879)) (lf 12819243169) (lf 1044962122311188646) (lf 3244315))) (node (node (node (lf 1417373) (lf 3277151) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 15906480325) (lf 8855504637150434525356)) (node (node (lf 3825410071) (lf 12080021509) (lf 3825410071) (lf 3825410071)) (lf 31339772813353) (lf 14899929238) (lf 8892402629997261095088)) (node (node (lf 8191210140627843104918) (lf 98966247473176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685107373) (lf 6510338129) (lf 141304358969585)) (node (node (lf 128104984289445) (lf 117661971955796) (lf 128104984289445) (lf 128104984289445)) (lf 6644342851) (lf 16712016101) (lf 3457321))) (node (node (node (lf 1695919) (lf 3424615) (lf 1695919) (lf 1695919)) (lf 16174686377) (lf 16040730831) (lf 69826438324303)) (node (node (lf 32437673631771) (lf 11274616839) (lf 32437673631771) (lf 32437673631771)) (lf 12416639129) (lf 121510733373595) (lf 17181909224)) (node (node (lf 1017911383730471076) (lf 102265856147496) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 1564735) (lf 1892579) (lf 3326211)) (node (node (lf 12550774955) (lf 136353804124246) (lf 12550774955) (lf 12550774955)) (lf 1630279) (lf 109412288167125515646877738) (lf 3473717))) (node (node (node (lf 5570256915) (lf 3441009) (lf 5570256915) (lf 5570256915)) (lf 33538930286643) (lf 1080978823360118928) (lf 131407411994831)) (node (node (lf 6241361941) (lf 10201735192) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 12839492372788570325020) (lf 1711436586065559612)) (node (node (lf 125906229469349) (lf 14631206964) (lf 125906229469349) (lf 125906229469349)) (lf 17114325175) (lf 130307497435301) (lf 3326221)) (node (node (lf 7315234853) (lf 16912449632) (lf 7315234853) (lf 7315234853)) (lf 114362498449544) (lf 68726792478821) (lf 3162431)))) (node (node (node (node (lf 92369178460297) (lf 3178833) (lf 92369178460297) (lf 92369178460297)) (node (lf 4228243495) (lf 138555109113976) (lf 4228243495) (lf 4228243495)) (lf 7315529805) (lf 130307900350637)) (node (node (lf 47832446984211) (lf 3473789) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579666835947558) (lf 14295793812) (lf 132507192107241)) (node (node (lf 6375596055) (lf 15436226662) (lf 6375596055) (lf 6375596055)) (lf 855786745484361882) (lf 122610245099679) (lf 141304358887647)) (node (node (lf 1035927981531660455) (lf 139650191573046) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 17248526513) (lf 136904835916005) (lf 3178789))) (node (node (node (lf 253969) (lf 3490145) (lf 253969) (lf 253969)) (lf 62125695672361) (lf 5436465227) (lf 1957999)) (node (node (lf 84122774184073) (lf 14362001413) (lf 84122774184073) (lf 84122774184073)) (lf 66524279136297) (lf 6510272597) (lf 1007715)) (node (node (lf 10805829785) (lf 117657945423896) (lf 10805829785) (lf 10805829785)) (lf 103916399665309) (lf 1859683) (lf 17249050873)) (node (node (lf 8560118009301034123428) (lf 126458065109076) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5570650179) (lf 136905372803241) (lf 3244331))) (node (node (node (lf 270353) (lf 3391851) (lf 270353) (lf 270353)) (lf 3959857203) (lf 14966972615) (lf 110620845065368920025317422)) (node (node (lf 120409073901723) (lf 14227767303) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297241) (lf 999920078253801626) (lf 140754200363192)) (node (node (lf 55528894308389) (lf 11275075624) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705583) (lf 55531981545509) (lf 3482023)) (node (node (lf 15772016811) (lf 15302606948) (lf 15772016811) (lf 15772016811)) (lf 12027736546106338197510) (lf 130307900137643) (lf 3408183))) (node (node (node (lf 29139004497941) (lf 3391859) (lf 29139004497941) (lf 29139004497941)) (lf 11363464596172608782372) (lf 5839151171) (lf 140203773452495)) (node (node (lf 12684861595) (lf 12080783412) (lf 12684861595) (lf 12684861595)) (lf 94905178124558541550665770) (lf 139103053766861) (lf 141304224653533)) (node (node (lf 56628003282983) (lf 128654940913716) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309471) (lf 1062975421309026468) (lf 3260687)) (node (node (lf 12684992683) (lf 131956697071716) (lf 12684992683) (lf 12684992683)) (lf 127557309071496) (lf 68726792478765) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2472616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e025d9c65b0e291ed644687b497632c244244baf85ba2eb62e186dc97572e8c37b4ba98022003c5804ba787a215e25bbc62b16ed2e961bb8b1c974728fc3ea4ba18c922e7e2a08586973b15042c54b9b8a8219242c44b4386d62d0a5ccc1950b292e5e2878718972b131c4614b9396f21eca5c8c67f0e4d2e3e1f2859290771c54584883a971b08cc02c4b8b8b4a1b5a5c4c3d70b0d2e1e16986da970b111438a4b838fe20cca598c00f00161b6c1778b309703003c00585c316612dfe17286da96272c4c3694b7d91361f4a5bdcb670e292bb6007800d15da1b6a5aecb5d16da23325bcc89b10952dde316803c96eb003c00586db05ca0bbc45b88b504ba06bc14f8a590f612d8625c83e5118e060445a8b6116e70bbc36e479190821e42586c6d30c922c32574cae90e2d2dc62de86d68b1f194c2c74b6f879a126a5b6c6d716c32b7c5b04b6b8eba222a5b4cb670e311e4e449879296cf22945b2c76316c7221c3694b61918e170c0c088b496bf1d7444586d296bb13444614b5b91862d6626888cc96af1c64227871696ab0c843834b538a4a01625a8c26b06311e5644a8794969b09bc5a64b4f8c022b4a5a4cb490fa12d3619d83189697193c38a4b498ec6229438c4b4784ae0eb25a2c34106312d0e13782ac96830a242bf4b3f82ee16ec2bd4b3d911e2a6c2c44b3b87a600f259cc26905a60ab259bc75f0f6d2cd628d840d09c52cce318803c966306bc45a4b2f8b5a2cb617786d896571e5444a878c9653143438a4b278a061c0a592c8891647226c44c4b2186e2293258fc75b10a92c7613482cd05592bfe57f87b69637147c25e4b1984ae0eba58bc63f0b291f6e3b087da962b0d3401e4b139112226c3e9828296231cfc36d4afd8e721cfc57e4b0f950a1f5a586c7171617221c584c8a711492c1e56b8886960b222c44688769607147425e4b018a82159257fc87b111d2bf646886e3119d1eae44287aa95f70b6436c4af985fe1fa63b187e895ef22c416c82b106ea2bd61b9805895e7003c006828295e30b6436d4aef87a20ffa3a6c04b0e9a1dea576c2e5050622da575c59f0dad1d363a6879501b12ba644688aa95cf0b943a186d895cb0f942cb4ae38efa20464428810954f2a9c3e94ae186960eba56fc3e509711f0643687c095bb097c193827e95b7097415b81810506162c56cc7d115af229c4294ad5886a00f2569c5410ac52b463038609005d2b3e1a3803c957310ac55c4acd8422073a565c8151126200a564c57d0af610dc314803c957b118455e4ac783c617aa562c5430bde1742561c66d00b12b062a185f70b9d2afe44b885d914e217255ec23700b12abe39b872694df150c2ec4a55885a080401e472194de27c437289f7155e295455e8721155e29bc4f886e913f21b944fb89dd122e0d141a1803d157e137c2048ab10e5d2afe53789f1157a1c8437489f906161cba55eca6f13e21b944fb86e913f2245c4ee872114ee0e0c39a8728957719044f7472194de27c437489f90e421b944fb8aaf0e3e2ad619d87068e432abc53789f10dd227e437289f713ba245c55a87211562117426f830b0e0d2ae62168702956f0c3c26e4ab594de27c437489f90dca27dc559c7350e552ac61c2838300b12abe1398a6f13e21b944fb89dd09fe245c280803d068613ec37489f9155e0c5c18c820103a6037c26a80590e0a1cc4397846114f52abe53789f10dd20dc44fc4aad8aae1b3a555c5530d9d2aa64258aa791362222552c6d313e92a8e050809f15312a864a1808112f12a7e14f8589153b1f8c54dc87b10b12a660c18a47948e002254bc5c30dad2a5618a84e2952712f45134a9182b215fa547c3850a4e1cba546c30d0d9d2a2e03c828294df078c5374a89863204d426e4a8786de0c62542c75f109d2a0e04e82a09503060414f4a7f8872178a53dc4b5144d29de291852100b129c62aa86ce94bf00240b08a5e94df245c5388a770d9a0c745378a7b13f21b8c4fb89dd068a0d0c2708a7d89fe00f253dca6f14e229dc366831f122e0e141c1805913ba14842714a6f94e229dc366831d063e245c53789f9070a0e0c02c840d13b929de48b8a7713f229f453585eb14e227742068059070629ea53eca7713f229c41c28a7b84e60c7a53bca71122e1b8c4fb89dd14ee29bc53cc273063929be37189f7068a29ba53bc5e914a629d628084e094e3245c53880ff13ba037c2ac8a7314d627e43718a6f13ee294c5364a738bca17ac105842d007929c61398559122e0c5c0968a710bca17ac21689dd01ba103401e8059041208cc0ab4a71825a245c11b80590cf611744fc8a6d0dc627dc4ee80dd14a529be48b86e313ee27741a1840b007929b62ac85e894d719f433d805894d31dec533c02f14cb1d343b74a638c8216223a3c747001129860048a5f805e1d1c449876c94bb0a7c52dc88714b3229c3ee4a578e621c9a52ac6e913f21cd43834a538c46188401e4a51881a293e29084da949b09ac19a831894970d7438b4a4987ca12d2523c04b0e9622543bd4a458e9a290e3bd804a94831bcc51fc75d113928f61fe83fb085e11da51dc2db01a128e605484b8946f06542cb4a35811a127a519ca2714630f4424d4a2f939e13144f64a27944e28b651589b7098a26ea515c4cb145313044e64a27938a275c25f89f4944b03f4070804d0079) (q (ReplayFast.packedGroup 6 0x16e4493891f11f619240c0871518de163264dc6e3198e326c17288fe998f229445587630eba225c42b86f30c02249c2df85a511f6247c615c5411855330636b82b512061b8c04b8cc11236331637185bd1902249c48f86010c921bcc63c8cc395ae225a660c5b10b3e16e4493891f11f619240c0871511561d743f0885705461b1c2c44cbf809a03040564c9b84ba0ad4371806900ce1c641ab83ab05de0c8447d86f702be228c3ed827e951b2bf460a8c9d0a1a1394028804d0a5e134c26a8c9b151a24aa65ec6931977229465cc8a710e52a364818933125e1b8c3a18927151a1b541728395073a23fc65c88a50ec6225c37b86f3064e17b430085f1120e246c49183190aa205242bd4cb992061c5438c8c510c7e19241ae8923123e241c2aa8ac6951b249c499892f0dc61b7465c86f3112e1d8c4528719151a0d5c1ae8a4d120d32e64938051009e17b430085f11236248c2cf85510d16178a64dcc1500a2013429784d5122e2bf44818c9d125e24cc62b850d1966326c1ca839d0da61b8c4438763114a1c641ae8907196f09cc18c4c9b89a2326a65ac35706420e92659c06700ca0ad415d82c111fe23dc658c08d01a532be5dc86f6995b1bcc655cbb90e292bf657e892b122e31ac654c4d111ed329e52086d2994b1bdc5afcb5f1139326e64d88f695fb30544998c9d125e1b8c28684e500a2013416c86dd0a5e134c2de8927194a09a43678afd0642156449185f118a22ee437c4afd8dc60a2c0ac856f0ab2246c57e8922994b24bc371806900ce23fc54688a50ec6225c37b8321064e0e941b58906951b24bc371806900ce00cc01887150e32314431f864906ae248c48f83a50aaa17ac5468354994701ac03486d70b4a1ae42d8891f0bda324448d4ca185b21b7264fc06700ca02a416f80d0993b315c028804d09f614ba64dcc5700d6019c03280d101a612cc24c83f6981b01a403387351819326632085470b0d325e1378316992701e46494c95812e12e2649c3c1093d32460af8ad2976f2edc3ee4c8f8b7a24aa646c06b00d21cf42d286ba990b1cf45b84c5798ae321448b4c8b8ab21b3a628c6e918a132262a88c8784e21b3a642c90b099624ac485806700ca133447b8c8509660bc40684c8580d6019401a83f707fa16dc1ea4c838bda1582571c3dd15c6012a640c06b00ca31fe1f285ab07f931f626688f698f702041414c798b6e170c48d88fb0a8231de0c08588963f06043658589163e21fa63ac29f18e722ac638c88d0fc131be4558c6d911a215a635c06700ca31a605482d701a131960338065056a0b1c6324c678aaa178a632c8f718c702a40684c61806a00c42854c5f8a9e1b3a62ec3c118b7057c5804c5987ae0fda62bc90f18ab242c25f891698a7052c3674c518c861c5257ec5430bde190c57e8562989f0b644814c4d85d21b62625caa90ac531260cd8596988f150c2b14c458822138a621c7330e09310645287631092158a61fc6530b0d30f628787149877027447b4c3983461a5251fca3f109930de1698269051530d61ab835d07560cec4834c338ca61622618c2cd075d30be27284a08ea711fc3a344f7805e1dcc3a9883309ed30b628684da985706042c54c2988f611f45304c278dca30962fb86f498470a7c574cae90fc130862a18c1f8bde15823a5c8950e9529a6534804a983b02741514c1b84ba0a8260cc5d90ba210642034c0f80d2019c15d8c0e982f01fc1404c158a3a244a609c50d09b91db63b6802e98231adc4934a419482222a522c37107551d26522876e8e8f1d243a34c0f920630361bb83ac981702041404c098ac229044264c078096197c3c0883910dd30165878562902b224c40a4c0388520f52593c74118022c543158b2698031c1c382850516ed2ffe37186f7112e1d8c4528a4a962b0d3c58a4bfd833216525fdc2d505552fe655c840e97ef1c9c395837b15792f461f38bd097eb10d41ea4bef97d618bc3188bee97e7153c2be4bf197d618b43158bef94fa00f45f6c34f0e0d2fae3818705069a29f25f4c12502620eaa53ec50114f92f9e3388be588e61aea5f1c3770e552f861a5828c97bf0f8c2c94ac38cde2b0a3dbc5a70b291d7e3db875f17bb223c3694bdb846a07125ecc18b03852f5e0a2828a97ab06341574bd387c212ea5e8c66d0b252f3e3e9875b179b22243694bcb86ba2e5a5e4c8c90bee23125e3c20700792f160bd859497871c1c382828d0216294a5e0c5550b252efe15a86da977b2ee43794bbb856a1b725dccb09112d2ede4538848905f22344174bb585d61b6a5cacad71091213e42787170ebe22b25c2c04b06ce1fee3bf886d0ff52e060bd858c96eb05dc2da857a8fe722543f94b6d8aa21b3a5b0c4fb0e152d762218b8496330b8458c478384d60cd4145475980961d643c14b5b8efe1d4c41b851896630c9c1804afd97621c5257bc8c717522312576c25d05050a7616986dc816f2e545ad829d0d8622fc05b809715fa2bc457688b90fa62db43ad87b316611ee6313803c8f630d2c383429d853a2d6a3b0c7610f710a7645f80b7012e1ec45bf88b715e222e412e8af7053a2cc43d9875b0fa62bb257bc097016e1ec45ae8b748f631ce43a188d111962b7c25c83e1096e231c1eb850d0c921c5445288ab0ec61d743d8885715ee22e45b0858c95ef0b6457b86dd02f6) (ReplayFast.packedGroup 6 0x2b2346c8b1120624bc487805b12560c34019803109ca12dc04b875b11fe1a34139890706aa326c44e888d0fc21d744998c1106ae313e39c872a9823097415082b50ec71ce436d475d920e326c44e888d0fc2240c12e806900ce013c026870f06ba0e2c15082b507491a36272891300b624ac49788b112060c344878c6100d601a4027804d006600c402880350d9e315c2ab855901c2247c4918cd70dca246c31d85f70de62274446876312661a34662875d18211d8e02d892b061a1d8c36b87270c7e313a676c7431715315e62b86ce8eb7318402d892b061a243c25b88b1009a1d6c0564cd58e721c9a659c74316fd22c6497890f00b624ac1868031006a139428588b10969315e2ac8c4491630b6436d8743194624cc640892707ae247c41e8cd7123520f637186011742330c379405b921e33cc02d830d19f1016e02d830d1491016e4818cfb18ae24cc49786e319aa0c34272891f19660d5c1ae8907122e1b4c444888f1116226c43d888d1132216441e86f30dee17b4190805b123622c4676853f11a709cc36748b18c7e194c49180f38aa233c202dc1f90642240c1b1836506ae234c02d88b10a82182c676865b0e26012c3bd8779112a224c3b7881f005e03cc237853c99db01a403383a5120616242c3818107ae23ec25e82ed19d9341e2a3865318ed32ce48f8cb312052d965b287dc9967315c499892f0dc600c401a84e50a1632cc36988891116226c446889911561bcc38b85ed0c7e194c491855919e11f9640087e49a07246c2a8857899e31b3c0a985e498af244c6788cd5124e0c340188035122e142c681888f10f62164683863f0cd6315c48f8d0b8b0e34261eb84b49a0f0c3466a89271a0b1cec3934d038da6134465984b711ee02a44814d018dd21c5a67fc04d0062038267ec2690d9d33561868cd519f312dc05488f709a2245a67ac26f0d9d33561868cd51492247a66ac90319ea025c679892f061a139425a8cd5126633ec369888719f2229c31f87dd0e5e1c9c1ab82a104c61d8c4834cfb806200d4659850a99f30f5c481804d111e21ec42c85870b1a15040bd8181123623ec056806900ca0bb42dd81c499ab0f5c481806900ce1b8c3248cd51112223c445889b10f6223444c885911561bdc2c68717064206041ab88fb19da33de17683a499ab192437183d700d2019436982b5057e0aec47d88ff02d206f40e3817b0b76163448d88550c02226c66a4cf5861a12da679c91319e313ec61d891699df0a84361871699db01340564ceb82be0a0a674c7330cd61c9a673c06b00ca0144672c3e907f9313e2e188fb109a215c64888ff170e31e44814c3580d2019c1ab8c35189e0eb2646c06b00d218fc35c8c8d0c2a247c3298922986b01a40338c3499c72e84637871899c331bc38a4cdf996631944814cdd87220a2a66dc357055533661358b6c99af16dc5774cd591321bca667c06b00d2333a669c87b10f11cf6312806b00d21cf42d886bc99a317bc6234ae180d2019c1728ae095470a84551829e8efb1df40254c438c4a310a667c6250d71210639a8be2907f210441f4ccd89ca2bf42ac892295fb1b942f886f28ec70dc457e475d89ca14fc2ab891f0eba154c48d475d924619042f886e500d601943798897113a1d8c3ae8853109a161c2b083d707820fda665c1530d9d32c627d8a26991f2afc2e84c3b8996242a57ec273061a1cec57e4b638c02158257ec72f0d9e014402785570ab21a1a546c4c5121d1d6e033806505d632c2391c4c7122d0c3657e8c8f1256328c481873916c624bc546890f09ca0c341ab8371120e1b9c131875b19361bdc47f832105ca1c8a3adc8970ec61f7436d86f9856a0bc461d82a0861b2a344878afd191e24ac65189030e721be44938b6300d2019c0198031075a0eac15a82e505de0bc4190835511fe23ec47b872904ba027431f830d112e226444e87630eb61d743ee88750faa0a8c13f818102b2057c0d1891f12361a542cf854f199317b42bd430d86421be44938b63125e139437b86fd0dca17b430089231226246c2a884d30d9e0c342f44ca38e7201a4033837705b20eb2391c06900ce0e9439183ae993b23dc04682e301a5326e37383270ded323e5468cc1121d1be657e8a8d121e1be439b8917098a24aa37ccb6315fa2a3448784e50df12bbe035806515dd1bee2de86ba8df324bc035806900ce327448186fb19360eb41d7872506e20c8435d86b9120e17b437386f911321d6c4448c8f0da60afc2e088fa99370b941718c9a8df724bc035806900ce00cc01888ff19921c941b886b9120e0d542f686e7064e0ebc37d889d19821d74495884d05de328c47d4cc9993a240c47f825d125e01a403383ad07560ad41908cc9112e33043b1892b0fba0bbc178872911f623dc335809d123e06041514cc980d601a437b86fd0dca17b4663c9230cca1ae2660c4c5122d3276034806706ee0eb416c82d7193724ac26488f698af19ac332891f0a8e248a5b1ca8d18ae014402684fb0a552bf65468051009a14c2546ca8d19362bf436d892a95fb2a3457e8903182a3274497893318ae14342728cb316c5326e5468afd182a327449789330a1a139415a8c9b16c624aa520c6d30c0229025b1c6e300d2019c5b18763114a1c641ab83ab0642329264dc9030dc61b5c66084b907ae326c48d85b10b3e))) (q (q (ReplayFast.packedGroup 6 0x5ec0c183d7037a05642b283c107620f241fb880708ce221434d87c90481350e6a684b694d718043698d711ae928f66ad898b136e068448488bd11be025c6a1855b0b76363c4b9825d147a272436e89c514d60aec3698889111e222c443889b10f6223445387d310f222ac3ee82a105460d941b1817b1b2224f46c489c71b2608ec6ca82571385365637186490d2a1a6c3048b5d00961dec44a876f0f422b440b2807f0505364e1d381bf0642056413f4d918b7600746c2c16b038529ae2dd86dd138a356c4c580971ab2363c4b985bb003a1b744e282bb0da6097444488871136229c3e987dd054605ec0e281c30746056454580d2947b16ec4858a3d0e521cac29385251562092c11a83a7075a071419c80c3028528f66ad898b1b1e25cc12e85bb012e1ce439d8735138a271c15d86d31112223c443889b10f6229c3e988790fba0a8c0bd8a3d14d602b40958cb694d70c841cf8d84947b270c48580a7003a28f40e2872f047618fc53586950be227026c7c1770f0528f629284b3147936360928d8b8672050a6c4c33b1b060ea26c3c6e30c021a5437a823b06420e9a384c01d12160cec1d383a9049609440a08059007a0f8423883f717ea10dc384480d9ab6262c45e88df0dc6180440689ba9a872eb44e28d431ab1361613f8159037d360e09280ac9b031c546bfc50d0969350e00e8d431afb270c12b8d658b82071c0a281c4901b19244068d750e2e1c5436982970a6e35926a1c9bd1a8627244db8d7904e6214c4de4d3b8282034a429c90b1a76214a6bdc2bb0da535e637489c11ae715644694d43936e350c6a6872a9a87356c4c58bad138a15044db873b0e6a270c4e386011ae624f416086d31112223c44d887b109621e442c856302b2353c31f86950b1208ec109817b1a8606fa6b9cd5b131600746b88d729aeb1504444888f113621ec425887910b2158c34a858902b235d26bbc51d0e5d35ce39d89c30e6a271c30089bb0a8235cc2b181590f0625cc15d86d3111e21ec43c88590d2a16246bac23b02f606f26b9c6011096213444d888d10ea222444e86930da614e415d86f312e609ac69cc6e51a7135c631f8d4e901b19242a088ab115a35c4446887b1006213442b8879112615845d08693101a0ec422083dc90a719242a080a7003a35cc38a850d096a0f5c1f08ba100b2062c4294d738c92150445588ad111a21ec426885710f215845d08693078235a61eb8d689ae319242a088ab115a223443d884d10ae21e42b08ba10d26106c1d883c89adf048c07d81429adb0f3c01e4d6b8f0625ca6b4c46707ed214e42a88531136229c42588730ac61a540ac823b0379356e6ad8baf1389359e2df86d89acb2e6c6b1c693197332e44294d618a3626e26afc4c7137535762e186de9ab70b545a186d1144e02a46acc93d09a226ea6abc90b075a0e943a0832106720cdc4e386f5007a17b423a86b69aab1a546a9c6f5164621d26a8c3cf0af129ce18f831701fe29ca6a7c72f1a9b14744dc47b98bda1a7231ac6290f7118ce319803b0c69352e15d836b131535263728ac49a8f242c37a86fd0dce1b9427289b91342270426e80df14d5350e39a89c70e76270c31f890911be350c4ac85af0b7626fc4de85410c02158c2b085870d261a541d8844103de09041ee87c51a8b224c4064d438c7e06044df85a10cea26f44e086010a861a540d185629a83158c2b48545079134fe0ca82aa9a7b223442b85889a7717bc69ccc8b138134de2f785431882314269ac26306ba0c02699c19b056534c601c80370c6d34be27d87071a5b137426d820b01fe2ae401e4d2b86ca145c38c4cbd997a292a624c55718912a9e553827e9a531414281803c9a4f0e741c882aa9a4b1b4c583858a9a470a3c1458109012534861ba80a50559347e2df8c4c9a3b1cdc5b84d1b90fe1b2a54fc1810a8e2a7a68cc16b0af5345e0c08a9e9a2b19cc1c187289a2716c436b4d11826212da686c25f04ba2622558c05915623432687c3891a1b149c3954cfb82be33ec6484d038a82150c503477991261de267dcb0f04fd2e562c38b950ac133e60848b7699e70dc43974cf1922e1be449584c500b521a6449886899ab12945134ccd84be09fa3adc15915a51be6489875b0df122c639b86d68df322c4493805b0df212942de8ce699471b942fb86f2987b1b8c61e4c618dc61bca458c6f9123e0c34630864911621ce44994c6189ca016c37c891f125e31842528cd719ce246c2a08601199a33541e0856110922134453888d10a6227463c86f312061b8c6518932999b1be448f85410b0e215444d889919993356035806518b13336272892f18c2333466a86f30c020f4448d4ccd925e1b9c4838ccd11a5335666a86f30c0216dc48d4cd58de62bf42f686011a06248a662c269051922c631f86490e4e24ca37cc9130df21d6e27d89170eb6016a37cc9170b5622c42aa805b125e1b3c12d827304e2241c48186e70dba33144998bcb06ba22ac63886f8998b22c41868c578cea3352415c88d1055315633a8726916316ac36b87431161304626388f69163248c3ae805b09ca1ce448b892f124e17c437289330a1e2ef4628475d80b6244c27d8c548eb712fc485468d911a213202dc913121e016c495868d09f6242c48b875b193e31f23adc30d121e016c495868d096e013439f86db05e2) (ReplayFast.packedGroup 6 0x9744e2847310a622ac44687d50fc20a8404b84d1074624f2677c9bf1216270c32486d31116223445587171a021b8c4e089c71372154430d840d0bd21c2c0ed8a7c83771c246c6890b06da0dbc02c81bb156326ec4e285c108e6289c26883e1127a00741fe48538e2e2e5c38c863f0ca626dc28689c107c226e4425c40d08c906ee4df870906e227244e18649072a36344e2839906d6262c485836d06de01641ab89bb0376214c44688ab1095214e42b888b17361b4c0bd82c115620712425c71b0a1a143c4db87dd87c212d20ddc9bb137e1c241b889c90c9236344e2839507320dac4c58357121222f40dd897305761b4c44588871096223445383ef11561f7438d8cef0a1a143c04b84bb136d06ee4df8d8d138a1c241ca839b07320dac4c583711392242445e826b0f0606ec42586d30582289c49e80d11af2214a6c6c9bf0e120e541b5898b06e227241ab81a1121222f43a1873f1386271c32486e30e2e22ac45488ad111a226c43d884d10ae226443c88091b192a0e15c8a8290131b8c3248b9b0a8218045698ba10306158437a81f51011218e43d88629b7700740694db9910e2c246284db78bbe13826c9c2b50576364a6dac88d0fa936ce0ba857a9b4f222442fc89b10bd03ee07d83a88ef71b8c6d4865700961dec44a876f1b4e17fc2fe802e9b630f3c2c04daf8c2e186401e4dad8bda1a526d5ca530e092b460ed83168e931b8c327865115a2368c3a48da68ef31de40254ad18dc6368c5688da989de0cbc37b4da78dea1bcc197832d09da00ba6d2c22304420a7a6d1c3651b43144c38c4ad18e922b426cfc07f065e0a026cec0f70501229643b8873111a229c42b888b114a1b4c38b82bb052e25cc5cd8d8f13792d6e5ad804a8eeb00bc41c87749b371bd434a81f1048136663728d978be21bd26cac6b508661aea6c9cd8f12e5354e6a986929b2331445dc8afc9b1b26f46c5c5b90db936261eb8d809b0f14fc3674d838776161a6bec6e30de935d62a089bc90130ec4404474b8e960022404c6950d26090420d87cd079220e440447098e1235b617789c505da3562532c3d7097521fe120802f14ca1f1a42cc88f10f62164444889b10fe15042c386cb07760f726b0c02f07921dc46adc885100d355e10a8213053d201644a88049a9f17b430089c71a8f0cec3824d4381fa025265dc14f029a0c5a612cc3d17b732ec34a4bc1803a0342558c01d12791f4e2e18a268e131f4c36e8708901b07f418b47fb8cea1cba3e9c5c30e1333546ad898b136e1c244df83e50b5e1f4c2a78d8f0dba165c4b989c502f6064c12e82bb0da6221c45387dd0546025c5e047d3936e1c244df83e5097226dc3e98d5d138a242c38489bf0b5e2ac44e48d5b131626f41f2880d04ae092c4e187fb127a362416089c70da62224447889b10f6226443c8d87151f18fc3218a8e901b0e9c1d68a3d1b191f4e4db8709137e0f943e9824b101a2f066a184bc951f2f044e0480d8fa60e7c12589b70e1226fc2d783e51ab6262c04b8a6b138a1fec49e82c10da6221c45387dd015a04ac18c86cd04b6165c0bd82a28ff7242c00e80a707fa016422a84b48fa726f44db8709137e16bc1f28d5b1316242c3e989c9147a24f454786dd138a0b045ed86d3138e2224371889b11321fec4e1880d06420e846128d570cc62702406c5af07ca0e9440686cd0b2e2f4425e8193025201625edc90b067620343668597097a064c6a14a8f921626dc38489bf147a24f46ad898b139216bc53589c505822a3c36989c711121b8c44d889917b6270c6c18d57074a198c1908c2513812a3e19d8a8e97b727244e386010dc61bd41908a8f9b060e92535c5af0db928f62d783e5003a07141fe8193097212d4053845500b11f4e4de89b70e1226fc2d783e51ab6262c48587390e761cd44e289c3138e18043e9893d05821b4c444889b113228f453586cd0b261c7c25e4a3d8e76270c39a89c70c02356c6c18d4f074a1c7c1908d468fa716bc1f2801d038a064c547871f09691c264db8d5b1316068448488bd11be242c51e87090ab616ec6c786dd12e6271412e82bb1aea2ac44e486d31112223c44d887b11321f4c43c8bdb074e0ea411d825704a2270c32486950d3617b42338d61127a35b438289c69adb0aec369888f10f61924445888d115621e4444889b0fa60974371871706ca0d8c6ca4d618b7600740a08d6d07fd2f6e485832106760ce419b827f138e00f40ac86e3079e1bd42f6858095631ca43958d610a4a0074558824b17b535d62dd8d8f12e6356c4c5825d0dba271415d86d31112226c3e983a31ab11fee347874486d3192c326804b0ff60da21d1c01d019e034403c83a3050635960ac81c69ac31ca439584630a4e2ac412583a71b160eb2384c709175a35644e24b538ca61c52547ca8f16a61cba6a1c90b1ac2016428f89b89a73078c18b4a6b8e6a271c485880d064234e437a480d863235bc1d24709937a28f44db801d01a204fc6a18709138e35744e28d7d1ab6262c4db890b101a2724395852514d62ac415d824b12e60cd41d34d43803a03441d18d651a8535c60a281c69a9b09ac18b4d43803a03441d08bad138a0e8c6ad898b121222f44e18d431392212c36982bb12e609ac18b81470f05212e3248541034222244478d75113621ec3018605109621e442c8b9b1742)) (q (ReplayFast.packedGroup 6 0x2dac6fbc6d31beb37d415f82c512dd37d64a982bb12a937ce37589a49be327ac4ee850f139537be131829e9bdb115422f83fc9bd7078c5394de992be379e262895a9bcb11ac2348a689bc7274c4ea89d10dca19042e84de1811e0d241464ddf9bbe255416489389bbf0b0415f89349bbb265c2fb89929bb704a40a14dd98c6a00f41e9857e9baf08c411a81569bab06642cd4dd3933626c46c68a209ba328046138a129b9f078c6d785e49b9b36bc2f14dcb8dce1b944d64dc98dca278a619c547186536f66de8dc7942e17dc5024dc59b1a266462889969b87285c50e8a0f1b8319042e74dbf825e03826deca171b1e28126cdcd031b2717dc2b04d8f8a861582690cd21142217dc4ff4d8d86ba1c62615ca0512da283c615899e9af3118c34580530a6135be2ac852d84da1b3a294c52d00aa14a26b6c6a70d56178a6b5c6e70dc626d26b3c133015d353e1e683f6911b13244464d4b826602c255dcabb13e134ce13686cf02960a2a692c26d0519142624f849d086a142408383f301a534862f8860113f9346e07084e099df24ac01e4c0f92d226c44c1888314012fc64f684d112892f9630089de912b264c436896e899322544e684c912852d364538b4d1349211e24f810b09350c3618684f9108d2d3637a832712ed229e37389a49137096410281fb0bc9225626284d1127d224e3738c9b0de618044bd488d93ea275c263894c910b25e44ba84c51305220e19386e70c0221b45d186f4910320a42c584ad895a0a8a43ec5e3108618f2436c15f15b9211e26984fd108600f2422c5ab0db9210e2f182010bd520e60ae8ad28fff0dac5a6401b80ba004c00d402f8ffe00ba004c7ff00111f3e3ff87ce8f5f1ffc3d7404b9072012a3aac8390ea9206e41c881a8ee721b43b9475790da1d5a3a8c86d0ea11f2e43687ca8ed721b43b54777910a1dda3a7c8850e9d1e8e44287a28f1f22143c74789910a1e223b4c8850ed1153644a854c906322544184817912a205a3dec8950f791e8644a87a08f0f22543c3477f91261dfa3fbc8930fed1eee44987ba8f4f224c3d346cb911a1b2a414c89b1a351fae44d87ea9003229c41447ef90021fba365c8810d9520a643e86ca904f220c365454d90861532412c8470a991e06422854c890720a4241477f904a120a3bbc8270905012e3c0804a8ee71dfc025402f8eee00ba3b8c771005d1d5e3b9802e80131d5c00447558eaa00223a8c75100111d3e3a78008958f156456343698c920da25cac54117292a6600b8a9897971d045f84a338da228ca5e1c5411a492d163758bca8b1f151c2c74b2d85e63572570c5b916592b361388d3295870bcc5e04ac185ae3482558c26b16892a3e15a8c0e81470054051424380c2090a122c061048904ee02f813a810f00340434a4b8dd6292a120c0610481058e007816282cb003c0b24187802e061a0c2c0170309062600b818887bb00641ee43df80320f7a1e5c01107950f2600883c888db018c236401b8016006a237c06308dd0216006808494eb1b8c38b4a3d8dca2b02452c5b70db9226639f8d4691170b943c1487b85c2363a43cc73f15c111de035847684b301a412c485783ce2b320a1c0670285214e0338d6e901310a420847e184de34fa3eac64311563402384c40d0bd10e8e3a18d6683771c24485836d06de01640dd87d50746095c56185a917c90e8e6b683a28edf0f9c2cd43a38ede27144e187d503761c241b5898b06e22724485836d06de01641d189c710a620244b982bb16ce0d5c4858d01138226e42aa86770fc1202619d8d8f10121c1438387831a6210e40b9803c90a7242c31f8643138215543f089b8901309ac5e147e1881a178c2f58a53062a29d21d1c9c50faa1c241b5898b06e22724485836d06de01641ab82f710120e8c4de85a30a9e363c6c98973144e09741f387e090131c241b889c90faa0dac4c5890b06da0dbc02c835705ee0e8c4de85a310a51f564dd87d505de0bb440489c4909b185438247d58faa1c24485836d06de016455887d50376359a35dc46308aa1aea3eac9bb0ede27143ea82ed1013134449e47d5937e270c3b789c50e120dc44e4864903760d5c3ea89c7067620244de85411a9e1c143838857111a213444585630da605646a58d6a90af242c43b88ab0d2a340411d89c1075e041c52948098e120dc44e4890b06da0dbc02c836b13160d5c6c98cee8fab1c241b889c90c920dac4c583570342242445e86e30e2e229445588a9111a226c42688571116226436988091b2626f23b7ca9703771c243ea81bb0b52242c1b7876f06da01642ab8bd1144d214e1f18a8e8fc3164c2cb867702f6270414f8c731a011f563ea89ba8747180437181a1121222f41f185af151e1c5c45588a9115a223444d887b109a1f8444c88790de60e8c20e86928fab1dbc4e18709072a06ec1cc836b13160dc44e4890b06da0dbc02c83570fa9201e20685550cee178a3eac9c512160f8c2d78a8f0faa22ac446888b0da60b045138a3d12791f5638d8d010a1e27044db85550cee2e3a3b7c709072a29ac0dd43a38c021bcc37a80f90d2a07c401787730ede1dc44368895110a1fd43e388070662366c6a0825d04f6355a0ddc70907220e541b5898b06e22724485836d06de01641ab89bf1b1a27140dd89bd1b1e364c4b98cef0b6a1d044e386e31376) (ReplayFast.packedGroup 6 0x3a5c250891b0c36202274ace5309f61c1c19087031d2a3a5c74c8bef0c3618944918c51124d3a6648d8e1b179627f462889fe9d2f057c5e78ccc9d2b24ac7118bcb18a22862746c15f0ad13a1627d87070642097c723ce471155394e27d870705ee23ec696834f1d0a2c52723cdb51c5b0a04713c07909392d263bf8b49138e25ac5118e2d1c4e143428985110a1e276436b84b70db6025c7238e53140616c42cf8a1b141a192452582d91339394e36d8e2d119e24b4478825f02be383416c894f133a0d7452582a10fbe2df466782830a8a150403d874b141a290c2d286511435391e12f88ab18e20b6471d899c9c4f389c7208a029c5b0adc7234e2792d6271c3688e2d1c4e394a5a4c2f7169224cc70bce8713912d265a4890b12b22efc70b8e8c9d2308743a64e1792163a2c2868d2d14fa140427f8e911156385c1058a5316ee08144e089c30c861c5c525835713163a4e16c83a69c2f242c70b4d2d8e0e34b43814e9182be242c3468db5199a0c8438287070bda14045298e8f988e2702745c90b1d163a365f789bc9d17242c0af8bcb138634dc4e08e199c1213fc2808e189693097c17b84fb0e0e1c0c1058e87006a12745a48a2518253a2622d88089d0f13ec3838703041634bc7408109007a3a1655c8e839b7e1382740c4fb09392d261058321093a126c36d8079021210dc15a803d050230d45a44e7f899a39f636d82f1126d1dfe3bf89dc9cf7190c5254e7982be2efc12f82831cef020473ace0d128539ce2cf85b11cc327bc32489f28eff1dfc7378e6089cf13ac2738a669ce30b14726c25f1c9939be26589b8891f0a0c362848f0ac939b626689409cd719245254e69876e0f2a614c15b18512c3e58782829ccf279c732caf1131d39864f38e611371398e23d847d0e8d39862668e0d1281397e36b86db15e20bc44a289390b3e39144a34e5d8a1a244e04b84b68eff25dc3bf89129cab1594521842314cd38960af8541199d244e4898e2513d1394e70e8a0c9c4f39147138a1f1c8f2bc44ce4e279c4615042c1815f04be1b5c36d82b5199e22a42de8e268eff1dfc4ae4dfd81522b7a577cdf512aa1b4c5858d8c8eff27ac5778dfd0efe27a2716c15f119e24b44788d371436387c50f8b8b0db6283416c8e469c3f057c2a182c50da622244438b7916fa2c242b18e2d19991dfe12f877f1c3e14344ef89e70a86057c25a86db07ae0ad46678855187e29244f04e1f8efe277c0af8d371ca622a47058e1f1ca9396e48e88e914d1396612181b29ca71dfc4ef815f1a6e394c15a86db1cab24ac5938a189ca7057c2a1825f199d1dfe12f8485094a382c16289df118224442a1815f0da622245bc8b7d1052158c2b2827f050601c42fc85fb076a0c943bf876c9b73057c667cb7916fa1594649828297f302a425b4aef95de14347208dfd13d62574489897713d2279c1628bf913c629244f086530a8e1b4c4478a9b1a1531960bf8a4695df27ac7208dfd1c162bbc4fb891712be27d44bc8bf9058a27c463289ef0ca62dea632cc6516ce3962632c59d0da636e44f94aef9c8237f44f4897718ca0f44577849b1a5218c42c082070e0931967298ccf11562dac6368e0b18ca24ac4b48e451c46266c32985470b0e0f5c25a84b9026602a4297801f08aa0f441fb4c658da613442d98df5058a319449a89671c3602a432489650972151c5c44ccf8b06382c38a8e270c7e333c5934e539ca6382c72a854f1cad39662a787150c7e2e3a72ac25f1416258c48f8e55058a22ac6da83d10936127c69480790c620a0c0ac85809caf292456f8b8f08c604cc2974e55923e2c9c7134e539c16394c4558b6b0b42282c71489629ca716842d98e269ca30b5c727c0a905593936191815b04fd39260c481b097f3186c5fc8d290e052fe631885510e0a07fc2f285e908ba2fe271ac8150ed9389e38a8e3518a2194c5044dfd9bfa389c4f48a2713d6272c2db8e4912ed392e6c68afb12dd39267248df11c16097c70e89b908f212fc4f88e3913dd39262a8861b0e061c142bc8435021a141a713cdfd1c82389a723c99d1c8b36341ae82b7030231cc6f74e4386ba2a02720c5b70dad38fe17886e09c7b036404387890f2d38ee1ae82a09c73151c32988291c6f22a438a4e359c6a192450889271c3538d648f8e1b140d389e6fe89e912ee27ac6f88e0b1c5e275c4ad82c516ce243c38a8e1b13a6314432989d51c4e2742719ce2913e938c626289dc9c5f277426289e69c4f18942ce8e218a9e2e9a6fec9df1bfa38844f489771be2382c12f8e2713d62304471891112ba244c4f3815f058a38a444488871c362de45be8b0913c6158c13f8e2d8e321c5432b85f90bf60c94715c36106be29a2714c2c50da5389e2a189131c4b386c4f14e239256386c5094e219be2272c2428e0b13d62304471895d122625dc4f4815f04be386c4f185431c3e22ac6da8c710d9611fc2408af1131e0d7415b82a1199a0a0c04e8325010e1d443c54e1f9b1a1c54628898f0ca6279416c89e10b4a1b6270ec5ab0dad386e70485050a0638665298e17962a1c1270ac91300b1384e4de8e1193da12fc4e74e0f84be20a2706c2f10db5382e37589ea9bfb37f44dc4e098e061c1c703c34f14a538163c7877c9c073634700c829115137fe00488129bfb277425f89ca9bf71d3c40c4df99156)))) (q (q (ReplayFast.packedGroup 6 0x2fbc500492384be23bc49489230fa229643f482a1193e01cc180492384be2164140807d11de24a464f89230fbd327e1508da51c0a028a646cbf91335248e3f583011d220bfa39ec4cb12d1157e491855f056e1cf457889028e7b097c2af873d05862fac7528bcb14a633fc3218e0d12951cf616182b7056a3aac39e850d0a1e3234753815f1c2e2124584871706ae34b43808eb2991b240c47b8c9f121d1cf615b82c31d5617b415a8715115622b43468db519a6323438383210e7a0a1403c8e931d3b019403380d311ed1cf615b815f03521a54753891b0e7a249a646c715115a334c4558c6d0d1a0adc75586f9191a3a4e7538e178bda3a942b1854314a6265c75c8d0299ff38344a44c8d8df23a940af8eac9247157c17b8e9d1d42248c286850f0e263aac64686f919fe1372646c25f05ee32343838321199a1f443f48eb4991b3a945e584cd14a629f427f863f191a190c4e984ff14fa294c70b894892473aac4918e930df230d43838719064222ac6da8ccc9d273aac2f68ea91d261c1c1908ccd0fae2f2c5428e091b8a2bec2b185ab1a053a4e7558ea917961c0438c83571d4a29f452982051d263712754c5ed04be22ac3468db51d513ad618080d509b93abe2aa85e49d43057c4918eaa991b252c70b89d492473a8448d8c8d0c36249c32189229d433a945f78bcb14a627fc32189fc9d3b157c750850d0a263abc74e871714960d5c61a8eb49d7316ac57d4eb597d63ad46964eb78a86274a75ac70114fa08141d384cd1d613ace1d3820514f93ac617882d912713a7612f88ab115a36d46698af310b2393466683210e0e1c1437c85011d3a22ac6da8ccd06421c142f6868d04be3aa675482829d5f157c0af8eaf0e2e292c61a8ea69d5f157c0ad815f001e3a84289850d04be22ac45488ad1b6a1fac66988591d563a9474e86f90e0e0c8426e80d5186a0c02752c50117d93a862af825f0e2a22ac3468db51c9a3a847528ccd05060c8404087050bda3aa472f4ea586c21c54455825f11521fac638815f1d563abc38383210602045c1508af112063a92757c15f0e2a22ac4568cd318da1be42808ead97de17b45e58a5313fe27f434a81a3186638744fd4eab8e061be45f54ea795e23a92750c55f0e2a22ac6da825f1d420c84666828102be020472f4ea18abe1c544558db510b2097c57987070e0a1be42808ea7050617b4455868d1d423aa624a85689d4f22ac6da885904be2bcc0af8ea09d4b2fbc4c94ea1915a334c74ec5ed16ee2fbc473891913fe3a5634a8693047a379270fc5b10db12d2623d854b0d95157e5df8b490abd385e25b84b5014e038427184590822294c489c5591d29157e47d89130a1a34b453e84ff162a1c14102855f0e2e292c1ab8e9312a9157e47d89130a1a34b453e81e517de258427f8b150e0a188c4b285430bda22ac3468db50ac621642af491392262d2647d8bcb12ce190c5a449138e2a22ac6da89130646385c5df8ccc9c2f23ec0b08bef12c1244e5df89129a6f11e43654b499c322592489c715115636d447d88590abe333419087070e0a14045298b7717de25944b38d3712c1216612f832501060a022afc8ad19a622ac12f882b11ae22d447d88f917de2f2c4b089671ca61db43b88e630d9615142a1855f0e9e259403e8e0909ca125a01ac77f05ee00d437589331c2e288a01ac77f169200d45118e1f12d6287c42c850f0a1a0b14369888714b2097c74e871312253a3e14080eb0601244e4ec896b143e0b144898e8f0ca63a1274ec9d912d6287c16286d3110e2c24525899d17f23a66268894e9d1f322450a44198ba210642ec48598a1e276428885130a1a25ac50f82c50da622245be8e7116f2233c49688f104be280c74b832510b2388c7424913933a244c150485993b2221c584892d11e21c5c1af875910262164742ca491419387e4e3896b143e387c50189c712d60b14369888716121c641af83610e2a22245be8e71112220fc4478b370fd624b4478825f1d3a3a6414080791d423a3c50a85511d46290c5d9864f141a3a1450d4ea38f2a1ef40e883051d3f01bc06c4e8f938e3a3c27e8e9f09413a8638c835f06c21c5449688f101ce03dc07580f11d1e0c1429e81d116ba1ef45214e998e320d7c1b083251d313a7631f896b125e056414180791d3a28542a881470bd61794205861f0aee00f427e84a09d3b18fc49688f118a2194c32b8a1b141a1de42ce854f0f8a1654121817b03553a6638a8e991766193c32b8a0d143628542a78e858c263a1274cc9c7119e24b44788a4314ce104c74c8e9d09363a7e1e889c69d3b24bc27e8499007a3a3c50a8e9b8aa2187c2bf4e998826271c24e863f125e13f401e8e8f142a154430f8e9583b21792747c92f18a2194c50d8a0d0c6a3a2e2a78e858b3a15ea70fca1f058a1b4c4438b091b1a267444488cf125a23c412f8e1f142a389472aca0d144b15546434035806a24cc4b689c9144213ec162870706423a5c5f78a04806b00d451289c49ca7180c23586929c47057c2a08c910cba3952697c13b0a7928964ac82c512163a2c28686d31a5a222453e8b79069a2fbc38289bd0bda188c0af8e8e806b13ec7298035058a24ac7118d2d17de2f2c2868a011432057c69b40359ca613ec383870304160c8417b8e851d2a143469784dd09b600d4028892b144a) (q (ReplayFast.packedGroup 6 0x326c27683270dea36a41af836104be299c3bd815b03da18340f9830501b201dc00388010b0a153276fc98b1dbb24f476dcbf9136d1ebe44e8c9b09ca0c9c12f8af305021ebc03c849d11bd3b3e36989288f030c9c12f8781113a36d4140807910da2dac3698e769d570f442c04e77938a2804607c3d1093d2d663b98a430f163a8c043807100de1b2c2e683048f03097c1938c9b09ca20943c08db516d60a0403c86d3146712744e24825864e24a44848e97146224623c0c78116b21e0441284d111dd20963c088ab064e326c6d4835f06c20bdc05984ed09ca1bd42688533111a271438a8a310c7e28046078dd10c1a28645338a431766282c2aa8ebc8f5f22ac3f68c9b09da36a41af836104be0c9c7268ecd14ce1dd41828a430f8614440e8877b0e291e0664d84e5064e1ebc3c0894d127a3a5c51889448f5f1ebc26288cc8f5f129464d84ed09ca0c9c37a8da906be0bdc51384c514622804607815f10da18343eb8a67166e1d9c3e38e588f03326c27283270f02275c74b8a33139d1e061ae83570f5e1e0475088da8f5f3a8445c478191561fb464d84ed064e1bd46d4835f06c2097c73b85330e2a1dec755871506be0d741b0825f064e3b343eb87d1166e2004767815b0c1a07cc76d80d9000e1e045d988250f5e2b6a3c0c04b0f0216162c281aa9db71e5c3cc87ab0ee62ecc56d4ecf94ce1dd43d487c7148621945d9864f0486183c0af8ada9d9b097c72682810eae01bc3cc80d89cef22ac3f68c9b09da0c9c37a8da906be0d8412f85330e2a1dec73b8eab860a07b43ba87c303a139de1af835d06c201dc06c87970f321eac3b987571766056c72681f303121f5c59b81aa8dbf00d436f89f912da39dc754c2c505863aac5104e7789d2326c44e8db504be0c9c26582811442020475546df806a0bdc6b58ea90dbe257c2e48ecd1db6097c1938e770e3222ac4548db516460a042498c9a9cef097c193811b06021fb46da8e7705013b362e4895f1d9e3b6c48a88c304be0c9c6648ecd0e2d332612f83270ca2196432e821d13e627c44f782ff0aaa16943f687ef1b6a228c666886d0dea056466489ec9d9f17244af8915118623947678edb858639d276cc25f113a225c6da86cb0fd20c0417f85cd03a200a40ad80d91daf01f41424ecf84be0c9c75d8b571d9b22ac4548db516461fac42c8e4d19360c042788ecf0f261db275dc25f064e1dcc3bc87991d76326c37a84f109e61db457cce4d03da2be43e84ebb84be227444b8db50fd23b3c18045c992be097c19389f5058a3a5c4f68aa51112221c59187eb16121bd417f87170bda17240e4863f1d7617944f846df84be0c9c2748c9b113a225c6da87e916120c0417f87170e322e5c10e850d0a26144439e84cd1d9a23e446b895b0ee61e6425a8ecf07ca0ad44b186df0c9216f44b34ecd913a0c9c76b82b71d993b5e10e8db504be39341408ecf09161e6436587c11dab17340e8473d8a22144c286873d191b13a464d889d1b6a12141938a27099613344778929129a290c3ca8ecf056e3232767c25f10b20a0403e80d89d530bdc01a8d6b06ba3aa47678af113213b4e54d88269d9f0d747678af112a93b3e76782c31da30d747664ecf89d2326c44e8db506ba097c193828101023b367068af112713aa6754873d12bd3aa61af83611d522394461891513ea0b143698e71858a097c1938889110e2c8c5be87eb19361bd473888590502109403e848d0eda1dc43a788010f261eec2a580d91d9707441824ea986ba0d5c73f82b5058a0b0c4cd8ea9129939fe2748c9b113a36d41ae835704be0c9c14080810996266c3bfc94d05ae3aa201ac2f70efe00d447f89851cfe3a1c4b94e7f92f23afc73f89829d93150c4bf4ec7930219244be4ec592fe190c4c04ec38e0e1c143188a7c9d832bc44b74ebf899625e275ec5a7171d157e2a2874a806b1dfc17b803513ee245c2af8e871375157e4fc855f12bd3aee2a7855113de39e632989f08abf245c5f789ed02be157c5f58e190bda27c42a1856310a21f6c73c455f922e2fbc4f6815f0dd6097c4fa82c51d2e0c843698889111e221c5be8b3716120a0c04089430abe1c5c48b8bcb1c323ace4f9864313e1157e242835706ba264416b83a7047606ac0bd82b10152289a01ac0350abe3acc266894e9d7311ec23e874a9d6b15442bd4eb38996383450f4e5d8fbe22a41508e5d0e31248e25f89d88abf00d43bf89230abd3ab6266895092471bac3768a17126638622afc55f12da132c510892305863aae7068950980b11e44ed492392da132c510825f12662fbc7528e0d17d628144a885ed14a6057c0408a170506150c602455f8abe1cf449182b50abe121415b82c50586266c495894d144e3aa4054837306ea12dc28d80589d5312147028a269247157c39e84cb1245396600d8e589d4f017403081b292471214491835706ba266c51384cd129a3a8616b8e05815233fe13882ac95b706240d5492399fe3814242825f144e12fc266894d1d4e1c6438b850d0a26144425b84b501520f5c1f2899b1416248c2a0832506462b6c49488ef119a12d475083e50fbe282c5bc8e229d4f22ac4548db518e20a0c24588290a82282c1f284b9012e02a4150899a9d43275c49488ef00fa02044a68c9f19193a4e10b82210355385e10e8a689c0b057c2658cff9256) (ReplayFast.packedGroup 6 0x1fa458482ff0e2e1c645ab821d0a263aea36fc6df1cbe26e2754c9bf0c92270a72fc25f064e13a464d889d1b6a2bcc42c8e4d050221b4040807d09d2326c44b87e9113e218c47189110806397a36fc9b90996279a002c00512da3aa436f4117822e01cc06c4ef5850201e473acc9b0fdb139424e46df8dbe00144b6825f006a0c9c3f6889d1b6a0a044368a0500f2303c4e447ed939225b45af8a21064e326c3f687d7150a39d44e44e97842a06c273ac4e509360f045188e1d140a316c50747ed89ca1fb2716c1191d992d7e4e4825f064e3a5c5028b5f113a36d4664c28100f2303a5afc3271d2e28144e48c9b15f3139451847ed84be38b2002c6df05ee00d46b5800512be2d7c73a874d922a230c472825f064e02dc4fa87ed113a225c6da87e916120a0418087170e322d5c075806f1992046c3a647ed84be0c9c64d86f5084a2be441980ef01ee0c041408db50fd92d7e5af8e75858a0b0c73a89f496bf0d744c880b715e227d2419c4f50eae20ca05bcb5f064e2454461825f19361bd405b883581ee1ebe5e78280816f109427a8835005e2f3c72640058dbe00d417b8d6b016e00143d782b51dea2bd615a88fb1bea0b1c49a84c512b62fe457a8e049deb1b6c4b44e919bea0b1c77689348f5f22d447c825f064e39dc3d78719115622a46da8b230fd633341408c9b06020bfc0f4806f09da1dc43ba87570f461f0c3cc816501b2309c70bc04503a11ebe73b88d711f2097c19385130a223bfc44e88971b6a1fa4584828106020bfc38b806f1d2114ee12f8889110e2df43f58b09199a0bfc38b81f71c2d001612f832705ee35ac29d8005056a0adc16282c30f5e1c6445588a91b6a1fac18082ff1646097c19382f71ad6326c6d486f509ca13b40f686db119a24a43b88789146228040af8e8f850a01bc0434af58a3e146c57a47af8db61dde4cd87af1299001629d825f064e39dc4128e47113a225c6da87e916122bcc726828110da0c0417f8b970e2e1c64037821d0a2603643cb87990f121f0404381d10ca617343658777000a3bdc48c8aeb1239391e12f83271936139477f8e470e31000e28983270dea2be464d84ed1cee097c77a87570006005446d8799054203643ef87eb060139de12f83271d1d209612f8327104a227444b8db50fd22c245798e4d05020c0417f8b970e2e1c64037821d0a2603643cb87990f121f0404381d10b9a1b2c3bb80051dee1344494482584be0c9c64d86f509ca13b457c88251dfe1c6445588a91b6a1fac579828110da0c043ab807900de1e2c04384d11ced3bfe2998c9a8a773bcc77f82b70a753bfe12f832715e2262c77e8e8f9b52227444b8db50fd23a3a77ec909117a097c1938efd0e3222ac4548db518e22c8c3f582a119360c0408b84ed1d993bf646f8909117a097c2878ef5136e3bee5918e5c9df336a45d18d9e9def1444289825f064e3bd444e88971b6a1fa4584828106020bfc38b807b1d213bd6288851304be0c9c64d86f509da2be453387751486219477a8717115622a46da87eb1d9a0c0277ac25f064e196410e865105fe183c3f68db510d92be612f8af89de7242445e89c5058a1b4c778c25f064e22244438b2316fa1fac5848c9b1b520c0438c84ed0a263b3205bc35d016e255435e8af112d13bb6286850f17f2256a35ec35d12aa0d5c268893505ae1314702895a816f1b7c17b80351ad602dc15a86db0d793bae2d88afa8d7b00d417b8d6b0dbe02dc16182c506be0d741b0825f064e2714466892b11de24a44cd894d0f5e3bb444e889f112e22843468db519a61fa4584883f0e2a3b4427284f909fa1af401e802b1dd61d64405882317e6057c14280f10a7a11bc3008d4097e727145008e7707a201e414281591d36284c32186531432282c2d98bf28d7b139416182c5129a0d744cd89c506be0d8435e8ef09da328c47688a009de31ebc49488ef1256233427c84fd007a07945338eeb14851af6209802d058a27141ae899b058625343d787151b6a24a4477892b06be0d841ab825f09fa00f4775877316b21e74142813b02be14f420f86bc9dd71c5432b864f14263bac50c46bd858a0ad45008e7700f20a140d486bd0a7a1a7409c8a1904aa0eb235ec92911de24ac46684671bca286431a85b304aa1af2777c65314153bb64e2835d133625343d7892911de23341af836104be0c9c64d8da90dea13942768a31140237440af8c270c1a180453387570eda2864521878b0f763bac45588a91b6a1fac142808700de3b2a775c715176618fc50585a71dd31554770c19b0b293b460af8e2705091f660ad82848f5f14342878bf913ad02de1ae8781016e2bc448040b78f020d7c1ae836104be0c9c05b8db515e63934140886d00f23b446cf80b900f63ba424e84e51936227c44b88a110c61fa4584883f0b0a100c29e871516ba37945218eeb0ca63a8a2c2c8db1dce239a29dcaf1131502de3f6889d11561ebc64d87d70fa21f6427285330a762cdc3c88ee1016e161400a801311be389c05d40b7801a002c05b80ba8b0b1c541ae85849dc33b841ae8ee30e2a16162c28bb30c9e3bae578899917162652201c35f06c2097c19385110e261df4521874f14ce3a8c20185fd0a96173a774c98b137a3b9e16c88a49dcb172c0e8458586be0d843b98a430f321612771ce0d11a93b8670688b28b0b))) (q (q (ReplayFast.packedGroup 6 0x282c0548e910a7e321a748c58902f633ae13882ae98b727144558c7104be13344a68e3b144d2bbe4558b6b1c523c1a2a6c035115636d4375825f05ee2bbc286854d12d2287c4f38f271e5a0b0c78f454d806a22ac5b58ceb006a22ac577850d1b6a097c17b854d1d223c7c4ae4aef95de316c4f34f3987ae28e279bc59d0a9e18942bd4e3b95be37f471d4f199426150c5004e3b812e38ec4cd4ceb9c5225aa62dcaef12ba15362a6803495df00d44558b6b15de25ac7148a1e95df00d44558db504be13ec577896918b6266c15b8cea98b700d4577896909f622ac3468b651416126c51883c118b62802675c49d146201e46758a0096cb155c64344f7884a13da577c6eb05ee13442a68935098a256c5778a5b89f61274045849b1e6e2fe22a6c8ab16d638a201ac25f0a9a00d44fb895f13ea0b1452d850d1e72250c78c8df117f2264478d84b7012e2d941504f198a1a257c1628f1913ed3ce62868f3913b93cee1388c8a9e7302cc27d8f219e4a13726e9c2711555296e37580051b1a1c544c8874113e6314432489f1144a27ba01ac6eb000a0bdc52d8715006a287c7908dd29e6328945054007810e001c03683df09613c863a08a190c92282c6288a25142500d63758a5b1b1a00d44ce84d1129e0b5c7904f23898a2762790c94f0dd636344ce871906ae131470289d8806b1bac52d87151b1a001401a89550e82259c780cc510c92259451289629cbf04bc27040358a9a1bac52d87191b1a3c8426880351e0214a41ab8e5f131d34be6f28d2e9e030b14369888916fa1bac38a86491b1a097c27d84c5093a01e4141815f14623c0201ac0050a9a296c79084d1006a3c8c7984f2f82761dcc3ce4f238dd6363479182f709f6131424d849d1e5e022c79bc51b1b7e09c427086cf0ab22022790ca5b0a9a001479084d11e621bac38a86491b1a13144e58a49132a3cd65fc89469e67065c1554f318e822792797c74113a93c861628f1984be0bdc7904a5b8a9a1bac002850d0a1e296c50f89d71e4e3c6438b4f2d93ce143c4eb850d0eee0adc78f8f2b96fa3972794c18114153c9e28689e709f613741ae877701663c96721849c94b7134452d4f238e822662721c0fd0121296e287850d0a9a390c4b5894f13b20b145fc8a49133a28341ae81810da6296c6f74e438a1a097c17b8e4312ba3a44790cbcf1e3d390e16286d30a1a097c17b8889110e2df452c8f1f1be225045fc8a49131e390c4f04f1f89f6126c24e84dd09b601e407e80e108520a0402a804d06421044529870a8eff097c3bf4f1593322fe44ea454d8dd600142a689f713ea26ec78a8d8d0e321c541ab874113e61924267899113de250c7258a2a9e2b26ec2678f1500093c762d08b8e9e370d745fc89909e2b250c28689bb14562fe44c88a4b0e8227cc3248a4913dd367630d870a8eff0c946ce454d8dd6001417b877f0a9a36346e98f138996262a2a6cf131e2a143c28885130dd6097c78d89c71212237c4e2898b058a0d7452586d31112221c5be8a59193e0a846f78da50e82001c03680750302290c4e182831052190c0af854c9e37143c28684cb143e266c4eb8a4b1e331d0450c86491492282a3bfcf150efd3c5e30d857e9e2b133426889c4982f097c1928c169e2725a4783c4cb12b139f64478a9b0b191dfe37580050efe1c5473e89c7127a1d044e18649137e3b766fe8a269cfb1bac38c840586ae1012725c0a915991dfe286850f1dba1434378c4cb144e2fe44a6440589961dfa01ac94f0e82252a002c005006a25da079c45f1e0500d6002803505ee35ac4c388fd11b222dc4bc89531e0e03cc45588a918e22c8c3f5885f1c9613b42778af112de098c1ae8f1114ce1db43c987bb1cfa0af41508def0136026408b817d06020c1c3a38a430de207442a58657080a173a788c3290dea07b417f4f0d86c20d7c5214e4b9646392a760c2d912dd392e36b86db056a0b644b7835d1bde06044be8b8b0b3e224c4c040f3800a00d417b8d6b130e3c1c4bc80f30a663b02079c97901e622746388e4b1d8336347604ef18c1a20e2725c50d0a1e25d425b86db012e0ad416c896f15f7098c71d40f391fa236445b86f70de60ca419580f31b1a1c6438a8e4b12de0d841af8afb1de2224c5338981148616945d9897c81e703cc5258ec09e0f00144bc89831e0e22ac5b58f0d1e1f134449b4f0d93061b4c44282b51bea3c245fc837306ea146c7814f07800a260c01a82f71ad6261c4bc84d11e0d3c2e5fc8df69e0f24dc4c189791e0e363438c896f06ae0b5c784ce0511093c1e49b89530a1a143c4ba8bf912de37d4131835d149225f4782c18114bb297436940f38dee1bcc194832b01e52bee57d85b10b3e3b1a781c8ff00b103ce4bc850f12ea144428985ed11fa236445b863f1e06290c533860b0bfa25ec079897e9e0718fc32e86590ca225f44bf89810aaa16945c74ef18c16181c4bd8eeb13011b7e6f7896e800b001436f89ea9ccf13144ed46df800a257436f82c5056e00147334ebb89d226e236fc00512ba00144ee800505ee00d46b58ebb1182244477886d313ce244447188c11cee1b7c70689411dee1c644548b231c8d3aee75d835d1cc93c064a28993139e37f44fd4ebb93ce0d744c78357098a13444e58e5f9d42250236fc25f064e1b7c46088e3122226e42748c9b112e) (ReplayFast.packedGroup 6 0x3ac41ae8e4690cb097c465892512960bc424e807906460a041428775034a057c43289ff0c1e30cc36e859f1411305e3a186eb1b1a1c547588c1719c723b4324884511d13236014825f01d23b2a643c4e509da127462d80790646299a62dc8b9117e38144594c178dd636347588743182e1c646288715104b193c324835f06c2121419386eb04be2114463891d1e1a1de4452880513f6057c3008825113a225c3468db50fd23504142802d00563a8a60bc6eb0e320d5c6c689991296305c70289d4982f1bac49288cb0e320d7c1b0848504be21144528a0913fe2ecc0af85411e1a1de44028825113a1a343658c910aca11fc30583c8904b0c9c64d8da90dea13b4306876c817302dc193825f058602e445588a91b6a2c8c77a47ed80f21fb205cc035016e00143a184c70dd61c5431f8d8d058620944418649017237144c68993132a154455240b98dd61c54161871904be3be405c4bf38b3e1b72412c6eb0e2a363438c825f05863be44cc80b985b22114452882511da02e2412c8830c9227ea05cc3270dd6097c4658925141227fc5d98cfb1e1a182c3068a66816f00d400280b70e7e25aa05bc035000a02e439f80b7138d1e0616f86dc816f1d0c50d8781115631b4412850d0a1e27643a18a1b096a0f5c1f28a0d0c922e842c68a03030202dc4524825915222ac266894f05e21bac12f882516b22834722899d114a280c671854107ae20a423c8a3913b12d661788844904b31b4375835706ba26744228a0d16b220944ec4b59914a02a450182b115eb05ec5cd482588f21b2c2a08b588f031d0c50d87810a1a143c4ec84cd129e20944ce84b5149619241f28a0c954b16ac5c747818e86286c3758d8d0e2a31444ce863f0c92285450684e78aaa16ac77043df901e0f721dec3bd07bd1016521877309ce1e7469740b9817210144f4473d8586305c7268a6689ef114c23b40b9806a097c00280b9080a13dc45588a9115a1a346388c6d19a61d0c5f9894f05e21cf44ce82b7053e06043c0473d94361bac12f882515ea2a9439e88cf11e2121442288a5141a280c2a08ce31ca62e6c41485650762069c1e4869b100611a46a2874709020f72552caa514352bd612f8af497e7097c1618bf3133a0a8414f8097013a06044ec8adf14192fce16c82c315eb21144528a0d1c4a280a27bc6eb172e276438c850d0e2e13dc3a18a1a89ef19247424405806a1cfc00240b9806a00141b0835d06be101445588ad115e1a346da8cd3107e02e415a82c30e7e26744a7874314362a9427b88258a1a143c41244f78e7a0ad412f84f7064a0a1403c849f078221144528a0d0fb32c04501473d856a2fca27bc2b50fb2233c49688f109ee1cf23ecc23f0d2a18145ac473d8586233c49688f1056a34bc3cd8a671ca62d6227bc48509ca13dc24e80790647097c19187d88173001401a8405115e20fc4568cd311521fac4558db506ba1cfc4ce8743016e286c05c850d0a1e276439e8aef97f2253a05cc92d11e20d7c1b08357090a1bac05c8aa515de2bd41928ccd17e7057c5acc8a514052bd6726825f15e637946978e950d3614f43cd823b0272299c1d285f306423a8c1404aef9c9a097c579877f09ef13dc74a40b9925a23c4726825f15e60d7c1b08357090a305c6f28aa50d363a5411d84f70a7a04e405c83a506420a02552c6490f032114506440586ba1bac3c084050a1a143c39f899d129e20965fc89d88f030d7437584050a1a143c39ec0b30e7e02dc4ec86bd896a172636e8f2109fa02441f5849e8a77116420844058e2a1d0c39f8a1b133a31443248e55142903c672f84da816f0b6439f899c806b00d405b89690a760b0c15b899b01e227144fa84e91936225c58487e9064e1bac12f84050e321c5c18082ff16ae1434289821d1919101620289f481e302dc07889e68a9b184c2bc40f1816e00d44b480f111522c8c64d84e5064e22ac6da825f1da103c605b8969006a0014377853b056e27d41618777090a0ad449488ef0e8a1a3c19386eb04be1c6438a836106be153464d889d112e22846da87e9107e3b4427c84fd19de07945f9815f050a17243bc8b59103e00ac078846f0a79172612a87150c7e1c641ab892b16ba2ecc32b853d1416284c09c85551b5e0e940ff85e48a9b02dc4b480350a760adc4fa82c30eee1bac38c899b064e097c27284ed09de153444e8db51da115365188a01125223bc46686eb0dea37443068a671e1a2ecc798453b93ea25a419386eb04be14ec3c089c509d2326c44b87e916120c0417f87170d7a1c6229dc9f50a9a25a205bc0350dd614ec47288c3122a257c16280b713762a942e4836106be39c205bc485058a1bac05b46bd843a1cf229dc53b058a25741628af48a772d9c01a882511ae22d447c86eb0d7a1c645ab85130da61bac73b832711122c8c64d86f509da14ea412c03509961bac4128ef30f031bac73f8780904b00d42a6c4850dd61e0473b84850dd61e044124035806a22ac5b5854d1c66257a2a6c035000a15345778969143e316c15b82c313361d0450c894d115631b471d8a0b0c92321a748c1470af538ee76e894c98b700d4455854d000a2bbc4e28969143e31c412f8c5b0a1a143c4eb84cd129a1bc44cd8e3b06ba3ca414f4c5b92d21bac4e28741143222ac6368c5b14163914324899b099a2534643ca2705ae)) (q (ReplayFast.packedGroup 6 0x36403781650509001e01a8003016e0c9c375800506ba255416c874312ce111449a8eed000d11160018035000a1d0c1ae895505b202dc05984450a1a143c4ae86bd12b511164b3835d12aa0b6419386eb000f001c64d889716121c54324884512c5001e4b3835d12aa0d7c1b088d7116a23e437584ed09de001c45488ad1646334c37a86091c5637443ba864f03131f34120869a800f259c7808714800702dc01a80050006001c3a186eb064e097c0c484450a1a144c288850f091613a464d889d112e2c8c6388b090e2e172410e890d0f820adc72e45c9802a005c46a88e1054e2fe446d421d84be225c3f482ff043a22746da8e3300961dcc52187c30f323ae476c448b83121114287850d0dd63b7c15b8e771df9111619386eb04be1c6445588a9115e36d459187eb107e38cc64d8da90dea0c047888c1709da13a42f6877113861e242f88601138226f42a8840302b23a3a201c5b70af50626375832704be100c38c818909d204ec202cba31935062616181890dd6097c77c88bd11be3bda201c2c30312097c77c8327115622a46da8b230fd638cc09d8e4d19361bd418082ff138613b42f887751d9a1f0c70b413b8586302a003c35d0e86001c286850f02763ac42028edf0f82316c1ae850d0a1e172412f8327193622746da88970fd2227c4318cd30e26111424584030c1208fc29b86988807097c64d88970fd21bac193808300fa22746da8e33113e218c201448b850a06a40af85370d362192222c25f064e38cc37582811c9a216403e8402880b13a476f413b864e097c16181890276237c274808119360c8e5d1828083131334484413b8dd6097c1618ef9064e04ec64d889d113e225c6da88630fd238cc1408e4d19dd04ee375825f05863be4389851109da13a429a88bd1bca270a003c35d0e7a3ac437587d7112e2c2438a8ce30fae228441f8c170dd6225c5848715113a20bc6da87b506be0d741b0813b005200b40ad8323080a001c25f84450eb21df479788230ed21eac29e801b08de192411f818903591116327865b1332252c4ea8dfd1411001e1af835d06c20d5c003440586be0d741b0835709d2001e4c589c3127a193c3248f0d0eb226fc3c388131c96021c4db8481000d04ee3eb88a1107e305c375889716121c5412f8327113a36d471987e90d1a2094348813b0056020c142815f080a2cac78644059056201475c86cb1cd2125a09dc6eb0e2a097c1938db51c660d7c1b0840502be0a1403e848b0d96157c3cd8f0d0276111429e44059656101443246918dd61c5412f8e3306be0d844e18c510c9e3c343b987bd100a1e74697802b191a14f434888a5137a057c6a0482589de209260bc90909d2305a595c64f10cb22944ff482589da13a4715864f13851f5e19386eb19361bd427489c30c0222944de473d86be0d8419386eb04be0b0c77c873d113a225c6da87e916120a0472687150102242446f89c318a2193c7518f0c8e7b1bac12f82c31df20d7c1938c9b0dea13b427488bd1212237c4e185f10c1238ac3ba864f0f861c5445588a91b6a1fac7168eca8b0b0b7c284c5bd0db902e66498284800700d405b83270dde1bac12f80050e8602e428680031be227942c2882512821b745fc8509131e01e41ae82b71e560a022c2c91111c6230428885130dd6097c1618ef91dee1c4c4328f0d113a227c6da8cd30e7a39343038e948007143c2898743064e1bac12f85850fae000c72382b71dfe39dc44e88971b6a31c43f4828105420c0403780a31656045a723c50f0a22144c28683270dd6097c3e08c5b0a66326c44e88971b6a1fa4584830105fe1c5c328864300961dcc3e187991c8a036401481d09c8b01bc19181d08007143c28686eb04be232c492894b13aa17245fc82b71df6000a3ebc50f0a1a0d7475885c918b61f5c64d889d0d1a391c2f886011caa391445289929c8b12dc0548e449cab26344e98c89139d391e287850d1c8a391c5fc8845114a265464889929c8f211445289d11922273a722c93f096a211445283d7128e20f44a24e3b847e182434a4e33801a003c1424c878c0e1a4a62dc8d511b62fe447047d786ba0d5c2878c5b0a6a13bc276850d0f821c4c2888f0d1c561f5c64347c191ea24045fc890c8b933c544a545858a261d0c19386eb04be0b0c77c85c90b0a3bfc44e88971b6a1fa41408e4d06020bfc03d80d90f321f0458487170ca2190c0e845858586220c375825f1df20c9c1ae85331936227444f88971b6a334c43187e915e60a04726807b0b0a1c4c1af85130dd637442018e2580c21a6a6f2cf0d1c561cf43ebc23f0c121f5c669869899df01ec20145c98dd6097c1618ef90166143c28688ed119624944ea8ef7096a0d744cc82d90b91305e031805f0a79219637582f7193636a45a684ed0c1223044888e2a904b0bc44a040b9806a00143a180b7064e1bac05c8c17115622a44568db518da2c8c3f58cd3193636a437a84e509da21943008cef104a28c447348258dd60c9c37a86090be217b464d84ed09ca36a412f88251c8e0bfc24e8079050a06a46f286491c493796272849d00f20a140078de51c4b14e434d4de5839218fc32881d10f861dd44908eaf1239209637583270dea18242f88c9b09ca36a41af8361064e097c24e807905020a1400781a91ba2209434d4dd180c63792677c6eb056a) (ReplayFast.packedGroup 6 0x9c479944e78d7a02dc4c080f3130e25e427389528e9b0ca436fc6090de9139e37584e70e3222ac456868d18e231b4669874d0fa225bc412897d03021f0436f879c904b098c42282b505e20a8449b8097013a2b7c4ba47d189ce1bac38c88ab18e21d344568cd318da1a3416c884512fa1e743e0cb9b0c0230e4569474d8c7e190c324897f12fa15542d5859502f6211436fc2b505b21b7a273c6eb11fa236445b836106ba25bc16c84e70e2a22a44568b2319a638ec3a684ef1d2a18043cec8a512f51d36452889289cf18fc321864912fe139c4be40f38d7a1bbc05b898712f200143a2874d0f3a1434287897513061bac4a980f3110e296458487170f8225bc6fa8def030229244be47c18c7e1f444be865312fe12d425b83e101563c0c0cb824f06e6077c11c479d8e9a1bac38c88ab16d603ce4c180f312a51d364c1897912a60d5c1ae896f0f3a143c4ba87c1111e2a6c3a68f0e8faf07dc37a47d18b4e0f94624479d86ba25bc1ab86eb12a61f044438b090f3a1c523e0c9830f821b4a3cec35d12de0d5c4c1879d0f830ad41648f09126d1e761ae896f06be0d841ab868f130623f446c89790da622244478b23166e134449b82d70f3a196c3bc87650f8a006c3e081b1035e07bc12147c1926e25bc0bd82b1015222123cec35d12de0d7c1b0868f11fa236445b897d0f821de43be87650f8a1eac00d8e49048600a4016879c8f83169c31f86571dd225fa3cec35f06c21bac3ac8e2b10e20ca432f85ff0de91af605b8005130a1cfc35e479b8b3e15ea35ec0b7130a25e44c186bd0f0f132c4b9474d8a1a0d5c1ae871312de0b5c0548e4b097a0ac44be83d717011cf60c08dee8d7b02dc4c189530d7a03ce36982b501e51af605b80050e8226044bc898705ee221c58486bd126e1cf4286850f12ee25d45248a5b12fa39ac4b7473d930e1bac6c6871518a225bc324897f144a25f235ec0b70d7a260a079cdf5059224dc4428f0917f202a41ba837301e612e235ec4d112f106a62d08e20816f001417b825f00062344479893112da02dc6b583270d7a288439e82c30e8628743a68a0502be180437a889d113e1a343da8db519a632447468563050a283c1e0853f0a8a01e424f89c9078e06a4041807d0ece1d3c2d5801b0ee238ec11f863f178a06b23a6c96d0d7a288439e82b511491cf64b686bd14421cf450288830e86287239ec9f90e7a1f6c4518c9b09ca13a451889c88e7b25b435e8a21064e097c39e89c9027625443a4c2f111491cf6193825f19911af64fc82c509962d7a05bc003000a288c39f80b68d2313ec24d40b7800627e451080b70b93132c4e4448b88d6108c349444580f2128210ec06d014502de00180b7144102e62a08a0e816f000c4b682c50da62224511825f016e281401a89ea816f2df40af828300f23a044f5403589f628c2003c08b0939000e00280350e86000c00280350e7e27dc193895f122a2394375825f13e6001c05b89bb01721c645ab8717088a225c3f4830102360872222c64313e219244f785550c7e0c9c37586f50bda18044f685e51ce63a4205cc9bb064e2454461825f115622a46da8b230fd6326c37a830105fe3c4427884f30bda17c430087570eea27c44f687990f8615442018159050a01f424680d90d96011477240b7864e245446188e50dd6097c05b850d09160ad416182b71286264405c8bf90dba273428b8445113a225c3468db50fd22c2418082ff0e2e19443218e73148627b43de815f0c0239142af8562888b0c9c222448b890a1bac3a640b7890a0c9c48a88c30dd6097c38c88a916461fac64d86f51e220c0430380ef1065001e002803500061cfc4f989f712be0d744c882d9000e26ec05b850d0916250c348889d01723c6c6da89cd11ca230c48a89bb1e1a0c9c375825f0b9102e628680b88d2314341ae8991064e245446188e50dd6326c37a84f109e6182471580b997f214544e640b7800626ec01a80050e7e27dc193895f122a230c47286eb04be02dc05c889d112e2c2438a8c510c7e193c32489f11e1a27bc2aa8691154a2732348c9bb118623942e4c4790d9622944f681a982be3b5c2af40b9864e1bac37a8601035102de19386eb0fa21f6c58488a30e2a326c37a864f09e213cc3048e2a800f001401a80030e7e0d744c882d913e627dc193895f04be02dc05c8c9b113a1a346da88a513da057c300800689170b0c44181a9914a27b205cc71306ba264419386eb04be139424e807901721bd46aa889d1b6a0a040d48284816f00d400280030e7e0d744c882d913e627dc19386eb016e22a459184458dea02e62f8860113e232244f640b7864e257c375825f0e2a1b7473989ed02be180437a889d0d1a36d4003c0b91d19000e01a86eb000a02dc001800712b213a464d8897161211145cb871712b6122c31f86430c9225944b1855515491116375835d12aa1d0c4b384450a1a143c4ad8bf9099a24d2222c71518a218fc324896512c6155455284bf12b5001e00180b7006a0014003844509171d0c4b344458dd6235c45a88f904be111438c8b9716ae1c5c286851312b619443218649096e1df44b28963012e1eac2aa86cf04e2061c4aa82a70e922c8c3ef4445916a23e4193825f115622a46da8b230fd6326c6d486f506020bfc78884ed0be218043b887570eea1e8c3cc87c31c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x40262fb8543184e158c19081590515401e2d58594a00b18543854d3d830234f2801c6150e0540067f3892a9fff12fc4874ffd8ca21a6a47fc0790502023447f4ffb84d61b3a7fcc6df14d13fde27986f69feb0bac4224ff38ca20d8c53a4ff185aa34fa7f7c65d14e93fb604982908887110c2278692946f168c51b41b5856606d41564feb8bee158a7f4c6cd05aa0ab27f3c4cb122d30263008c089fcb227463685869fc713a457e4fe198de1c5a663c06b00d217b42fb8cc6948b01a40338a449fbf0adc67d4fdd875a0dc41aa4fdb80d201940bd818111f60bbc2df81c49fb30d8c328871a9faf0bb40684fd5816203427e9c08d09393f462b286c705053f3e1b58fcd01fa29327e6c2cd05193e8e2d18fa29f9717bc2e744ad8d9212b27e4c989136a341c4d64fc783c617a27e2c26b05160cfe19e833f00793f0e1368553051e0a2c2bd857d021210dc105803c9f83078418b82370bc93efe10a8b5e9f7b1bcc37b860706561db27ddc2e905d6007a7dcc5530afd3ede21c810d00793ed62ab8ebc9f67294c1a987069f63064c2ca4faf8e863ebc1d4813d00793ebe3a18255074d1fde193832d06ce1fdc3b64fad8a4e3eae1bd872a9f531cd47d3c6811f4b0de43944fa38b5218f27d0c011001e15a2307c02f10ce183a7cfc6d315523082779cef309b93e7647b80589f3704240484f99821a040418d4ec1856e3b027cbcb2310521bcc6d483b509da13a46b04f95885a10427c9c429081d3e4607f80e09f1f09440de4f8d8696041c3834f8b82060eaa7c4c10702853e1e08080e2954f0aec12e8aa70da538862218e2094c315542cd4a5f878e0f1452f4839907229827c2c17f1d2616223f0c2d506d61f827c1c2d5056110162028adc9f0319d43944f7f8dea1afc2b14b5596aa0a027bec6531a013dee1f083f89ef31ce436c4f778a921d3a7bac4db1ee7118c2f141158cf6148439741138226045438c4f718e5e1a9c3954f6f85ae3db60548b42997332e434d4f6b85b22c427b4c26110513d9e0908b849e2f154478b4f6584ca11f441448658dca21927b1c4e919353d860f0831e9ebf12cc1fb4f5d8f4605927adc44b0b0d3d663d581869eaf190c6804f55824a02c277fceff0e313d4e19186f49ea3190c6a44f4f8cae1de27a6c5651e970ed41e44f4986ca0a8408f87189e8f182c74684210de51b7e19686de9e8b0ccc3ab87f49e8713c43794f41851e0e341484f3f8766101a79ec7e505453cce3ab87f506613cc629184da905f1b9c4174f2f8da620044434b3d83020afc59e86d29e5b0cec18b4f2b86e21caa794c335062d3c9e3208547163d3c8611582589b431bac1b08da09e3f193c28887149e3b1cd43824f1b8326092c11c4f1583220dcc1584f098bbe0c6a783c3631b4a1c5a780c1e10bc93bfe5ab8b5a9dfb198c75e4c4b82be20de62586d28a331dcc41b84c10a313bee2a287469df31b8c3248d5489ef0fec27b83fe989f0dc46274ef7878e0f145304ef59002225a779c45b09c1311e0b08c469ddb187c30e803c9dd706042a482a3013e1d3a774c08d05193b861ec83db148d3b7e1a8835300792b56382870306a20d4c56a4bc78e0a1c0c2bd810d178d3b7606e84e09db3130c4a84ed7913a1a342b04ed190aa1622766c9f9097e2722765c201063907fe18c81ff063d3b0612e8541192206044248ad714b21624151829f023a0da2758c6931d5f2c143694ea38432073a748ccef0ac13a3e5bc88749873150c61c8c929d0b1a346da85631cff1b1c13f4e7785a60b444464e7387020c5a738c415079139a661c85609cbf1b9c72ac721134d393648b80589c8b05ec66d483d865a183437a47c18dc618042a086490f821c547228587172a20f442a8c6d002210845bc8b2310ee2b4c37a8ba30d2603e40fa802f16ba14d4411846c9c8b192437187c10e2a1504300844b1c8a21dc43a868d1646158437983b11c9a203c25383dc9c9b108440284910791392616982aa9c8f00647234e458dc619243e087150896006438b8e45024215043008ba30d261de43ac881f102639242b08a85113e1bcc725c41d0a6a11b2724c44b0762106c1ee850f08d91f0632485410dc6180445588a9115a1a346368b2319a62b4c2b08ba917361f0437986f517461a540fa8421042603e443f4e4794ce3892722c6490c02087c10a8b9b19721a52719c2e30f0538b639c8e0c9c4f04ac0564e25889638860908a429c2f01ec13082809bcb1d0c7754b3b893a127c0868b3a959f37845674a638a8e298a697c6630b2933be1e0849a99c7095435c4cd19c4e0a0a0f4c1e903a1305e60b889e9147180434947ef8fde228a664c6d313cd324e0af8cd0991b1c546288649140d316e6108bb118a130e65428826982f334c3494c0b8026005c4738bc582be06ba5d1c0631c492e06375835f16bf194438b4b338c5e2cca595cea702be2462552c77914b71d9400d4a258ece1f1c457c01b10e306cc0d78213048521962a388288f3b11b4017882281e70b145e640b78a9e3c72002c00501e61d0c05b44e78b4a1b7205bc0f3016e261c4bc89531302139c286850f0f3a25d2417c74d104a1db427686070de5209627787d186561bda3cec6eb096a12dc1eb83e507c225f4324879d0e2e22ac6368ba10b1a25ec0c08ec111491e761ab835d12de0b640558f030d7b) (q (ReplayFast.packedGroup 6 0x389281bc01d1fa940d6160896ea06704b426e50318ce21c9a817c8a9149540b61ae8263054d32b63718caca05700144b850298f8226025fdc19117f5409e0e485d0a04b063c0e15023905222a438e50218dca32ac651501f85b20aaa6c9c5431b2540764b8826312dd406e2158410a03311e480bcef50de540564d789a912ae26ac482898911ba32a2809c9a902be255a44ac89512a9404627184db201f04040705001806e142a7ffc9af0c0226a27fec0310e56396c3934be597ca27927f3c5410ac13aee75d89dc9fbb02540694fcb82b205ec11d81be9f8f077418b4f7f9e7a138c26d81010862142a79ec451084e11da78acc0309c6136c08084350a153c4605384b69da73b4c64c4f03870e3b02772c5251dc319ec3934ec18cfa1ca274ec2370d0d39ce1f48e7187f60ff421783d49cb704c455e4e39803a071a712c01d0389388611a8058927f133449f4dd59d761bca6e2c2751af5366e0d08d5c800709d400146f1890a1bc26c6c5c71b35311e2fd8c468d0b00c407e803c8d071a0c02b86848fef0cbc3fb4d7b834200126aec70f0009297e0078a5e9a6b00647704cf184ea0012673c6e71e2130a60078c2880071c3c00146f1899a1bc266fc6e91c71319600b8c6499af1bac6e24c4b858a312a668c8c71cb5331e2a18fca904b1b9c412474d8dce1d3261fc547187d1d76373875c9983018c7104cb58032389263dc5571ba930ee3758d8c97bf1bac69a4b8d8ab23f1a530c67514c124ae16a8f1487670ecc738492384de39ca48dc1ed1dc9245e1fd845307fd243e5ef805980620162485c969032a282a36cc0311719016e49189c6806300c448d805b1256335c48589170db2016c4958031114a246a02dc9171982243c61d84a500b600c4518891a98d70d746f74c3585d62292606c73f0e052e2639c8b7e96ab01ec1414b179f7e3ff2546c7310dad29162878c50926709bc1c082aa925f09a405482d1055d249e1348d22920f16c457349038dce0c9c7a948fb8b721be247bc51117651ede272849a8ebb0c9c37a46f985e61b72150c5a10b2901a60a786ce80cf05ec58b40658b1a0974028cf3d10b5013e3a18e3e8063013c032893300621be447b87391769013e032893300621be447b804f0e623832027c03100ca24cc39c80310df223dc032893305e22912018c06512661d7439a8030809b1d9400d81b080672e241fb403192561be447b8917009e0134028892f0f6e18044938f0300620ad417682d711f6240c0af825d0066312c44486bf19e22de45be8a411d1a0a0c2748b5480630144027804d124e3c0c3db892f0c0224ac0328933122e01a4033803106e20e9419080331112221c5918b7d14b21bd437e86c309d2242c54686f911ee38144818cdf054100ce028804f009a249c61a8f0280630144027804d124e3c0c3db892f0c0224ac032893300d2019c0198031120e0d543738327074a1bd41bb889d12062dac6bd492792561be460688f68f6f1edc4934c1583c617923dbc06512661cec3aec92b0df223dc3ae87b7181b245c2658cf11fa6242a5aac90b088b0f042224a8f950a2f723dbc06512660144027804d1e062a3c49786f911ee291417688fb0f6e2f32522c06900ce00cc0188fdd075d1ede5be8b2316f232d4032893302be21b45228f7e8ebb24ac028804f009a1edc7818b5511f6057c48b875d0df223dc3838321154e13144818c6b121d2d56032893300a2013c02687b71e062a3c3ae86f911ee303416d890304ba1b4c4448b7d16aa3f9c24e890a96ab01944998051009e01347818a8f0eba01e45aa4c0d80ca24cc028804f009a1edc7818a8f0eba305463d8065181a24ca65fc18d055531ee03c8051009e0134781890304ba1b4c4448b7d16a9305637c8e9c8f6f0194499875d18f51c8e173808d1b751be63db80651266245c268892b0df21334391890b121e126c36b83eb182a12d265ac065126618046638926995318047604c9d86e21ca2640c5411d211ede48b806512661ce43db4a45920e0c845224c7d85d2357263dc7350f6131e612e82a28f6f1344495406b8cd61eda032c06b1256245c0328ca898230cec38548ff8cba29d410f900a80cb31e44438a5911122df4028804f009a3044781806b1256245c033806509961314678890b121e31a466f890304ba0a8417688fb02be3342150c06900ce019406880d3012e23fc65a82a098f30144027804d18223c0c0358c359256245c26586d3098a242c66f890e982301ac4958c111216245c033806509a23272608c06b20012a0e5bc8560923f097454148799c1a2dfc048406b80d6242c37c8879123e2b6449387c10c9224bc39f8c3515e2240c60886d7093a126c36d8cbf07d612e2608c91f122e243c673850f18f231bc38d4ad98e862dc243cc9171902211448782f1182101ae48b806b123e32047ff46d985e231f2035c04f009a01440358c7b125e21e478186d9056a0b6417782f1120623ec47b818104ba057c56c46d98e1e31ec49788790e7e01a403383af0676241c36c8fdb8b86001263dc06b122e013c02680510f8213a44938743201e0ad417282d905de0bc4781890311f623dc12e815f1fb62b6663d8ad92015403e371806900ce0eb41d7835706421bee657871680d701ac034863f0c92249c3a186faa01b13a4630500b8a821622724c2691c91) (ReplayFast.packedGroup 6 0x28547be8a0c9763284c5008a0b143e3df45d88d8ca27344dc53a4eef9dde284a89bc9fd0ca627ea882c3970b7a44448825135944244ce87389c8a2172764846c4c513ed10262048a229a97132c4df4409944225b45028dc71896261a1cbc2732216352c779830b01ba0c54204851b07e60f3424e839700790ba6174908c881309cc8858d4b1de60c2c06e831509b6102422c803d096a0fcc24e839798a60e5a898ca0311e224b4506896b133a26145c1c25d170544be51189d90a1e27da883d107139d44b64f7850f13a144ae49888f312da281450789871952267a894ca1d13aa143c4f9439780aa08341c9839706d6222c7ea80909a9744446a55127943a28246708a10a22f067c0ab4d4ba2160dc41ea8c03007210bc1f983eb0b56352c88b512593fa27ec891c6e919c1448650d8a2313b2285450189f70bde158488fcbb11489340e68189fd0a8e27ea6a5c51b04e6314c6af836b1a96222c1788095019d44766468ecd9d9a276a88dc6e30dca285a885d1112215445e5c6868308c944462a988d2a2173bcc18a830b2216116426c840901ba00f425a83f308ba09cc88b9110a21328744ea89f30a1e442288bc557111a445c0a2859aa233275c28789f4a22f155c02a820d02ae0e4c1cb819b1fa94456508896713fe28644c091138a86312a885d1051de60c2c38580dd062a0dc41e08b8d09b6143428d83f3079a00f487d8273221644462e28167221f0944106510b9a4214341ab888d2216056473386e30e3222ac3468569221b28bc5004e6793f2399c510510b8aae055c106819b07260e5c6a580d0a213287450889ff209e150c38c8bb10ac144166019104a20f143c4f6510589b6440e28d8a26a20313a44f650ff85160a441738092a1fb12fc4f950fb9436288c50a8c5b140543e64f689f11f3e27d287bcc9312b143d64e789d51842274a6afd0f521ee357c49e50f7897e130c4a150f5939a24fc4db50f381ba042418e4f9d89a23e726e6c03d08163732878c13102560c7a877c12b016143b601c803b06a943ae8058b07960e1b4a874c5b3174d439e26589f8a1cb0d641ad8a428cab05fc32a85889da7151c76950e384960dcc1d650e184ae16a40e250df94fa0d3428087ff06d6037c1d383ab05ae050a86ecef31012138286dc26d0521436677984e11012128286bc6670cd2016286ac1692049434e21a9096a1a3099c40050cf82e60a4a866c0a700b1432e2a785a30b294326293852500b1420e2a79082a18f153c2d09042a18b0c9c3ae87ef06013cd62688f34a18702a416b82b0a1830c9c6cb50bf893e211c04850bd83220ac285dc24b037928de2a78a36a17302ac1ba82b2a16f333c44450b586d60c62859ce5b1fe142c62318135046e0162857c45707ed42b61ba837300b142ae33c867700b119be336866f00b142a63d18770a14f0f4c24d50a584060962851c171051d20ee41d853ca143089c12c509f88721cfc84f83ab074e041c178803d0402214c18d509f8872081401e8101196d427617783a707520944083803c9e9f19647a7509b832a0aba84cc4cb13d9425e1a483470079425626e84db01ba102c01e4aa398e21b2c2a48aa295a30d0c56850938dda2692845cc0121161c1438185031dbd42460b5857c99c3194c6708c32a11f1cfc70d508d82d20a2a845c62b1dbd0bee45588a910be1b2c17d85d0a113077c02c4f2f8a8e3cba843c339210b0cdc01e50838b42243a840c70b20ff0d141a1803ca0fb1c1c3818345166541ee1b582aa980f1c5c5ab8c06a0f31fac5ef507781c600f409683431c0f075c18b40318062381a7d7c0311f5d3ede0188fb69f7700c47dd4fc580623f127e1c0311f852b560188ad4959f00c45674edf80623b7a599c03116653bb60188eec9b5700c46d54e1b8062386a5e3c031178d2cee0188b3a9a5b00c46964ec380623b0a70cc0311c312fae0188bea9d0f00c47434dd980623762704c0311c11373e0188dce9bd700c46f54dcd80623732694c0311a5118d6018863494e700c45394daf806236ba67cc03119f130060188c0096ef00c45bb4b2780622c9a5f7c03117dd2fde0188bf6962b00c458a4bcb80622f2a53ec03114f929560188a54959300c4564401f8062007a55ec031157900f6018803c94a700c45294f87863a0c5c0968f86953311ec23e8a98a0eb058456981f904fd16662d3866d07c61662631c2db18c541ce01884fd09f200f2838c2d120d1035e3b880d70ef93fae2a18feaa0df0b6c7274a77806229da836c6c7054541ae4c8818113dd0cfe018833ea0d300c45678ee8a0cf082c1048292a0cb02241718d24a0c713a465150618b560fd282fc03114a6179272dc031055e165c72d8594a0bb117482dc4e31606136c82cc1012075415e4c884cb13352e0e15b81810a82057c2b2884910a22b5c52c87610fb6402c2c5829f05463e140d5827f0506113408e81f101ea1de45c1505598de402a829c9eb20a31b8c4f4504f94361b8c50e504d8d7e20da825c5590bc541261a580311f66411c6d589dd0a0a26e426589e70db60bac7365047806213fc2808edf1b553ece0188fb30e054116018873f1c31410e01883d1146215e42be88470872082401e43a385de0e8a820c459081d2b962d78ae4a07f05ac6eb503d8d021cba81dc12b01c140ce09a9032a073194c4bf4e258b82))) (q (q (ReplayFast.packedGroup 6 0x46f678289568e7b31c45b586d3136225a4505873d1335331638e830b229604d4269851b23d2016238ec71d061647cc8fc84fb093210d427283570782170c2d58cc504da0b948a3d09705191c7638e850d23e60c2c8fc84fb234e13941ab83c1228e46d68c590fb0de6227444b868d16121c6454951478e3a0c2c8fc84fb23e614348398499086a13941ab83c10b4e451c15a85c1236a331238ed1f3061647e483984fb093210d4272835707821c742e185ab198a0b948dad0971f9b05b41494cc5a34e00144d689a9136617dc89c471d8e3a0c2c21a83eb23f247cc25a84fb234e12641ab83c11cce3f348df91bd0b5e001484b9205236a33127e6d1f923e60c2c1f584b5078213ec733871d09320d5c2d385c11a062ec48b888851f9a48168fe838a9f9b10d484b82711f9947fe098812719c7032c446471d861647e41f883eb23e612d483984fb09ca0d5c1e083f319c616f42e185ab06e647fc7068b7f0e3947fe114822f00a60d5c1c8839b072a08347ea816d0e3b469c8b689f713b2288c287871c99c708cc11b8053234e0dcc8ff8ce2a28344fc4464ce3a402338c8a0839b1faa2232901c4bb2076138a8f9d1f3026a14841bc8058a3ff14fc2cd8d02a3e747e48fe830b20e613ec27e83c107d60fc48f991ff0e721c9c22e80e109c547fe25a91a709ca47fc900853f1a0619fc0345201a31647ec5178561150a227c379910aa3e3462c8f851ff8e7619c467151f3901247ca8fec055025a202427151fb9402287c6048a18a3f32fd418551f78e7e38328fac6cf055212e28f9d1ef09c544e668186f3113a225c3468b091526158489c51f196f22c8c3798c1ea3df040409680e086271a2c2f2831316d947b619f8290a3d716f42d5868aa2cb459426e519f9402288450f919f141547a611b904aa3cf46cc8f2cc6f1ef946364d88a13143e28648c68982a3c728848dd86d2959f09a41668acf0515478650a899d141a341c4b551df8dee13a44e08d971385431612f90c4a3bb469c444888716462c2438c91db936a288c4c391c70eb94766149916709c13f264d58fc912ad475e4da899f04c645fa8e5d1cb13653b167628986a3ab26c45098a191306097c2f890c4a3a740ec26f50c19112221c5918b090e2e26d450b8a1d2182261a8e8c9f313de27c44c891b312bd473e84b8290a39b26c44c1825f0601472e0018984a393268c0018974a38f285c2f88a1ca38b00144da51c384d20a3a8e0d01312e146fe6818bb11cce4604455868d183e34842b08a2ea37b26b44d489a3134e26bc2878c5aa36b0ad41668005236940e681c897c8e3b28544ce898513b228344a78653123e31cc38e51bb933e0aec4c351b98e862bc28dbca150ca628328dac9ad135226c47cf89aea367060453151b193f245d62658a20a28f45dc8ba8a930e3222ac5b586d3228d46be26589a6a35b27145008a13143e418c4fa51aba3561bac37489aca35726d43768a16a35328848cc8986a34f372c4d986ed1429469623c8f26a347389c8b380d2983f280c50a8c1f1435468669086f4a33f1f0450c519d938e462626589f6952736f4511430b95260c2c8199188a33705b41064a93861640cc5498058a333281450b8a1d133e465e15d8f9ea32b27e48c9c4d112a146362f8875ca31734848c68a0295272a4c2ac91789527014c549916521b92a4e1858a932316154c2ba918f2326016406f813509be20240f185e50b4216cc345519384e608cc8c8c1dd02ad463e1c1838500b1462e549830b1806462c26d518d942a17bc50d518b826a46261b68058a30f25844fd89fd132645ee7be8c6f1a0d45de88d917695272a4c2b68e8387aa300c01c8d1b9d06136a549c30b07d645ec2ba85a10b7616dc68d880922f2016409a917900b204c45495185800a37dc4d851839ad61bac4d951818e321c5c8948649225945e611b822f0bc9346e1ab8d1b09b6143409a90b100b21b642f1822f02ae096c136827109c203fc385917d22f245fc38c88ab16d637dc4b48d9b136145fe4b68a21130e0b144b68a0f14423c144cf517d8a3a289a8bdc3d5180600e468d51799ad645de8a28a2297632ec4510517590922a14584888f0e321b4c5104d1b9a3645ce09a812d09bd45c600189b312ae26a489e89aca2df44148b6c005136a26a44d587c1135d45ae1389151011e45a60b6803ca2cf03f40705105800a26ca779c00513610c2e882830b00aa3bcc8b2c0e101fa12728b1ca0322c6286a598c25f1661458e6108a1480d301a42cd51618a8e16228afc479139a132c4eb515d938611e44ea515b9382151c4df5159943e286c50a896b133a28348abc64122ab151c59e506ba0d6257a882d1050aea154c20191032299454e58a870aa2a3425c8a7c2cd05154536513914b87d612d28a4ca23142a33845064e999d3227da882c30b00ae01541ab83c107aa300c01c80e122920e2c88285bd0b56137c286851b08c6412c5788d030e7e44846b58d211d9a1c6445588a90d1a2c8c2b086f3220344044de51058616015460183d50072038488251498a42137a882d10309bd314e68183978aca36344bf815f12c90c2e8828ef306160e5c06e831518a5451e5098a011b26287a8a2c6e30dd22852629c3cd18a5450e2ab88d2a2830e541c986b8a27f0b8c774513d8bee312a629c03d04e60954629820ca277) (ReplayFast.packedGroup 6 0x17941168058a35344140028ef31352255c8e089711ffe15a41628a8e9b0328fc3ae4a938e5e48cc26d40699552469c1e08069235248fc2728a9307d616bc6818399240247c44548d80a47f4424741523d82e60a2a91dc9930f82266291cc24b074d48de3ae8978a353469c1e091a909ca0fac8f385af1a0648028d4d1a90e3901a68d38aa9078201a4671910909ca48dc0029105135226b44d78543181148de2e2923584da2ab2884d10921ba364c24e523388ba2022671cbf51d0501a655483eb07e617141e091e70e3a46a427284fd093201a4340867f14ee2024271903b01c2048c6714069a34e480429f8068a353442486e849d0a46459a5d8c73d11552aa65d883c1235217042d38d6f155148c64899072955300144d889a912ae47044b889ab058a2aa2917c327060948ae1ae8f04a453156484485e4a44b15640ec85e8a44747ec24e522181b6244c01e4aa98da62aa458051fb89b6364c27051a9976219940dc873b0e51461626e89130d0945c67e9888ca03b459c1484d0d9a1a40720cbc2ab032e01627aac35d13152ec65d891b523f248946dfd0dd1d02364e097916697633d5428691a9235606e41e083eb0b4e17046818dbf2442489c1e691711762364c8c286d3056a41a61369068a2e32a4c27292229b7f340c2869227079a48a48b8922d1b7e09c483891faa2e345c44d882cd000945c66819171245536fe914922d04e247ec6b382b1028a0a3c24c808f1b7e4372916c51b0a3e1af402c522ba3560ad4369888716121c541669038a4530f0473382711526102428d84b909ca0b346f0880920761382913cbf5244b0f5460184e1007236fa911ca2108123f4c8995221a44246545105221a3562ec46c98ddf0da5487e4fa894d099a27126c9c889110e2de458492151b261c6290ec35d1335485e4d9835d1339364e904835d1b253d568d485a70b82340c1f983c11e2a485c88484e509322a4c8a591fb111a0b8c0698f55019d2a4e5028a1714462a4c51f8ca2a42f3c541e683eb096a399c13891fb212e0b348848499051948564d98a0d142a26743298a4a9b27364c4d45209a412264a6c9cd93135948264cb8ddd1b1d47ee442800522e226c28fcc4db2212300a5d8c9b113360d745d851bf82be26128dac4fb17e946a61f881b90e763dc453b8673049e1ae28a0c8530755442626d916500aa202287cc9c1099627c21ccc3990c92190c50343999412194c508430b85ca0a320dcc1b9228243e41858435037216f41cc83d520e616ac1b89108a1f306e487c91418ada15d420150f9861610d40dc85bd073213941e083eb07aa126427d90730b8616ac89c837121f144ee681889d113e1a34431856113fa27fc4fd86e51b8144e60b691c8a1f345dc681918b05ee0d5c8f888a921f20df490491812272288a87cd177227244c287aca011426150c8fd4ad593260aec4bd470983b617a2189c4cb12bd06e618983d106160c4c8fc84fb086a1c242e0874520e612641cc835707820fac1f985af06de0dac19b825121f243d40ed8ad5041a1b340dc831d075e43bc0678f88a1f341cc1b584fb09ca0d5c90a90f92213156456a50f9a2ee462c68191a923e244e4454913a96c7281450e8b63144543d68bb91be8e130c4c1e891f907320dac185831320e60cdc1b7836d242e13ec27283570782171490e870922ee462c8da8e67240244248a08f191bea37dc87c88890a1e2de487a514184d6450290ed20f149147f609a91fc9d6f3adc4e751b5a2ee46d290dc56d0d9d486628989eea2ff267c4c3825d22fd485e18983d106160c4c27d91f920e612641cc843506ae0f041f585a706da0dbc1b58337242e09ac90a9140a42f0bdc89887091a062ec42048df7230e22245bc8c52a42b41cc19b826b239244fc0fe831d09aa484e71384baa4130dfc90784b4a3f30dc41cc51ed8a4219ec42551e78a3a12d28e4c26b23d90c4e185839917ea15b42ba85a10b7616cc38e831295ab45e40ed85e50bd21034345431397ea2b548e49179240a0c4c2068a95952a17a2189d1790625472667a83572392475e5108a1312d2282c50c91e7133547266fb888f110e2a6c58491d1099648228a6c9970be2266256ac43504d6481c7e2850b072a2b5238eca270a3a452a1ccc71d0b6e0c2c1cc871d0ada45e48e49073229a04d438451c9861647e41cc871d0ada45e41ab83eb0b4216ec2d9920524260e2c09884bb1ade475c8f58ef309824722909c4b519fa47ac77984c1242347244ed520589a6178c231868aa3f30e6438e856d061647e426987250bc547d64d88c9b1305453638e83d12299477615f8f0497df1cfc5f743998e3a0f44902813506161c742ba856d086a100c1f585bb0b6645f48ee8a7d073247d4513439987162fbc58a8399045e08328eec1350a1a0d5c29691dd23d63bcc8c284c1226647241b9920f8a360162906c50b04da481a904c9c124122722905cc9b13022bf44bf52099efa26fa903c10b021a0a42902c71d23f30f448fc51ff95fa26b28fcc71d0aea15b4201914ca2a309a48a851eb934227240018972a3871cd45f74cc585a2470a38eccc50e3a0c2c1f98bf5093241cc8fc8f3b23fe481402a805323d6244a8ffd1ff240b41cc1c5823712251c260ec80590ab21c228fcc30b0e3a2fd4839837b06f2244c8f9c67b00b147a637385411811)) (q (ReplayFast.packedGroup 6 0x32a940c4e9138149fe84c89bc96a301a40dc8b5104d6289c26d80f10a3601640ee8f28a4fb363451f8c26a4af23fc53451b5937e13044e85191a32201627f6c26b066a38cc7f64c0d80d215b47fd42e78bc60b9c34544038aea09ac1e7833f08052d46135842918060cfc2ba8403862e2d448e481d70d0901a6034873d080646d46064ce3897e2742201c0690b5601a42de873d080601a42e1916f19c60f3403482e5212e495c24c8fcd20e549663e089a8a4af338c24e8d6f21d906760ce82aa99c71cf4671518793260d748c35255800626044be8953126e25bc0c08649057a48961ae8c751495474e4a98c7712dd43b68fd90dd1012405602a916689a7474c25b440380d2100c2d584d2880701a43988e870e061c145fa8a7d040e15b420144d3837201a41e090ed0e7a16f41f585c323ce1d8c39c8e2d056a0b9416c872b24aa139483984d3202a27dc4ec84c7129d4056912901512e148969128a0913f6258c441897ca44b48944ff89671302057c2025225912622743468db518da22549128c5313fa46cc4b052558e5614842918729093a47ec92a92058cfa0162876c1b900d21cf41ea8039007616f42e1873916fe1cac39490ed0a463c841d383ab05e2050a8e7c9a713422aa625f89a28e7b16dc03441d583aa26fa254d25713b10a9e50d84e913e507565548a0c81970a4414582eb012501a6034856d0aea032c39e83eb0b4216ec2d99259239e3bcc50c8a21141619244b489b114fa10d41a89151133648740c0835d04c6292c0ea88ab240a31c463682a70b1a025c25484bb13ad473e27d91cf235f46bc8f551cf8a0229f427d843506a209b48e7828b05c6024a39ec0690b4201a42d9873ca39f09b48e7520d9ad61bda39ed259019610d4034920d1416288450c8649136215d42dd8ef3212e45444cd835d149622ac39e82b5249f09b4145520da4b2032c034857507d60f442dd8a27241a12d42868005238a255c4d589af12e21924162924ea41b10d49065277814a0162935c6bf0dce255c4d58b3d1311032e03480cb0e160f3c58a40cb80d216cc0655215a3c231bc90a52499a0e31bc52540fb935a259407d899681830aac06082b2a3b326fc26589ee81974924065925900d249dc8ec52638eba25f2915c5f10d29335e66b922b135947662ba85a10b76455c1cc921d24c649ac8a5850d0a36493c40482b523b237d290ec9b1243a475a8abca1d1442285c507896d22ae267a93bc0cb24b201a40dc9277234e15d42d085bb079e452c916850d056a454477991c507322dea93dc9af0006260293cc9ad000625fa93bd26300d149d600289a6a4e726cc4d384e9134149260659248a4db44645104c05980a2722934d2530e29492602a880901e146be00291aea45731444d740cb80d216cc03485a101953dd60018a4b12dd032e034856d0196226e2068f74819706e4034856d24b249b493485bb0e8a0f3c44d80cb0a1a1b3c1369229238a3bcc6fa863f249d07560ea82498492083207dc263057e48aa065c0690b760fcc0dc84dd229643bc8b380e101f6032c6b782f49137015402992490d16226c1d5812909b9499e84492669ee710347b95271934e143c4d1526f84d20b3c1455269a4b201a41e885bb24d209a4645526da4b201a4935c3d10b760f3c84b9269a3d600148d78ef2a4cf17947108156a4cb137427085211011498e1e88a2683e71a6c0f98692a4c30c14180821b03a1497e06d803ca45f1b9c917525d9346495c64d525b8cca1cb292cc06907a21c7207dc0ff01f53e2e0848f8a819705040655257939a13a44db5255901248cc290872ca44f477c8e851eda152058a825c263133531ee63d80589d07027c69a406980d246d474183cd22a53a0e8da8e829faf264c4cb8c5b13312aa627489ee85cf178c11885e8845b0aec163893882e726a4525899280d301a4554822d0b5e0b9c8f6922702e60154029851f0d160f342ac8913240a00f47eb849c82e72aa4034822d0b5e0b9c8f681731af214c4206904a82e72aa4034822d05ce47b43a28172a4a72d8c3248999187626ba5b1c9ab187626520b9c3eb244e0f341f981b902e6494c24e41738a3601642ac9255006e05cc12381d50bca08d425c80910182059c0de40b9940a02e45b1524fa3062dea0b9c17300b209b40ea924ea4ab00f4084810300b248a411583aaa4a741cc2699224a3db01a417383eb07e247b42918a770cfa48a2928c75d1305493e0c58156a30b264c8c2897aa48f26644c0918585760a027ebc08b11190b9e5548069045a16bc7eb8f15079a0fac1f981b90782461427284fd093241cc25a924704da0b9a923d19f22161d14446910d110a491c44486d3056a0aec0678dbb2076049412884e3074e10341038059037a0644926c991098a2632925c2ed019d4926029868b2441461626d840d093a45948c2924180a61a2a7ebc069045a3c541f981b91fae4904839524796f22c8c9228c9b0c023f9c4d542e782e60a3c173888ca48b26bc64d8980a48719f40ea85e4a4831564395923fa3e21b3a900c13f111947a64d88a01143e282c8f48a18a3e309440a98167029e08341ce81bca35318043ae4fd780d213741168f1507e612748b2812b024635bc7eb8e42845b01a455481b9078217141f591a9045a1fea8d4c5c5246a46a2116c555100e3e04291871f14c2) (ReplayFast.packedGroup 6 0x43427e8745196a45fc1ab929f1f32089412c4cb59bee22245918c612339067e345856b196a33f465a85b30d1615cc2b8856b0b76067c31c80390872126c7f6419f84d64a941b6819f25114a9e1cc8716996b1a2c2b585b30b7633d465a52a5866e080418b4cb5a2ee455c65a92a10c7210b421c84db0a1a447494e88ab18da2dac6fb8a0b142625a4951d1b313354a8619b91ad840246b285ac26f21694a7e1d383ab02820bd294cd07309b94a5e29090309b87102c5c64c8f828e1792345c5530d150dfe1bf837d00b11a2e345856d0afe05bc53e8c1082ab09cc18f823902a91a2e2d98c8f0aa209cc5c681e31b86102c20685e502de00f434580dd22f220326e1cb8d03c6055c20685e5046a1a2a647c5b322ee323c511855305ee28846e189870ada15fc0bb8cf522ad370e50b8a0f143a19042a391c711a224c49478b2310be2bf46cb86df1b86174407c84170eea1f0c3e68ea314c62a6c636888f10ee1b4c34a82c504220902947c8890da60b142dd896c991f154c6475281977a1c5a647cffb191d499e1eb8c6d0ae9499683984a0991f16ec6475227942a326450d520989ca44c620084da991f154c6474df983920c5a647c5b3191e32d61cc91771bf244c2647d1a50ada16cc0b78273028e0e648bb82f7062e0c8490d92091252282c4b48a19143e284c6cb85f10a8e227444b8d55191e31b4584823f047a073c2ba929d0e2e1ef465a52098642482290dd073093548268bb920919ea4562904ccf51bee22244478b231536489a8d2c56d0afd44c61ab836b23ad37e61ab871706d637e2780c6691e01407e20686670bc54006164894e9f8f07fc8394e078ef21f14121473d8076400238ec95f13e2341c4c84575941630fc509456da51e01a20dcc4e302ab037c02c406980d206e45fa8154837306e439e446592b627444e9898d030245820dcc5b7037201a438e43f19376257c4f891a5132106e62d985750ada407c0aa8435037244c453e850104920fac1f88e070d0611947e3513182aa10d40dc9209007a03740868cb688cb44c42324fc780b2037c7e3520980d2055421a9000a39325640c0898a8687472413581fd0685381e898870880d305548398435037201a48438e06a293421c69c513189ae3f1a890c255210e083288ec967141226640c09126a207421c18d50858e7e2faa80fc155037201a421a901d252e0f5280ec4d520e63f1e13981fe98a72644274898a983f4a044f84c1d84d60cd41728ab7862e08941d34249a10e092401e4a9384de407a43ccf8b10f11ae612b82d5074913667c8901c8807262c60e893c86870cfc18b424983a60922188c15f12d10c3e22a84630d710556842806905ee100c0dc83c109b20554190830f09b6137494a8ab7080220241888aad0686081c2de8057183e300c8c585c3093a3f1c7cd8151018244c489d8a9322ee468260fc56d0b723f1a187d08500d22264034815509b23a24270830f01e2421417b840303720f045568c1f0a42147402c8d1524361b3c0a88c532206170c39c8af10ec644c417886e5223a2702881c3c10b8612747cd80c122621b944bf892111d6281c4fe8965132e32a45084c539a0634548c5832105ee0f042e1873915e21ca4898863f234222743468c6d0ac2314c9048c7712c1345639b8d14983f01a40aa84d91d1213841878321155a14341e09265243645dc681910307321c5445588a90d1a2c8c8d08c1ea23b274c2618948a22f45dc8a44fc799ea445a0aac4d9210a01a420181b90e16055494a8e0784e6381a0aace8901e2055429082731f8e01620aace8909c20374078850d078245dc2de827319760c5c0eb81dd02aa00f402c845f08c6146c2cd85b72316340c2e183cd22424a7c3799101054e0e5c4248b0922391366034929909b2136c26e9095156e037c103840d0ab2499a26cc0690372136294cc069037234e2932c5bd210b421403481b924ca136626c8b8c9a7309cc69c44d989b22036139880ca4cb4214034909503b606e419b91ad84e60c5a842d085182201a287dc9630ca62592842d0fb0b824212881ca05142e49f45115085a10a4a64201806924ca3a2427080dd01e243ec94782730372440c74484e10622340c204917701ba03c41398337007a0f3428686cf02a2289c28d8059049e08e431f871511522c8c8d6871511562dac6fb8b7b056a065a932c06904e606e49324c53941a314c4fd529b88f2337a87dc06903724a3c94c908525363a2427080dd01e230442868273078245dc87d929f23420c84881c31703ae077401e8059079a440a94fc89d112e1a345848dbd253b0e6438a529b84e6499694a81d7066e0c5a842c06903720fac8f3827324ca037c549852100b2077418b80dd144e0f34842529980d24a5e2b688d2a52b136c26e842901ba00f2949c6e916f54a4613981e300b2037c18f528fa28601a2946cc510c862f6a945c45f08c6166a0ccc2730aae46440cc8058a513075c0ab5287873232aa647c6e50be2323c6cb51bfa37e25aa889ca0312d626148898a14854f0a9c4e1528590be1742606c1d7007920360f1831e880701a40dc826b0806303421a849920e60cfc40691c8a50709ac19a913e981b01a420181b9093a023c1e6826b067e2d46703803c880701a40dc8b5108062fd25a8c069037230341ea803916a20cd41358317028e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c8c625860b0c1a2324490868f13e236a43ba87710f9a1da412181b309a2006a345cb7b192a161a1cbcd031b121a2c14a848522ee340c32990270bee0e5c42a88a91afe30fc38a84a712b6312c4ba439796f22c8c42f83971fd62ea46518c27147a10840fa80f90766200c4058815005e010c79f4d7f8ca635fa813c6531232239c4b0897b058a1b4c5bd888f110e2a6c5848c3f0caa3dd67be844b024237145c24b0b961643e2711c4cb16b537e632d8e229617340c5858d8992c625f489e89fa99b7215444488a918661b4c7be817b056a336a585c68b22ee340c5138653161635fe42a88a91b1230fa64ac3d71afd2c2e3298b791646217c002927f1fd6309c2fb91c106421744137836b1bf11a2e8bb8df711122de4345896312fa27ec45cc15f1fd51a2e6fb888f153622246fa8d030ca62dec286857312c231dc4c9457390be2c8c651920914790bee85682ac81f726ac32989ac814303ec0508fed05f6154430d868b0afe05c40b591c485f716ec07d80a105f615cc5e5915685f703ec17d85bb23890bee07d80a117961a2c59980dd0ffe16ec8ab40fb81423fb407d82fb0aa2186c2bf88b902d626c4585800491733fb405082fb0c3615442bf816b1fda028417d861b0aa215fc07d88b916170d2c0bc8a7d1b3922e630d8551028e17a4205915309f646ba17dc5bb1172028417d857301f63bca45cc2fb014222e42b9c269059a0d2c145857302f229f438548b98b7603ec0508035235d0bee2d980fb05f616ec90e42fb8b760bec2d980fb01423fb464a8b330ae618c41a9926511720e647ba86d31616409a45cc2b51172377a813c3991496485264acc9506961c2a64aca7d02f23ee217dc5b301f616ec1cc8df71eea221c58492ac81f702843458b330c5e15cc06e83451d8603ec7e28395156103ee2dd80a10d162ccc1a2850101ba16cc30d83990c5e17b407d8a0b14261ba42a382fb04de0c7418c81c906ae17447be8c1390c622b217dca0b1426151c4b48a191336475c8d9835710aa440c42f902681f71ffc6fa83991bee223c54d80fb0d7e1ba40cfc965132e31dc50340fb8732304c5bd40a18b7603ec050819f0b66288417d92b323890bee4b68a23136a1b9c50e8a0f142e471c17d864104d20b3464a8b231b2e2bf419084e522aa0a3264ac64110aa32548b051558a8e1b9c42f85cf080247ea64ac875111248ac0d386d281f716ec07d42fb930e476c591928e81f7067c05089b5133e098c2d98a211446287450788f311a224c44b682bf0da63c14444835b06b22c8c07d864b0ef220bc4fc423d89e613c43b640fb941e060415f89b504c61b4c4438a590546223c54d8f0506b20d6c46889310b1a0f5c64a8e8313b502862dd80fb0142067c4d880032552260a050c5bb01f6266c50585b3143219240cf89b1149622ac63688ad19a622a45918c71143e24a447788cd230625a40c08e3b205a16242c680970a920f5c25c89d707b6028404f8d350e961d1c11e8821105e3ef434a869b084a11b207dc0fb25520bea243ca27146a223217dc0fb033e460c2d98fed0b76121c17d86d31bbe28d48aa9215a0ae262a8aacfed146a1b4c15f83138626256245cc08905250bee8c182fb110e2c2445c8a0d143639ac4ce48b9910e2c2445c9253089e1c4c8aa89990c9226528aac88714b22c2444487eb1646098c67391550bda3bb430f8c6101ce499490a86490ca2258c4df82bf09e23d24668521592ce477450451558aa2455245cc8871612223c66988891646292c38b871512aa236c45c8901133238ec90a8d7d18c21a4c221832b083a38aa90ac5510bda45560b8857e95c715242c34487936626ac4d7895713124a7c3248b3d0da61b1c447888715362c2452c8ae285f70e6490a8f7522aa1b4c6ef8a35256a22a459192b71afa318495c8997132a262c2a3848705f54ae613182bf12c625944ac848710c94ade8a682bf12ce17c44b252b587324a749538a4b06be0d844cb88db120226644ca914d13164aac2658518a557110c225887718da30fa8aac3991112223c4438b2310be334c584929d254e292c4cb88db117224044cc8995229a151c6cb844325553dd64d58957135a45544c440fb833e16cc07d85bb220a460c2dd8c8924f634346fa8df7111e221c54d8b0914b22b8c0018ec71ee92b8e46e89051356255c4c48649167a06047f98f490e2a1524151858d095e112c57140fb833e16cc2dd80faa18325e415d89908fef25cc15d898a81f7460c88280fb052a001493c927b0be20e6445d89051356255c4b88547058a1b4c7588b7b1112223c8608b23153604846cb8afd0caa10743fb52b38aa233f2932c08f24c94ac6193825f05fd4abe16282c9126d3a5e0bf8e96a55b292c4aa8dc512dd2a465488282a5570ca419582f9083238aa954c55319f94a7e4ab82bf13113fb62b8806881f737dc447888715362c247e480fb12fe25f44b78d0712a503ee07d8dc512c503ee07d8653149637144aa4cb592c625f46e289aa8ad70c9c5ff419f8d1615ac2b9819f0c3a3bb47f68cf5196945fe84390b49fdb0374135833f240e36dc18e4cb58d16067c77680dd01ce187c30e85b30bda16ec65a88cd11de24a45058a191442287c4b486491f3213946308cad13ea227c2898cd31c763a5265ac0dd0bda32d47ccd08709c2177c53c4cb589ca) (ReplayFast.packedGroup 6 0x10ec89e90870d4e1aa4333866900b22fa425b443b8c2e102c23a83cd09f210ea133c397023e143413388b58c3241cc94c86850939099e1cb811f04ce460c89e86670cd201641b7914884cf15b41cb811f0a1a099c4af850f12b622d436984d1126a46d478548b592d6257c289851111f2235c45a8889111e221c5918e2315362c2447f8a4300961df43fe881121f2255c4128a67108e079401e50f99612150417b913d0c7e402c38b858706ce12ac14d880084cf15b408f850d04ce22ac5b586d3058a46d46fb92af17f22212133c56d072e047c13386d3056a0b1487c902b236b28d48aac49f22d6377a87cd087227a18fc35386a90e2e0d5c1d342678ada15041cb811f0a1a2224447888716f22c8c54d8ba91b123f3c8aa90f90e26161c63b83d721163bc47118267122a143c25a890c84cf112c090804b0efa1ff4408836709563c144008b5b04ce34d287cc7170c7e143491890f8a313134447a515789a224ea8aad087227a18fc38b835704e62bba89ec50d19b6244c84a4cdba10e09cc66d50f989ba12849109166a117143425a912e99b741cc0ed8cdb0bcd047e8ec8bcb023d401683f90049fef00144d44df98882161a66dc4d706391f4676f870a823f028493f83131fee047c1cb87d1138e37e415a82bf058a0b244c58973127a09a45138e4f19b62fe2810c6e31112221c5bc8b231c462c247788825176638ac38c4df98dc626ec45e88df0da62dec44488870cb62de45918e2316123bc438c8f05134237e47b4c6171b8537e646f88bd13761b8c5bd865b0da622245918e2316f23bc44438b090e323c144d083571caa25cc6d48df906ca289c268898b1d4224f2782c8251c551f463e886e32339373672a8f6906ae3c144ce47d18fa20ad415f82c50592132c51389791322250c25782691c9e336e28d90ac8fa3047c5bd863f072e1f4401c803b0ab237323e8c11f0da62dec32d83972312221c584871906ae15044478a9b1b1222245bc8ba91646388c7788cdb099625e472a89a71c5613cc3e84e938996146272ac33f04d62bbe18c831701ba38d208fcbcb023d14663758e54823f047c8ec42159d2629d410a821f0355047e189850d023e1b4c51382bf059212bc2658eda823f2bbc08f82bf0592146476dc50d1376262c49e850f1db5146628684cb145212be4c88bf91285047e347919d1fee22245bc8ef1111e2a6c7e785411b122cdc286811f1376143c2888513136e1de43b287c50486134400d893d03622fe48e4411f8dc6223c54d8fcf0a8236244438a591612143426584af16ae047c26085191322273466d811112f212d40cbc2cd04d20f8485681969fef242426589149f9f05fc32e900a9eeb10942b04f69a12e09a41b58fcf062e38d60ed803c9c472c8c5bc860b1fce10846304d898032005c2c54cdb8a8222245bc82a51de22ea4591815f083215943b68771078a398c7b4874e895f15044438b09111e2a6c47f87130242402c2c38017095d320e47e82c516552bbe050927e8d1729f484a44af8896146220cc32f1fed0e5e0508d03072e10644fe90f9095e259436982b5057e0b244cb894904d228d47ba8ee8895f22245bc8491146a252426889f089230f046418068854b0f1c3058560823f06042c582a5095e047c71144198dd20e5c050841912c627ec3458aef09222f2c5064aef911222a43698719056a0afc1648357132a251c1348e4f227a46d2248c8c711d2247413a8b7916463fac6c68ca3184e05741e0842101f22bbc4558b6b0da6124416489bf146a251a577c7570fea1ba438a87190cae38ac198468b93f629bc444868b141a476427d8d89211529be28686d3057e0b244ca894717f244b2345c8c711d224745bc8b2310be3fac6c68ca3184e07d421080f9005e1db440e8533147a48647a7453388923cfa20cc6e9072e0284329868b083222d447c85330e2a22ac6368c3f101e2f2c4b5480f8dd21c54454885f164622ac34690211fd636346138a3d084207d407c84471c6a3cfa299cbcb0a1a194c4b5857310aa30fc1eb84a7096a256a20ccd0322aa2f2c15f82b51a0614cc20c890119b624b2299c2c90ca61ba438a8ce1115606943468feb0aca253c1e08a352339106615f86530dd2340c2998855115230fc7be8aef10922a1442e84188a670afc28682c916f22c8c5d48533133a253c5fc912e8a6736347788ca3184e1084299849101f220ca20cc44b094e455c10d8a6f08320ee41ee8407102e203a8abc44b00320484025877d0ffa20441b384ab07ba209c1dc82fd0bb12bbe28682c9186630fc0d284a71fd6276457791e099b709a466d900996f22c8c804515597961b4c4438b091efa223c54d8c3f11122de45d48b230ca643ac0c086e916f6455c090844b10be06040bf801700961df43fe881106ce12ac8aa88288957112c25591d787760f728abc901125a09a41669008a2ab099c17e8c65077229ba345c0a112c2194c37483971a0649fc34582bf0592264c4a28269227b44fc51a8f75a12e10dc034468b8da62dec4478a9b0d16441a1cbcbcb072d36263558b0b8ada126a1cbc0a122ee0e5c478892d141a280c50a896b236e261416286d316f643ac447888702fe060454d8b091eea30fa1cbd1770142340c585839713fa281c4bf8d8912c9409e40583c89b13057c16286d3111e2a6c59b8f851112)) (q (ReplayFast.packedGroup 6 0x44e5e5811288131d0438683af02822dda089c5c1022627e47cc8409136a28840028fe120033f4c8c94fe18226001483989f9144213444a88a35011a0b8c83380689cab398c86887468813044c0508a05141e15047f08e5508113da616389509cab39547b49086881317042044fe1822628847cc928323293e6608991349ecf13ec2e44f0584e64a2272ac1e304e634e418e812d01ba36bc1814e4581ba138422d8cdb063137be12e86e90a82057c15b8d07091e2152117c22f063136fe12f880099f3074c18b4c0189f63004801870316ee33e407f90d89aff21744244cbf8c5a0d34386448f96f22df42478828986336fc24d4b538dd22d4a5f4c2d5107d2ec64d1825f12e92d6e4d3825f12f1228648a8b5a907f09c465f482184de0dac407d08715dd1ab62378f048227170408946ab988e28fc41e457589da182c630453da016087c38b446f8c1a0ca46be443b8de61d749394397907a1db2181c559203e3e6209cc16703b2083208fcda924ad044e5e5811f014228045058a1f022615d42868def24da452c6bf4113823e044c4d88a1f014210ec35686ab0bda25a45008a0b1252233434786191b5e185c073830313ea00144078139072e2a2c4e243978dc6150480684e9072e099c44b88a114ce2c2441f88210a7a2ecc237480f93620d2461883af0756266c15a8357176230ea181c0e7136225a41818a8b00090c0e28689b1143e150449488ef119a27144fa85110a260e5c1338e2b0605044e08f8a1f01422804407811f08761a3c30c8daf0c2e044c8398be8822702845058a0112d2287c72280e70dc617b42a0892911de23344e289f5201a13a41cb8267113a225c4508a6718da2c2441f88211f9e2ecc0894e4581ba039c2f68541125223bc466850d253227144fa85110a2640341cb8267113a299c6368fcf148510ee5e5843a892b2df424a82828877047c0508a01143e10ec4074d7f94261b8c936849b09ca328c5918d7e901f15d42868a131416194c37185731afe44622baca0b1426194c3718929119a203c38a8c6f0ae937be4e280a11402287c50985f712d2282c6f789b11c8a260c6c08c909c8b143446688ef1252282c50988391336194c16682690ae621544548c331c8a3df26f7c50d119a23bc4948a0b12d2284c4e288390ca6150417b85731426282c49488ef10aa22a42ba86551efa112c7b348398bee1b8c2a08d0710aa2de45918f651b1a0a9465183c509e620e221dc11f087600144d88dcd9b9a1bc26f5c55904e637aa089ca4308de044c29e46f1971a34e42059086887715b4378843b212e126c839825519051bc608f8a1f014228045058969138a37bc4d88e550de2289c28f851b1f33016433492289cb309a416682aa8de327d41338541072e1b8c49488cd1cb227d461d86f11335396645588a9164620943b689f511de233473186cb0de2412a72ac11f141602845008969143e27142a089f504ce37bc4d88397125223bc466850d24da14442898e55060600e420584e3207612da72ac511125223bc46683570e263c141ae889d133631b413482cd201605ec15543038dc60c0c32e8fe11f9d0c0e1818a4284cf3bc4306826686071ef42e38a6701ce2094195850b112e13743f480d503a20c0a6f7cdcd1b8639526e6ccdb081a2e3266dc36d14df0dbc02c43978c160a94133ca3f2019047e0508397023e10ec133896114de17b430a86191b5e280c8398a8b12f60b14369888916461d745f489a894df099c0508397023e10ec53784fb0fa240147fb4a6f8ada02841338961023e0e5c50186e319b625ec00282c513521b4c4438b0914de0284133896119b625ec16286d3110e2c241cb811f000a26a4501843b227a18fc53a83572291336e13380a1023e15b451a8bf0990707648cd4267872e047c13384fb0c2a2c2a133c397023e10ec13386191b5e41cc545800519062fa44d54c839516001483985ed0a822fa44b88c4b12ad2fa606e8f98951741cc354c08f0939099e1338397023e15b43548963141a1b8c545800512fa26ac16286d3110e2c245374a8b93de15b451a876989a2251a354c397023e15b421d85410d521b0c8c186eb0dc6233c496896b0ed226148df82c518961b4c4448b7916fa2c0483a828304fe108c07a8f448ed328d48008dcc8d530e5c08f843b04ce15b4354895f0ed200144ab908714de22ac5b58df706d609bc5774a6f8e2a18fc5454769946a134449a46a981420e5c08f843b04ce15b43b480050d521b4c6fb82c5255e221445acf6f12e11aa6002868f08762224447888716fa2cdc5848c830e2a1c6431f835714de2a2c8e08971220a0b144478a9b1f9e15046c4888916f22ea459b8b231c463bc445a8da901661dd43548770951710ec66d849a94df25e44d3815f058a421c5778cdb04b62a2c25047698ada28d43b491550da51da62a08889111e2de454d8ba91b123a644438b090e320d5c72a8bb311122de47118ef10ed2462445ad02122ad1da61ab8e55122a269c61d8e2b1322039c8b48ace8d531f343b48e588d4f455c4d34267872e047c21d850d116a0e5c08f843b04ce258c537888714b22c244478b3711122c8c4f785130a22283437188c711d224742b686a7135600144128a35108e126c4a3803d09ca0b240f286f30c16334471582150e2e05641108acf1bde2652353c50d225a) (ReplayFast.packedGroup 6 0x42340198d4b1a3617b452980e7041a35643ce86d309920ad41168ce109360fac8a5922d09720aa4645479d8c922224447879d16f2334c54d8ba915a63f9c5d1869309162e840b08469005e0ec44058813079212fc1ee4d59822600cc8ed479d8c9222244478b7919a62a6c5d48ad31fce2e8c3498ba102c2106c220879c9a9700cc2b68d4b093633826a5c0330172346e27d8ce19ab2133c265894295eb134426789ba8eb73e4426e420d9e1e25e2034c971058e24ea019c0b90142044c2e2801d05da01a45058a190c922bd450986e90bde1d6c286926d041a2fe4918899b1efa292c1ab89b1067632c426d84011e7a331c430868d18da00ca658ca7d0dfe09441d3475b8bde1ba494e8ce1251a22ac0bd823b0eb50836106856d022601a450c8af5142617bc3748a0b0c9202842e2801d24622d4c28684db08023cf466383f724ce2182106c11300d2286457a8a13141602842e280b905da13fc53e8b1504a208323adc68d0eb606f2106c56d0bde00746b48159041a05340de4af5817201a484689831416150457a8cb114a6050405081130b8a0bb400e80d30116289a658c113017215b44eb9119141628643248cb10936271423c8c11136230b63758e0f1c6d2bd605081130b8a02e4176801d1a96028408985c501720bb400e8af509fe29f458a9046895f31bc5d040698142044c2e280b9211a01a44be8d1b1e6a281c1cc89ef14120bb42578c2d0da6132c15d89bf132a127424d8f6d21d930b63748889110e217c5848cc718a210046164d1b9e6a0bb400e8d1b1a97188452985010282034c068808b01fa3d7a68dc9ef05da00742578af58e160cec58a834f081613848fd903b019d12be27d8d4a80d3028408985c5017242340348d1b200a12bc2a082ed003a4a7c57a8a26895f1504176801d016612bc92984cb1db62bd624d83cd092218dc424825104122b5c57a81bca00b044c05085c5017242340348d1b200a15b494f849b144d4a7e65880b8a00b15b400e80b3095e494c24d9004a4a713ec802c4cb1db719240dd89c1134217bc9188b5314963b6a257c64913e225e42f7925324621b4c5a982bb0a1a12ba68dc0b9200a0cec58a834f09fe102c68d50058142044c2e280b905da0074802929f0c42294c0a080d301a2022c07e8a271ebf2cd423b84e109ba300c7af529fa00a1c2c05c50058142044c2e280b914fa188c8234069822602842e280b9253e28442a09005138613ec24e849b01160f348768491109209cc5848f7d00d200f41ab92a4a53f0bb494f833b162a00c427f840b0e0647ec1d08dba9c1f1bac707529f93e60bb400e929f0e16294c0a080d30116486294fc4fb24314a3e6368c32a51313fc3815231915622b43468c6d19a648c2929c6491112223c5bc8cd3153648c63498467006715043248491006535a62a0864915a621245bc8ad710ea161c6b48692a43b294c385521b93e6486626589c2a3c3269c26589a0a36b13ec4e29131899a27d2846c0b90142044c2e28d3b85c205a41a5924e823f0b841a5801d023e1c2c52980891a75047e08f834b14fa1bfc823c251027140868988cc6823f411c7d940b98142044c8cf811f13f2464c08f80a10226171481080b923c646d473340b9823e0284089919f140a28745118a0f0a8227e42e29021130e180446889311112223c4438b7916462a6c52c80b9169e1d740ac8161136a3e5c3619177211715640f1827302ae05ec0c68589133e46ec31f829f06ae29ca7cbcb230dea09e47cb502193f2467c26589c9191b434c8c94189a0ce41ca08fc1130142467c08f8a2f0142047c4f68113233e1714646897b03121b4c5f891b515a9062650186e313fe27ec32488e7123223140d08889111e221c5918cd316121b7c6d487151e3e29d4289835703123fcc5f489928313012c6e88188991b028408f89ed0226467c2658bf121a626f208fc1130142467c08f8c8d1e6a1f048468fe09e6b27bc26289d0991b27cc26289d4823f044c050919f0b8a408408f91e10142044c2e2919f2042047c8458c8d130a3cd436982bb133a46d68da8bf89e6b028408985c5233e408408f908b191a28343248541003a2224447888716f2334c54d8b0909222e8438a83d7228a460c1fb84671e7a1a4c2f68b8c991b1f0430089ef12fa323436982bb132a3cd48dac0a90a36147c90d508b8a1a2fe48da8a0d130a267415d86d3111e2a6c5d083d7211546d63e086e313de25f44ca85110a260aec3698a411112221c27684ef16462c2441e8ff319a1047e4f98981236a413c5048a1b003a047c90c86d3057626645fc80a918d204a428d921b9256016290cca09209e286c47688cb124a22244438b231c462c2441e8da90e2a4a7438c8bb31c5618fc1ab8deb135d047e47688cb124a1434288851317f2266415d86d31112223c4438b231c462a6c584883d023d434e13690d2a04340848ed91e1a3c248563b489eea3c31f0474c51db93e646d6268894aa04309b48699020a3371f044f950d3946a3f4c869913e991b28343718a091112221c5918b090eba1c546468719135645a631f915586ae37aa89ec3cd243542ee0c590baa1f3051c0de4c1b8576306a86cc1e302ad408681091d8a1a3132c4de5021a00646743e09005899627ca081c103020a0a32801c9c30f82271a7f0c9d50f8227627ccc071010d))) (q (q (ReplayFast.packedGroup 6 0x1a726a5c63102de15fa5a0c1790afd19365a0870a846f08dc3268c45a38600ca5f5c43f039a1d6e6a582408c9b35a48a5875b1e16193426e84db08ba2fac8b28a268c9b452c3ad8237006613ec27f8501144e19346224beb896e40ec01c84108eb735a48a5823700662fac8fc849b144e137425b879d20761d6c698870a97d708dc01984fb17d61bfc5174beb846e00cc39a8bea8f3b1e746bb515981fe00f28a5c237204200ca82ecf131321416e2668938a0431cd470c4f7588423dd2785c05500a61a1a722c58707ae479a326c46120b908de3268237144d0f2e2a483ca846f19346b490211c8a08dc7f685530d9e3c2c444905b23393c2e670826d1e15416e8d38b2310be456427282a703aa2ca426d85f12295346e21584dc8c9b346c6b4902120b61a1c02982371fda047c27c84110c99416e68d823700660154230845d20b6193451351598de617b42bf81711f7119367f6864ca043408411b8d1b006619f433d8fed144e44c62a884b70d9e016409584e30292176c2bf5021846e346c019867d0cf615447f69159221600cc11b8fed0aa2346c33d867d22b216ec33d867d00b2154431f86cf04e240849358889164644c40a4857ea2b312dc367849f108e09b402c80a70121453692e8974a26317b477685db0de6036c27284de9a3708dc6b4803310fa346c89885bb22b1452e2008dc0a26308dc7f690c51a364672862c551218939162dd82369a37346c8988e45144d44c60198d1b144e44661f091e6909739141f08f7f109539167e380329a37391411b80331fda346c3974dc18a8e3702862ca311db713f48398eed1d3607f42f24d1b9db60dec27e84f91a362a2a7e3cfc71aed391601982371fda015408f907309fa13946b4887d0fba16ec722889d16d640862438df69c8b39143974fb9a41647fc9224f23881a210a722c3571a36469c37985ed256e45347dc8179241634348de89aa9a373bb4722487d86ee1cba264c4c90e550fbe206887c846f00cc1f7872b0e4e08dc585845d09c647bc26d44c9846e1e7455e905d00b10fbe1f784c92339300668d8240899335a479186330ada340c1f78c010b8a13248ec863f234e462c7bf90c510c2227437984e5054e44048108b28a18b31b42c38c5919c13c8e60083ef00663c8c33e8ce1144e425686684b6a11b0b840b48292a0e30b848a34f239802132253fc40b14fd13260198fdf0e5d0fbe6b483ef0c6615b4600803309923f7c397868700a6047c4fb8f2309f213f462244c99ad20fbc60085c520e218fc343805322ca18cc2b6918b234e340c27284fd09f21bcc23b889d18da311479a84c918b2161a622c4b720763112838c03320e20dec397507187de30048b284fd09f22a2a81bc3790e5d407e15d924ca00b0b5413882aa9fbf0de4585c37b00b10fbe0198d690b8a30041f78fdf16153cc612883a496170fbc397867d00b2401479885db16154016397867d00b213e423b84c905da007409f80d309320fa41fb4fdf86f60ddc7c8c39507363e421f7c4b723ce0fbc7e38d770cfa016409584e3253215642ed923e9f8f0de43ce805898b3007462c4c0198021f745134c019ad201542e28033180201541bb839507361f747c8d03709913006397845d1802136a7b8c6e72189300627184fd01c11cce3998c008e5b19cc1bc872c9ebf154480f48818a8e2202201c9bf2392100a797c6e725613c3e13490709db71374250812d22cd39162a885e51c6f051c2bf4d6980661cec6b4803306f60de402c873b252d37fe13183271fbd36fe6d7901e9b6f35dc5134d699ee229dc69dc6730e5134463768dbe9103221c52c888f1536222415f818104c6220260fc2c510d92ea626a8fc69653307c50a4a8b81c23112517ca2723ce14747fe84b68f3b1474688468b870637aa08fc11f09b919362719167093d047e8b384a0822700dc93240b9951600f2050c37b0a461cb2019c1130066028451080b913f2047c8ba89c909f642344c3864d093a126c1e0843721da466431b826f06d64a92326c033017227e48ba89c909f62c2a08fc03313f2288405c811f14a6140426589c9000e464a154ca9b19a6193480582130d29047e05c856d175244d4019c0a1006628045f880a1006627ec50081130b8a02e408f89fd145e27b44ff8d3b055222ac6368b6b187e1b4c1eb8a3915a90aa64bd86e911ce24645a98f7d1e3e14342898bf913262b5412e83630da63cbc3ac888f10262a6c2558c3e823f00cc0508a0117e200cc05081130b8a02e450089ed13f627fc324801d023e0aa43ce8a5302821a2c4558b6b0da644346318ad48d17294c0a086230c421a2c38a871b0dd60d5c4d480dd1b6e440a345c50d220e31a434581728f3b028405c8033140227b4154856d0996126c4de42a989f6434208fc0b90142044c08f85c4806702e4089908d00660aa45058a19129a1e7450986e90bde46d48988b29138935666ff83dc9a973cfc68dc81b0f99322e24d89c48f3b0aa45058113143200cc4a6908d017227d43ce85ed14a6188c2808031099a271464589b10dd62ca6324849b093a0fcc721923116521372645c501212a09cc7224a5f8a82297a3cec0b90ada1e745d4c4fb094230448a9840b23f5297e5698a5f0ac11e76019921f05530aa40199214855302e484680331a360aa4670849d0936390c86e42a98172) (ReplayFast.packedGroup 6 0x295c5fb8e191d3a117422b84db0db60bc400f8bf507ed301602885b7180a014441c84b7109612d422c90850e7e38647ca4c0580a2170c661883900a216f476d8ff7208a301276dcedb1411419e8f580051eaa268a602d1ab20ce26d44c3896d180a285c12f8c38a0cf40ac00292791346255c4d39019a23e324a76dccc3107201442de89af143a27fc4c0896722ba1bac2a0825f1002212464885ed2109330e0288839124f421439f82e51d4a1ec453e8bb50126419a41cc0510b6e249c0288839141a355450489ab198601445c4892699c7000c4be4927a03220e450789ab00a2249c4be85c30005249e41c8a0d13f635545078927135635bc50383990c6615b424d849f09f215cc4548a4b22d62652661c5c313f625f44b188831db60adc4ca4927907226fc4938cc319c53f6e25f89ee924f20e44d589271fb60142493cd551072283c4d58a0900a235bc5038399141a17c44df89ef201a227444b85b70d1a2c244fd8feb149629140ac8995124e2742898c9bf19c7338c4f7483980a216dc41c50af856e0b0c49c48399aaa20e402885c322de1ce41bd8bf71c5a1cac39386331d3a007c2b690aea1fb212c158507981aa41e287ac2b71105431693d8a1ca0c7286c3248a22a0b327fc3248a04a0430154920463d887218f276cc9c91db2276a80cc5b700a120e602885b700a20b9441c8d551ade18cc2b6849b09f2425c6994ed38732190450b4d378ada126c24f84f922d520e602885b700a2170c41c8a030a82355450d8ed31986288c32489b300a225ac6b784b7231612d404b83d7173e215442d8b790fca158c0ac89271a6e2672493c2d3124d20e67698cc31aaa391441c80510b86330c5028d6f096e461c7e384b49987014425b84b50e723ff241cc0510b8635547698d6f096a0f5c80c88390f8227e44e48a171856330c83148399422287446588ed124a270c4b388391331406625a84b71f8f02ac0cb4c17982e1bca722ce4513693b4e769805b80b627da1bdc7390e561c9c1bc837b23e53d5625f89a69da73b4c0288b891d993b6e39c8be29da735547094e45a4b226ba709ce131b2f3f8480187c121f935562de80509a6f06048164d2d8ae62152493cbf9124d311644e8d7c97d73d544d04acf93b6194c4e94a7fa072261a3add1371409124627d8d2c846f18bc94441b59e16028205cc2b71305014605c85bb1ad208dc50c81b514261d6c50f85f113621bb405c8fed141625a42488f0b00a212dc2a9884b08023704430886318da227c8c68cfd2545212e26d905909c501464b48a191426282c4d889d7144e047c27c9073109628d40bc8acf129a266c04e82bd030246cc1318050909728645098a1f0be219044d886ed0a8e46344c1889d04be0c9c6da8c6d1aaa16240d181a704fd124611b89691ad206d43ad80b91fda00cc24887dd1f8d12465098a0b136228644eb849110fa266c0c091b304c6215442d8b230fca463451a894d013a0af415144919432287c2f886ed0a8e271450f89f510fa12423adcc45017106d605c8033238606d2264cc6d0b1906d605c8fed0066132452884dd09b6102c3ad867d00b2036c0da475b8066132452880b91fda3f1c8628a26899308dc05c8fed00661d6c2648a7f1362287c33d867d00b20dec4b4884b144d29fe33e867b1fda44c2425c4e520e63a6c0ac8207040605e44c18405056a0b0c1d2813f12991d6e05c85511fda35a476d884b0aa23b6c51344c98b7602e20dac03d02de3a6a05cc237141635a401985c5036a29fc11b8a011ad228640da8a130bde26c437680b90c7e282c2a085c5034200cc39a88411d0e13244cd89c513ae098c23c88010d963b4c4138e69109221cc43083db05520f1c56986951b8207bc3ad41b5806640840198237017219ec33e805906f6044431f8a0b140215046b485c51362286449488cd143e1b9c3008beb09ba136c06d812b0816176c25b81b5007a275c4cd825104c604e419086f5113a227c6368d370d952fae11b8a01143e26c405c80330cf619f402c863f09ca2fac6b7898297d735a450c86010dce1bcc505889d18da04442a0825f17d61804379889d18da227c5058541125223344eb90171a6f0aa42c384811a692fae7228032836b09c40da40b9846e35a42e2803301722fac517c7351d0e28ba5f5ca0b14ff287c5008a19142617bc32089b10dda06842b988750d2a08ec53f84e509ba136c2008a3d10c2218c346889f169e46346cb815905c20c84149916706f6048c1d24a7f9432284c3208a010bde1a543498a1f0dda43d457e841b113a227c3468863169e370456281ef17d502e60199021017112464cd8263191502e611b8a011ad2286450f860113621b9c50585410b8a00cc53f8a5109ba136c205887d1336098c7e389d70922260c05c89c5191627d205cd09705c2459405c837b02463cc2645c4e92031124611b8a011ad2286450f860113621b9c50585410eba22743468d370922322a53fc237140235a450c8a1f0c0226c437385c5141600cc27286f323d222743468b4f02b2452c170915f14fe425c927515f8d9a1c9c66e872e9a6f34dc4eb514b943e28045058d6914321b9c30084e50de622743468b4f1306058412f889f19a615042e281a111de233401989f505521b2c1da855914fe0fbc7e389d722be12043a780090f92202c12083c908d6)) (q (ReplayFast.packedGroup 6 0x13cc7fc411588822a8c39c83710d163d5408a80589547110465d8bef154626fc45e8909037626ec4b989c3138e25644e4898b2392192415b86e304ba30f463a88ab06ca0d8c6388c6d18f23a0c2c64aa39fb6110483c90871a723b34220836d06de0d5c8e791bd08f232ec25f913b12f2230c47289151322257c72688ab04ba0adc21e8aa298eb31d489d51cf85de22928ded1bd097e397a8decbef237932ee1b5826f05b20aac65d86f106723bb2132c2650e9d464e1cc871aa2d31a2c708c059231e38428a6cedb097e35666ac89bea263189c6a850bd807200dc31c50798c3a370a7e2c26b067e3f141468179011200f2801c57f0ada15ea7e5c68b022a4a42571c26f05550f661ec8ae28ecb1d943b6801b02b606ca1dbc3d9076e161a7d7d00313213d5629183850e553b0e12e8990846f3b0c11b907e9a2b345439b92971c3f463c02c85230e5538665968d5e9c270e14708c0df1019293e2e186f88bcf148408a840d0cf6293c271873d0c7a0c542f34e038e3245a438a4e018c7e37aa6cbcfe1139d35e691d899c9ab338644e44d3b8dce1bac51144418882289a659c6eb04c6380a647c73b191e4a5c53b8fdf1a75323e39d9078985b3cf45fb454d8aa21532220d1310882323c616805b0882323c6ac8cb3171230b47fb8e12996711046478d5919661d0c2a082e51c3e3842659cb890a820b9429f804f22b626f43098f5f0b6215e429883cf026a425c7d743f193e60fc47608e4c991f44c46ac91cf124e2e246598d9700b609a40278d79124e0b9428686e71c023d544ed89cd13aa12a47f08649139e1c544548b23201a483457e85ed0642274c1458551191d3d567fb8e01124e12fc76d4e01924e27247fb8e189b2f249c02d8b89009e32cc493850d0dce365c48689db117e23844db89d5095226343248bff195a098c61d83290656181c455876d1cc61b2a6cbcb891966249c7fb86e71db63b346cb8e19132611e41318e01168935664ba897315d312fc4bc44418882289a561c2db217911068c98441239e2b0c290852315d130b65f790451a052e864e98ec100b12ba639c805906f21ca433e8e411a05110689891930a1a09d48ea91e915d2268c4ed88bf11c226dc4ea86eb0c921c5461688ab115222b423e847b18da2c8c669914d13b22fbc84289cf0bda2e8434984411ab12ba65748f5523d22b0e6af827515860012574d1e923aa143413a89a1138626ec4e486eb0c921c544548b231f96477c8f5853115862ba27e5c9c9138619244d086eb0e2a22ac636868d04ea2fbc8229085137a27042f691eb0ac62e6c94685c305de3f2a8efc6eb1c32271c193875d23be17b42a88f7295d3272428689c31342097c09a813302522ba45f79045210a1cfc4de89c10bda479c11d928c95d309d44e391eb15d20b7467f51e99c5a357a760c3791d81479e1d683ab056a0bbc1908cfb12b147566af91c385e21422561c01d0b8637b4298813302522b0a8dec4bf13ed46d632089c0a34710cc23b519b84a205d471c5199879e00f28c9c04f144d3e5e302816115a51dee0078f968cb319643bd4fbd8e9a3ef28c0c01d249544ee3879180986313ec61847018e022262832c34920c93b4e3478ed29d2b2e8c74a5109a212126a7dec6e71f7941de690913a9b97372c8ea4d419f423502072d07701c932f63758cbc914323944504cb19f6e32c2703c0611c0d2ade1b68ab6a13f04ac8d147018e02427a6cdc2751b351aae37286aaa00b0dd48024c1d86da3072890c03b22410d0e01d8342a1db1264876519184e6464232ac5470ca9240e12f8902a1c713f4003468b8cfa1a2a769c5831da540fe12f922e96631b9c59842e984da0ba2150c54f05413e3616a90e29b9f154c81f439b87363e326a5c5591b9d32fe3a08cbe8e5b1cec39645338aa6352a20ac4150a65428e13690a29e7f105479f51838e1e460a7dbc20b1f6d3bd612f84e90dce3bd464d4e3985da38e28b3c61b1d6944de2878b529ebf184c7af4bf580de4982027c04f0e7e2fd2602c42d0c6d2fde22c83fc80cb2fdc4f7404f809e014460282b505b20b941779137196a1b5c25b84b50e86025c1eb902b218a471400286491312255c0c08064a2cb31cc57d4ead93923ab44fc404f80a2013c8afc2e50db93fde17288a49f8705dc937475389021d4a6aac1711f85328621a8578809f0144650804e95d335ac4df89c912e6262c4e18beb127a1924574891e9073194c43288a91a01013e02d91cf009e44dc41c89d1095227544c6897513b619242b54839a2be013c89b8d6b1d9a20e423c84bf118624544c889f312f219241ae871711521fac59188ab064e2ffc27984f11fed20e64dd89731316270c1938b450c9220e445484e51aa9457e7ed89bea26f01447ca404f80a244dc02783a322bb001449d89a1099a269a8a5c74315c144de3a190798e561cb494b8b0a9fef1b7c3ae876d0f261eec7fb5003914a0b7c6af4ff798e2098c5ef86cb05fe045c48d818320593e5639c86d69db727dc4f689ef233627e274ec2e505de45ba709ce131d99386680189bc9aab41e426e4cc381fa024a602c0510db92fde4f689bb13f225e44af89f11bde26425fac0510dad20e64e389a113922ffc4c540519072014427d849d09ba126c07e856d14a643b2028c0510b6e01442e18d55180a20e402887310e56) (ReplayFast.packedGroup 6 0x3d56397812d0e012abe3358aae9dc30fa438e4e87898e27526a9c4c713a52f5637286411aa50bae2a8904283133f4c04682eb03120bac51a856d0db921e639c887917aa14845c84bd58e7221e47d38f0100b121e6780873910f214846278f5e90f33b847438d1d1e0238b439c805906f22f543958729003e147411583e90e3a21e47aa4e878e72100c7434ee18ab23c0439c86cf04e63b8402c85211ebf1c9c22e90109dc31ce47808ee10d9e09cc743826d1a3a38b41bc872904563d7c7c580909dc33b0402c85211dc13d7e36b8f55893e3fb4319856c97ab0bbc39c837917aa092c39583ad020a376a747ce8f0d2533fe1bb82d919fd3c0639c85231f553b3633c8fb09d870e0c81e40c58a9e0f9473884b90dba031400f4caf8dc632bc38a459388be118c2c94eb38c862b1230cc1db0c3217926afcb591abd3a962068677158d3a760eb831c9d0734f436c8abd0b29387e3748e1e9c4f190c37485ef0a86387e2e78c131a01386608684dc9bdf0f8c8304de39bc6234a6f2c73f15691a262cb8593046a1a226f1c557009d36ce79e90609b2f3acc4fc4d3d8b2e38842c94d1588ba11642c94cbb8b2a11842cb4cb18992253a63ac5470ba130a60c08649184530761908bb98dc61c645dc8d7c8df71b8c37d4bef935226ac4da89af0f8226ca5eac2ef24712e862a881db1dda17a2567c1550af210b401e49278dc64a022becd9713a113264a3894b0f8225120aac57d041215e2032c99f1af22652027c06502aa1474627804e82ab01940aa804f0a3e146c2868bd515b2132468189271ab2016476d918b1d3a2eb45678ba0924f13240aa8bd50e7e249c5788a9723d647140029279183a32d44b889571bde2622264c06515b20554027851b0a1a2fbc2644c1da30e26a25eac06502aa013c28d850d208a2b642648e9d175a35bc8b744c9914a1d242db82d905ca0bbc8628cb5238a001400f8649230649a44ab89890e3a22ac0c083d709912ef64be8987130a40a44bd4acf86e61af20aac1550a1a35cc5678aa3152a2b648888d591db6340c8c58ba1a2ee447434184e917421bcc507896d133e22747698d3c97434a1c6304683941a25ac4ce8181222d05560328d73152a1bc425a84b705e2470c05383e100b21a0c1b681dd04e60c5c36d86cf073e05440aa4b298e86344a464c8c911d624845344ae3918a239c48c8a6895c310e431c4acf952a019439f904503aa38341b7836d241e1bc2551c2ef17592a561b582d915c6054467a41d58e7e0752126c24d152706440e2422f845e0c7249fc5f712fd24ce055805890731bdc6be8b290bee440238ec3fd07f610bc23b470189c6406c26e46f1896e389c05684e309ba015480d45e78a36147c02c45b1a3ca30fa256c993132e17bc4cc44a98a0229f45998db287e302a45ea4115840e3f02032c44100ca274408a873906e2345439584031eaa1ca44ea8521095227647e58e210d0e2e8441c822b15fa263444e8c6d2366256c1778b2d075a0e9c0dac1050285045603289cd022a26dc8e1893e822b019408a89cf13b627444db84411fc21cfc8229085124e0cec55a89d312ea13fc53e820521be26346f7895b05de427459683af06de3e2208ac44107e201944e68bef13b226dc254844112ea04543478de5036a452c256432386461bda256c9d1131a256c0c082b713a6151c567825d13b61b8c470890d08ca448c42a885b0a26144459188290ec21f948068da9053e17f42ff8c2906c6381c0d541b58b6215447af86131e0215ec02c814722620dbc06f9102822b27344ed8bef13b21b8c4e888e1121a22fc17b89d5022a274c2a385f115fa227444f889718da218c5848de318a244ec10d85130a221df402588110ffa0d9c12e8801153212ac2c7411597de276413990790aa227344ed86e3101e0d5c1b7836d22760164454840d164640342f68f73152901968ea844100ca222c19a82e5022a1ce41b88f79183a0e9c0db90a4822b045403289272299019608a844105ee12b4032873906e21cac0da87290a42388441c84030bce12fc4f7897911ca24544f689f313ee26446548e1912bd179e17b89bf1212237c0dd8973137a270c4e389591952262a201c3710e7207563808ab480cb100c256811508821cfc842833b156a3a9453e820521be075403282ef19620ebc1b78b2d02850756220873f156a421453e820521be12b425f89bf037627040ea89c8895b04542209045095a1ce42f3868b1c3d12b68228403a29a045608a844107e305c444541d58a1e472489141158882045468a81151bca2fbc22081d522960fc44df89bb12e627044ac89c91316472412e9137056e143c4558cdf18e231b4256858e87e3379423c84bf13de25e44fc89f113ee264412e886510aa1c720eac5511ebe184c780805906de1bc208ac441022a075439c8371036a2b8439587290a42388441c83f1131626fc4b989c31382256412e82b723661d2442d87e508050fc67ed844103aa045439c81b506e21ca439585211c4220e457084bf12f21c8476183f090730b6449941d5822a2fbc22081d5107206ec4dd89c11392143c891817b23920dac54941d5a2ee27bc5048a0f140e28340ea8a450be22ef241ccbef022a45dc25f89791186239448a89f313f227c44fb8faf0be2151c23c825d1072337c365901706ca0d8c28a889d09e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48c43e81b9034a42fa19ec49b033229240a884fb234e41cc27288790aae1b3c1388149037216bc1288e39217d06e6889910c834b0bb45e04151a2220544135819910f2361c0d28a13143228040dc83c10702287c19e86e509ca30221c0c87909f6136c7e98381101106e643c81a51426280450c85ef13ea06642428691143e06e450586410ae621d434984690f6e07f20d2c151033206941e6833d20e6126489c433d879a136c208845d19e506960a8826b093641cc19e8385034a21e40cc8a35076e1f7424343b79f3a39321c2c38319f109265248486848f09bc5554151a22205420ffc55302a905460cc8879090a05445098a1913ea28042a185ef0922287c0dc8a0b0c8215cc43a869308d207f427284db080228f4430868d1d2107f6372854315fa302444f8863070e28f20dcc879143e28647618cf30c7e19fc02c80df09ba138c272840115fa2afc51e41a5870a037c0ff4151834a13ec8c5863309f241cc27e84e5033221e40fe83c10372340c0a88235076e092412383818fba22320a8c26f07021b3c395815103ae248a1dbc8790332069427d81fd0c6615b40dc8d0309320f048c584f909fa139411a8249076e1f741ed801d230243bc61684e287b744546fb888916f22c8c2b08afd13f9092602b8053049108d650a8a1b140626148cb899c83733b0c67992330cfe06e20fed0bf0332127c0fe823510f206641db8cf308c2115c89e43b78332091e3438cf2846b06640fe8383048e21f413782350181091e0d284e509fa13e427d805708ee014c681918b0c66091c124c249113a418437e42498d1a2dac3698ad50492158a123c985133a091c15d8b068493056412442479a06462c7f68a0d18b2489a0feccf30cfe07f411cc0df0e0107f67618058834b066426d849b246633ca0ccc8790a3a06641e8848710f208e450981fd13621bb450c81991306097c51884e520e613ec50f918d064e22746da8c6d07a2431c24f8a0b00f2190419182850aa605542dd9161034a25a211cc19907a2147443c848703fa21e412384fb09ca066428e90c70aa6410c2dd82390da622141628de88473469c4448b231f7228546e9823883fb091c26a84f920e606641e8837122062ea40fe82010d9a15fa123ca31033108e64ec8a0d133a25ac44089b28457174c2ea419990f208ac5098a191402150c11c83c1048e45c40cc423999ca066643c822b1426280450c854304720f040cc824789ca13ec50f86e51811066611c83cd078221e41158a011306284c50c85ef0a8614744eb89f511de233486e81991362097c3768247141615847348641172a21245bc848108fe0f6c42e88751b82394c6fd8406848f21e41158a1304720f041e690dd033226c406a89831402286453b86811862287c8c68fb1113a225c1ab868d0fd2324c81f896903923c6a0ccca010a46148406e803d1ff20c8483f8207143e066493e423990f208ac5008983142627d450c8a770a421474242849b09ca41cc27d8a1f1946227444f88970d1a31b46698c9312d213644d883b71fbe1a042d78193048e08e40fe8e39111913667c58a76876f0c9c5008a1913ae23bc4668a0b24fa190424583b70792461c401422b8a4614841158058870f0ecc5658f3e845721e41c3871f229a1c9429185210a3a08ac80e83c1079a3a2426c84e109ca2ff48d391bd11121b4c15a90691119136613686cf0296136419f8ff8a03b33941154bfd84d62ea2115c879070e1a04681822b04621c7c8a6918b0c66148c2908e210e4a147488484e509f211dc80f83c10ada3b8480e91a717f9407e2728d03229a462c8ea888d221a3cd480f918f0da60ad4158849f017a0eb28c7d1a71112463c5bc8b2307ae158c7dc83f7003a46fa8eac4d509f2440a8a6c4fb0e061c1c8a6820b0c6d0e1e2918521070e01628ded18b23a90e1e88484fb1f16469c1c3918b20e613948de83c121da09b40b6828f056a1b4c44491d596f22c8c3799162a37b0e1c672c8790a3a121a1c3c5230a42016488484fb231618cc29084f908ee139428e88791f16469c1c383c10ada1af46818ce517fb2234886801d222a30247f646bd8aae2ff21c3c4e5111a407c1c382d70d79407e8d3918b221a2214889801d07ee0ffc1eb85af1e6a463c80f86d2a31f22244478b2315361bcc9135113a31637d488a8a4122253e2e1c18f8aa30f150c3a98d10a297452c506513d87ea0fdc00e85c4a21344f4884517190f214748b8513da27a148429191869fab0e741d08fd4a27b00ec89e5187a10e3fe28a6c3cd0d21452e504897d135646a44fd513b89b6137420580db1b5e488274dc1791d35440633d840d158d43d62bd883302b203dc14250df8ea620a285ec75d193617b427285e309ba102c910509d8ef220ba83cc7351c3541861908ff8a0530dc439d872a82df154c0b7857aa0372ccc01e870b040e15ea491c26f1a4e248a248c73509210a4e04682929ff309cc02c81dd231e0c5a7f6ca03130a312c4b54f238eba25ea2e9c6bf0ba5345633a87fb0aaa41cc7918fdb16152b3e2a78d15101215e485e8ace9eab01547aa4fe18ae215b27edc37920793f2e5008a1f12d226c44cd90f513053f0691b89a69f63372c50f4faf865e20ca7c5d07309f213540e991029ef3155c68a4cf7827e33da7b9ca13140217dc50f4f5f9096104438080392075) (q (ReplayFast.packedGroup 6 0x118623084b48a47148c88c81b88a47062c12481b900b202447888ce0870b04c40968385160508e60c582490472016211ec74d047a3ef2290c73b24b514760c081b089b3051471c44d5931a0aec4ba449193320aec4c043ed81b20c121c1c66b1a090de606e8b32861b0654865423f8bea08fc34a424981220c340c58491049227d44eb8383143e323c50c83790e5e19f4509903d141602444e28fe3113a31b42a3863f1a150e0e0c58379156509260c582490706015c0c581b91ebe12da1c1c09107060fb43398db687db0e0c0298057031602445138d770e563884118892307da062c1c180910d1613545138d770c7e3b0c265915b131606ec59e895887db13540c583ed01223b0c3458491041e26ec4618915139a1c844fb89f3132227c455d8547167a257c26c887b12f20aec3698889111e2c8c6698afd08321b7c91584f110fd13664fb89ed0ae621546848c9889ab062c0488ec323b10fb60c583ec8923024466a43f3959205d401e43ed87062aca0c5c5210a46062c02c43b78c3646948b3418b8122062c186c04f0e723e9a082c3a7075a421c84b820b020a0d520dcc091144d062e048917c823f35141ee40a193e227b44bc8c9312bd024604880a10cca21e411a811f09fa41cc6d7873b01c1047e0508a51031606e4048866522760162070c2550d6903261d580c9074d02860dc8879012208d439980a107a20f3439d830d023e136c27184fd01c247f4395411f8e7648cc404847317ce1acc12a863a814306e443c8091046a0edc39d80a10ce2126c27e84f91f562a2a050c0910e76028408f84fd20e613e412a8be715150e161c284e2876f06e4186d0290121093600e81c0846b169c6b441fd8c6a43a20dcca7703170244339873b1f49044e16d801d049902fe47e8b2b11f102460898d6f0226062c04891010821024643c80bf07a2062c0dc83cd0782044c11a83f31c2601442ac8f3b076e00dc26a81fd0122223425a879d0d9e12741eb83ed0c7e053c2728491061a37da0fec113017e0fcc79d82351c26062c0dc88791e2207f226aca191402287c30085d48923059c1edc25103810ede92f929883fb01441e883cd0782438c770803d003a0f6c6fb8889111e2de45918a9b2296124431f83b700f2127427281fd0a82474c2b2815f238246fc4498966876f37dc4448b7d1a1a13541db897a89ab37dc4478a9b11122de46fa8d0d0a82474c2b287af23820c9c8df44918ab2244c2f68fe712f626a485e8a0287e7062c089824900b108d60c584908373044c68a87fb0aaa19d452890331d060fac63d418b822608d40dc8879022602fc1e083d109aa13642e985230a4214741e690e3093a00f403c818b1dc200742ac80591e760f6c9218df71bea17b44448b791646452c7f3897b1352240c501418b817e0f34871803d10f2044c1e083d109aa13642e985230a4214742b683f30b8a17b41048205031617564c189b11402287c5058d811fcd062e8868f3500b2062c7f381bd150a0ad45ee45d38a4245a226cc8790a3a223427d81130a4614848718a530e061c7c91444d58a46148433a8c7b14ee0fac35e40bf817e35bc08944878c0215047f286f2887f280c5cf8a0c817f02fc85f430d9112223c5918a9b2296161c2a081fd93fe26a44498a02817f07f424d81131a2a13e4186841108ee02fa208c055081a40421edcfcb14310ede4d48a03064e4612186c113220245a2124c67d206d02fe028849f07ea0ffc05f84b707d107f60fe849a846b21e428e888c83fb044c0dcca770cfa156418641998b7642420a8c22d206a24da089c1b902a206640899235082208d2089c1fd10f205440dc8113033208d4785901101c20e1425a8486846b1c9c3978395072234ca0fec8790372066412441b982a221e40fe83c107a206e45098a191402150c2f783b71dae46320dcc1fd07a20f040a88199076e0f6c27281b91a0608d443e84119e1648cc8084235a34e46f444486d3231608d456a8ed71f7106e61ed84fd03fa0f340a88199037221f433f8a8b1ebe47f456641b98332292443c83b703fa0f6c83984fd09ca0f44319856d02a2469c1e681b9082219fc54591fd0e56155c367818f23e20fb42cb441190f207f41e883db09ca0edc0a891a7033229240dc8f550e5e3e4439343db82a20edc8d381fd07a2462c1e0819910f2136c2009233101221f43ee823507b641dc8d08fc1110a131419389a287b7066426d81fd10120edc1e886330ada3de21dbc1fd02a207fe8768e8083fb06640fe849b20e6054419e805103fd0e060ba81be867b16842a7815483fb054443c84850936139427d918b234e0cf45098a191402260c50f89b1231a0c9c44f88630702282c3208dc117aa10fc0fe438190f20cf450089831426286424d84fb02a2463444e868d192625a444f88630a86469c8c581990b063f6c1c0887d121618fc33f85cf00b210041c4884b1f050e0643c833d033229244eb8a011306284c50c849b09f605448c6889d0d1a324c4b485af112e227c66985431362287c4fa918b20e607944cd8d11090211fc1c080d509c60e1479e83f4870326c450c892911de23346e5835706b20d6c397874f0c7e1f243be824108d21a6219ec49b02a2066419e805107023cf426b83f5070b1164380438182a2066442584e310f20cf424d84fb234e13948088f0b0f3a) (ReplayFast.packedGroup 6 0x1b726fdc3d1108d21e64f58845009d18167cb860510f137a66f489b885e70bcc5354def9a621c126f4ce6d13b9377684383189b9f144c84e4dcba1420eb26e3c103028529e60f18a789b7f19741af871683330f440cc4db789722cb425a4db3a18e33826c0c57b0af205e41e9803c9aef2544321894899c3338490f4d698a9e168469ec5931a7935463798a229a6b3e844624d2f914e1bd268ac67900b106de0db83ae9a1737cc38a4d098c862862517c2e11bc2425c5174d058aaa198c75e8e6699f3198c2aa86170d6e109c2f14cf3832a16a46724b4da3162d32675c96f12a637d4674c1811785201e59a840d0a36136c08086770aaa201c4218dbf14a618f2672c5551a5d335650f8caf144132ee04889e4994302444f341fb83f60962647c2d11c9d32068398fd2946f341c54e8ba892670c344998195146e2af40988cea98f7029c56f4c65802a005c63c88da98b31c54111871898af16b40014b4785da2d1a629c5bb174d2f1e2a8861b0e0615e421a8bc6988b46d44e14c3185ca2c42065c73f019530b64ee84bf13710d0624d849d086e1a12065c3410e0e032c604c4fb1bc5032e1a087050e0e09ac7c382011a52051c0654bfd87ca16ac5248be79bda1c725ecc26b06821c143838b3302e2481a5eaca0f012227825ccc7391d823b947d68b9897830d4438241f9850609fc07a81f91e892ea615f818118d5112e5d9865b089616325d2c6c704c21d3c632877d0cba162252dcb1d0009027e4438a5903020afc4478a9b0b121b1c151829f023a15242c68b37013a027c69a874714b63a5a158c37705612e660488e14972b00dc0ed905e909b1d044264acb9596127a5aac9c909d2288a596c4b3026634f2566cadf1d7a029c3374933832a168c2a78cbb061a09c45668dcf1265141e21a8291240e12642834b07922202444984b038a1e2b864cf8ad38122263a565c43509392afe7428c44951702445454abb98a62672559c09113b92abe2d28ae6955b37744ce4a939b8e288a545c9df13d217dc4f14a778e7e2a5a52bd07f196d294637489e2946b09cc74e4a2fa47a00f2491c1790079244e0af86011d09224e12e884910a229643b087db18f206bc05a828291030ec41ee487d8d1a320243ccad30d2a07bc0d191ec909740044fc47d3879a128a3cec1330a551c068cd91988d7b153c5cc8a3706ea2af2298c03d16663542174c01d05da063c87040cf85da007426c81c4816302c4176801d034a04fc380853101622f4c05881a5027e00740678baf165a3f5417440cf8162007417680cf011a289a298c5310162007417680cf011a1af46f685bb0b8216bc2e180330f3a1494513479d93d61cce4f489e113be1f044f246bd8162069409f801d05da1c02298c0b1003a0bb4067808d0e661af2295c52b012214c2058d0d30e661af4058473d8e0a10e4283471f87c21c7a399c2ed011210be0a08dba816302c405382ed003a10bc39947379432282c5318a128e6709b40b490bb00b20f841fb8471212e0a2a380c05902d242ea217c0b121a610bc2dd83eb0b861c0405385c105da00740b490bb00b21c7c6ac919f0e47132c76d471f8a4a12d2058c0b104d21c7c046849f20e210d47e940b18e3e1c8c09f80b080670244019471f8fa610ba35ec16904da0d2c87f442f8e020bb400e842f00aa029c09f8d550e4639ca217c2ed003a1c7c217873300b20f8435e4733849605a471c471f85da0074046871e8e4b092c549471f82d235545ec80590d7a0f84738470185da00742d790d48327064c12581c487f30f8c23883f88ddb3aec4f4405380ae014c12581c50db20e92217c2ed003a36ec1fe83fb028210bc36bd097219e00f22bec57d13b51af60588169031a070a35ac2c704c22d52345cb79188e2c8c2a18ca3184e3dd47d7468986961cfc382467f85de29ac027463b9bc627aa2ebc04f1349175604889a4829f053c3668cbb0b2a19e42ed80f100b1174e4d889031305118604884608b233cfc0e785d68a4709ac556448796f644ca230c51b07ca1a22208c09122650e260bc857a870b1f0c0e7424990ea1a7211cc175159106e63038f42831711b412087cf10450246048818b0372013c62b818b037202440278aaf0472378c124859f159e136c271900f012206e402782390492167c567854f0316136c271873d15c2036c650803c849306e478082488197481c0654249870a06e4048804f0492062c5c88058870b08e40dc8091009e09240c5873700b23c547bf8dee8473062c0dc87310e560e1409682390122013c52b867519d247f46d984e2870b02440dc804f03161cc45c8824900b108e604881b9009e062c52b87310b221b5a0dcc1b903160e1411c8411096a148c4fa8091138a118450f84e9047226c437381b90492062c02c848701560e245d28983064e097c788894d01020c8c13882b50559121e124852300b2266c2ea8c8f0ba60f5c29189f5012227142308a1f09d208e44d886e703721e7431f84868bab148c11c89b104c6092402c838513ea02444e28461143e13a437381b903163c442a8894d0a5a260c19382b901020c8a243ca191416121c5004385831606e425a81b907c206e40c584b50372062c1248059070a35dc2e98c8f0d0d174e1f281b888c328bc11cc249031608e42e98e10847306e40c58cf308c208e22e9c67b19e5))) (q (q (ReplayFast.packedGroup 6 0x1106048861b04b23bb459a90e3009e11044e28a1f144226c450589f51de6260c32484e9064e1bec5ff82ed06ae38144cd4b358c3e2cd460ed07314612cd6048861b04b217b402789c5143e28844d88a0b13ea3bcc4c1894d0c9213a404083270df62ffc2e9835713360ad441f48219a7635ac4d947219d8224da12cc2591cf2378a12cc0911c32143430e85ed1d0639e412c89f51442271480686e3112e2c240488a210e320d5c139880e84b339e474180910c36184c3a28cd91c32143430f8eed0c3a17b42a882590e4220845dc90e6904303744108135064209cc1178059166a289a390ceed01ba0d5c3908821864232da390c5510c261874776861f19b23864286861b01221d147418e7904b217b4390889d16d6208475f47218dea35f437e8b550e4120862a886130c3a3bb430f8cd91c32143430d80910e8a3a0c73c82590da60aec410905684b3037404885ed13921b8c60e8f0306ae3c546be889716121c5431f85eb03c226ec1ab84d1127a421c0dd814104b20eaa78ac0dd06420c6c0f081bb09c2096408383aa9e0702444e486e30e3222ac5b58821037637da780c80d21622b1a60ec5ed0bbe09cc18f831d06ae307273cceed01ba187c73c4e838c363bb406e861f13ee287c26589c71cf341cc27085df04e60c748798b3a9c333bb406e8e1914f1243e02c8677121d32ee21c83a9074e041c102803c978b32ec8944229845242925a1c08d19892a965ac82f113ca024402788a521c6062473c8aa513322ebc588916f16860dac1379129055633d40bd8559224d2a964f28b59009e0bc445289ff031226045048aa5178a36e612e8541056e36e2552c9e516b2013c0c4898104ba02448718aa51cf32874375904f181226bc5298898954b0bc45ac89e5114a27fc0488a1d141202cc49288ed154a2f165278966954b22a442a87df0f66060415b8bc51f9e112c7a48aa4835706043d987df10aa22a40d58f491f9e112c7034bc583020adc5e24b4385e22c440548b4322dd36de65d8a1c8cbf022c2514047808a011c32f4bab975609fa64ac1351d051a16839849b093a43741e6868497ef27bc73c89f8971f2d4c64a8c3e965f131c6584b039012114400e8bf689872644581898c88c336dc5c741ff8986276a062c0c508c213fc53e90850e7e2c541028ed705ca031439f81ff009e2cbc0488de322b93b5e1d783a7024e3e22230ced7018b07fc02780911bc63fd45279067190a07fc02785ab149203142304ed783fe013c0488de30e7e2cbc3d8915c83ff3b5c0ff86909daf13ec6f24c099dae02448bb91ab18123792772c97f0dd2261a76bced71dc337244f44ed79c9a100c764ca5113d53b0e1778a6a996332c44a84ec1800624ea292c52520613aee33d92049d3b27b44f885ef13e53a5e39c8af09d23000c4d34e73831e2b926b3cd6705592fae5f589c89ce33b244bd4e6d936a097c4c34e4da126278a710c9e30ca627826dbc5ab07ca29242318db69bff1ce464e481b839e1f0c40d841496172c2c3954df9833624ba6f7c5b32261379e4ae895f012237d44a9800512ae0dac15a82c7126a09bc7278de69a2f25942fb89608a0f1b8439443b78c36154478b83b70a0d32f63218cbc9a1f0af40c08c22972b1c245ca845d1f251cf639e870698ff0d4c6f746678e7e0d2c70486671b5531be502809113bd31367728f031a1e01625f3c97512ee143c0488986976f31bc63b4b1997ce12d253ac5b718fe0f9405b84570e3929be2dc8c4c94bf013c4f4408981120b4414645078a0e1c2a352c6a513912256661828c909f1cac3948f0b0dc3118c29546a5812226e2351c92305151a7e1d483af04520962333c10b05ca3492325c1950b5234fc2ab8e5a8bbb3e4c22e85e48787192c6fc8692871b1d2c1e18a6686eb184c30b8daf0c2a17b431f86690bba199c331869f0d421a9435185db0cca01640968127071a0dd43708a231406283444a8985133a2834501812706ae0dbc1d79183056a29bc4b5884f05de287a427c357140628344ce8985056a29bc4b582ed129e29d460d8099109e23c449680e71fce297c1e08847138d29d65068a030fbe1f8c5bc8a9b1fce10fc1e083d707e929be12e8c91176e2a0244ac541133a288c44989b3163225ac63b8a9b075e0b943f18ba9143d224e135831c8dc3199433186150c26176c334866700b2185c1c68375024e1a94350863f0bda0d5c3708a05141e267c2a083af056a224c4da8263112a2c6468b896c912b26d44cf8a0f140a0d5c4c38dff12da0bbc6b58e210eb9224e334866714dd1b8633286630c2a36bc30985db0cd2199c02c8617071a0dd472681270d4a1a8431f85ed06ae0dbc1d78e6d1a1a224c37085ed1e460ad431f85ed14ea22541779250912b18fc2f688950bda1d744a948958a8222548e9832719f5225642a885b16fa1f94540889491270ad44d4898912e229d44d882ef05e2404c4ab893b192206044494e6d8dc618fc2f683572502049c09684e5021e45cc04786ec9c9b049c35286a10c7e0d5c1b783af056a1b8472682e5141629d65b38a749c9b26ac2f692628dc3225c5848a74871b1a8434f863f0bda3edc8b983751c9a0e343704e4da0a60c841ab909713d21bd4710c89d112e2dac584871723c51dbe33b876e9c2b17942f5842d081d384e16a8b4286fb0df47b04e1185e2) (ReplayFast.packedGroup 6 0x2f265fc8c69022637b4545c12900b10a6e545911b0dde2a4c2848d6318f6340c5e48e5b1112223c4438b2315362c246c488f71e2a27f448c85ff16a630cc7be8c3f0a26087c7238759104a204c5c284ab053620a278ac5090dde2a2c5498d63223623dc5918d8b1cf231ec5e484d1099633942c290d3127e36a478a8da11b463c5c7b78aac9ac7358c63dcd210dde31ec6768f7298f7142469084d1098a3c8c6728e7918f619ba791cd21098a3ed473c4f17935a17dc4d44e5b8c1617f44fe4df988be116426d4d8b898a14226b1c9fb0bee281a545c6ef151531ce6398b44955f02440278aaf1bc619fc68bc0050169337625c84b5014e155c69e45099e4627b21c7c5ff0bee2b8a187c2b50a12345c6c58e5b1ee60afc5568269061e0e3c0cd82aa871f17b48c58d8b061e358c2848d171cb63dcc15f8aad04d22b0433790ad193a142468b8e5b1ee60afc5568d8b1ac609a415a83911dd2289c2848d631b16345c72d8f73057e2ab46fc830f9b16142468b8e5b1ee60afc55682691ac60ad48c585ed1e2e323c497814519ba24bc64781451c8a02a4134830f071e0a2a187c30f17a53c8e2fb89f09e2f142473c82b51ac614246c58e5b1ee6345c15f8aad04d21304262858516863ba40468321212e05141e682ab09460d5c1bb84e515262fdc37d4f158bee18344908ec1140d39e64e985f7139d396e6b191c32315362e284918b1a2e24fc1628f730e862efa2c2c9c10bee26f2284c2b5231625ac2c28985058a14247b9458592d6358c8c58585155a0afc7b98743176916166b182b5231609a42c28f731b16396c1c88ee92339396e647910a9b17462c6b185851ee6362c722910a85f709a417d4e45a15a323a6c5ca8b2316358c2f68e451b1624bc5e9817b0a1a118c64e91169c8b358c0548d8ba31616148858f729ac7362c68b8ce505923dcc8c58d6323722ab249fc93f12f5362e6b18aad231625ac4a782c3059226147b98743170d358e6b1896b057a253a6b1cd17057a33964a485f7128932762d384730d6519ae39d866b19392ece5d9865b1eb52d2e72d82aa965316bc0194b198b4600ca587c2bb14eb09747a4493b829a3392233c3e516323b0c00f40b5969602d449d441b914a29d4177801e816b269c05a84cd134102d673c80b5239e2b6423380b51696007c2cf83d107f60ffc1f185d4816b119c05a8ced135d02d62338ec313522ca44ab91c11ac626246868b4b12762ca44b882c31366180478a8b0f08ce22ec48288dd0de62eac44e832d065e1a346da85690ac60a0c29f807b016a3bec0bd876d0836305c31f90069ac7119c16c884496972d642334b2988ce3fd45948fbb08ce2d2c55789ae969724ec4d384670d1e2d2a594c84508cd04c609880ae961f2c3c4d78ced08cd2c3e78b8d6312ae1a3c59489a109ca119c4228a31093a126c15a82d905ca26a47ff8079078225c468691c1161e3a326b1cec308cd2d2e5fe8f22965312144d39273134a119c062855515521c762d584608baf14545a544678bae391477384668bab468c2a98ba688cf26ac6c58b29135e39142ea89b50c923d0c00f8e4107a216dc38e873f07fe26b47e489b308ce17c46b14f438e923912594cb291c89362e1778d8b1c8b17547224f359ffa12d2722cad91356391478b4f23898e268a78bc9b31cf330a44d24e4d9cf2393278ac9b3104202444534f038dd6269c6f991830dd61c3c78191aa9e2313ec8a94f0389f613449118e811276102c0458a5322a53bae00f8bfc9d9b0ddc16a83a69d83388c92b4e838d7a3fc273cc09123553866130807d0505157e2af838d0ac136fe08d812123991fbe3ae87ef1e5d181601686049073451441c4d3b8d8e3baa1e1c5410785212e4258a2099b31bac6df43f184e20fc2044c26901110df6137837c991f09a46474c678cea319a614d045018930760b585bb037d2fce30d808113d128ee00e8a3a8f0f473c3c34b5592ee000c4d2490f954a252a485c08113d5240e4ae8c2913c11e1e3c38ff7000a02046b989a48f0f16dc7ca472192ee240c4d2471d8b6e0baa05acc710f6a0af40d780b50545110632489e084530ebc11483a88103020421dc5510a59053e5aa89f8810310ec2a884410102187c839859f029e1b3a21dc25901221c744d3843b00091c760408eed21c6024412c843b238a1c842688ef28877187c04090730882096430e861b0aa23e8c0a7816b031e055c2ef922281031c7421d921f0bda186c0488259087611043c3890b220a243c4da89c912a225b44c382c30102240a487d1eb099a1c82485cec308811e1e4d3897913ee250c4dd808112060ad45f9443b8e3a110412c843b0df32d640488ef288771c74220861b0c3e18747d1878708761be450f443b812210ec33f8a20887717b430d82590122208421d88971612187430f8fa30342160c2a88a4f1362307461d899b12163b34802890e983b0244286926d1e223b344874787949e260a38ec25923c21b44670861d0c3e186c22086d1012200147d18613144e007405b83e50cee1c72220c0910c36184c12c861f1dda18742208c1d24361b4467091d9226646743688745104217b43c3835719b20bb48d747878c921c5c94088a924e62c8c3ae87871f8133662f68141020a0ea411d83211df11106048861304b2110450e8a19135e260459ad1cf0005)) (q (ReplayFast.packedGroup 6 0x1724543804f03fe41cc040817520052a1e04886298dde05522e4c0910dde0e6c0aa423981220bcc2e480910736013c83984fd04710bce0488a871516288417989510c522bd2545c3a3073518a6543859d0a9e41cc27e8ac902ea18a2543c09105e62a1c27d8bfd02a92a1e0488ead05e70244179839b14422a1c4fc8f6702a92a1e179862981220e6c3eb85c9944227e42e490730c5205ba179c54f0122168c54384fb20e613f4179817515920552543c09116b244d2485c5a304e23a0a403c5b9006512a604884fb13f22724254854f009e45d2254cfe1012213ec4e489f909520e6c8ba47d78b3a00ca37ec0df150d15162d48032867b0fdc1ff83e5006502b65248adf026602b210bc269229d055651089f90b9205545108c8d13f105562428a1d02aa0cf44438a59111e2a6c669888916fa2c8c5bc8a230c0228844fc893111a2261c1c08e67042e25b47468c4b058a1afc2a287d71e8e35821c0c32f09de1bf210bc1a11446180459189870eba26d44f58b79144224c446884d112a20bb47b6899f04ba0e044039177142e1bcc6d48feb09da14e410b48078ab6242c5078555100e29242d78b2c921728845a7854102b2422a1c0c6011646261c3ae89b516f228844988adf141e2d3c7cb85411fce05643bd908b22350cf651089f90da6132c2688e6713922544869898723c60b145fc80a9147225b41f0801d18c624ac5454155944628140aa91c7226a15444854155944227e42e489eb140a354c61a833d02aa13e424d433d986a28745118a21151a2f1c5d381a90b02227444f853f198e283c6368b6b19a6126c36985890d2a41cc0d3817512d9055661a8a231442287404091770c721bcc546833d02aa081444e889f141e362c29f8c6d16d6334c36985890d2a0ad40bd81a7070225b26a9ca05186a139424d814e9a4303c429584da960b2c1434e4cc78a9e15446c54c35944227e41e885c8978f1bcc4f5911b151a15440408578951b1684019490b8bda06a45d3803313d521e62a88081200506760ce927705591cce2ac840e897b0b5449582ad0bce42b46fc84bc854b182c6b182a48ccf0e6c31d915f0b56013c399834b0e7e199c42bcc7f0e7918ee7fb8d210e9237a2202c5510809177657e89d2880b15ec0a385790bba17a21cdcad90c7616dc0ff839b0e7e2f1a1cdc63b0b6e2b640ff855110ae15ec0ac8579079e1c744b68a23029e21e44c38147073625441618405016a378c207439b8e3a0e6c4f548798c762b6421d81fe90af18ec56c890b03fd18ee31d8ad903fe215c8478a2290af21e44c38ad903fe287442b8a0f12da28140af8601169e2a1444f875d1e7644aa31dc8790c75215e2d58e1110ad18ee31d91c490af2b644a8885703fe28744b68879130e0b0c5028a23110602d44228e1d072a0e7469c487995b235bc0ff47d1811a1f4242bcc2913d51be66dc8854825b04b4071440f8bca17a422e840e88370dfc18b439b8da2013c6f18ff51d861be20ffc1ff154625b20ffc1ff130e285c50e839b113a31b43468c93140a1c7450e8ee70e92267c76c91b30836283a38ec74917f907fe1cd889f10c6334c44e868d142e28745ea8c0903fe28142f78cc71c8e288c6de82e513f21a4c2348879090a0e1a0ffcc3517fa16dc551896d073622746368a17143a07fc50791b3053a267a0ffc9c9186a25442a7871d03fd0e6e54689c90736215c5fec8a505de007c2ea4857942e28745468e47144617c44fc89c9126223445ea8c09140a328c4f584e509de13b4551896d09360f046c7884916f2217443a8a3d158a38ec91584010eea1f0c42b82f724450e6e3a48a8d1392285c7238a23140a18cc65189eb09ca050e24d856d1c21049e39f82e506960e9c1d781270736050a546c9eb13f2285c50e8fe315192f565ea8ec317aa2ff46a98091108a0b948a191c49aa72f545fe89eb0e7238722c2cbfd0b0a2a3604880c5144516165fe858513d62a344f44bd59aa62ff46c5809113c2354c5fe8d8b01222f526a9cdb717fb1c3c5fe890f1b2e3a1c2c2839917fa2a942334bfd8b0a384432189f10e1e35dc32183991cfe007c5fe8d529cff16145b94e7993ca190c4f14e5b9a523edc1028ed69c8f03144f54d8b9da6283a5eac64113c516162d583991b6e16ac1cc8bd50b0a285a5eac5ab073219045ea4d63947e3182692d063141934564c889f91b2e292a5fac5550a592a26544822f09ba138422d80589513037c5444b3b8dd2190c66347d7865a1f5c73f47d18fa205e459d8d248fa309b414742178d261a740f7821710fd19365fa80868bab0f442db83ff07f6114c2ea4577901a37ac75280df1a290d4e1a983519a520d446b143538c9a2ccc0478353094215dc86d464d9b161f442a9864c9b1712843e8c3d30fa1358e694817921b634a424c85329abb2b7c0538d69096934860028de301692a7654e8a8099cb286c7598a1498f715544694937a15e24dc15e896e98d3357405a4b8f8aaa33d25c5d1b918120a6c4c989970e862e2c4ca899118d22b844548855171e44dc4c64c698a861ede5bc8b230ac21bcc1e087b6979322a489b4aada1921f7484a42218b1608842c3493f85a23ba214dc6ef05363dcc56c8d208b0b02444f14509803a2f2214dcd8b1cf21bbc2848d2105361b4c265830f09a216142e08ce521a6007449f82bb155a) (ReplayFast.packedGroup 6 0xc9c37b842500de07dc00785c916fa097c1638d9f09a220ca07bcb2302761d7437383270dee1094037800f02b20bcc2e4825f129a279c4fa80f71b5237144b4855d04ae20a40f6899b037f0b540df41ed80de003c591875d0dce0c9c37b842503ee17243ab879902761fac13a82f717be01dc06c81171b7e16b207bc7d70a8a0c44500406f96fa097c1938285001a03bc2e487eb16461b9c3ae86f7084a03dc153855b060201bc3ab860f0f3220a42e5883880df2df412f8327050a2c8c37386f709262df412f8327050a1b9c3f58b230eba07b4182806f19ce046437b80f7199a08f41638e3c847b04ec4e2823d16461d742f682a7027617fc50983978aa243a2180cb7d04be0c9c1428b230dce1bdc07b84e50eba01e4666813b0b921fac2468071072e07b46738305023203643cb878906010e5e038848d01ee13942128079001a1d5c3c58301810e0b1c51942a796fa097c193828516461b9c37b80f70eba10942f6823d001a333409d85c90fd60a6c2e382a7091a01c41808087058e280441e87750f8649843ab879901b2279c088830286032c8c37383270dee1d7421282f30b921fac12f87850f161e4c3ab883d03da339c502830506c20362153cb7d04be0c9c1428b230dce1bdc07b875d084a0034666813b0b9220a415382c700f623bc5008efb072d0a9e373825f10522c8c3ae829b0b8e2df419382850dee03dc212823d001a333407782f3027617243f58275054e28044738a050c1e0b1456a81ed19ce379c679830513f601bc2a487510eaa1e643e183ec854f2c8c37383270dee03dc3ae8425001a17243f5825f107a1d5c3ba87990f161f0c3268a4724c108f6077832716fa097c1428b230dce1bbc37b84e500f2127415340ef85e609d46bd823d12362c8c3ae86010dce0c9c37b86df1b321fac077423d85ee09d4591813b05e61d742f686010dce0c9c37b84e5047a12145be825f13ce28047798b19100e28ca11ecb230b9204ec3df88cd05e6271411e87bb0f261b9c20c8a21064e1bdc3ae87eb16fa097c6cd87a5050a123403e8a4710520fb418047bf96460bcc3ae86010dce1b7c1938d990dee1fac48d8a8b1392366c077c7a501de24dc7ae87be8f4b003c591875d0c021b9c19386f7084a1b7c2e487750f4a0592545c91b001e2c8c3ae86010dce0c9c37b84250dbe36642e487eb16fa097c20c823d0eea1e4c3dd87a5126e291c14082c502c9291e59186e708320c9c37b875d0fd6097c246807d1052036408c8a4692372c8c373832705e61bdc3ae84250dbe36642e487eb16fa097c13a8ccd050a0ad416282c7001a03dc6f387570eea1dc43cc878b0f861934246807d1052291c1ab83ed11e646ec1388d3f1eee283a1f6c35f06c2246c1f64a479e5e2cc4564891a927707a479749378dce0c9c12f8301207e086c0f4490f8a82273a3f6c8ef119a291a1cdc5b51d550bce048813b13ce277417982b505760b1c4c7894106ee381426289ca85e7024459186e7064e1bdc5be825f0fda0a0209dc13b07362c8c3ae82f31a3a2f922aec1f72152157209dc2f3027627aa179c13b05e5164e2c98c948cf71ca467f867b0f391fb637787ed0dd90e6e5be832704be04ec8e7839b0ec60ad4140807901222c8c37386ef0dee139424e86ec90730bfc18281191d3d16e613a893712aa0ae449a413b951604ea2d6c2b902e7459461d413b8b921fac5be8b230dce0c9c3ae86f7084a04ec2ad91a9107a309c8d089f3121e232c27787750eae3cec3e1879913322f7c1ae82b91e5e2b7470b8af482772c8c37383270dee1d7421285ed027612142e48b7d04be05cc46189ed13e6366436f800313e216e42a890f482e716b459a8b230dce0c9c38786f709de17243f589fb118a27fc82c8d990dbe20bc00187930f762ebc19382f7132605cc5ef835d1156045c7978c71205a060c0e845ad98ae2dcc001413b96fa2c8c193825f04ea2ff402785ad02763d8c4f6854f0eba17b48018159050a1d24550413b964646a449d855b17fa013c19386ef0276155441c493b8dde0a9c64d413b84be0c9c5be8bfd009e16b459191a90276156c19386ef0eba20e42f68663127516b65fe804f0e1e2c8c19386ef0eba17b42d6855b235220e44e185550cc6169449dc93b0bc916b6591875d0bda013c13a82f7137a167c2a7857b02d647aa09dc5a50b5a243c09d896697fb2c8c37786ed19352f1e7c9849a95eb07a4564c04501b12a1e0b2855d0c0223b486f89d491f72e5c48a45c98b9224a45be88fb0e862a1c56e83a311f2057c689891891f72c8c4928ac9120224942e4892916fa2c8c193875d1b3217b430089211232154447d8add02b2400c48848fb856e0ae447c88fb11e92b26193875d1b3218044908c8912312a1e543893115170e8c0014a879c5a0e8c47a82c311f117265be832704be172403c82810576240401280210082010c011803f150e2b8c1428159056a307c47c86d116461d74300892504ae24442a281bf831a06fa2e4c5c912122c8c73a4a878da217244848b7d16461b9c193825f05ee2444583875d0dee17b4272800316321274403c079050a056480185810aa243b22e4cb23193613a448a455d8aba0592254c09111c50bce048823995460e6a0ffc09105e608e40ff8a2314fa12a42994239812200cc403839a83ff154c11c809105e6)))) (q (q (ReplayFast.packedGroup 6 0x10c0128041004200fc03388c919da24945ea83890b3e0dbc230890c86df018457587390e7e24c449689150be230921adc26d03590d660d6835906de24a21acc2c5057e23f41348900835b008c02180250082008401f806711920184031835902b2317c5718543035a24942f7856304932de412441ad835a24b45e58910835b008c012803f0082010c0108c5f15c60dd4494835902b2019c464806100ba3fac424885116121d8475381ad056a0afc0bd890105560d6c1ab837712623d5c2cc892486eb019c0118025007e0104021802118be2b8c1ac815906ea008c02180250082008401f88c900c2018c75387b30f6a2de443b8feb125a32144928bd50bde1a5a1bac023008600940208021007e019c4648c5f15c60d640ac806100c62eec2d2892517aa17bc34b88770d1a3fac1ba892c87372eec753435b80c2017475381ad056a0afc0bd8901215a0aaa1acc023008600940208021007e019c464835911fa0d6c494839b125a10941f68918884b0b140af88b917263a9a1f6c023008600940208021007e019c464835b12520d6447e82c5073624b41f689251d160d6c494835911fa0b145ee85ed0a9e008c02180250082008401f806711920d6c494835911fa0b141cd892d07da2494030805d166e06c40bd85990da622242e489051646008c02180250082008401f88c90dca1bd419089110dfa46421f6c06100c617c406c439b86b624a41ac88fd058a0e3c4928023008600940208021007e019c4648c5f07110e3e1628023008600940208021007e3cdc571815f06010e260218041007e0094010802315c62cac5c98c9286b70d6c496806706eb0314488435b80ce0d6447e8023008600940208021007e23241ad8ced00ce008c02180250082008401f88c900c2018c4928bd50d3221dc3468c9318be24621b7c2b510890d6e0218041007e009401085ed071e153c3cd4359862a24a40dfc2e51089019e0df806722be24a418ac9150996134448490d311e90c46745815906010c26030806306021b4c0ac888f0af6334c3dc43058e1e2c1a06ccb050da5019e47e8067125a15540d0891101220364469800312090c063698aff1d4d019e03381f783ee24a2033c55500ce0afc162890119fa23f211ec42b0bd1019e11e8925037e1554030805d0da6223c6698b371746019c0d8423d837e1d042aa86630c2a178c3598427162a21320fbcc29122106fe0df81f703ff245416482c511ea23f426590d3121106fe0df81f78b5624a20dfc6d3111e2cdc2d081a117ea02fa09ec5552156166a09ccfbf048103c651191b7087d03662ac81bf136a14b44c38045111208e4510813901b208f444d81bf136a14b44c38045111203c411c813d13b6478c13890ad20dd04f6252813b8472399a09ccf690da503c6377823902aa25b406c823d037e26d411c8a2101e6261c09c813b027a102c078413d807a023c09e830281e303c4181413d807a425c06d813d021d04e611c8a21037e26d44b680f3130e08f412a813883db15441c440f3808a03ca09cc03b212e320a06cc1f701b208e468240d9827641cc0f284f903fe281411c80d903ee139411e81bf136a283c019813912da00140f6899f02da45420f6c23914422344479893104c60afc0c091dd03da32948758bc306b20d6c305832b089a29a209cc2550602425c09c430181b208e45108987064e32948dd82c712a2142473342f38aaa3bf2153c23902a908f611c86ef047a055411c8a211b5e13f4899423d810228142f681bf136a036411c8a2103ee36bc11e89871cda01143ae8889113a225c369868d1a0a0b1c50789510a823f9c40083c10912197c4e4423d83ee08f411c8411144108f63548dae83ef08e431441bf84e606fa0f6c239194e28820dfc55904721bbc0df81e106da29cc3348154837f37343778239037e203c30b8154837f08e4510836f00b210340df88430bd60c2418a8a8920e610420dfcdcd04721bbc1ba815481b3036409dc9c9047246c206cc6ef20a6446c6b582391b9a05546d784fd01ba0ce406c411985c21e0a07bc55101022a345d340d984e62a22022c27505e6001406c81a100890366179806f164620944fc406f81b22c8c37383270dee03dc02281a105e633c2022cb230eba1b9c19386f7084a01bc00785c904be011207bc13b09de27d206cc0f700de056409d8b7d16461b9c19382750dee06fc06c84ef0efe366c6f3825713ba151471c40d996461d7437383270dee1094037800f0b92097c00181a1008b1574414806f16461d740fb86e7064e1bdc21285c9001e1dd43e187710f461d5c3cc87eb04be0594613926100ee03640228119127506fe07789f301de366c4f282f705e609d48628b230eba1b9c19386f7084a139403781f701ee02cc00785c90fd62df412f8f631b521d5c3b887750eda1e2c3d187c3037e309c543864d248e09c405484bc837f1e8c0fb816481ef03bc09d80f71432252c26781ec81ef03dc0df8941045b13444ee41bf81ee000c59186e7064e1bdc3ae85ed00de05640df823d073608b20dfc0f716461b9c19386f7037e08b411ec4e9099e250a116c1ed127906fe591875d0536171c07b86e7064e1bdc212806f03ee003c2e487eb16fa097c24281bf045a0a043bf87570eea1e2c3e181ed0c9906fe09d80030a8a095c0378159037d07b6591875d0dce) (q (ReplayFast.packedGroup 6 0xc1403088e106de0ad451c83e104e242b4727436f8032005c5e1430591aa134447241b1860a23640d888ef11ca132c26888df21a623520ffc2e103fe16d40bb90970c4e36c21adc4cb11c90c5600b80150da6223c4438a9b14b241b46c44305849206c44778305058e0aec16288d511b6235c03088e1017709c405d4305836223bc00b801917860c5447388ed0e8223c41828889111e221c0378a9b14b223742c78c6504de2db44754315836223bc184c0170032192473e86d2860b06c4169c6d311dd06c60d881f78e8623b20d8c4a911e607dc47387c10361092625488f283ef160c3a188e30e3a013a0d8c73f11e1018603088e2835b319446c41a99d5605d469440fd8b1e23aa030c06101b323bc05fc4c511c9018e26388d480c3024447988e5098e23548e182f1185223b445288f10f82239a02fc05f11da239c46b8c0b19220b0c30088d523ee23c202fc5bf11ae302c16187431dc5017632985b10772387a021c8a713d101065f38978807f1a3c5e5802593ca32144f34023873e063c0e24021960e018c496805d11f2017c49482ef00420e8c492402180be24a401f80410046010c010802500c20b4c668406380be07da030c05d11f2017c4948a6b00ba23e402f82ef1251017e0d6805d11f205ec02f8023004a00fc020804300421b4c4478a9b00c223245838c33031e2472030c05f0da6221c52c81ad02f602fc4808061120a31ac58340618046009401f80410086008406c8ae300be06b40bd806319a243ac31f80bf029a018449286d3110e2964480805d11f206a41ab829f1a96097419c88fd112603f484641a98046009401f80410086008406c8ae300be06b40bd806319a23804875406380ba23e40c781ac80c3017c0118025007e0104021802101b22b8c369888f19a60184031869d0bda17bc49081b10c7e06b40a685590bc903660d6805f060a249406c81a912421544369888f19a62e8c31f814d0bc906a61828925007e01040118043004200940d48cd1035a05ec03080630c8232e453141a981b206a4484830906220924486431187ca357206cc5ed060a249402f806100c60362182c91500ba23e42da84cb12120c062a99042835b017447c81ad123a2454262890d0aae2b92124c4c1218e24220d8c05f049106b602f806100c606c449286d3111e334c0d641b1836224520abc25702ad07fe0bb924e8363017447c825709a223d40abc2ed1c4905261008340817f09c448a805d11f213144869189017702a483784b917f2117c856406782ee08da02fc915056a017447c831511fa0b1c15d88f5120213141f8890c80bb052449481ff160e00fc020802300860084012806719a2055c32989210c7e018402e814912520c1405f892d0da6223c59b81b10302240402f82cd11fa03cc482836b1bd5017e18888f5007e01040118043004200940338cd100c201740a48929060a02fc49686d3111e2cdc0d88181120205ec44887910602056402f8359120a03cc47e826905560abc04b80bb00f23d021acc26f20f50c4601f80410046010c010802500ce3344030805d029224a418280bf125a1b4c4478b3703620604480817b05ae0c44486892f1eda23f4079890486232c1c0a48929060a02fc49686d3110e2c2437188fb007e01040118043004200940338cd100c201740a489290da6223c59b81b1030224040bd835721860c444864157829224a40ab8311898a2452184c4cf11e9055e486803f0082008c0218021004a019c668806100ba05244948b07060a02fc49686d3111e2cdc0d8818112021b8c5bd850d02f62a6c1808159096a12dc1eb83e10156161c61f827100b214fc49081df02ad0c16583803f0082008c0218021004a019c66881491252249432482499d5e2e8a05fc915029224a43af80bf11fa0d2c01f80410046010c010802500ce3344030805d029224a40d88181120209a4753815905160b448c4423784d20d2c8a740bf834209d4124888f166e02fc3a08b070342000c4828237122109267678149960e052449681a10e1e092448c863b006a2442124c03f0082008c0218021004a019c6688149125a32144928649174621cc584887718da1a340d08541173631dc0bd8901049223f40018c91120a17b444c42498196392448283570dd61c5a0a4c2490f6a052456c8925007e01040118043004200940338cd1060a24c4169c7c1114a24620a4c14911fa00fc020802300860084012806719a2018402e82b505a606c40c0890084932b64492803f0082008c0218021004a019c668806100c621dc0d6c69b0c922c1a0a4cad9124a06b448c85b70492056418488770f6a052477389008613249403080630d3a1a6c2f68eb517a9092656c8925035a24642db803f0082008c0218021004a019c668806100c60e6c3da88770d3a1a6c2f68bd50c9224c40488404835b00fc020802300860084012806719a20184031815f0c0209245a74149807e01040118043004200940338cd100c2017415b851c80cf0d6c47e81ad0046010c0128041004200fc03388c906de24a4184892506222b8c212892d02920e3a188c309124a0d6c47e836f125206b41888625125a03cc139890486230c24492836f12520d64188430986b623f41b7892906b206b43668023008600940208021007e019c46483890b420c221b7c35b11fa0d640d686cd0046) (ReplayFast.packedGroup 6 0x2e92292c01300423bda28ec0210d1507e601081f889a700848f644c180261d4a25ec02110fd12ee01087648973004c72a44a98042004c356449380423cca246c0210ef512260098e06890f00840098c0688eb008400990e488e7004c77d4461802600847a740d78042004c06b444f8042004c5c1442780422a62212c013198110160098d3a87e3008441743ef8026008465443ed80263ae21cfc0131cc50e6e0098e94871f004c0108f0c871300840098e2a86eb0084419436f80263742004c01300110da6009874a86b7004c3a7434780261d1a19ec0130042290a18ac01300421df2189c02100261de2184c01300421d62181c01300421dca025c0130042012a16ec0210ead0b4e0108774805f0084017428f80421dc2146c02114cd093e010876c8493004c0108368847b00840098658846b0af44b189610f82259a112c623068107de172800483bb052c0a3823d0e6506c65c6842b0e6504c61578131055506b609786e082e7412c4d8414f96c6283a066ca211362282c500899b0a8232ca061c6eb24d102fe0a680618bd6116c70a404381220d2c39a88568033434c00c824900c202fc190833500861bb465289e8817f0b8c69940bd8e7614940d840618492089436880c3212e02f4030823502e612d2030c2250492024403080c3212e02f412790d3094a06b400c80b105c602cc1368d55017e0f541fa80cd029e15640fb81dc849f029c58d41f788e6115c1f741dd88ee0164181824f0d5e0eba0a7c8210da6221c52c8b09111e2a6c4448b231f9201cc549814f1aa1033637e81f70bce01642398f7e817b024411284a5035a006405882e301661b441eb83e5006609b46aa80bd0dfa0b4a05ec8210179030e03082490da2024411284a5035a006405882e3016600ec061874502e61a7c19a8821019a0f5c1f280bd00663552066c0390976480c81d8d1a818700ec11282e30da208d423a80c3066a09ac37e81f705a6179c1fa84352529030e11280c70122208406140c78aae2b32061c4750da208d40488225094a06b400c80b105c602cc06180cd018e0fd41eb90a30179031e01c903b085210d427040c388ea1b4411a8091094a02cc06180bd07ae0fd4214843523f5030e01c86351bde0f3c0a58580817b1b4c444888f110e2a6c5848a59185601cc4d589a919d2255a039c02100261fac1318a4b18760d7457d8f071e92113c64f804b00ea01cc3e1882917be0c1c0f58ed480c309243688091044a06b400c80b105c6050409f828f046a077405e83d707ca0f841368059049e030c0638d550da6223c4438a9b161230ac1468475067a10dc18186b700c23f22146d097007a05b414540c384da0b8c8a3813f044a0f8402c824f04da1b4411a81dd0282434c00c82e308ea0a3428684b701860cf4214843509a50a360488821051a02441d08d950c7e121a05ec235017a11d41fe80c3097102f60a082e3212e00f47e680bd0971077609f82d303ba179c25a41dd866a0772169c33507c201640eec36d03ba3532147c22502e612d417182250492024416e90d307ca428c1694173844a179c286809104921b443a290d3035a0064171828f02e60cd41358ab682e71b4404881550972478404b8172851f0924368874502aa089400c82e307ca09b4147882116ce49a216ec0910da2434c17180bd15be00cc6aa82d38e463562147c335156d0926171834b1a6503661a5869f01b22f02112d0d3145907ee11281fa840f0d2c832921c822f0bfc18380ed022d07de1b68d4d044a0e920d7c26d227d06b60d781ad09ca3f4c55d41ad835e26740fb8019194a0c8413681ac83ef1b8c57041af84da0d2c0d6c1af1321006600c82bf132209b40d681afa27e3c4a0d6c1ad00320afc82e41ad80320afc1a38c81131d0066136801881b30ebc102869e803302c400c8312817f155c1f28bd70b2d018631f8a4a803302c4171808d227e0a3c1038c8112b9004e00c88ef002602fc470401391ca018406c801911de004c47484d111aa434c0d78dfd1be9036600c88ef00c2004c47481f7110e296447280d911c2134446a90d31bfa06b20fbc01905a506c63968058835f0064477801311d2131402f88e081b3006406c40fd87ca16bc624406385aa24ca030c8df00320d6c477405f8b5e0f9466e401980322384472801311d216ac70880628033004c4748e1d03ee1a3c00988e9002f16ac00acb5908cd004e03088e101fa06c400b8019002614fc2a3854111d6239c3c382490b1a18fc00a88f30c92344c47640158e521c9c8bc90c8802703f40d88d8910aa216c5bc87610492004c00a88d700be302c1618e3f11a900560098d8910b61f9407e8015056a0b74632401581fa06c436d401381fa06c446c8c7d01fa23646c4885b0362235c0098b8711b5004e0d880fd176a23543f28761002e004c00a82bd054606bc13181590629092642d87e50ec203f40d880170026005412488d914de235c18481af02b22e1c46d82a304c60c5644580b4861306c45df80fc8493216c3f280fd03621b6c15a82d918c903f647780fd04910c1619a826b1e562adc86440fd860a236c07e88ed06120aec15f82c111b2235c05888d481fb0c1446d80fd11aa0b0418a40fd860a236c47280fd05760afc46c80b111ad03f600b80191786239c36984cb111e237c54d85b305d603f2182cdd311ce))) (q (q (ReplayFast.packedGroup 6 0x273c091847713a216f44ea8f9f0da616143d789d31112221c01e8b7916fa29647e881590bba12640e1817b0d1331e404b91808387007417681c28bbb1554190921d13b2063c1938f05134516f64c6847705d227422c2d0e3139511de09183cd08ee161401e81078116127408382ed1b7511de12e82bb050e273c1e089d50da61ebc444832116f23f9c2f6860113b22d844e541238da2048a095c98d04ba0aec14389cf093e01e4295801d0936211c09583ff122e10c401e84770b0b094c15d825d0da622245be828302b238e2295c95b060b057c589412b893e01e44c6825d05760a1c4e786d10da622245be828302be256c091cb2913950346091812b01a10a1e1e88a31093e211c27280790aa6410c2d989d50da622245918b7d0a562a420eec6d1144e22340598305021a22140ee8287071b16cc18042878d1e256c59389cf02be0b1445f89cd13b203cc36989a31112223c1378b7916462cdc45c89d314e227443028ef11602333c36182611b520e34512410d9fa639dc136808d1dd2331424f810d02da0f3401e41dd8da2289c44681dd21a622120eec1dd139e1b444ea8305144e256c16286d311122de464989d316fa057c14383c1160209c453889d0850f09d424f807905060a1c5d883210a670dac69c41dd8da2223416b89d5060a256c51383d114621f4442384e5110a0b143698889164614ac0ee85331a51077659184e507a2276457e89d301ee15440ee857e8a572ccc77685dd13b112de1fd83dc860b0c144e54191803a0b6c23880590322071401e83cd07fe10c424d43058da2223400e82db144e438c594872508e20c1402c80a5814a28ea238c01d05b611c401e818d038b070c10181c488e30f3423883fe860b1b44594888d003a0b6c182872500b10c16368920085f337b43ce852b025203420eac94117f2263a06cc9b90087132c4ee4025891e00945cc89cb03aa27a483c8c2c804b2a8c4ae859313be123c2de81d513d2010c4bb815f004a02d439889e51812278c2c28c931092214456b885d14b21f6c56280d923ee25041618ccd06420be438287071cb60b644c791b3123e27844e58fa7219212da06cc48f03aa27a439885bd0b26036419081278e0a34c439e40d98b26277c2de89e51546123c0ea89e9008625dc4ae89e3192621443ed8025016a097c0af873104fe0adc73240438d12049c06c804283ab0c14247837b0e7216f44f28aa312ba164c4ef8e0d12822e244bb82c3110602d46ff867513c207541f7898e860b1b9c4bb8b89091d06b6172873916423cac18281ad1bfd1b9e2de8bd513c630244f2859313be180424786ef13ba2a8c4ae827519262124542873910ba227c6a48b4d1b32375434581c906e20c8470684e51e4a0c6a2dec5bd1162123e4ee848f15b22792247c23915461b9c5aa86e712ee08e42c989df091e27a43e089e115461a3c4ae8e1d108a005c1ca839d139634e44f186eda23e22e2373c2390b26277c24789e90f8206fc4f046db8c9e0cf2247c73f004a02d45bf8aa300090366642873f05ca0d2c06c8fb3020e1cf2012c6d10e7e00920d5c48f035519ee82a87168b27473c2c9463b86c62d7a2c9c5931c821ce431d45939c821d0c38e440399fa263a065c0cb18a907565cc83770cf5032e2c98f80804b279c065840312ee08e40ea835706d6263c36d8c0904ba279c01291f712820ae454b8e1d12051b6e6f2833b1b56040453c46b784d63ca2359c3150f560612357c2bd150119b658a910e8b4f3af45248adf0b4e19b45964587900a0cf2229c35d0b0d0fee4088314826309c409843e987a20fec1ff845307d1188e28684b5225116c640a824e8b0f2a748d941278e7e383409344b79e6a12da109c213097906a62dd81a8840b16ec51881a99bf62ccc0d44127824e1ec41028d288a7309a449f40078dfe001c529444789420f4c84b41a7902e0cf20c5c92322a1023e0478553168200f2087c08b021d0006000805d8a8e1ba432492ab0e2a22ac4548c6d10be161c2238dc080031ba4324805d0a723144000886310be227c43a86f31c961a4a000c6230316048418a87ab0612207419e86e90c92370463a8001113a227c6368b6b19a630cc3698695052e069c0c240019afa1bcc07c81eb082e0a3400084068a7322a44568b2310be334c3798dc10d26105c29c846c80bb188c3748649103e208c02e87cf0e2a2dec891928d1152069c591885f048235f40f58c748317188c2a386e90c921c5c49385b1161a387c45588a9115a105c2238c6d1646217c6698c331afa31d434a86930a7207ac0d3818a80bb151c6a283130242145c2d8805d07b9188e2a386e90c921abc4568f571f7e086c311922a8d5f19246698a9b0d2a084c619465f97aa197a356c63f061a0e620adc15b065a2a9a08cc16902311a6607c83748d2f284c4bf82bb132d1a2e14d86f28cd3288450290eb141d197e6848a128cb3287c6138a008c9b17fc2fe824e8c5332849364623a50a21d205ccdf512d202e44cd46178e3a18ea307cd75137d181648789d08b970d1c12745c98626093a2dfc9630f822582132c23b210e0e9a009c01304c9008601087ec8b4b004c0108efe8abf0084009855e8357004c0d5459b802600845c245978042004c760457b804218121c6c02100260e322aec0130042373a04fc0130042027a2a2c0210026) (ReplayFast.packedGroup 6 0x288c4ce8b59141a0604706874314362e6c42a89e9031236e44c24305850e013e027848e85bb2b648e786168507215443a8b9f07860da41ef41bf850606fc1438df1009e167c16e915f00810b7614182871be2378c05a81bf009e167c1bd83050dde2b3c11c8bc506fe143403788a91cf6130c16c82dd032a1af487e42dd850e08e41418df11bc6000c05a41bf860a06fc16e430585060b743878aaf1be10a0e1bd837f0a1a0e8c17284410e86347c273890707b60c145c58445050608e2222c50d0e1e441c3298d071a5a37c2220c3a30a1a0a1c6f88239037e0b9436e859f00a2222c2b78ffa837f0dec0df43a3804a2a8c0488005016a450c1ed8091000a02d454a84c306f608e41bf850d225a194c0c083a32222441a1d1c5470ae63b420dfc1bf220d0dee286837b1be208e41d188790aa20a4c36780b504da05ac00243a3a20e11041d185550d9e09b4883844107463b0c63443a3816a1c3c6f8850d225a01443e0912915ce0e8c00244418e1e31ec89687c115b244a20dfcbc50f8244b4300870f1be214341bf8ec307b606fc05a85230082324c4248a8510ba227c59d920918c106fe5e287c1225a1c3c76181bf000910be3de833c87cb01f404185ca860b27bc18289d087b7257c182895a86ff27c44e983058a1e0b761438238852709cc5b6428781220092141c72b0e4e19c47ef427f85c60a4a129c44113c909366ce81c5a14e2c52086ce0b1be626d2003ce1b000e04340fe8c10821b071408689a4838b071410ec10714a607f408ed21d16de2c52086c4fb21c6488c90e840b162903de52483e50a3e34f2072c2d5018309c40ca90b280d7281450b8f9f143900d63688a27023a131406089ed00d600d44ee406b8da2289c08e84c5018227b403589f30246043444282c522161b4c4448b231462139457e89f101ee2772060c11d098a01ac4f981230da2043444282c5144e057c54780c101ca442c72f86011482070c2b484e50889039608e84c50da2043444281230182289c0e180791d022772060c11d098a01ac4f98123021a1b445138885058a2a3c0af86c70ac6159430083c10439002636382610aca0024813406b8d1e048c368810d110a047426288c3111a02cc5158a2700d60304072910b049a397c13f86351b5e27b412989f084ff13f44ee424d8da2289c03580c101ca442c2f684e5021a221409182c50d86329a072c50516ed030603584e50da2043408e84c5144e0304361825b16b604ac126850501c9093609186d1021a221408e84c513da057c34782c511862234059910b194a329c369832f065a182c44782d3051a2cdc3e68767115d03962818d2909f641fc0728a348257154c87440c180d61a3c09186d1021a221408e84c5118622340598a2b144e030412689f10256442c72f8253181e27b2129c5431172212442888010fb61204129424d80d61b4408e84c5144e04ac03581230da20434442811d098a289c126910a84a7057c162828304fe03d419680870f0a1e2c23987cb0ed60b7400d860b10e22e4c2b1424d858a156487489ed02be2f3c13f886d0642269c53c8d39171a040426b812c81831b44086888502460474262888d144e01e404580c083fb140c69484fb03b21cca035c24d0da22234513808b00f2048c0868885023a1314035899104ba030606081c303fa27b20e1c2c506090306162853f0aa627b40af81c280d71b44086888502460b140d0811d098a2234513827100d627bc369888916f203042a9849b18ba27b2060c11d098a09c455986d1021a221409182c5023a131444681a100d627bc36988871612223c54d8a270116399c0028519134e094c1ab80c102f630cc4f88daf1a96380c874863f094e2e7c4f642538a323df438b89f10c7e352a035c557033603042cc806b06fe49d2126c6d1093a289a10ed10b0d2227720eec2ed085d048e08e84c50da2289c4af812309361b444468a2703ba0f3401e808b023a13144af81230939077608e84c512be27743688a27111a048c594821d012228c408e84c5049a3b6c12981dc849b1b44594801d02ce063c1ed421d8da2289c091888d003a08745948691049a2c0c6908ded09b5093601b803b14a63c4210ece31023904ae27d89dc82471b4408e84c5144e048c368888d023a1314128812b019d07760b38e3882572ca44ee4123a0e62772086c6d1144e223408686d10032223208ec6d1111a289c0ee811d0032221208ec98d04ea097415d8287139e048c4ad852b02be01e408e89d91d0204ac24e81c31a52141429f8eb714a62e544d181c5a0f2001208ec0b3131a097415d82870246256c4e7852b023a1b4c4448b7900f203cc45c81c51346274c4ea85550cc6127430c8476823b273c4e88605030204720e2c15f0c023a3482683c1185e2902091c12b131a097415d8287139e093410e89d50da622245bc83c1003a02cc091849d038a27443028fe70aca0474300815902f6276469482ed1f1d093603c8122843b17041e0898d04ba0aec14389cf016616144e886050da622245bc856502b2048c24e811d02f609341298476823b0aec369888714b2223c54d825d0b1643ac14f8c791b4a113408e821d0f1e0c522c2c49d038b071423bd073139507162d7801d131a11dc17681c488ef0aec0bd86d3110e296434441c3a16e1b4a091c3cd0782263412e82bb050e)) (q (ReplayFast.packedGroup 6 0x18601289e701de277c0c789e101c627a405286d3111e2a6c4448b2316f201842ac81b10e5e18fc332900b13ca05ec3008b4f1fce056423884771a5d06c607789df031e278407189e913d6414c0ec802513ce029436988871612277447b888f1536222459188c1107a01146d489a50b2e144c70140e39e7641e40ea8887161206c44f5818f13c2263c0fe89e51cd6038c4d241fd8ab218540fe85e90bca11745e341d5804a279c03089dd0da6134401a827f03a9038e6f58d39101a40841a280e28363156466540ef80c2156415f81b1134a03bc296897681df00944f390790a4227a44f280a501dd06c615f8559004a279c1398deb03c634e44068ebb064203fc8788eed081e06c41e982890afe25dc0ac8145154e0acc4c742bf831e15644ee802513ce0a844d282731bd6078c69c880d064203fc0718eed081e40840d8803b051237644bb8159028a2a9c4c784c52172272a150c9eb1c160a844f48bf303fa0932150c02513ce02945e680a5004a279c0c789e10ab227744608b23008a25dc3698887161229646d088f719b20c4c1f889e50c262dd44ae8ba9080504be591846f0b2d01860308d39101a04bc07f80e280c301840c7802513ce0a8415f840900690afe23190210a5d0a864d2863f0a1a19944f58d0b11522c9c4f4804503b335bc4bb40618ab2332c030418f8ab20afc33a83830ff63e04030814d03b229842ca82c105420fac6338d6d031e128c37f863c87070afc33a855907061282160c2bf08b241047c9842b218e063c251427f804a09fc4f342bf817e128213fc2c1057e0aec4a0895d12ee0d2c0b4827e894300944f3833f949200d205fc5290ab204cc2978463017e4a2a099c13315bd063e2ac802513ce19d419f87fb00c2077c0c7433f8cea156419f838380c204d40a6928b21110cfe62a833f00f2277c39a838313d22794052860117ea1c8219fc67506e237aa158c9df13c60a6c6c741b386ee1cd4158813303650a2619f83d30afe0a2425044538b76114a2b7c02513ce41445b443c38da622245bc8f97111e2a6c669885f192617bc7cf85cf0d2a0f0c1548c011e7d103e71a840e8ad3129c4f4454b84ba3c1a295c6550a8e2ecc6838f7d16a604842cd45078e2e086c2834523934a147e0228889094d141e2e8822b0a96105c22485b1080d129e05284a681df03bc5e645058c160a32263c443114108b6012822d13cd0bee1668269215a0e946e3812505f50296052802513ce2774263895d05920afc4c78e6f004a279c4a08b4309cf05144978034898f029401289dd13ce02c423340fb8a822ecc2cb40a5804a279c4bb82c505760b1c4ae8941095e00944c789e7020e029407d89e5032216bc2dd89e113be1f044f58035015224ac5564191820e02940c840fb8b8203ea052c13f0149130e2b1827b0de912be4dc8043804a010c4f344a7804a3322245cf59062910863008afd0dca363c2a186470842093c3dd88150b2111c64ee832108e225dc01289e7099613444dc81af128111c62a089dd004a279c19389a508e220dc01a84d1057625047b7898e88e31f044f58327134a0dc401289e70a822774625832d065e0c84460827b0da6223c66982a90726190469c89e288cf13444a043938d2a122c25e42eb8b760baa0e0c02508e1063e864803482d7063c0b584670726070223bc27321b111c601a89e68333154c0cc446782d6168c81242218a822e7411086b281971554065428795c2263c1438c2913390a1e2338287132a1bbc56c8d7888cf2b4c16e428788ee33b44cc84711546007c4aa85ab08ce211470e8991131a0b941ce83950e7e1ce44b785d5133a267c14389931a721bb44cb44779316264482d847196b238343a18e2d1c221b5458888a500c9022e24e849b01160f4c2a9901a8367141c5f1400b8016003c0d944098cfa4322089c04b0f9903ee238811300b103861cc8c8501f618fc23b80e11c4103ee07d8653094d03ee1cc8cbf190a3bbc3a0870f081243ec07d8b15007a1c342f686250eb6340c625906512f903ee1cc874101f510261cc8c850e8218fc12b82ed08122c546ca803313c1129e1cc8c850e8218fc25390fb04ae0bb42048b151b2a00cc4f144a787323214777870f0e82068425380fb8c561c341a5833b2072000c07d44a7997e1d0458a803d0e1a17b4312875b1a06312c832897e891f0e9435883a888ef0e645bb85011c4103863a0803301c229f2236c96316a62592229c1751d550c761ad8818825b04b418e444597aa32ac34540c3816a08e400b80c28883009456c809104721214220405b92ea274c4ea898d12b627442dc8452809f016c676804e853b378c012405b853a016c00b8a5e80b70a7402d44419bc619fc3338c68850f33c405a417d8ca205f4611404f850e013c14ecad905390b7e2398564853b0a747618441053a0b7c775444193b20b7c4a784c713ed0f7e6398afa853b0a1c14e848e87b711b40178822853b2a8c143859314062834692896b053a261488283a3152a26721d1c5410df231da14ecd6f050e164c16f829d0d061434378912e853b18cc69b829c85bf293c16f437f97f228e428683d7095e1c52157c45f055e04d436c437b850e062424742df86f61e042d5837b2372164c14382df22de06244f442df85be0a1c1ac8f6f02f644bc79d911686f725ac2c98a03050e) (ReplayFast.packedGroup 6 0x390c5659086847f13f4012422d9ae608ae0628024802b38742d587430029088e0488024840b3b74012412d825a0c5a043c08705090766012850d06761c2c1bc84dc838302d44d841b1847228820d4c03509a2017c4a841358f7620540e78f3f045504ce729824e825f184c1cb410d8ab23052044c2d104d23b7c04486a281c7023460740bf83a2045a05ec31d080d010e130835a804b010c4f08025094102de05285110679011e28980470e2901860af8214804b00944f3810d01c61c3c29480bd20a20184286804313c202fc4438b090e2a18fc05b40bf817a15a2052c889110e2c8c584823d0e29018608681350222143401280bd13d202940d8897713ba279c46089df094e2224447888716f22c8c0228b371612269403088b902be278c05f89eb20a615d42b78215107a36a416987fd06ce2a9c1908d3880c3009408689e712ba0184071c9eb0a4e00d2030c1b112ee02f44f484a7111201144d2888716122c8c4ef810d026a0444286804313c2277446090510aea20f46d4871500c2093c32780e313ca095c2d48cf92291043628680bd017e27ac829852f087a04344ef8061804a02f44f480a513ce06c44bb89dd1182129c2b78b7b1112221c1118b23008a2c2441e85751b52269414680610679043605f852f08c6010c4f08057210502fe02189e10382432434080b7017a27a40d889770a3e277c02189e1038243241078025017a27a405289e7036225dc4ee88c1134a19ac4f286d30c0222244478b791646217c669838118f6278c15888b90d560e4c3228420817b010c4f081d9040a272c05e8133008627840ec82051396084c29783e71ad102f602189e103b208144e58213004a279c0d8897713be02f44f28741017e278c2a1810d0a5e19bc097895d189617b464e412f84ae16a435d410d8e82076401289e713ba04d4094810d168e119a086c04313c2076410289cb042600944f381b112ee25740028c4b134a17b46a340bf817a279402189e1040a0bcc4e540bd93be010c4f081d9040a272c109802513ce06c44bb80bd12ba0b14369888916f2324c05f89e2817b1a3c02189e103b208144e5821313d606a401289e7036225dc0868e7902fe263c12e82bb0da6221c5848c3b134a0cec05e410d840a272c02189e103b2084c01289e713d606c44bb81a9025e278c0bf898f05762dec086833b04ba02f605e8d38825f00944f381b112ee314494988ab05762dac097898e84273ea48644205804a38ba0ecc043094227820d4c04313c21434250418f8e6a3ea45c88b0a82ff15540ca876f215a04961388ff0817b15541ab8cdb0ede05ec52e4043804a279c4ee8e6f008627a405e802513ce06c44ee800708cd03be2c4858d0a920f7205ec0bd038203bc4c78f6f031d03be01289e7036225dc02189e9017a2c9c4f280ef1d92278c2a389eb0c920aec59e817f12ba08144ef40ef86761cd41b88ab50e0a46b469440bd804a279c4ee8e6f024a278c05e89df004a279c0d88977134a010c4f489dd20f22c9c4f5810d13ca366c32481c101de2c345bd90eb06ba0d7c1b085110d65049601289e7095e00d40d88977004a279c84980bd13be010c4f480ef024a05fe2a08641078503be0d88977004a279c15d82c5058e03bc4c740d987f612aa05ec02513ce03644d2804313d206c405e8a30824b2c9c4f240bd9a5206a41a686311e3a0012021c1b112ee148c37781b112ee277446080bd13d6414c2538889111e221c5918a9b161236a447b804313be20f42cb80619b460762021c043137228c425380bd13d62774272817f0a22144c3779053008626e403089e5036225dc4608889111e221c5918a9b161236a437986f70bda0cb42cb89df024a263c0ef83130c9a0e5c4f1412593ba02f44f584e502fe144c3779053036225dc4448b231b52223c54d85111182221c58486f7065a165c4ef83211be2143403089e505ee0dac1378bf916da278c295895d0d72384c0928f8882ff02f402189b900c227940d8897702fe07664c789dd004a279c26880351ede25020bfc6ef20a627ac052817f06ca15ba0bfc4a713ba2304444888f110e2c8c54d8b091b521bcc37b88f70bda0cb4095859713bd02f603089e5004a279c05e803480c300944f389dd1cde05fc0d0806103b107f62358c8683b300944f381b112ee0294369888f1536334c4448b2313ba23044f18dc914c619040ec922b0dbe36a4109417f804a279c0d88977014a1b4c4478cd31112217c59182f713ba23044ae81fd02fe01844f18dc90c8207642f8823f18ea36a4169838483fb00944f380a50da6223c54d8a6300c2278a0efc3631fdd06c601289e7036200d20ecc4ed0bfa329a05ec73b017a43243398fa4817b1cec7d580bc836306c414a89dd004a279c00c84668363263c0d8822d12822fe422f8e4483ab09a41668c8f163a0e940558dc68363263c1168a391281063e1168940825f00944f389dd0da6134416280ef928202ec4ae40e393c62944230871480c301842ac89dd004a279c268803512821c7c556867d03be3852030cd7313d601841ab818f13c200944f389a50542277c07189e901de22ac5b586d304fe3cec4c740ef831e2784030835713d6269415089df01c627a40868717164e094a071c02513ce277446086ef014a15bc36985130a222224447888716462a6c5848825025d))))) (q (q (q (ReplayFast.packedGroup 6 0xfca1f2c03b0cd9003600683e488731704284442f8b761c02008c0110a49003e00784d28843132c0e0441ba33a06b2208c37317f503962d780e4881f09bc20d44099f6e32ea1b0c5bb23350b8617086d685b70b6c1b044079d3206b2201c50316dd07b630f81ec87f7155c73943f5a21606b21f8c4d5032d0fbe8f081c080d301a40e043e7841a05521eecad501890f0e3fb818e870b46ec0d8438397e203121c0cde704610d86054836086f7136c012437989be00921b8c5e700490d86138909a869b138c01243458d9a192a19bc39903c6045411480c516a61ba46098ac4863f1bac38c430b81522b0a182c2ab059a0b54002406f987601bc4544015802a3bba17ac0150d2d02e600a80b885e7005433442f1802a18a2177c01519410b9600a865882e700540b94021802a0082066c01501990b7600a8f1885b3005466a42d1802a29ea160c0151b650afe00a8ce0856f005442542b1802a1cda150c0150ba50a7600a9114851300547b94287802a467a13fc0152319098600a91f484b300547794253802a1dda11cc015110908d600a888c846300544b4422d802a27d2115c015119908a600a8a128427005417a4201802a266a0f1c0151431074e00a8744835b005450f4197802a275a0c7c0151389055600a8982825b00544a64115802a282a062c0151401030e00a85c4816b24ac1b98a5a812300545134081802a31b45b586d30e6d00ce0198ee1012245da02dc3c1150500ce0128091104209cc0f18559006617ac539840d19b500ce00a80911042020406f90d7016a0204048882104e6037c06e803300b60964061405b810200cc048882101be435c13980dd0186176c26d90b10aee34e4105834100b5030e2ac8dc3113600f402c81151bad016e00a8091233e10446ac86e300b502d63718154810302444108a7901020244410908708162b1a040c091104209cc040840d0bc2336c18f408189c6024478088208067005426b80911042037c06e8a230d7e09cc0f18559158e29b486b85ed08723edc0408a1b007a2bbc50182091e0a2af40bd86d91d4a115c5068033173621545bc856107820fd202dc0150122288c7498a1e80a32d84012404f9d02009200bc213031d005600b8015060a005c6af4015802a0c1200bc1d3025a2b64111823900b6005c0d6871d0186014405a8e491672013c0bd80ab032e188c79d9126816b09a455190d3003e2dfc85683910fba0f8422a830b1a9e45aa027cc31009e1f047248b3902f602ac0cb84b50a1a35bc8924051835a030c1348aa318622b6438e80171db608e44638a0913f6258c0288d87018a02d41b08c31009e18040e987b7040221d4542889f0aea1d3441284a90c9e0e6a028cad9002e28240d68c31009e1c744fd8601018609a417286dd0472074c0628d870f6e22a401280511ade14348c942019546434c00f8b7f0ac615840ac83c122a230dc24d843107220fdc7e38b38818706b456c801718621c748698cb1009e2a8c11c81d3018a02d4143826d04c60d740618a0913f6258c30082bd1cba361c3db40c38472031405a828706ba098c56c8017035a30c438e90d31962013c55181d3018616fc3248d0e818708e406280b5050e0d741318ad9002e06b4618871d21a632c4551896713fe060435787e318e22a6c4558b9d01860f5c31141ad954606b202dc2230472031402d884505de0b94634405b844608e456c82011862016a100c2dd0af9016e0628bb1016a423c8fb8f6b14ee016a0c4c5110ab904b609680c503123874422873905de0b9468b418984462b640c482d9018a0b9468682f105de02d492a8238831322943b18b111db504b6252812d004a0b6406280b5175a211474b8af1000a09a436e818900a2359c0988145072230da0fbc045115230f2096c12d1c1a1d0c70891f7009e38b40628b590b861d241bd916c825b2a8c0968c29004904b656c801f050e12940fb812d0446013c06280b5047232c404e823507bd07de06280b51c3a211439c81f683a7031405a86d10dd6049a0dfc4fb004906b668b80c595b20314116804f037e2a8c8a18a951ae630245ea81ad04724a744558c6d040211940e991d0840308b40278d73181203148a181ad037e2a8c54a911c83a708b402781ad1ae630240629143047206fc94e88a91646074c6d4829d040213b438e822d009e35cc60480c5228606b411c81bf253a22a459181d30dbe22ac6da8aa3152a0a1c12e8d030b7e1b2c15b848108fe2bcc2e54201845a013c6b98c09018a06b411c81bf053a1c7422241d395b235cc11581ad03a62a8c14e8a952286031402781bf1ae606b46048bd504724a744558c6d08ca47441729283114a2cba0dbc1b70451074e2209143177a1c744b941ad818a450c6b9873906e2213a0a1c42f039d04b62db83e8824f088c0d840c5818a1d0c5b880c5a22235cc0a180c506761cfc6f28899024e34a4698820104e604b20a1caa32222450c54a828705ee013c2208143138635644df8959137a06b41f789728287450c88882311db62a5411c8d73231618cc0278bd515463024143802503a62a947089283028616fc2b68bbd09ca41cc15b849f04ba249c63081e500f20d9444e889f1ea61a34669832f1a6a0e6a0e9cd73152a09cc37886850a36179c19b81d319b60c5a118c2731bfe313c86482311c5a0dc40d6831f062e) (q (ReplayFast.packedGroup 6 0x8040a880b90a52017c4c8849107aa05044ca83850c9210c403283dd09d6001c17a84ad1fae308429b8e8e89d7080425d89908863054405c801d06c216ec217803d07fe10c451884ba87ab0efc11185270a5a0194275820102a202e400e82b501a60f5404a8499837e126a1eac2b50402054405c801d01a60efc11185270a5a01941ee899509d612441c2852f007a3cc41ab83d5000e126417a84ad10fa1f52297c3cd012914b6275820102a202e400e82b50b7610bc0298529034a245c8664529806a0802293c20102a202e4291c05f006913ae10081511322137605c81070977132c1e143f781a6350c0128c031e7a0fda1f4c40d0bc50efe05c820102a20d7e15a85c102ae007412b8d7086a3170412b80ce860f221c584888f19a6222442f8b79090a190c3748d0118a214340908a49220e150c2f7856116762b1422183b30436161a162c275058a0e0217fc28904690b4611481e3035a0bc46c842898b76431c00e83e884c3362c50e41c599b60ea20bac363062504e615c812c81db14342514067824e0a2406281c500ce035e15f83110121019e2f68289018a0efc03380d706761c2c24f8471007a05d40eb83e481af0a240628139038a0efc114818f022a019c43d8155045a06b406b820101d30dac5f440d78a8e1ba411580d711523df447b8da306c60c4c19e864d083222741f686ca81af1ba41158b2310ca10641cf864c80cf0a240628139038a0efc00a8115031e08b411481c100ce080452588a91646035c0d684af09d207fc13040d78dd2151c2f68a4b11523d943f588ab0d962d241ae822d0456136c3a081e30bea17cc0768bdf05fe07341cf835b06a2035c27580e905a103b61ae86e90bda0c84385849f08e200f40ba83e503920c1c076839f06a10b4628884691075019e0e08289018a04e40e283bf045204542a38015031e08b403381ad095e13a40ff81551dea0c9c23e847b195e0d7c37d4067831e04542f68295034208b426d874103c617d42f982d108fa11ec25d8b53115636d403382cb02a912ee2a386e90a1a144c288835f1efa22a43f5885f097613721afc5110a260d7c01042d18a8e1ba4365882919be22ac42a850d0a2614445c0804b0f5a06142c783d705a1111e223907c877f0efc0e082890a4609bc55580c48a4b065c178929a8a4708c411481150a8e00540e2818f0dd204e4116820103020fcc1b28363163e448c290c47d08f6144401043f384620454100917b04510efe1188229022a0054290870f051203149548004838b1c3c09c8289018a08a42f681c5035a12bc2ff85fd077e07048638115002a154c1f985b5046200149248cfd04011486924820087e71c3c08a81ad045a15e41e983f3046200141368d811bc20ad429082cd040114861ae8a9e87e70454374822b03fe0fcc0aa80e7008a0a344548f7d11ee0e3a1dfc289018a431c0e281ad095e0a240628139045a08a400a8115035a17f42ff85ed0a420efc11845218bda16d427fc5531a310efe2a381ad0dd213fc54d83bf104d147e0e486b6877f1ba454d88ad0e2a144c47b8f7d10aa217c2a382f70a3e050c1df85d889ff151c63b84fe8a3f151c17b86e90456215454d8b2310be22b438a8f7d11ee143428981430bb23064200881d06f600bc28f846502a9050e10d814289ff091c10041c5837e0a2406285ed038a1c2a27ed0c7022913e624f84f889c7330c27144478e0a11c483f43518bea17cc127413986a2111c27e81c102e6097c0aa8091027202a4722837117a513f61a88289018a17b427e820104ba055419a82e31f8a13fc28dc4710e1513fe27e820104ba055414480c506a238cc171814b1f8a06b46f784ae89fb111c1a88f6f0121111e27e8289018a0d4412d84ff038205cc12f82d702aa3ba4046844689ff13f42f684ff182206b227fc289018a17b409584ae89fb0d4412d84a109fe4a0c0aa84fd04ba080227fc1c102e63c3c12f815486a30a2406285ed09fe08040b9825d02aa0afc28d8351035a12bc28fc4a1047e00f40bc81d72241146e1448503018913fe12d8289018a13fc28182bf059a3784250818a8a130b346f090a7031513fe14480c509fe140e51882be8a0310041bd44ff857e055412f81c104b613f61b584a1047e421c5a844fb820205b427cc4710079138e0a3889289c32fe404844df890a031a26ec3070bb20354200834c8977073401042898ab60a2425d85ed0e82136e382870308e22c52192c325049d031e06382be899b0b0c09642cb84560fb41cf87e7049e1334165885889af133409644d589aa1272027c1bf009e135626b84d50935135e1bd8d93004913567448809202a128a269d0eb141112ee11481e30bde0312257c2290be2078a254c275058e01a4022894e883f08a408a80e10a8e408a122c55703362d2a119c695083e1a6a09cc92f0466323a014c1390489009e0148026800317c400044a7806e2e82012c4e10049128e26e8024894313e4012449f8a02009223bc4d70049036e06d802481bb037401240df81be0092238c4ff00491036206802488cf146c012440b88160092232c6ef006636a2230c6ef00661bda22fc6ef00662902013c0270af5002e00584ba88bb0aec2a5417d86c605f2011c39d004511667d0855e88af15d425440f781ee395a22ac03319c91116675815488833fb40d643f38b6a) (ReplayFast.packedGroup 6 0xbac32483c30e2a22ac4548b230dbe10640dc824f051e356c11684e905b209f40b5c39f02cf20ac36583cb092d034602a8039035a078c3878041017200741df8031056a024414483dd050e18042d7819305f203446308cad112e18fc584810d18760702068c4e501a6128c0688058807300c401c8b150e1600e405c80410062007415a849f007a09440ec816707c900e6238816b008202e401882b50072100c0e683a10e1507660a690f8839b00747ee41c583b61c2466d8477220506962068cda82d700c426d41658c761c54212871682af09cc6ee413f8ca21b6a091c63b1b461b6c38a40d38aaa19dc1f4405580aa02e41df82bb044601040d080d3027e048c02f8199177904fe05c813984ae01042e0810589b2055a069c031080606fc8a9409588e2304202ac3bf05760252018c0b900820d7c0184041877e054409c81548063088c1c2804103c6055402a83dd0bda0efc05c82b501a6041401882f50cbe34c416e810f026b00742f6811b031e06fc5b7849b007a0f0412882091b1e071c0de88490b5e05ec56b8b9b0229046e115847908fa11ec0cb805f022a01741418b7910be3f9c59d831d1e7d043e12e88291002209c734887511522124431869518a2292c62385d116763efc40d403181720efc02a83dd00820e1406982b514a600c424f8107028200740438091034a0fdc84f84b30945041637486eb045207045298031010d034e116828700be065c17880d281ff322c5bc8b23105220f437a857508ca11fc017827b10160f242b340d383c606b43e0803302aa08ac2f680d301fe2de4591883d0dea40342ba8465005e09ec4058d4081ff1b1441688a90bae368c5cb8fd9062a0a6440883bd0961034e31981ad006605542f680a711521c545a28b970c7e45540e040a796f22c8c261404180aa0efc05c82bb044601042918bbc808301541df82bb0446124405382f51d8a3b94738897901720efc15d8223130e01541ee85ed01a60bdc06d8f5718a20a5c020805f12fa2e6c265885507862de40df8cef1841036e45588a9115a1a3442f8cd31842158c2658b3b158a1a5434981ef0766084423481351005034e4b8835d1cf632f471388ab08d21a3461084cb070d029e05c83bf0576294c08380959d7e0f0a043c0dd14f1015605c805503320f0a02ac0b90b76015203bc63502820ce42474055877e01dc15d80b9090a054402a82b5010e0fc40298141086225e2043c077077e0aec5744053803a029c0698059012a0424029407780aa156c1df80b9056a055412e82b9025a088c1c280db04ae189431a86270c2600cc0d681410a4e0bd4073812d045617b40d080ff19b6070402283270eba3dc43f788a91772227408d81cb039a34045ab8db506260cf42e687850f3e1b2c0b283ed00ee021a07fc14104ae17b41d283ad06420ce43508d7d1772070444b850d05e21fbc584810f0392340402c8f1b0029036e1118385077e055415c812d04ba01542f680b9056a078c0b58033035a08b40e980db027e050402c8eed04960bd407f88971612368c62881d90a1a0414204842d06f503fe0d680330dea09fc1908cdb074d036e0b5822303a606b4019815500aa17b415a80db11522c8c02286f503820c840e240db82d6088c0e9822d035a00cc0f18385077e055412e805501720ad46d180ff049601640ec84090752036c1ae81c10672421c776842d05ea314428684dc81b73d5c38c82290a1a3bb406d84a283b317b41ab8cdb1eae1c5c5ab81c104521944181833d064e1d747b887ef1dda1e643de889d03d2039c6da81d881ff00cc1d783ad1f6e082c1ab8cdb0e320d5428680ff0945076674f828482d7186c111805503b20e141df8155057204b45998141069e0d5c17a86e9077e055415c812d04ba02e415a801d0b76066402983c300b2029c0cb82f108f205ac20f41d984460e1430d82f5077e055415c812d1666050432f834f03c617b415a83a9074a1bfc11d8bdb026d029e05381a4826f1ba473d871503b20702087c13f19ee029c1059159026d033e00e85bb07fd015611180cf077e02e415a8385021e0fe40aa82b9025a16ec18083c308662ccc0a080550dfe02441bcc01d07c236ec1fe8ded1a8611441bc405582820d3c02b805507520e2c83e810b1b7510ce2dd801d06c217b401981ad03a613a48068897161213ac31c82d1086610dc7bd44eb9dda0504275871918760d5c0e08339075113ae286840d1b76042c1bd44dd86ae10241bd43f987f2054426e810e87f3033c24883bf057605441c280b916663bb44c282f5000225f42d1801d06c210bc1fc803c819f17b431286350c4e184c11180cf021f430411640cf870a0bd405c85b504ae0efc08780cf02a1043e01982b502aa06b415c812d0282149c087846709d6045400a8f7d0a8e249c4548e1f09ca0114200837901ba0702293c35706ba0e9484381c0821f0bc40cb8719177222a41908327164612fc0e08c61031e0374272810e89d7153c5e844bb81ba128a0f9c5130a221c44389869b03e63efc0898028895b102c1bd43bf8402054405c83bf0a4626521eac34f0a610efe1ea8201077e264411180b9095a0f742dd8301097512b62c189910402156c0328b150996100c4c543d58402264425d84ad078208040a880b90a52017c4c883bf07aa0504111843109320192256c3bf0446))) (q (q (ReplayFast.packedGroup 6 0x14644d38035094a01ca040c00701bd002e06f8019001602044f9833b01be00c490c8051810e0a742f68050810f27fc17681bf0e16126421b863704a2082400e81c7037a16bc0bd839909a5020600589f303264862005c0df0032021c00589fd1326037c018808112c237dc4478a9b2366450c4fd408193da050c17689fd067606fc385801d16de18dc128820904e6071c0de82ab0b5e05ec04088aa8017021c06f80b301ea00646fb888916f2028400584cb0595002e0188df71112221c584885f06760bdc2428385037e1c2c15985ed132e25fc62586bf1e3e002a07ac0df0032021c01882f70da622245bc885f111e334c4438b0901ea04e40a1c4cb037504e619d81bf02721c2c1ab8d3103b24a841a040f593e2146474e8979188e050a043c08713da064c868408781be021c07a8030810f037c07a80870326417207ac33b040e38cc0a384fb1125021e06f835f01ea1b4c44482f70166064c04382f5033e1b0426582b912e5067e369888716123c7c265819e85eb294c2aa8c1101a611c40e2803c810f0cec043419f92b2002c4b940f58da6221c584888916fa0bdc05986ef1322230c28c895f003225e412e815f0016193c5ae8eb10c0607e2005c6d3110e2c2431d8a59111e2cdc377825d161e057c0e18313154e03d43f8833303e200b4005405986e2016206fd1db01be2644268893881db0d2c0df837881bf0afc0768ddf0da6221c584819f05ea037c09c835d22ad0de6354921c81bf2c2491a80de85eb0014353419fa3b60e0c17a837901da377c3698889111e221c42f8a9b16120e2c91a819e87171ba47ab864306ae147c562419f8732340c0cf43858da6221c584888910be257c4b286e916763e7c78f838685eb0afc0df82f486f3064c15f41db867609ac824833f093e11c401e81db15a2224c1ca889481db03b415f42bb9cd6061c63540df9322269c73589ee81b30aec4e1405981b2128c06f805886d30d2c135878309c62f821afc33f0676127c238835594a6411c01e433f86761c2c90e8205081a177c1398cdb1e5903b619280ed067306fc17a84d481db00d419280310da6221c58481bf05ea3c0c180849d24d2390c076432588060c761368a2e860316bc2aa80f685f312041b442f582d612720c9c33b037e064c25d921c85d734544d342e7a55e0e02165c2cb13790aee5b382ba859727044b981bb21ed0aee4e08beb1ead0ae6307898b137e3aa47078b3d134206ec4ac42b398a22cec2868500855731447ab850d06ae0dec9528c04853326fc4ac915b188a2cf214bc00507dd05762a185fb02ba158a142c85f16f2308479f8b3a8507017c15f427fa0fa111c24f8b3284fb3c1c243427b99c626aa060c5550b5e0302112c23307b61a6a10ccda70da5084625d8b32828731447ab8643088604840a1420b8f76093a0d1c40b004a015602a80df21ad05ae24d83cd02d6390c0d141cb89aa022e24d808b07a615c484041a3a0fe09cc0708ecb0e1505ae7218f9b14f1050e0a18ac48263155c2d34109852a48d401840ff833604c2070c637007a34a424e81090e1503560f181150b8e019c11181b10dd203fc454885f1b8210044558c6d0d1a11c42a3837b0a1a03540aa834b0e1618bc062856317364a340d180b10461035623881e3022a171c033822303621ba407f88a910be3704200802501aa0dec28680e118ea22ac6368db50d1a08b4201818f0a8e104c0b581c1182218bc0628c910ac62e6c946823102b205ec11d801d05da06f20b5c7eb0456072c7078d9b05960e7c1928bde81ff088c0f181b10dd211c42e38c51254e14341ab837b01fe10b4608870b03820d2c1ce8e7b000a20fc100414988062c5209cc1bf02722c5419d8f030e3214341bd8429093504e60df870b02d61c6409c8f030326464c8638d310292336c2338034829306fc38581d9029209cc79641d9804a295418d4193837e1c2c90e862101ba081422d8cdb14ad05ae286850f037e1c2c251837b044a10b4200853b02d64a9c8638a49220e2f1471389d282d71ba425a89d2827306fc25187190e363c0c06e921d067e0e6207fc7030e0e082c1bd84a31572456206cc40d06f502be139836b03360aac15982d7015d034603382290362045400a8b530a8e458461f8bb30b9e31d42898219077212da02ac0dd1a9501061b1865d030619ea018c0b9027200c201cc045205d00c602a812700aa00e40d68033077e055412e822b008202e4387803100ce197c06883dd050e0b7402f8197045a30f407f88a881a30154018865f00ce0bd401c81ad03c600cc02080b9077e06641e180d103263642068c2f102aa0974115805f022a08b42a38fe309d2144c288889d124e405c2138c6d06c603642c7405386f2014a018c055007206b405c803102d603442dd8551174e0f0c0c9c4e904590346068805500721c3c0208193017105ae068805500721c3c02080b902d6064e0c9828682d7034401c8055006201041df80b90b7615445d383c302d6064e02f82f082d715442dd8ba706c2156c0d681e30e1e00cc00e815504560ad408a86490ad607040b5871706ae074c0c98141085e00f448b840b05cd064e1d48339039905ae12e88ab11522c8c36f841903721bdc127828f04fa356c0b540d180aa00e40d681e30e1e00cc1df815504ba08ac02080b901a2017c14381150ab6) (ReplayFast.packedGroup 6 0x16bc1168053032e078c52288ab0d1a008c176801d0806041c27b803d078209446b285668047014c11a401f8b5e002c100801f0362022c70d80cb003a100c083802306a9032e1168053032e04b404e819302120f7c0e0408b801602261168053032e12fc0c7405380a601ae3a084db0c5a2ddc27c8bec80a7014c192806a8103217c59d406b80a602c415f4053844601ac0058007045202041fd85bb057e0bb406a8361007a05040ee810b00a502060cc806b80d6020405d82be8103002c0f180c50362001c32f8229045a01ac0c782dd0dd2019c0aa8201021e046c26b406b810e002c062800705ba06c411486e90cbe019c0aa81e30402020408a810f08062c540df80e100d61c2c01b82ed0269020602f8339000f02040058007038a0962040c0070102002c028c05104b102060058155000e08c4062815f0362078c377803104020964002825d0102063c04481150302113c5cd849510a90226005800703b20962040c00b04020314118815503c631ec08a86490745001e005808100a2070400380a9016a0dc45fc4007800e0afa040c00b000e063c0aa803104020204044861b057e033c1b084f88113002c0f181b1022a192412e822d045603142a0835f03821bac73588ab115a1a346da86cb19a63e5c42c839f026502061418007801606c404080071e7608041808115037e01ae2018b15001603140f1849b093a1c2c1e0816b0bda3f9c0e08849161239aa005c2230015005e420873506ee1ca4231801700d63c2c34386e10616092c7c681b51d9901ae39a82d506ee21043948463189a3aec704879d025210241568fe90752054c2f4842b1629005e16a8841002e06540d9401f8e6a16bc065400b8016007c89981bf056d007e035800b003e02248e2808b226502260059133033201ae0059133003e01ac0058a1d140a261c0448a170a8617bc62580df12d9022600f806b001606fc0288089238901ae005803101a601ac89983c10931034e005801f000e44ca067c2ed09b61c2c1a783a103990226083811c803f4654005c00b02d2007c1a580cf011218bc28d409585c63f143178094819f05a400c801f8396486c00f81cb0016075c14b800b02d2072c00f80cf01a622ac09c890b099631b44df89c119323ce404841398c36071410891eb000a1082069c0cf003e072c0b4800b03ae04e400291eb12e20b14369888f1536071c628814324f209ec30d80d28287192438a871b0d7e0d5c2c4817b21862aa2069c2d701a642b4138819c8273002c00f81d7019e072c0b4836109f208243568e4d0e2a14342878bf9099626da067c01f039605a409c801f0016075c113401f8396486c00f81cb019e052c0b4800b0122417426583110531007e067814b0062002c4f882270da6223c4438a9b1612474400f8c1109f216840b740cf829600c40e5816900160d8427c814316ce335c28684a306f6350c79e81dd085e033a0a1c23b0396050a11dc14b006205a400589f106c213e4369888716120bac608801f84fe3144286801e8297002c0e281cb02d2052c14b41c58c360cfc27c84710389052e2a883610b76052a113ce9112f1072e0df800b0432072c0b4408b837e022a10cc1bf049908462dd84fe83af1ffc13780db01ba2ccc60881d709f1052e27c814a84130b547048d9d072220fa0b4c169057d081e1a58bd906d209ac1ca8319198603741a18b3309f230420e2c551038a103425341d9867e127c17a4169801606fc281414b87aa3672040c5510c36314a00fc6ff0421002e005801f13e602040a5834b0a7248620a5c01f001602040a580f524f5052e00580df010105262d781908103476c00fc0810016007c2738236803f007c1c140c3844e429200fc00b010208dc0ac81690292007c134814701b639340a58d03018607643538145060907661ab90ad254e22ac34685650782245a0a5c0350016020411b819b02963964856928b149106f60a2892e833f42b40ce41699ade02020a4c00b010205a411b40db86d63cb2040c00b0102036c07a81491351036e040800b01b6052600280df817600d206dc0df0102002c06d80f524f225c48e085430bde0b1441b40db8292037c0058081033e0e6468181bd1c9a26b42f780db0e2a071e2868bf924e106f604080f50015067e16d80348293037c040800b13da27c428c8d971d3a25e42a18c4b12be00d416d837f13dd03d67b7803481bf020400580df01ea001409cc0bb012103d606f800b00a20fba06fc0070103020415f40d9927a0b1c4b9408181020e0a043cbe9215a0dcc1b887dc810302040278f3b00150206005833b06d61ffc721885300a2020415a82e71e6234a460887d30c6d0206005836b04de3cb40e487ff00a2020442984850da622244478b7919a6021c1c283e709a2324c4a4408786d60cec16a87e11e620e941cc8d29047636b4608408193e214644a18d9712f22b14163821880a30dac19d8d388017037c00c800b13e6486400580810062037c0a480508103002c4f980df000e4862005c0df0032002c06f80b300621b4c4448887161229640438081009e132c06c408181be02cc00580310da622244438b0914b2021c0408f130102002c14b800b00621b4c06f80b31a1a22244438b0914b2021c04081a101ea1bac1f740f58da6221c52c8b091e3e18ec7a483150f560aec1f740879322)) (q (ReplayFast.packedGroup 6 0x261400bc5ed00c20a6a009c0f90ac63dd40fa83748023001c00b80130022088c14340118446027411180070016004c0d880c5035a005c0f18601031e08b427486f3112e2c2444f8cd3113a20ac34681550456024c008820104ba368c03e40118016001c00981ad018a055400b81e30c02063c11684e90de6227404981b10106004411880e501fa155416840119b6a1a34008409d802606c401880c5002e078c0c781550046227444b868d017a027423c80fd032d02f6003803102aa06b41188259117209bc5388228813b1f8416a80e50382030429f8d11045101f631d804f00be0a3422c84f1078e11f403e84968107001c0d6860102aa0cbc041891305421f84118401182be3a3470c801081270cb40b08e8480bf002c19e813f16ba228a011c007001606b430091a90dea0704190836b04de008c5c78317109208a40e4885d1ea1008e00381ad0fc22e3c11888b90451004e00380170026024c00b8013000e088c3914013804625cc009803101b20b1416d80908027001c0058023138e26f44b98017138622f44dd845f0da613b42778889111e221c1118b791646011459b8b0914b2272441e83ef1e3e0a3416581bb171e262c0098da30679008e84c8ebf0046017a04ac0070835024e1118d588093002c0248fbf0449022600580fa804700c401182c4802f088c00b81b1012600c404481548127088c003801702aa063c15f809100ba06b411680c50d1e06c426f81150112080404983510461024e005854104ce057c0d5408981220afc0448f6f00060702040c2d50101022e4a18f6f134d005e00b80310126022c4b94093802e00c475f808b858a022615f8439012102061a280e4802f005c4b989bd0d4a001c0058091057e271c4dd88bd00d626fc3698889111e221c591804515362c2452c883d08ca0fbc47b8597161e3dbc4c5406b818e024200bd0991d7e017c26589ef0446001c00585410996230c4fb8091057e44cc36980171112223c443895f16462a6c5848a59087220f420c8bb320ba29d42cb405f800e3afc15f80910996017c4fb88c3002e257a030c6630219017612f825d03823dbc100405189e20a92027c00b065e13cc0418322807f002c32e853c8067002c19788351949005e005815f1c5222245bc8b2316fa20f420c8f471c32093c00882de8027002c22e806112a9002e0198007800e004c076800700260d4c0038013002e0d2c03581bf0016078c3d8870b00ce08a406282dd0362013c374864304d60174155815911521e0c42f83950a3e174200bcb270115004e003834b007e004c6ce84f902f209b41db401380a2001c01f80890362004c1188017040208a404081c100d6078c73d88ab18da46cc08a826d18bd02261a58c430115020601f8007012a081a01fc051002608c400b8201000e0314040803f03c60bbc0d8808902e607043758093013a2fd408a409d8c92150458f4093807e0bbc0d8801303c608c410086c517ea04543248bb71cd502260408007067e076c27c816d1c650206111805105ba08a403380c5031e08b400b82010456001c0d886e900d6078c040817303820d7465e8e7b1c4e11a423588ab11522d247b280bc81030d2c135805d02b238cc145829119862ac41ca8c7f0125017662085631afe0e2a029c019057d001e02882ef000e014c10c805300a206c400380130462005c1008229164e078c32f805d037e04da02ec8ab18da46cc27e405380a2001c009805303260962029c05102aa004c11880c502be06c4003822d00ce08a416e86e9164e078c6498c41109229146288ad710ba065c2868a4901a1001e111809100a2001c02881b100a6024415f8155002e080412e8013046200c411486e900d6078c12c831100b9014e111809100a2014c003c03f000d017608a8f27031e11ec23e820104ba004c11882290dd202040f1817d00ce04541f9805d06ca0082040c7410c4a351a029c051031e055400b8201002600c403581b104521ba416e8067046203140af825d045a078c32f817d187231046d185210e290146035800a804f144432b8b7a803f0afc2708a3901520b5c1578e50802f01ac00f801702e208da00fc2230016005c00981d704b1005e111800b018a004c11681e30362005c1a5823702b2007c32f806704520b746208a451a02065c1ab81d50186396200fcd6f002f002c0d880c5002608c40f1815504b209bc06d81c9002e065c003865f04521ba46498d7f1589005e00581550362031411680130462078c00b90190451005e0058051002701ac00580890332002c009801f002e06c200fc00b004e08a4033809d018a007c08a8053090a002c0cb81e3045a0bc45228c5b00ba22a41c38080804f027400581e3003e04543248013018a08ac02981a1045a0bc40c981c10dd61c5445588ad0d1a31b4669900b02f6032c2f68a530552039c2a0802707261582065c271037e386c693870a8027002c00981268117002c17740138016078c00f8115011608a4320806704020314029819704560684374822d05e22914020928d066e22ac0f38c6d04820f643e287c90982004c66f409d80a60242045c00b024e002c045821d00a60bc41008197025a02740c98d6f038216b40aa408b8e1e002c00f8053032e063c23c82f106be033200fc01f0047155c072401f8016049c00580c5003e019c11482dd0116) (ReplayFast.packedGroup 6 0x1e3436480b7090e0d9c151807509a2028a015c6c90186070a00dc01312fa27bc00588c70d1e1b4c4448887164601145848a590aea119441e89ab051a21ac00d8963005620a4681854300aa011c02f850d0a220d34668840b08ba45fc4ca405f8016380a015c25d01d2265200dc00b0da622245918575107a119414687c70f521d9c12788871612223c59b8b7d02be017c4388aed04ba20a4239807b00350026003800b0d1e004c0088485130a28344fb8a230a821b4c444888f110e2de45be885f15362c2452c8bb3007e002401a84a501261b2483a80a105ee02944ce8f4906060c24025881d0f86073c05f85c700aa00ac7f383b5090601c43d7832114f100ae00586d3110e2c242a0888f15362ecc01f8a590d923d24184886706061fd43c5888916f22df483a861100560ccc14080c389a23e6205fc0070016288c50a91b701e20eec60c40a5800e283416a835902f643ac6b991b68143001c0058a0d0da622245bc8b7d01261b2483a888f1536221c584803f0a822ecc52c87eb13ee26cc6d0830300961e643e180a1133a485c57d8f7d017d0286003800b141a1b4c4438b090a82223c54d8bb313ee36840d0829504420f5c51c84068127002c0038a0d0da622242a08e0f105226cc12e80e9133900260038013141a1b4c447854111122df45bc8985119e0044242896b237e110400291050fb2108c0fc825d133a0024041c05522fe018625081a2805b002c30686f503ea158a004c007142a283464885f91602233c54d80f107620022009c2230106004c003868f054d00a60058b16802700440168083018601840498485002627b426289cf0b5e155c07b4013800e002c347918b0342117c369801309da2224447888709de2de4591804519a62c2469a86df1e3e0b4c017828d0f9a207401482850d3a14d409180a48027001c005868f2316068422f86d31112223c4438b79164601146698b0914b234d436f91a100261a6428e86c7083a228c34e80a50ca2193c0148f49022501860168003014201844d4800b0da6221c5848e030a1a2924883406180160284016808301861b4c4448b230dbe2de4001860100c23e8437a832f051e356c369888916f22c8c0308011090a350463d90128143001c005802d0106030c369888916461b7c5bc868f002212148c580a10d1634d423284ed051e356c065830713f9032e369888916f20e14063c15f1a81030e04186d31112221c5bc885f1612030c063800706020fd2063c0070106472c369888916f2217c4438b0918f6030e0038a030d1e28548b18455167631447ab821b0892105409081a6814b26b43f089968107020c4fc81a90016001c04189f911a2281450e8a23005a0044242896d238a057c369888916f22c8c41e84651e8e0a3c6ad80171a81024e18080348107024c041802d014a01f44f9803501861b4c00588cb0b0622244438b23008a2c2452c883d0aea119463089af051a13943f089991b46117405b848714220d5c02c867903c23c6a061c00b006a27cc46585ed05361834305817f13321b4c12e8889110e00cc0228b0914b2093c4d78da308ba0434189863f0a222dea052c0070106029450d40bd80160d746358b570915029600382e9080d020e041809380fa27fa013c0070016280c369888916461bd419688871612217c65384ef09da231401380a5047a141c5714083800e002c01685830022121403e8a1b119643144b389f30da6057c444888f110e2de45918b37161222e441e806108ca0854508824f051e21a46ad80470626144438a863f021a17b46a0407d826200d2030c00b0aea3d1c4af405f82be08541218ada805b001c2c18011090a261445b897b130e01844b78083034201f4005845f0c021b4c4448b230dea03e44438b091fe629644478cd30fd62de401684ed1b46024c02f81f5100a350203ec08300c2261c4c085a90342095c03e409d8016292c2e881eb092501f6003800b130225bc4bd88b7130a160c3698889110e2de45918b0914b201f437986f509ca03e44bc84ed1b46024c0f281f508de3fac2b1897112fe1b1c3318cf91e0e043401e848701ba08141ab85df2205024e00586d3110e2964584828d09261ea41318c6b1e0e061a041c06112de25ec00884850106002c003898508be1b4c4448b230c021bd407c88b7130e221c5848ff314b2223c66987eb16f200b42768f1f1b46001418a84931ab607d46a0402d801603e430080130d8e150c7a4805f0f2a1ef43f9883109ea00b40e8833106ba045c57d4083800e002c4c0897b12a61b4c4438b09111e2cdc4448b2316f201844b78987116e26142c1807d194e1bd4272832101f200144bc897109da368c24981f502ba08544bf84870cc60d5c0868daf01ba3c24102407d800e002c4c08a59161225bc4bd89850b0617b414d85f70cc604344b88d0d06ba3d2413e4061800e261c4bd898500221214030845f0da622244438b7916462c2403e80070016261430086f5116e1f844b88b810106062478f8457063d020e00389850c0222dc009853f01c901f60058007130a25ec4c3806108be1804369888916461bd419088871612217c272902b06d60acc69c897e80c32604040800700161b4c4448b2316f226044c3897b116e26144a9800512f240ac2ba826f06d6018465386f509de0c84249831902ba01544bf4061800e)))) (q (q (q (ReplayFast.packedGroup 6 0x12e2053c00b014d001e00384a8834f001c2034073801601ca0bec00b02f90676005852a832b001c172419380161a2a0c4c00b194d061600382a68307002c586417f80163c1a0bcc00b161d05c6003830e82df002c2d2416d80162eca0b5c00b11ed05a60038d2482c7002c5d54161800e0b620aec00b0895055e0058ca482a7002c62c414b801606e20a1c00b064505060058c748277002c95341398016308a09bc00b182d04d6005848c8267002c6e0412980161062093c007225d047600382868237002c5bd4117800e485a089c00b2341043e00391048217002c78f41098016405a083c00b0dbd03ee005883c81e3002c36540ed80162002075c00b105103960058da281c3002c69540db80161c5206cc00b0e2d03560038a1481a7002c38c40d1800e074a067c0071339033600381ac8197001c4c240c3800e253a05fc007138d02960038a1a8143001c506407f800e27da03dc007144501d6003850a80e3002c379406580161742030c00b0de9015e003896a807f001c4d9402b800e002c0d8822d02aa06b411585830056019c11480150d56011c025889d113e225c3468c6d10c62c246c68a3d18ea00fc40d871480971aac2a085751946119427282d3051a1f0c025850d0a22144c1bd833d0802387c51e821f251e2182025c00b16a6448c4548ea32509011e005854104be0114193803919f621544548bb3186600fc6d086b2805706c411684850b8e006c05b805519b6119c038401b800e002c2a08155035a08ac0e0825f008a0c9c42a88a9176600fc6d0831500960cf43c487c3003600ac37a82a1157e227444b81e90d961fa481f80eb1f3100ae005832704be1834015846509de225c19187e901d6498200dc007001606b40aa81c1064e08ac00d802b0dea0a8455f889d00f60584346845880571834282401b80160c9c12f84ef00fe0c8a004c223001225ec00989fb003627fc502905913da001c0058b0d14061b4c4438b090e2a04844448b230dbe223c54d8cd3118a23dc262846503fa2b8c147821f004f2044077401b8446006a012c055016e0694012401b801227b400380091406004c369897b111201144d480110036018402a908714f1006e003800b140628143ad89fd05362dec28980268013088c003800b002600241538edb177a1b4c44488871646217c5848a590036283450480a3008a20f4232860108be3c7c5f786f509ca0c841598a070056016401a402b8016015c10781e119a2103c58789948037001c0058009054e004c36988871612223c54d803f0a822ecc4448bbd1db6006c8318b7b0e2e10fc2898309102600ac17b859b04ba12ac414402b8016001c00980090da6223c54d888716120a9c2a08bb3007e3b6c5de801b20c62dec28985890e2e44145f781a106ba1aca00dc00b000e0a9c36988871612223c54d888916f22bdc52c8b231db6011441e84650f822fbc0448b0f00ca00d47b791da8013004c00880090036011c01589f902761b4c4448045136a2de457b888714b2223c54d8b37014a01d4050896d017e03a44cf40bf9b4a060c17940a18a82057c7c2407580161504369888910522de4591802d08ca028c169886f051e356c1278045090a01d47a58dbc80eb002c2a086d3111220a43c489b5110e29644478a9b16fa2de434784850b8e02844b680e9133e02dc1ab8cdb183610f403a86611b060d6a05bc05500c2055a052c25d133e13447b789508147002c30584ed194d00ae00586d3111215045bc8b23005a004c57b88871612223c54d8b7d002212147118bb311fe00ac2328089051e093c6d187890f56204401a84a5014602840c291d71785028636481c301423e62051c00b00221b4c009888916f22bdc2a08b23005a011471188871612223c54d8bb311fe00ac23280890a26368c38c8035094a0d5c14788110f5620a412d80a3034206145e188811fce0a6c05b8f3b1a19028e005825b00221c641ab80a3014a02de02a80611bb9029614d8c4b08d9028e12d8d0d1ca2455a015c00b0da6223c54d88871612222471180450a822de4591802d14b22df4242851d134e27c401a802b006620a4044824f161e2644045836b01422fa44af40a182be2c0435a83b5068d00ae00586d3111201144d3854116f22c8c01688871612223c54d825d13220284197802b1949028612e8991008a269c1b580890222435c6f540478016002400d85410da622245bc8b23005a004c57b888714b22c244478a9b002212144c389791c462ecc47f80a10d9208e42528047104a13bc4b8868b0dee0c8402a90b512de3d2419e830301461e8440281a102c63d32051c96f0d92254c222818105460eec03a84828143002c4bc801b00261b4c4448b7915ee2c8c2a080091052096c11c8047104a13bc4b8868b0dee0c84049c055063208bc66d837100e310341a64047801625e44c385410da622245bc8b23005a221c584888f153602242898da116f625c453f800b1c4625e404484931b4632944b7802b89ca016402a837c803700240098a0f179a006c0088485002625f401a89ef001601144d584a50d1e1b4c4438b0914b200ac22e89951ede1da2015c00b164620f4463857508ca0a3443586d3110e2c245bc86c50056011c2fb8d8d091a3faa015c00b164620f4463857508ca011414687a9051e1e2401581870da6221c52c8b090ff2) (ReplayFast.packedGroup 6 0x46c013ccd315362c2428885130c9214dc01481f3062a166c0c08026809302e40018a091332259c369825d03024774447888702b60d941b18b3715362c240ae804c8073088c010800500720b1407a89708073000c0c28021000a0a54059803912f2230c73089ef13e6022c4af811b0da6060c4e685171112223c44385150b362c8c6698a9b1612041c1ec85450066012201cc0f500060614010927b196a060c26283571d424842010c22301be00c40d08003030a00e40b4807f014202940c180210da500e606f8017006200e401289788073037c00b800301a2061401882ed034200e44618e6113de27cc4c881830da609741b183571112223c44380331646334c5848107008e104c1328232808f0a3425e81650d3500e606f80170062009600484cb033206ea010c88f110e046c6698b090a6e07ca00bc003030a00c40108017022e02840c180a4804300c4001897d12de26044b8835d0305005e0018185002e39844d380391321005e001818500620024265819920ba0fbc7548038800f4abc26681548007088c0358021000e00c415a80170b3a000c0e0826f0489000e0358021000e00c40408155000606c200bc06b03620084003803101020e040aa82c3025a08b4066829500220314129815f008e07047b78017004a08a47f58a3f009501ae1118021000e00c404082c5056a00144b8806983360d62003c223000e08d40348007010e0bc4116811503620554066802100620ad4041800503820dac03b812b031e13a40358229002a149413b8cae80d716cc035408385120242034c007010e04540cb80c50a82004411681b102aa0334010803100d200140e0808302e208a40538bc8810f001c01a406b80d61532034c5c10321001e0038021006201a40aa8021025a0b0c1188087006101a65fc837101523dbc05a81c0800f001c05b802100620b9c15a8257031a3072003c0b7000e0832015cb23104a36840444007816e0084163894512a2250c4a3802105ce129401880e90a820b1c45980c3255e00c414a8069000e097c42a88a911fe05ac6d08315067a2044015889d01e2475c11040b7804200c40548bf91ede0dc4018892b016a0b144b8402184460082037c5ed031101ae1e7908722fe017c06e8c0c805f256405e89c080430084035802f218e008202ac311057d0086017806f01c2001405b8155036207040c7822d019a024415f805d1ede16cc01088a916460154033900c804308042d980cd09d204540b580e500aa08a403383f30a8e0d8c084847b08fa008202ac4e900a902de037913301c2001403780bf01f627bc4bc807f134e1b4c447888715362c2452c80b701a626440ef817901b628a207dc06f01c2001426580be81db067449a40bf8d1e25cc4df89a10da6223c4438b37161229644dd816b12b202fc04882bf09a23dbc4c591c903be05e40ad804d8626122402640e180de038401740558c260154190908702c6068c0ac84350b01015602a8a7881c3095c2da8105057d034e1b580d281b712940b7835701a7015440640c787123df2060c4cb017d01be037802f0332001488881c0816f27bc4f8819d12bd01be037802f016e44448e240b780de001405b40bd8da6223c4438a9b1612067205bc02f222226ac4ab86d3111e221c54d8b09033a04bc4d640af89a2030a037c02f146237ec31a8453094200f202fc36b192d00be111801a805703ec2ba84650519008e066832700de2ee410083570249006e004802b032e06c41168155018a0334008801b03c60474057802304520b7409a8a4480470bc40d8822d0046225c584805e804703340f187c10c0208ac24280fb0aea1194030824f051a00bc19087a71016008c45588ad0d1a31c466985330402097406387c7016e1a546ab8240816f194409f818706ca0a7a011c0cd03c603ec115857508ca0a340918023040102be0f182f10362055406681c104b2011403788a90402314416a80c10451006e004802b032e0bc40d8822d02aa0314066822b0022006c02381c1002e009411482dd0096227444b868d161222e40a980db0462195c040820104ba0384076833d08fe0be2025c0c502aa03340088197002e009411486ab05ba08ac0ca857508ca093c02588ab11521a347f58279098203aa025c0cd018a15d40aa8011002e009411486ab0456119412780db026208f41008111015d005e00b80cc808f06c40aa80cd00de0014040820080370554066822b090a045400d82f7008e00941148015226e22a4591804a804b02dc63084e50049011e0338047016f225c58480d306ae02da023c0cd0c161834033854104561194127808304020974020804711561304078404782d60384189401b82aa03340e0801b0bee194c023402b80120334062802b03c61804068811d036208b40aa822b017a07040b3823102be2afc190832d065e06b411482dd0cbe324c6208b7902ea21d410080e5073506b611680bd18f607020bac36b04de3dbc85a831710a607ec1d54167818a08b408e80cd03c606c4180822905ba04d4628850d149104d63558601115622a4620868d026a363a05ec0cd03c6011444187df115208c407e81b1019a1f041008da1170202f2098c0e5047a036c06c851102e900ae00480c5002200ac09881148017002c0b3416580160592020c00b008106ae005863a8247002c09141a98016)) (q (ReplayFast.packedGroup 6 0xc003927f000e44cc369888916f22bdc443888f1536001c1f791d9164611bc5848b791c461504004802b0c7e2fdc73089bb001e17b46d78fe701ce0f140d4824e801f000413485590bc61794206814d215a0c12003c4a5000e004400786d311122de457b888714b2223c54d8b23003a0084507899f13f231bc4b68c2b0a82098c05188251de231dc540828d089a11d2010c6d311122de457b888714b22c244478a9b004227ec4b08ba913250086591846f004227bc4ca814f014620946d0826302fe14442e44021964611bc015895f1752264200ec0010da622245bc8af7110e2c244478a9b135626244da8957134e26a477880e502d6165c2778157064209b489f9156802300fc03d807f019e1b4c4448887161229642688072801f001c007801080370c74009c4a116dd003e00981a10da622240068b230536340c0c98383000a2c8c030832906562de42b18f75001d004e000808d1fa608fc25082e0802326ac45d8989136a269c4d485410da62224447888716f22c8c54d8b09005a05b4072859709de064c006cd6f0001001e003807f002202ba004c0010da6221c584826921d603640bd83570609001e00386d31112221c584888f153600240064011800206f45a1400980022de457b8b2304d20b3479d829b1a06064c004806113f628144f689fd06560ca40b684ed018d00364d589b512ae067479d89ac800f1b4c44488871612223c54d800700022de457b8b23059e09a45178411082612841b884ad0536340c004806113f628144fe832b065205b4063400980022c8c5bc9009140e285c4f8802d0055001e00082cf04d226a45178411201212841b884ad1359001613a80008007030403f40018446000c0028031001a000411682b502aa06c4003819700120072003c00100060034002803100c608c400d80068007088c00080cd0006078c0628601000a00c400681550362004c1788011000e08c43f08023038100460008011000a00c400682b50292007603482588027004c006401b9ede0962009c0050062000407e8dfd000e08c2006c2230002000c08e80051ba600c2002c223001a0244006800500aa006a006c005218e006a004c0cd0fc20c340e0863f03ed001600d8001045a000c0d881e302aa08ac06681150c92001411882590012065c1788c3d115622a445684bf18e231b45918cd3031e0f64232810703fa0f44127828f0982010c078853f080a080457c8001036203340b08c61064217b471b805e8013002415f8009000600040028259046206c40f181150c92034400d81551ba60804109825d030204e41ab800102aa03340018c0f07a201e4721849b09ca050c190831b03f60e9a004c4a500060004002825903c6045411881b10c92006c2ad80d1045a055411580cd00ba3dbc100818102fa04e41ab83650026063c02781810c92002445588a918da2c8c63b8107029615240068020801319240b5801d062a0024408889d18da03ba009c00102aa017400181e30456033460783d1146201e42a984e502860c84197832d01920dbc09b85ed095e04342bf82031e410016000801b045a00140cb84bf05fe063a002c00500260afa010c4e90c92002c303846b026d002e127828d051e00746ad88ab073e002a009c001019a08ac0aa800303c606c4116801b022a00140c7805d0176004c100401d81ca0072009c04f09d20684324801310ea22a40fe81ab008e18241968ef903de058a009c04f09d219242ad8b23020e00240a5824f051e356c009801d11560e7c075800b0a92003200ec1ab02d60cf2009c01d0b760bb41b2813902f63612002c199003500061118035004200140008031058a22d417340018002004c16080010622004a010c001004203f401840218002004c86380d6802f182434a81f100c10026083814b02520a32000c021034e0084001800102a2002400b8979118627bc4f9899112be41ac4a186d304ba03cc0ad91dd1112223c443803316462a6c52c82a3013602641248c770a920d6c147860700e2107475840178012000411184d1004d0026111802107ce008411a8003030a0684010800102a2129400488c31cc227bc4f9899102361b4c0c1825d02422224447888706c600cc5918cd31612041c0238607098d0026010800102a2009400b4001844600841f38021046a00e4004802105ce000c06881850052398411389ef0236000428689f102ea0c84843815709ca12b2014c4a5007200240108005000606143b482e70051002601082e70012001400181851412259c369888f110e2a6c584819d14221544001818519ea49ea01cc003030a008401c82c70992066415f40398006061401c86d31112011407489a6807300e4010876903060d5c5f440398042000c8ed4021804200e402480cf0446032c162805700060284369888f153609744438a5903020a8c04b818502d2046c2c6850d14ca049a024c2230042000c01c80cb058a06140b4810f02363dbc0934039804202cc01c8223004f02e40018005030a009c4618e6113de27cc4c8895f20d6046c3698183013e0484447888706c62a6c584815d1141009e05c800300923b1c4be8981098a046c6fb8183111e009c44340498172012402684c5009501364ca896304ba1b4c0be8033110e056c58480e50216334430384ed0311012e05c80298da619240c1888f110e) (ReplayFast.packedGroup 5 0x3cec114402b802e014c5e4401f8076007c02180470026012c01e8255005601d200fc049009a12840254019800608aa00bc0cd0007088c02d8017005e000c00c8045048e377a00bc02f002e00641604017807e017c00f86d3111e2a6c669888910be2c8c00182f711a2283c8e38a17143a09840c4806114c60504099801701f23a8c20b820a807f017c00f86d3110e2c24017813b06ae000c00c8035008a01ac01f81fb01a2450203bc40b0c3a2e3200fc6d3005e000c022801f00be133c03b405f80060a4c017401f805e000c022805f071a007a03bc8871612223c54d801900060bdc4a8894701da252202fc019025e0afa017c02f00b700640d3402f80e2016c03d401f8032000c17b801f139200bc4df405b80060034681829b00ee006402e8ddf0032016c1c1405d806a017c0a3805c80f7006415f407986da0784035405b83121b4c272888900b6126a03bc07300050016002809c8003023c000407585f60002039c119000101c691a800080df062c000406b8d6e0002034cfc50001018e0ff800080bb085c00040578162000202ad0d30001014e8048000809f0d0c000404d9fa60002025d0970001012689f8000808f3784000404590f60002021c2cd000100fe5268000807709a4000403984d6000201bc005010900d619a800080670b8c0004031964601c200cc001000603d400c402d80020cd41358092803f2564164893c800700d40008003003e00b400c8dde805b0004029801b8036000200fc003056a0004134801f21a6004c6f0909722a200f410182fb0057119c3ee40038056000c0008b650032069a015c223005a00ac15f402d800600ac01680ad006900b60008003005600b416680ff000209a41668de10aae292400980f701a2376c84b81b722a100ae000801900060b8c134819f006200b401580908063119c5fc402b80020b8c134819f07c62b0486381af16860c840a2813d005500b603e80038446000a015c6d3164a044a014cb3f0001002621d80008007002403d80a1000600a40b480a50056046c0c18357022e0344012812680570024001800f034d00a6004803f0006025400080a103fe015c03d8011019e28dc06a8bf3072d009e1e980268013002401a401180020b341348010804f128424d4025800209a4166801d031600ec72c8e51163a02ac6918dc702ee372a004c001001200840294023800200f403a81ed1d36128c1f5921280430004134801e803b00041668269006e0d240818fc30d3d00260048002802337840c584a10a11003e0718000801300041e88a31181e004c04784e500dd001e279832b08c1000e01a80010006001c0294003800e))) (q (q (ReplayFast.packedGroup 4 0x1400181e2800b01c41118005000e0242007d087196e0374661804f007900160018007036204540028035005a08a403380150a8e08b4006c003002e00e40c784e9201a249c44f835710c6003418b40058006001c0d88115038200141148067002a08b4004c0030032005c2a3818f09d24034493889f112e218c584806502d60bf41c783ed021100160048004800f000c002800f025a00140089111000d00360e48064800f000c00280630462080415e8115030206c40e0817306ba04e40978014800b000c003822d0362045402e8201003608c400682291a0e31b445580030032005c062889d0aea218408a85410452019c00a8193032a13bc002401b80e6001e001822d022a03142a081b10382007c10081730036063c01582310302008445588a9097e31b40788b2318ee162c23d80070cb6047a015c057057d001e0018017018a15d40034021802e000c00c80c50a820144020835d1b4205ac18f83130612204c003889d18da03c421384ab1739001e001801700320314003846f049d006e001801f02e608040e0822d0362045400d82310042015409640218006005c00c80c5008206041ae82bd0d5e04e43ef8c710cb62de459188ab1de215d44128da10b91007e00f80910042007e00181b1022a000c062803b008608b400f81970056) (ReplayFast.packedGroup 3 0x4522005c017000e000c002811d0aa200040c78011040208b408a81b10c9217b43048607005208c40c0800b025a0af4009807906e2016403b80230202003c0d2834c8027000c10081c102e64892005c003000a04740d88115016600cc005807700d1002e0018017000e006427482010c921f040e081731cd62ffc195800b11560a3c6388789205a01b401b40018006004410080050006005c08e83d1022a0664009849b181e08c4000884709ca06042f68eed056200c442a4011800e001400180d1023a04540d88649003a01bc00880910006001400b822d031e13a40128c8906ae12bc493401180060014013811c800f)) (q (ReplayFast.packedGroup 1 0x1400b80030c9212bc11485470012070401a800c8017001c00b8003000a08b4000818f09d2004410081150362192408e800b124e0d5c1ae81c100ee) (ReplayFast.packedGroup 0 0x1c41118003045a04540d88001000a002c0484005800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472616 : (runProg 6 (evenMask 217) (s2472616,get4 s2472616 0) p2472616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h45 h52 h58 h59 h64 h81 h96 h100 h105 h112 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472616 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u70 Z1093 70),Z4150,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1852,Z2764⟩,⟨⟨Z437,Z3837,Z437,Z437⟩,(R Z1292 u58 58),(R u57 Z2080 57),Z2850⟩,⟨⟨(R u70 Z668 70),Z3985,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1451,Z2365,Z3204⟩,⟨⟨Z907,Z4059,Z907,Z907⟩,Z1573,(R Z2593 u122 122),Z3388⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3690,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u7 Z1129 7),Z4166,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1923 6),Z2787⟩,⟨⟨Z493,Z3878,Z493,Z493⟩,(R Z1345 u59 59),(R (R Z2168 u105 105) u122 122),Z2887⟩,⟨⟨(R u7 Z706 7),Z4005,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,Z2422,Z3246⟩,⟨⟨Z951,Z4079,Z951,Z951⟩,(R u96 Z1629 96),(R u100 Z2676 100),Z3489⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3763,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1184 u32 32),(R u7 Z1965 7),Z2807⟩,⟨⟨Z556,(R Z3921 u45 45),Z556,Z556⟩,Z1385,(R u44 Z2226 44),(R u57 Z2924 57)⟩,⟨⟨(R u96 Z777 96),(R Z4023 u45 45),(R u96 Z777 96),(R u96 Z777 96)⟩,Z1514,(R u57 Z2490 57),(R u96 Z3305 96)⟩,⟨⟨Z1000,Z4118,Z1000,Z1000⟩,Z1693,(R u100 Z2692 100),Z3522⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3805,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1226 57),(R u71 Z2003 71),Z2830⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3959,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R u96 Z1412 96),(R (R Z2327 u105 105) u125 125),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z863,Z4041,Z863,Z863⟩,Z1550,(R (R Z2562 u52 52) u58 58),Z3339⟩,⟨⟨Z1045,(R Z4134 u45 45),Z1045,Z1045⟩,(R u100 Z1777 100),Z2742,Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3639,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u70 Z1102 70),Z4154,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1880,Z2768⟩,⟨⟨Z459,Z3859,Z459,Z459⟩,Z1312,(R u44 Z2119 44),Z2856⟩,⟨⟨(R u70 Z676 70),Z3993,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,(R Z2379 u112 112),(R Z3208 u125 125)⟩,⟨⟨(R Z924 u17 17),Z4063,(R Z924 u17 17),(R Z924 u17 17)⟩,Z1579,(R (R Z2616 u52 52) u59 59),Z3415⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3703,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1144 71),(R u70 Z1938 70),Z2792⟩,⟨⟨Z510,Z3882,Z510,Z510⟩,Z1360,(R u44 Z2179 44),Z2892⟩,⟨⟨(R u71 Z721 71),Z4009,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,(R Z2429 u112 112),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z962,Z4083,Z962,Z962⟩,(R u96 Z1636 96),Z2680,Z3500⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3775,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u96 Z1191 96),(R u7 Z1973 7),Z2811⟩,⟨⟨Z565,Z3929,Z565,Z565⟩,Z1395,(R u44 Z2233 44),(R u57 Z2928 57)⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z4027,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,(R u96 Z1519 96),(R u57 Z2502 57),Z3318⟩,⟨⟨Z1004,Z4122,Z1004,Z1004⟩,(R Z1715 u36 36),Z2704,Z3547⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3818,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1246 121),Z2019,Z2836⟩,⟨⟨(R u6 Z635 6),Z3967,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1416,Z2341,(R u57 Z3116 57)⟩,⟨⟨(R u81 Z873 81),Z4045,(R u81 Z873 81),(R u81 Z873 81)⟩,(R Z1558 u32 32),(R (R Z2567 u52 52) u58 58),Z3353⟩,⟨⟨(R u6 Z1063 6),(R Z4138 u45 45),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1798 u67 67) u97 97),(R Z2751 u125 125),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3645,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1113 7),Z4158,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1901 u69 69) u97 97),Z2777⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3863,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,(R Z1320 u122 122),(R u44 Z2128 44),Z2862⟩,⟨⟨Z686,(R Z3997 u45 45),Z686,Z686⟩,Z1462,Z2390,Z3227⟩,⟨⟨Z929,(R Z4069 u112 112),Z929,Z929⟩,(R u96 Z1617 96),Z2626,Z3437⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3743,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1152 71),(R u70 Z1946 70),Z2797⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3900,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,(R Z1373 u123 123),(R Z2196 u59 59),Z2900⟩,⟨⟨(R u71 Z729 71),Z4013,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1502 u32 32),(R Z2433 u112 112),Z3291⟩,⟨⟨(R Z976 u52 52),Z4087,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1644 1),Z2684,Z3508⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3783,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u96 Z1200 96),(R u71 Z1988 71),Z2815⟩,⟨⟨(R Z578 u108 108),Z3937,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1404,(R u44 Z2242 44),Z3052⟩,⟨⟨(R u81 (R u65 Z834 65) 81),Z4031,(R u81 (R u65 Z834 65) 81),(R u81 (R u65 Z834 65) 81)⟩,Z1525,(R u121 Z2519 121),Z3323⟩,⟨⟨(R (R Z1027 u5 5) u17 17),Z4126,(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,(R u100 Z1733 100),Z2722,Z3563⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3825,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u121 (R u81 Z1257 81) 121),(R u100 Z2038 100),Z2840⟩,⟨⟨(R u6 Z644 6),Z3975,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1420 96),Z2346,Z3178⟩,⟨⟨(R u81 Z880 81),Z4049,(R u81 Z880 81),(R u81 Z880 81)⟩,(R u96 Z1564 96),Z2579,Z3375⟩,⟨⟨(R u6 Z1071 6),(R Z4142 u112 112),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1837 100),Z2755,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3665,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1122 7),Z4162,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1915 6),Z2783⟩,⟨⟨Z477,Z3874,Z477,Z477⟩,Z1328,Z2161,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z700 7),Z4001,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1477 u125 125),(R Z2404 u45 45),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u81 Z937 81),Z4073,(R u81 Z937 81),(R u81 Z937 81)⟩,(R u96 Z1622 96),(R Z2645 u123 123),Z3446⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3756,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1158,(R u70 Z1951 70),Z2803⟩,⟨⟨(R u44 Z540 44),Z3909,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1378,(R (R (R Z2220 u105 105) u108 108) u123 123),Z2909⟩,⟨⟨Z739,Z4017,Z739,Z739⟩,(R u96 Z1510 96),(R u44 Z2446 44),(R u96 Z3297 96)⟩,⟨⟨Z992,(R Z4114 u45 45),Z992,Z992⟩,(R u1 Z1653 1),Z2688,Z3515⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3789,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1212,(R u71 Z1997 71),Z2821⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3947,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u96 Z1408 96),Z2317,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z845,Z4037,Z845,Z845⟩,Z1545,(R u121 (R u81 Z2532 81) 121),Z3328⟩,⟨⟨(R u81 Z1037 81),Z4130,(R u81 Z1037 81),(R u81 Z1037 81)⟩,Z1760,Z2726,Z3569⟩⟩,⟨⟨⟨Z421,Z3829,Z421,Z421⟩,Z1274,(R u57 Z2067 57),Z2845⟩,⟨⟨(R u6 Z653 6),Z3981,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1430,Z2360,(R Z3182 u64 64)⟩,⟨⟨Z889,(R Z4055 u112 112),Z889,Z889⟩,(R u96 Z1569 96),(R Z2588 u122 122),Z3382⟩,⟨⟨(R u6 Z1077 6),(R Z4146 u112 112),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1848 100),Z2759,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u70 Z1095 70),Z4151,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1858,Z2765⟩,⟨⟨Z440,Z3839,Z440,Z440⟩,(R Z1293 u58 58),(R Z2086 u45 45),Z2853⟩,⟨⟨(R u70 Z670 70),Z3986,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1452,Z2372,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z916,Z4060,Z916,Z916⟩,Z1575,Z2594,Z3390⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3696,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u7 Z1130 7),Z4167,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1924 6),Z2788⟩,⟨⟨Z496,Z3879,Z496,Z496⟩,(R Z1346 u59 59),(R (R Z2169 u108 108) u122 122),Z2888⟩,⟨⟨(R u71 Z714 71),Z4006,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,Z2424,Z3247⟩,⟨⟨Z952,Z4080,Z952,Z952⟩,(R u96 Z1633 96),Z2677,Z3491⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3767,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1187 u32 32),(R u7 Z1967 7),Z2808⟩,⟨⟨Z558,(R Z3923 u112 112),Z558,Z558⟩,Z1389,(R u44 Z2227 44),(R u57 Z2925 57)⟩,⟨⟨(R Z787 u112 112),(R Z4024 u112 112),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1516,(R u57 Z2493 57),(R u96 Z3308 96)⟩,⟨⟨Z1001,Z4119,Z1001,Z1001⟩,Z1699,(R u100 Z2693 100),Z3524⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3806,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1229 57),(R u71 Z2004 71),Z2833⟩,⟨⟨(R (R Z628 u69 69) u73 73),(R Z3961 u45 45),(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R u96 Z1413 96),(R (R Z2328 u105 105) u125 125),(R u57 Z3106 57)⟩,⟨⟨(R Z866 u17 17),Z4042,(R Z866 u17 17),(R Z866 u17 17)⟩,Z1552,(R (R Z2563 u52 52) u58 58),Z3341⟩,⟨⟨(R u81 Z1048 81),(R Z4135 u45 45),(R u81 Z1048 81),(R u81 Z1048 81)⟩,(R u100 Z1778 100),(R Z2747 u125 125),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3641,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1103 70),Z4155,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1886,Z2770⟩,⟨⟨Z460,Z3860,Z460,Z460⟩,(R Z1317 u122 122),(R u44 Z2121 44),Z2857⟩,⟨⟨(R u70 Z677 70),Z3994,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,(R Z2381 u112 112),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u81 Z925 81),Z4066,(R u81 Z925 81),(R u81 Z925 81)⟩,Z1586,(R (R Z2618 u52 52) u59 59),Z3417⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3710,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1146 71),(R u70 Z1940 70),Z2793⟩,⟨⟨Z519,Z3883,Z519,Z519⟩,(R Z1370 u123 123),Z2181,Z2896⟩,⟨⟨(R u71 Z723 71),Z4010,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1491,(R Z2430 u112 112),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z973 u52 52),Z4084,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1637 96),(R u100 Z2681 100),Z3501⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3776,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u96 Z1194 96),(R u7 Z1976 7),Z2812⟩,⟨⟨(R Z575 u108 108),Z3931,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1400 u32 32),(R u44 Z2235 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z4028,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,(R u96 Z1520 96),(R u57 Z2505 57),Z3319⟩,⟨⟨Z1013,(R Z4123 u45 45),Z1013,Z1013⟩,(R Z1716 u36 36),Z2707,Z3548⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3820,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1249 121),Z2025,Z2837⟩,⟨⟨(R u6 Z638 6),Z3969,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1417,Z2342,(R u57 Z3118 57)⟩,⟨⟨(R u81 Z875 81),Z4046,(R u81 Z875 81),(R u81 Z875 81)⟩,(R u96 Z1561 96),Z2568,Z3355⟩,⟨⟨(R u6 Z1065 6),(R Z4139 u45 45),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1828 100),(R Z2752 u125 125),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1116 7),Z4159,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1905,Z2780⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3866,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,(R Z1321 u122 122),(R u44 Z2130 44),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z694 7),(R Z3998 u45 45),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1465,Z2392,Z3231⟩,⟨⟨Z931,Z4070,Z931,Z931⟩,(R u96 Z1618 96),(R Z2641 u123 123),Z3441⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3746,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1153 71),(R u70 Z1947 70),Z2800⟩,⟨⟨Z527,Z3903,Z527,Z527⟩,(R Z1374 u123 123),Z2214,Z2906⟩,⟨⟨(R u71 Z730 71),Z4014,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1505 u32 32),(R u44 Z2436 44),Z3292⟩,⟨⟨(R Z977 u52 52),Z4088,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1647 1),(R u100 Z2685 100),Z3509⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3784,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1202,(R u71 Z1991 71),Z2817⟩,⟨⟨(R Z579 u108 108),Z3940,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1405,Z2304,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z4032,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,Z1526,(R u121 (R u81 Z2523 81) 121),Z3324⟩,⟨⟨Z1032,Z4127,Z1032,Z1032⟩,Z1736,Z2723,Z3564⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3826,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 (R u81 Z1260 81) 121),(R u100 Z2043 100),Z2841⟩,⟨⟨(R u6 Z647 6),Z3977,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1421,Z2348,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z882,Z4052,Z882,Z882⟩,(R u96 Z1565 96),Z2580,Z3376⟩,⟨⟨(R u6 Z1073 6),(R Z4143 u112 112),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1841 100),Z2756,Z3599⟩⟩⟩,⟨⟨⟨⟨(R Z163 u36 36),Z3668,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1124 7),Z4163,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1918 6),Z2784⟩,⟨⟨Z480,Z3875,Z480,Z480⟩,Z1333,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4002,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1478 u125 125),Z2419,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u81 Z939 81),Z4074,(R u81 Z939 81),(R u81 Z939 81)⟩,(R u96 Z1623 96),(R Z2646 u123 123),Z3470⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3758,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1163,Z1952,Z2804⟩,⟨⟨Z548,Z3911,Z548,Z548⟩,Z1379,(R (R Z2221 u108 108) u123 123),Z2910⟩,⟨⟨(R Z760 u32 32),Z4018,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1511 96),(R u44 Z2448 44),(R u96 Z3299 96)⟩,⟨⟨Z993,(R Z4115 u112 112),Z993,Z993⟩,(R u1 Z1655 1),(R u100 Z2689 100),Z3517⟩⟩,⟨⟨⟨Z315,Z3792,Z315,Z315⟩,Z1216,(R u71 Z1999 71),Z2823⟩,⟨⟨Z610,Z3949,Z610,Z610⟩,Z1409,(R (R Z2323 u105 105) u125 125),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z856,Z4038,Z856,Z856⟩,Z1546,Z2541,Z3331⟩,⟨⟨Z1039,Z4131,Z1039,Z1039⟩,Z1763,Z2729,Z3570⟩⟩,⟨⟨⟨Z424,Z3830,Z424,Z424⟩,Z1280,(R u57 Z2072 57),Z2846⟩,⟨⟨(R u70 Z661 70),Z3982,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1433,Z2361,(R Z3183 u58 58)⟩,⟨⟨Z898,Z4056,Z898,Z898⟩,(R u96 Z1570 96),(R Z2589 u122 122),Z3384⟩,⟨⟨(R u70 Z1086 70),Z4147,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R u100 Z1849 100) u108 108),Z2760,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u70 Z1099 70),Z4152,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1864,Z2766⟩,⟨⟨Z442,Z3854,Z442,Z442⟩,(R Z1294 u58 58),Z2117,Z2854⟩,⟨⟨(R u70 Z673 70),Z3987,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1453,Z2374,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z919 u17 17),Z4061,(R Z919 u17 17),(R Z919 u17 17)⟩,Z1576,Z2607,Z3412⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3697,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1139 71),(R u6 Z1925 6),Z2790⟩,⟨⟨Z506,Z3880,Z506,Z506⟩,(R Z1347 u59 59),Z2170,Z2889⟩,⟨⟨(R u71 Z717 71),Z4007,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,Z2425,Z3257⟩,⟨⟨Z953,(R Z4081 u45 45),Z953,Z953⟩,(R u96 Z1634 96),Z2678,Z3495⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3773,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1189 u32 32),(R u7 Z1968 7),Z2809⟩,⟨⟨Z561,Z3925,Z561,Z561⟩,Z1390,(R u44 Z2229 44),(R u57 Z2926 57)⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z4025,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,Z1517,(R u57 Z2496 57),(R Z3311 u112 112)⟩,⟨⟨Z1002,Z4120,Z1002,Z1002⟩,Z1701,Z2695,Z3545⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3816,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1232 57),Z2005,Z2834⟩,⟨⟨(R (R Z631 u69 69) u73 73),(R Z3963 u112 112),(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,(R u96 Z1414 96),Z2329,(R u57 Z3110 57)⟩,⟨⟨(R Z868 u17 17),Z4043,(R Z868 u17 17),(R Z868 u17 17)⟩,Z1553,(R (R Z2565 u52 52) u58 58),Z3351⟩,⟨⟨Z1057,(R Z4136 u45 45),Z1057,Z1057⟩,(R u100 Z1780 100),(R Z2748 u125 125),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3642,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1105,Z4156,Z1105,Z1105⟩,Z1892,Z2771⟩,⟨⟨Z463,Z3861,Z463,Z463⟩,(R Z1318 u122 122),Z2124,Z2858⟩,⟨⟨(R u70 Z679 70),Z3995,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1459,Z2382,(R Z3210 u122 122)⟩,⟨⟨(R u81 Z926 81),Z4067,(R u81 Z926 81),(R u81 Z926 81)⟩,(R u96 Z1614 96),(R (R Z2619 u52 52) u59 59),Z3424⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3718,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1148 71),(R u70 Z1941 70),Z2794⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3884,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,(R Z1371 u123 123),Z2185,Z2898⟩,⟨⟨(R u71 Z726 71),Z4011,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1499,(R Z2431 u112 112),(R Z3261 u125 125)⟩,⟨⟨(R Z974 u52 52),Z4085,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1638 96),Z2682,Z3505⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3778,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1196,(R u7 Z1977 7),Z2813⟩,⟨⟨(R Z576 u108 108),Z3933,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u96 Z1402 96),(R u44 Z2236 44),(R u121 Z2943 121)⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z4029,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,(R u96 Z1522 96),(R Z2511 u17 17),Z3320⟩,⟨⟨Z1019,(R Z4124 u112 112),Z1019,Z1019⟩,(R u100 Z1730 100),Z2713,Z3550⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3823,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 (R u81 Z1251 81) 121),(R Z2033 u36 36),Z2838⟩,⟨⟨(R u6 Z641 6),Z3971,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 Z1418 96),Z2343,(R u57 Z3123 57)⟩,⟨⟨(R u81 Z876 81),Z4047,(R u81 Z876 81),(R u81 Z876 81)⟩,(R u96 Z1562 96),Z2570,Z3372⟩,⟨⟨(R u6 Z1067 6),(R Z4140 u112 112),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1829 100),Z2753,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3661,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1118 7),Z4160,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1912 6),Z2781⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3868,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1322,(R u44 Z2132 44),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z695 7),(R Z3999 u112 112),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,Z2399,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z933,Z4071,Z933,Z933⟩,(R u96 Z1620 96),(R Z2642 u123 123),Z3443⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3749,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1155 71),(R u70 Z1949 70),Z2801⟩,⟨⟨Z529,Z3905,Z529,Z529⟩,Z1375,(R (R (R Z2217 u105 105) u108 108) u123 123),Z2907⟩,⟨⟨(R u71 Z732 71),Z4015,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1508 96),Z2437,(R u96 Z3294 96)⟩,⟨⟨Z986,Z4089,Z986,Z986⟩,(R u1 Z1649 1),Z2686,Z3510⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3786,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u96 Z1204 96),(R u71 Z1993 71),Z2819⟩,⟨⟨Z580,Z3943,Z580,Z580⟩,(R u96 Z1406 96),Z2306,Z3096⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z4033,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,Z1532,(R u121 Z2525 121),Z3325⟩,⟨⟨Z1034,Z4128,Z1034,Z1034⟩,(R (R Z1744 u66 66) u97 97),Z2724,Z3566⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3827,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1269,(R u100 Z2049 100),Z2843⟩,⟨⟨(R u6 Z650 6),Z3979,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1425,(R Z2351 u45 45),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z884,Z4053,Z884,Z884⟩,(R u96 Z1566 96),Z2583,Z3378⟩,⟨⟨(R u6 Z1074 6),(R Z4144 u112 112),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R u100 Z1846 100) u108 108),Z2757,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3670,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u7 Z1126 7),Z4164,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1920 6),Z2785⟩,⟨⟨Z484,Z3876,Z484,Z484⟩,Z1339,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4003,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1479 u125 125),Z2420,(R Z3237 u59 59)⟩,⟨⟨Z942,Z4075,Z942,Z942⟩,(R u96 Z1626 96),Z2674,Z3472⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3760,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,Z1170,Z1958,Z2805⟩,⟨⟨Z554,Z3917,Z554,Z554⟩,Z1383,(R (R Z2222 u105 105) u123 123),Z2911⟩,⟨⟨(R u96 Z768 96),Z4021,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1512,(R Z2459 u64 64),Z3301⟩,⟨⟨Z998,Z4116,Z998,Z998⟩,(R u1 Z1656 1),(R u100 Z2690 100),Z3519⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3801,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1220 57),(R u71 Z2000 71),Z2824⟩,⟨⟨Z616,Z3951,Z616,Z616⟩,Z1410,(R (R Z2325 u105 105) u125 125),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z858,(R Z4039 u45 45),Z858,Z858⟩,Z1547,Z2548,Z3333⟩,⟨⟨(R u81 Z1041 81),(R (R Z4132 u45 45) u112 112),(R u81 Z1041 81),(R u81 Z1041 81)⟩,(R Z1768 u36 36),Z2730,Z3572⟩⟩,⟨⟨⟨Z431,Z3833,Z431,Z431⟩,Z1281,(R u57 Z2074 57),Z2847⟩,⟨⟨(R u70 Z664 70),Z3983,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1439,Z2362,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z903,Z4057,Z903,Z903⟩,Z1571,(R Z2591 u122 122),Z3385⟩,⟨⟨(R u70 Z1089 70),Z4148,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R u100 Z1850 100) u108 108),Z2761,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u70 Z1100 70),Z4153,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1874 u5 5) u45 45),Z2767⟩,⟨⟨Z443,Z3858,Z443,Z443⟩,(R Z1295 u58 58),(R u44 Z2118 44),Z2855⟩,⟨⟨(R u70 Z674 70),Z3988,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1454,(R Z2377 u112 112),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z921 u17 17),Z4062,(R Z921 u17 17),(R Z921 u17 17)⟩,Z1578,(R (R Z2615 u52 52) u59 59),Z3413⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3701,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1142 71),(R u70 Z1935 70),Z2791⟩,⟨⟨Z507,Z3881,Z507,Z507⟩,(R Z1348 u59 59),(R u44 Z2175 44),Z2890⟩,⟨⟨(R u71 Z720 71),Z4008,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1488,Z2427,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z956,(R Z4082 u112 112),Z956,Z956⟩,(R u96 Z1635 96),(R u100 Z2679 100),Z3498⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3774,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1190,(R u7 Z1971 7),Z2810⟩,⟨⟨Z564,Z3927,Z564,Z564⟩,Z1391,(R u44 Z2230 44),(R u57 Z2927 57)⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z4026,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,(R u96 Z1518 96),(R u57 Z2499 57),Z3317⟩,⟨⟨Z1003,Z4121,Z1003,Z1003⟩,Z1710,Z2700,Z3546⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3817,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1235 57),Z2011,Z2835⟩,⟨⟨Z633,Z3965,Z633,Z633⟩,Z1415,Z2340,(R u57 Z3112 57)⟩,⟨⟨(R u81 Z872 81),Z4044,(R u81 Z872 81),(R u81 Z872 81)⟩,(R Z1555 u32 32),(R Z2566 u58 58),Z3352⟩,⟨⟨(R u6 Z1060 6),(R Z4137 u45 45),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1789,(R Z2750 u125 125),Z3582⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3644,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1110,Z4157,Z1110,Z1110⟩,(R (R Z1900 u69 69) u97 97),Z2776⟩,⟨⟨Z466,Z3862,Z466,Z466⟩,(R Z1319 u122 122),Z2126,Z2859⟩,⟨⟨Z682,Z3996,Z682,Z682⟩,Z1460,Z2388,Z3211⟩,⟨⟨(R u81 Z928 81),(R Z4068 u45 45),(R u81 Z928 81),(R u81 Z928 81)⟩,(R u96 Z1615 96),(R Z2620 u59 59),Z3425⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3719,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1150 71),(R u70 Z1944 70),Z2796⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3885,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,(R Z1372 u123 123),Z2188,Z2899⟩,⟨⟨(R u71 Z727 71),Z4012,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1500,(R Z2432 u112 112),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z975 u52 52),Z4086,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1639 96),(R u100 Z2683 100),Z3506⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3780,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u96 Z1198 96),(R u7 Z1978 7),Z2814⟩,⟨⟨(R Z577 u108 108),Z3935,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1403,(R u44 Z2239 44),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u81 (R u65 Z832 65) 81),Z4030,(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,(R u96 Z1523 96),(R u121 Z2516 121),Z3321⟩,⟨⟨(R (R Z1025 u5 5) u17 17),Z4125,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,(R u100 Z1731 100),Z2721,Z3551⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3824,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1255 121),(R Z2034 u36 36),Z2839⟩,⟨⟨(R u6 Z642 6),Z3973,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1419 96),Z2345,Z3158⟩,⟨⟨(R u81 Z878 81),Z4048,(R u81 Z878 81),(R u81 Z878 81)⟩,(R u96 Z1563 96),Z2571,Z3373⟩,⟨⟨(R u6 Z1069 6),(R Z4141 u112 112),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1835 100),Z2754,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1120 7),Z4161,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1914 6),Z2782⟩,⟨⟨Z474,Z3873,Z474,Z474⟩,Z1327,(R Z2142 u58 58),(R Z2882 u52 52)⟩,⟨⟨(R u7 Z697 7),(R Z4000 u112 112),(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1476 u125 125),Z2401,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u81 Z935 81),Z4072,(R u81 Z935 81),(R u81 Z935 81)⟩,(R u96 Z1621 96),(R Z2644 u123 123),Z3445⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3754,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),(R u70 Z1950 70),Z2802⟩,⟨⟨(R u44 Z537 44),Z3907,(R u44 Z537 44),(R u44 Z537 44)⟩,Z1377,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2908⟩,⟨⟨Z735,Z4016,Z735,Z735⟩,(R u96 Z1509 96),(R u44 Z2440 44),Z3295⟩,⟨⟨Z990,Z4113,Z990,Z990⟩,(R u1 Z1650 1),(R u100 Z2687 100),Z3512⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3787,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u96 Z1207 96),(R u71 Z1994 71),Z2820⟩,⟨⟨Z583,Z3945,Z583,Z583⟩,(R u96 Z1407 96),Z2311,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u81 Z840 81),Z4034,(R u81 Z840 81),(R u81 Z840 81)⟩,Z1534,(R u121 (R u81 Z2529 81) 121),Z3327⟩,⟨⟨(R u81 Z1035 81),Z4129,(R u81 Z1035 81),(R u81 Z1035 81)⟩,Z1746,Z2725,Z3568⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3828,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1270,(R Z2061 u112 112),Z2844⟩,⟨⟨(R u6 Z651 6),Z3980,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1428,(R Z2354 u45 45),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z886,(R Z4054 u45 45),Z886,Z886⟩,(R u96 Z1567 96),Z2586,Z3380⟩,⟨⟨(R u6 Z1076 6),(R Z4145 u112 112),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R u100 Z1847 100) u108 108),Z2758,Z3606⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3689,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u7 Z1127 7),Z4165,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1921 6),Z2786⟩,⟨⟨Z490,Z3877,Z490,Z490⟩,(R Z1344 u59 59),(R (R (R Z2167 u105 105) u108 108) u122 122),Z2886⟩,⟨⟨(R u7 Z704 7),Z4004,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1480 u125 125),Z2421,Z3245⟩,⟨⟨(R Z949 u67 67),Z4076,(R Z949 u67 67),(R Z949 u67 67)⟩,(R u96 Z1628 96),Z2675,Z3488⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3762,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1176,(R u7 Z1962 7),Z2806⟩,⟨⟨Z555,Z3919,Z555,Z555⟩,Z1384,(R u44 Z2224 44),(R u57 Z2923 57)⟩,⟨⟨(R u96 Z771 96),Z4022,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1513,Z2488,(R u96 Z3303 96)⟩,⟨⟨Z999,Z4117,Z999,Z999⟩,(R u1 Z1658 1),Z2691,Z3521⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3803,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1223 57),(R u71 Z2002 71),Z2829⟩,⟨⟨Z622,Z3957,Z622,Z622⟩,Z1411,(R Z2326 u125 125),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z860,(R Z4040 u112 112),Z860,Z860⟩,Z1549,Z2551,Z3335⟩,⟨⟨(R u81 Z1043 81),(R Z4133 u45 45),(R u81 Z1043 81),(R u81 Z1043 81)⟩,(R Z1769 u36 36),Z2736,Z3574⟩⟩,⟨⟨⟨Z433,Z3835,Z433,Z433⟩,(R Z1291 u58 58),(R u57 Z2078 57),Z2849⟩,⟨⟨(R u70 Z667 70),Z3984,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1450,Z2363,Z3198⟩,⟨⟨Z905,Z4058,Z905,Z905⟩,Z1572,(R Z2592 u122 122),Z3386⟩,⟨⟨(R u70 Z1091 70),Z4149,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R u100 Z1851 100) u108 108),Z2762,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472616 ok2472616)
