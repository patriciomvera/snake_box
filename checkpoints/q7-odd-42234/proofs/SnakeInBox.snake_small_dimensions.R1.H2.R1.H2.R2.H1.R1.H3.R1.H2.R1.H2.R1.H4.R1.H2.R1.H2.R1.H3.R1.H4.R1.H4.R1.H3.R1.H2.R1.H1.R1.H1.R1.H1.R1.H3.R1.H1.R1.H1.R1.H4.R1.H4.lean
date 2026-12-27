import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2477275 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 17047716088) (lf 548869) (lf 548869)) (node (lf 6644097059) (lf 128656283091016) (lf 6644097059) (lf 6644097059)) (lf 140200551866543) (lf 51683154018330)) (node (node (lf 1433745) (lf 3227973) (lf 1433745) (lf 1433745)) (lf 102816082649251) (lf 47834057990211) (lf 140202699579551)) (node (node (lf 47830836371475) (lf 15436128358) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 981897982156300482) (lf 16712016073)) (node (node (lf 1286173) (lf 15704342545) (lf 1286173) (lf 1286173)) (lf 2287666513556575436826) (lf 1794263) (lf 61030076833871))) (node (node (node (lf 73733) (lf 3227913) (lf 73733) (lf 73733)) (node (lf 15369281699) (lf 126458199326806) (lf 15369281699) (lf 15369281699)) (lf 34088887386144) (lf 12839352759550854397980)) (node (node (lf 1450129) (lf 3342673) (lf 1450129) (lf 1450129)) (lf 7315234853) (lf 8486466154191170060422) (lf 6913024067)) (node (node (lf 7896026202252887867526) (lf 12214255623) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101167217803412) (lf 14027432139) (lf 131407546245291)) (node (node (lf 10805813397) (lf 125354526933016) (lf 10805813397) (lf 10805813397)) (lf 4094124077) (lf 14832803989) (lf 1076488969238724782))) (node (node (node (lf 1630343) (lf 3277077) (lf 1630343) (lf 1630343)) (node (lf 12282290339) (lf 16913268860) (lf 12282290339) (lf 12282290339)) (lf 1663171) (lf 139103053717709)) (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 119310502125705) (lf 130307497435301)) (node (node (lf 119307280507017) (lf 15435874311) (lf 119307280507017) (lf 119307280507017)) (lf 104465954168982) (lf 5302214727) (lf 68726792478765)) (node (node (lf 6375596055) (lf 136351522422836) (lf 6375596055) (lf 6375596055)) (lf 103916399665309) (lf 999917878962077846) (lf 16712016057))) (node (node (node (lf 1417361) (lf 3162407) (lf 1417361) (lf 1417361)) (node (lf 12416491657) (lf 139654889193596) (lf 12416491657) (lf 12416491657)) (lf 125908377182403) (lf 12913288357382577569822)) (node (node (lf 117110136283283) (lf 12214902838) (lf 117110136283283) (lf 117110136283283)) (lf 16040452263) (lf 58829979623499) (lf 128108608413863)) (node (node (lf 50031738707987) (lf 12482723857) (lf 50031738707987) (lf 50031738707987)) (lf 101717107974297) (lf 8781650092566125297862) (lf 1135037413930598604)) (node (node (lf 2214830105) (lf 116560715481146) (lf 2214830105) (lf 2214830105)) (lf 4228309039) (lf 123709622395033) (lf 8523726942)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162371) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 117661971955796) (lf 11476983971) (lf 11476983971)) (lf 860289795624386718) (lf 14967070923)) (node (node (lf 1695879) (lf 3211591) (lf 1695879) (lf 1695879)) (lf 837765199746654370) (lf 98531217785703672605851654) (lf 9371950412022486253726)) (node (node (lf 84023517438318590189256710) (lf 16644087928) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 29140480991253) (lf 1679437) (lf 59930565173323)) (node (node (lf 6241361947) (lf 16912449553) (lf 6241361947) (lf 6241361947)) (lf 270248416591036442) (lf 1794195) (lf 69826438291535))) (node (node (node (lf 1122437) (lf 3260685) (lf 1122437) (lf 1122437)) (node (lf 12148121765) (lf 139652339056726) (lf 12148121765) (lf 12148121765)) (lf 4765294659) (lf 123709890978005)) (node (node (lf 1812111379) (lf 3277149) (lf 1812111379) (lf 1812111379)) (lf 12684992683) (lf 40136939708425) (lf 1876069)) (node (node (lf 13745439023113) (lf 13422362631) (lf 13745439023113) (lf 13745439023113)) (lf 34638307680279) (lf 14027432133) (lf 130857723322538)) (node (node (lf 14832345237) (lf 138548666662936) (lf 14832345237) (lf 14832345237)) (lf 68723570860085) (lf 1761367) (lf 7449976881))) (node (node (node (lf 13490135177) (lf 3162395) (lf 13490135177) (lf 13490135177)) (node (lf 15503646887) (lf 136354743648356) (lf 15503646887) (lf 15503646887)) (lf 46734412128323) (lf 9298167940976811344028)) (node (node (lf 46731190509587) (lf 3219847) (lf 46731190509587) (lf 46731190509587)) (lf 7449468971) (lf 128107668906181) (lf 129757741613220)) (node (node (lf 119309428007061) (lf 16643981319) (lf 119309428007061) (lf 119309428007061)) (lf 1515577) (lf 7449731143) (lf 8389501005)) (node (node (lf 10805829783) (lf 109963377180726) (lf 10805829783) (lf 10805829783)) (lf 139100905971885) (lf 136904298930391) (lf 2072701))) (node (node (node (lf 1417373) (lf 3326247) (lf 1417373) (lf 1417373)) (lf 1044936280432230564) (lf 125908377247941) (lf 140202833862875)) (node (node (lf 117110136348821) (lf 13422862408) (lf 117110136348821) (lf 117110136348821)) (lf 401455) (lf 12175328513094859710530) (lf 127558852591782)) (node (node (lf 87421711769747) (lf 14227767313) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297241) (lf 5436448841) (lf 1135037413527748780)) (node (node (lf 123705863938201) (lf 125356808634426) (lf 123705863938201) (lf 123705863938201)) (lf 8523341855) (lf 8265118743802991411352) (lf 69826371108926)))) (node (node (node (node (lf 1204359) (lf 3227907) (lf 1204359) (lf 1204359)) (node (lf 55528357404707) (lf 126458065109076) (lf 55528357404707) (lf 55528357404707)) (lf 1144019320927797406) (lf 1810525)) (node (node (lf 927837191354318982) (lf 3162443) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288703019) (lf 127007083520195) (lf 15101304993)) (node (node (lf 100615985504407) (lf 17046741118) (lf 100615985504407) (lf 100615985504407)) (lf 252230719546621972) (lf 7315497035) (lf 58830516477995)) (node (node (lf 4093878293) (lf 98966247473176) (lf 4093878293) (lf 4093878293)) (lf 103916399583387) (lf 6174711876) (lf 131407411994831))) (node (node (node (lf 1105927) (lf 3211535) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 128657491050586) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6644359235) (lf 139103053766869)) (node (node (lf 3422773267) (lf 3277151) (lf 3422773267) (lf 3422773267)) (lf 15906250925) (lf 43985364631560) (lf 59930162274341)) (node (node (lf 252219172996694036) (lf 14362001415) (lf 252219172996694036) (lf 252219172996694036)) (lf 279253966913945622) (lf 15906480325) (lf 7315742821)) (node (node (lf 2214846491) (lf 109963242962996) (lf 2214846491) (lf 2214846491)) (lf 4094074909) (lf 5839044630) (lf 7382859824))) (node (node (node (lf 630801) (lf 3178785) (lf 630801) (lf 630801)) (node (lf 127005875364007) (lf 136354877866086) (lf 127005875364007) (lf 127005875364007)) (lf 55530505183301) (lf 52232909938767)) (node (node (lf 46732801155093) (lf 1187845) (lf 46732801155093) (lf 46732801155093)) (lf 11879702699) (lf 8560262142083443769540) (lf 61029808365607)) (node (node (lf 7969822186296669536392) (lf 17046683655) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825655833) (lf 14027448519) (lf 110016824868412175078228012)) (node (node (lf 14966579355) (lf 15033876534) (lf 14966579355) (lf 14966579355)) (lf 1135011022429913244) (lf 136903762043033) (lf 8389361724))) (node (node (node (lf 253969) (lf 3260715) (lf 253969) (lf 253969)) (lf 1044936280432214152) (lf 8412670172895966150788) (lf 123710025162911)) (node (node (lf 7822230220957683957892) (lf 14362386518) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959857203) (lf 129206509478091) (lf 128108608659657)) (node (node (lf 120409073885339) (lf 14630469649) (lf 120409073885339) (lf 120409073885339)) (lf 16711622809) (lf 123709085573321) (lf 7449960527)) (node (node (lf 1008894837687255184) (lf 138550948364346) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 69823216705583) (lf 1794139) (lf 17114587327)))) (node (node (node (node (lf 1597587) (lf 3326211) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 139652204838996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 4094107697) (lf 68725718605901)) (node (node (lf 401425) (lf 3342667) (lf 401425) (lf 401425)) (lf 3288703013) (lf 127007486173379) (lf 7181475939)) (node (node (lf 118209782145171) (lf 10200743943) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447573) (lf 6241755205) (lf 495455339819909162)) (node (node (lf 10805813403) (lf 116558433779736) (lf 10805813403) (lf 10805813403)) (lf 103366643761306) (lf 50583239688212) (lf 140203773452495))) (node (node (node (lf 581639) (lf 3326223) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 15302656100) (lf 56628540203047) (lf 56628540203047)) (lf 13624713411) (lf 139103322218709)) (node (node (lf 1220755) (lf 3309933) (lf 1220755) (lf 1220755)) (lf 8707709976289488486564) (lf 128106595147973) (lf 59380406452260)) (node (node (lf 88520954929301) (lf 1835015) (lf 88520954929301) (lf 88520954929301)) (lf 105015777091751) (lf 5436465227) (lf 68726792478821)) (node (node (lf 2080595991) (lf 15033860148) (lf 2080595991) (lf 2080595991)) (lf 68723570810925) (lf 14967038151) (lf 811059))) (node (node (node (lf 630813) (lf 3178789) (lf 630813) (lf 630813)) (node (lf 12416508041) (lf 138554169589866) (lf 12416508041) (lf 12416508041)) (lf 97926681079912863791333380) (lf 69825364451359)) (node (node (lf 83418980840616371454885892) (lf 10201636888) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11745452199) (lf 8560262142083443769480) (lf 60480052543526)) (node (node (lf 32437539397651) (lf 12080021521) (lf 32437539397651) (lf 32437539397651)) (lf 8120639541) (lf 16040714443) (lf 139104127639757)) (node (node (lf 8191210140627843104918) (lf 136351656640566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228341815) (lf 136903762026697) (lf 16980353213))) (node (node (node (lf 647199) (lf 3309887) (lf 647199) (lf 647199)) (lf 10994736874783114616866) (lf 56629748359235) (lf 140202699612375)) (node (node (lf 30238650343447) (lf 1835141) (lf 30238650343447) (lf 30238650343447)) (lf 3691405347) (lf 120410416439491) (lf 15638257865)) (node (node (lf 120409073868947) (lf 15301640209) (lf 120409073868947) (lf 120409073868947)) (lf 33539064487963) (lf 1761493) (lf 7449927727)) (node (node (lf 3422855203) (lf 119860189937736) (lf 3422855203) (lf 3422855203)) (lf 96114251522628260181950494) (lf 51683221266506) (lf 17114833121))))) (node (node (node (node (node (lf 286739) (lf 17047716064) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 136352864600136) (lf 6644129827) (lf 6644129827)) (lf 140200551866527) (lf 14832853195)) (node (node (lf 1695889) (lf 3293509) (lf 1695889) (lf 1695889)) (lf 129204361715875) (lf 56630687883331) (lf 8265145767599913156766)) (node (node (lf 47832446984211) (lf 15704342533) (lf 47832446984211) (lf 47832446984211)) (lf 31339638579237) (lf 1053955576194228418) (lf 1117020816129425608)) (node (node (lf 2214830107) (lf 15704662122) (lf 2214830107) (lf 2214830107)) (lf 279256166205636650) (lf 1761475) (lf 61030076833839))) (node (node (node (lf 172037) (lf 3178765) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 128657222615126) (lf 99517413499043) (lf 99517413499043)) (lf 34088618950688) (lf 12839492372788973043740)) (node (node (lf 1712273) (lf 3178845) (lf 1712273) (lf 1712273)) (lf 7315365933) (lf 8486466157489704943750) (lf 6913024035)) (node (node (lf 7896026205551422750854) (lf 12214919222) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103366241058964) (lf 13758980293) (lf 130307900137643)) (node (node (lf 12684894365) (lf 126454038577176) (lf 12684894365) (lf 12684894365)) (lf 4094124061) (lf 14295802005) (lf 1144045712696787118))) (node (node (node (lf 1122313) (lf 3162391) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 17047486590) (lf 15503515811) (lf 15503515811)) (lf 1613893) (lf 139103053717661)) (node (node (lf 29138736029715) (lf 3342703) (lf 29138736029715) (lf 29138736029715)) (lf 7449485359) (lf 119311039013061) (lf 129757943210180)) (node (node (lf 119309428007063) (lf 15436144742) (lf 119309428007063) (lf 119309428007063)) (lf 101167352037526) (lf 6375989323) (lf 8389501029)) (node (node (lf 6375858207) (lf 138550545711156) (lf 6375858207) (lf 6375858207)) (lf 139100906021045) (lf 123709622509781) (lf 16711884985))) (node (node (node (lf 1679505) (lf 3211559) (lf 1679505) (lf 1679505)) (lf 15637880997) (lf 117111747322053) (lf 12913288357382309134366)) (node (node (lf 99516339658901) (lf 12482723845) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 58829979639883) (lf 131407143297191)) (node (node (lf 10404224882845128286226) (lf 12483436602) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297269) (lf 1712209) (lf 1135037413930598572)) (node (node (lf 10625473221738958618640) (lf 117660227125306) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4228309023) (lf 136904298930329) (lf 8523726910)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 93469629776035) (lf 119860995244116) (lf 93469629776035) (lf 93469629776035)) (lf 1144019321196298414) (lf 14967070875)) (node (node (lf 1433759) (lf 3227975) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 98531217821735768226848774) (lf 15101321433)) (node (node (lf 84023517546408279781031942) (lf 16912449541) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 33538661720085) (lf 5436448843) (lf 59930565173291)) (node (node (lf 2214830101) (lf 16912621692) (lf 2214830101) (lf 2214830101)) (lf 279255615845777434) (lf 981902380739608722) (lf 69826438291503))) (node (node (node (lf 1220741) (lf 3293453) (lf 1220741) (lf 1220741)) (node (lf 15369347237) (lf 15034171482) (lf 15369347237) (lf 15369347237)) (lf 5033730115) (lf 123709890977997)) (node (node (lf 3422724115) (lf 3342685) (lf 3422724115) (lf 3422724115)) (lf 15906218155) (lf 44535120437257) (lf 59930162520133)) (node (node (lf 18143619768329) (lf 13422878792) (lf 18143619768329) (lf 18143619768329)) (lf 30239992635415) (lf 14832771277) (lf 129758144315562)) (node (node (lf 14832607389) (lf 139648178307096) (lf 14832607389) (lf 14832607389)) (lf 68723570860077) (lf 52232641372183) (lf 7449747505))) (node (node (node (lf 7379382255801213173892) (lf 3195163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360931) (lf 138553766936676) (lf 100617059360931) (lf 100617059360931)) (lf 55530505150531) (lf 9298154428528259072156)) (node (node (lf 46732801122323) (lf 1105925) (lf 46732801122323) (lf 46732801122323)) (lf 4228243495) (lf 119310502109321) (lf 1062977070777794724)) (node (node (lf 6789122479188201341064) (lf 16644104312) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825655861) (lf 7449862223) (lf 8389500973)) (node (node (lf 12819112095) (lf 116560447045686) (lf 12819112095) (lf 12819112095)) (lf 139100905971869) (lf 123709622509721) (lf 68726792364093))) (node (node (node (lf 1679517) (lf 3162411) (lf 1679517) (lf 1679517)) (lf 1044931881714614408) (lf 7822338331541218279556) (lf 123710025195679)) (node (node (lf 6641530511650192507012) (lf 14227767301) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 401453) (lf 12175328519692063703115) (lf 1071984270166769830)) (node (node (lf 102815008792731) (lf 14228267092) (lf 102815008792731) (lf 102815008792731)) (lf 12416622745) (lf 12396576851988690042896) (lf 1957999)) (node (node (lf 725166411895472272) (lf 126456320278586) (lf 725166411895472272) (lf 725166411895472272)) (lf 34638576148527) (lf 9150593986187843240088) (lf 69826371108926)))) (node (node (node (node (lf 1335431) (lf 3260675) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 128657088397396) (lf 55528894275619) (lf 55528894275619)) (lf 4228358193) (lf 51133398294605)) (node (node (lf 1187857) (lf 3195211) (lf 1187857) (lf 1187857)) (lf 3020251173) (lf 118211393167559) (lf 15101206689)) (node (node (lf 118208171548823) (lf 1187847) (lf 118208171548823) (lf 118208171548823)) (lf 270245118056103956) (lf 5436448837) (lf 495455339820105802)) (node (node (lf 6241361941) (lf 100065759117336) (lf 6241361941) (lf 6241361941)) (lf 105015911211163) (lf 6174711828) (lf 131407411994799))) (node (node (node (lf 73735) (lf 3244303) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 136354072559706) (lf 1368103) (lf 1368103)) (lf 6644392003) (lf 139103053766861)) (node (node (lf 225194276496244755) (lf 3318163) (lf 225194276496244755) (lf 225194276496244755)) (lf 12684992677) (lf 43985364615176) (lf 59380406698052)) (node (node (lf 252215324504653832) (lf 14362402902) (lf 252215324504653832) (lf 252215324504653832)) (lf 252231819058266134) (lf 15906611405) (lf 8389501035)) (node (node (lf 2214846487) (lf 116560312827956) (lf 2214846487) (lf 2214846487)) (lf 8389107765) (lf 51682885550102) (lf 60480387940400))) (node (node (node (lf 237573) (lf 3211553) (lf 237573) (lf 237573)) (node (lf 8486322024707295297670) (lf 138553901154406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55531042054213) (lf 69825364451415)) (node (node (lf 46732801187861) (lf 1089553) (lf 46732801187861) (lf 46732801187861)) (lf 11879702695) (lf 7969930299079227113608) (lf 56631493189671)) (node (node (lf 7969822190145161576584) (lf 17046757502) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8120639543) (lf 16040730831) (lf 139104127639781)) (node (node (lf 12819095703) (lf 125356540198966) (lf 12819095703) (lf 12819095703)) (lf 1135011022429847708) (lf 123709622493385) (lf 68726725247036))) (node (node (node (lf 385041) (lf 3309867) (lf 385041) (lf 385041)) (lf 1400875) (lf 8412670172896167501956) (lf 140202833862863)) (node (node (lf 1237015) (lf 14630469637) (lf 1237015) (lf 1237015)) (lf 3557187619) (lf 120410282221763) (lf 15638257893)) (node (node (lf 102815008776339) (lf 14630920282) (lf 102815008776339) (lf 102815008776339)) (lf 1116994424628740248) (lf 123709085556937) (lf 7449960495)) (node (node (lf 1335331) (lf 139650460008506) (lf 1335331) (lf 1335331)) (lf 69823216705567) (lf 52233044189259) (lf 140203773386943)))) (node (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 10773348927599370608644) (lf 119861129461846) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 4094042145) (lf 68725718605853)) (node (node (lf 663569) (lf 3178833) (lf 663569) (lf 663569)) (lf 4094042157) (lf 127008023044291) (lf 6778806339)) (node (node (lf 118209782210711) (lf 10201653272) (lf 118209782210711) (lf 118209782210711)) (lf 103915996881045) (lf 7315497029) (lf 486447590205374506)) (node (node (lf 10537361557) (lf 117657945423896) (lf 10537361557) (lf 10537361557)) (lf 104466155389082) (lf 14564368581) (lf 140203773452463))) (node (node (node (lf 1122439) (lf 3178773) (lf 1122439) (lf 1122439)) (node (lf 10846928735012479320070) (lf 15436873830) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1614019) (lf 123709890928797)) (node (node (lf 10403111059) (lf 3162479) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 110514274869385) (lf 130307766132933)) (node (node (lf 84122774184073) (lf 1835143) (lf 84122774184073) (lf 84122774184073)) (lf 105015777091735) (lf 5436465223) (lf 59930565189709)) (node (node (lf 4228112411) (lf 125356405981236) (lf 4228112411) (lf 4228112411)) (lf 68723570810909) (lf 14967038103) (lf 802866))) (node (node (node (lf 630829) (lf 3195173) (lf 630829) (lf 630829)) (node (lf 15637880999) (lf 139653681234026) (lf 15637880999) (lf 15637880999)) (lf 112713432342723) (lf 69825364418639)) (node (node (lf 99516071190675) (lf 12080021509) (lf 99516071190675) (lf 99516071190675)) (lf 12819226795) (lf 8560262142083443753096) (lf 56631426072614)) (node (node (lf 50031738724379) (lf 12080783412) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119897) (lf 14966972615) (lf 139104127639725)) (node (node (lf 1318945) (lf 138550679928886) (lf 1318945) (lf 1318945)) (lf 4228341807) (lf 119311307448473) (lf 139104060407996))) (node (node (node (lf 647215) (lf 3350935) (lf 647215) (lf 647215)) (lf 102815948431523) (lf 47834058006599) (lf 140202699612367)) (node (node (lf 47830836387863) (lf 15301640197) (lf 47830836387863) (lf 47830836387863)) (lf 3691405331) (lf 129206509461699) (lf 136904835899593)) (node (node (lf 837756402579759250) (lf 15302008932) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064422427) (lf 1794261) (lf 8523735119)) (node (node (lf 6644080675) (lf 15034024008) (lf 6644080675) (lf 6644080675)) (lf 105015911309487) (lf 423388948615217178) (lf 17114800353))))) (node (node (node (node (node (lf 548883) (lf 17047683296) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 138551887888456) (lf 11208532131) (lf 11208532131)) (lf 140200551833775) (lf 14832853147)) (node (node (lf 1302663) (lf 3342661) (lf 1302663) (lf 1302663)) (lf 129205167055019) (lf 56630687948871) (lf 9371954918371161129118)) (node (node (lf 47832447049751) (lf 15704563818) (lf 47832447049751) (lf 47832447049751)) (lf 33538661834789) (lf 1053962173263995074) (lf 1925227)) (node (node (lf 1946378261) (lf 16643981329) (lf 1946378261) (lf 1946378261)) (lf 279256166205636634) (lf 1761427) (lf 69826438324303))) (node (node (node (lf 303109) (lf 3195149) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 136353804124246) (lf 125905692565667) (lf 125905692565667)) (lf 32989107322912) (lf 12839492372788972978204)) (node (node (lf 1204243) (lf 3195229) (lf 1204243) (lf 1204243)) (lf 11879686315) (lf 1646665) (lf 7181459523)) (node (node (lf 1253401) (lf 12482723847) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 14832738507) (lf 131407411765419)) (node (node (lf 14832378013) (lf 128653061865496) (lf 14832378013) (lf 14832378013)) (lf 8389107771) (lf 119311307415701) (lf 1144045712428351662))) (node (node (node (lf 9739988966106397196292) (lf 3227927) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 126459138850916) (lf 12282355879) (lf 12282355879)) (lf 46734143692867) (lf 9298167940976811344076)) (node (node (lf 46730922074131) (lf 3252619) (lf 46730922074131) (lf 46730922074131)) (lf 3154468903) (lf 128107132035269) (lf 129757943210148)) (node (node (lf 101715631349909) (lf 15704342535) (lf 101715631349909) (lf 101715631349909)) (lf 855785096552431766) (lf 7449731147) (lf 7315693645)) (node (node (lf 3468267126628559306774) (lf 139650057355316) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 139100906021037) (lf 136903762043093) (lf 136904835801273))) (node (node (node (lf 1286277) (lf 3227943) (lf 1286277) (lf 1286277)) (lf 15637881009) (lf 125907840344261) (lf 123710025195735)) (node (node (lf 117108525703317) (lf 12483338298) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651750) (lf 58829979607107) (lf 130857454854342)) (node (node (lf 10404368998033204142098) (lf 13422362641) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416639129) (lf 5436465229) (lf 1067481769849749676)) (node (node (lf 123705863954589) (lf 119859250413626) (lf 123705863954589) (lf 123705863954589)) (lf 8523341879) (lf 136903761928345) (lf 8523595838)))) (node (node (node (node (lf 1335429) (lf 3195139) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 15034122324) (lf 1351717) (lf 1351717)) (lf 1144019321196298398) (lf 14698504347)) (node (node (lf 1695903) (lf 3293511) (lf 1695903) (lf 1695903)) (lf 1053944579064430763) (lf 98531217821735768159698950) (lf 15101321425)) (node (node (lf 100615582834835) (lf 16912523388) (lf 100615582834835) (lf 100615582834835)) (lf 270246767524986916) (lf 5167996997) (lf 61030076801099)) (node (node (lf 4093911069) (lf 17046683665) (lf 4093911069) (lf 4093911069)) (lf 105016045559979) (lf 1744981) (lf 110621361574202983892762670))) (node (node (node (lf 1351813) (lf 3326221) (lf 1351813) (lf 1351813)) (node (lf 15369412773) (lf 125358956118106) (lf 15369412773) (lf 15369412773)) (lf 6644342851) (lf 139103322218715)) (node (node (lf 1812127763) (lf 3162463) (lf 1812127763) (lf 1812127763)) (lf 11879686309) (lf 43985364631620) (lf 59930162520101)) (node (node (lf 31338296188951) (lf 14227767303) (lf 31338296188951) (lf 31338296188951)) (lf 34638307581975) (lf 15906513101) (lf 130857655943338)) (node (node (lf 8117414157133615939732) (lf 100067638165556) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860061) (lf 6308945990) (lf 7315529777))) (node (node (node (lf 237585) (lf 3244315) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 139653278580836) (lf 127005338427555) (lf 127005338427555)) (lf 55531042021443) (lf 9298167940976408625308)) (node (node (lf 29139004497941) (lf 1089543) (lf 29139004497941) (lf 29139004497941)) (lf 7449468967) (lf 128106595131529) (lf 1892455)) (node (node (lf 7969714099905612644488) (lf 16912449543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772813337) (lf 4058707078566841499718) (lf 68726792429645)) (node (node (lf 10671579287) (lf 117659958689846) (lf 10671579287) (lf 10671579287)) (lf 851282596235411612) (lf 136903762043081) (lf 8389492828))) (node (node (node (lf 1679533) (lf 3195179) (lf 1679533) (lf 1679533)) (lf 1044936279761125512) (lf 8412634141899923931268) (lf 123710025162959)) (node (node (lf 7822122132367603810436) (lf 14228168788) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 97318457409680) (lf 12175328519692063694914) (lf 130857387475110)) (node (node (lf 120407194837147) (lf 14362001425) (lf 120407194837147) (lf 120407194837147)) (lf 16711622837) (lf 114912858317001) (lf 7449960551)) (node (node (lf 1008894837821505680) (lf 128655343566906) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 34638576148511) (lf 9150562459341049888920) (lf 17114718431)))) (node (node (node (node (lf 1597575) (lf 3293443) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 136353669906516) (lf 55528894341157) (lf 55528894341157)) (lf 4228358177) (lf 68725718605909)) (node (node (lf 139273) (lf 3244363) (lf 139273) (lf 139273)) (lf 4094009387) (lf 127007486189767) (lf 8302034753247350751392)) (node (node (lf 118209782161559) (lf 1105937) (lf 118209782161559) (lf 118209782161559)) (lf 270246767524872212) (lf 6241787981) (lf 495455339820105770)) (node (node (lf 6241624093) (lf 102264782405656) (lf 6241624093) (lf 6241624093)) (lf 104466222637226) (lf 5704810516) (lf 140203773485263))) (node (node (node (lf 188423) (lf 3260687) (lf 188423) (lf 188423)) (node (lf 56628003266595) (lf 138553095848026) (lf 56628003266595) (lf 56628003266595)) (lf 441393450110713923) (lf 139103053766813)) (node (node (lf 10134659219) (lf 3342687) (lf 10134659219) (lf 10134659219)) (lf 15906218149) (lf 114912455614661) (lf 59380406698020)) (node (node (lf 252219172996694024) (lf 14630469639) (lf 252219172996694024) (lf 252219172996694024)) (lf 279253966913847318) (lf 8707854109071898132676) (lf 7315742797)) (node (node (lf 4228128799) (lf 117659824472116) (lf 4228128799) (lf 4228128799)) (lf 8389107757) (lf 14564384967) (lf 7382630448))) (node (node (node (lf 368645) (lf 3244321) (lf 368645) (lf 368645)) (node (lf 12416508069) (lf 139653412798566) (lf 12416508069) (lf 12416508069)) (lf 55531042086981) (lf 52232909938719)) (node (node (lf 83417800140907063963435012) (lf 1187973) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819243183) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 7969822190145161560200) (lf 10200743953) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136281) (lf 13893198023) (lf 130307900350669)) (node (node (lf 14966579351) (lf 126456051843126) (lf 14966579351) (lf 14966579351)) (lf 1135011022027194524) (lf 136904298930389) (lf 16980484317))) (node (node (node (lf 647185) (lf 3277117) (lf 647185) (lf 647185)) (lf 58827831894059) (lf 1630279) (lf 140202833862815)) (node (node (lf 30238247673875) (lf 14630821978) (lf 30238247673875) (lf 30238247673875)) (lf 3557187603) (lf 129206375243971) (lf 136904835915977)) (node (node (lf 120407194820755) (lf 1835025) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 941365585509941392) (lf 8523735143)) (node (node (lf 2617548835) (lf 116561655005256) (lf 2617548835) (lf 2617548835)) (lf 69823216672815) (lf 52233044189211) (lf 140203706269886)))) (node (node (node (node (lf 873787397950718084) (lf 3178761) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11611185315) (lf 15034138710) (lf 11611185315) (lf 11611185315)) (lf 34088887451696) (lf 68725718556749)) (node (node (lf 1187977) (lf 3211601) (lf 1187977) (lf 1187977)) (lf 7315267629) (lf 127008023109831) (lf 6778806307)) (node (node (lf 6715326495144419672198) (lf 12080021511) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366442524836) (lf 7315628109) (lf 495454789460115498)) (node (node (lf 12684861595) (lf 119856968712216) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 14564368533) (lf 1144045712696983758))) (node (node (node (lf 1237127) (lf 3195157) (lf 1237127) (lf 1237127)) (node (lf 10847144907794593103878) (lf 15705309290) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 13624729795) (lf 139103322218701)) (node (node (lf 1237139) (lf 3211631) (lf 1237139) (lf 1237139)) (lf 3288719403) (lf 114912455614601) (lf 130307766132901)) (node (node (lf 101715094462613) (lf 15301640199) (lf 101715094462613) (lf 101715094462613)) (lf 105015642742935) (lf 6376005711) (lf 59930565189677)) (node (node (lf 6375596059) (lf 126455917625396) (lf 6375596059) (lf 6375596059)) (lf 95509714816837451367415836) (lf 14430036119) (lf 2039929))) (node (node (node (lf 9887797121271134814212) (lf 3227941) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15637733513) (lf 138555109113976) (lf 15637733513) (lf 15637733513)) (lf 125907571876035) (lf 69825364418591)) (node (node (lf 99516339626131) (lf 12080685108) (lf 99516339626131) (lf 99516339626131)) (lf 16040452267) (lf 1663051) (lf 60480052314150)) (node (node (lf 32437673615379) (lf 12214255633) (lf 32437673615379) (lf 32437673615379)) (lf 8120639513) (lf 16040714439) (lf 139104127590605)) (node (node (lf 2214846493) (lf 139650191573046) (lf 2214846493) (lf 2214846493)) (lf 4228341791) (lf 136903762026649) (lf 2089087))) (node (node (node (lf 9961593105864873607174) (lf 3178821) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204227498147) (lf 56630151028807) (lf 140202699612319)) (node (node (lf 47832447000599) (lf 15301910628) (lf 47832447000599) (lf 47832447000599)) (lf 3959840803) (lf 129207314800843) (lf 16712016101)) (node (node (lf 981871590655615122) (lf 15435874321) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576115755) (lf 1745091) (lf 8523735087)) (node (node (lf 2886000675) (lf 125357748158536) (lf 2886000675) (lf 2886000675)) (lf 105015911309471) (lf 51683221266458) (lf 16980582625))))) (node (node (node (node (node (lf 548899) (lf 16913465568) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 139651399532616) (lf 11476967587) (lf 11476967587)) (lf 140200551833759) (lf 121510733373595)) (node (node (lf 1433735) (lf 3162439) (lf 1433735) (lf 1433735)) (lf 129205167022243) (lf 98530627489893313900199942) (lf 9371954918370892693662)) (node (node (lf 84022336846697872777953286) (lf 16643981317) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 33538661834773) (lf 1053962173398212802) (lf 61030211084387)) (node (node (lf 4093878299) (lf 16644186232) (lf 4093878299) (lf 4093878299)) (lf 279256166205571098) (lf 1794243) (lf 69826438324271))) (node (node (node (lf 565253) (lf 3244301) (lf 565253) (lf 565253)) (node (lf 125906229436579) (lf 138552827412566) (lf 125906229436579) (lf 125906229436579)) (lf 1597507) (lf 12839492372788570325020)) (node (node (lf 1543675923) (lf 3244381) (lf 1543675923) (lf 1543675923)) (lf 11611234469) (lf 44535120453701) (lf 7181459491)) (node (node (lf 18143619768341) (lf 12483354682) (lf 18143619768341) (lf 18143619768341)) (lf 1499191) (lf 15906480331) (lf 130857723322570)) (node (node (lf 12684861589) (lf 136349643374616) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 990910679573102740) (lf 7449976913))) (node (node (node (lf 9740205138888510980100) (lf 3277079) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503581351) (lf 128658162139236) (lf 15503581351) (lf 15503581351)) (lf 55530236715075) (lf 8265136760400524181660)) (node (node (lf 29139004465171) (lf 3187075) (lf 29139004465171) (lf 29139004465171)) (lf 4228243499) (lf 114912455598217) (lf 127558718357668)) (node (node (lf 119307280490633) (lf 15704580202) (lf 119307280490633) (lf 119307280490633)) (lf 104465886920854) (lf 6375989319) (lf 7315693613)) (node (node (lf 10805829787) (lf 102266795671606) (lf 10805829787) (lf 10805829787)) (lf 139100906021021) (lf 123709622509769) (lf 136904768684216))) (node (node (node (lf 1417349) (lf 3309863) (lf 1417349) (lf 1417349)) (lf 828759099600830600) (lf 125908377215173) (lf 123710025195727)) (node (node (lf 117110136316053) (lf 13422362629) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 12175256455500821782594) (lf 130857454854310)) (node (node (lf 10404369013426501156891) (lf 13422960712) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16711622839) (lf 5436465225) (lf 1135037413930401964)) (node (node (lf 123705863954585) (lf 15033909306) (lf 123705863954585) (lf 123705863954585)) (lf 8523341871) (lf 9150593986187843240136) (lf 69826371108926)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 125358553464916) (lf 29140078338083) (lf 29140078338083)) (lf 1144019321196232862) (lf 999920078253801626)) (node (node (lf 1695919) (lf 3342663) (lf 1695919) (lf 1695919)) (lf 1417261) (lf 113812943986883) (lf 15101305049)) (node (node (lf 118207768879251) (lf 17046683653) (lf 118207768879251) (lf 118207768879251)) (lf 270246767524986900) (lf 6241755211) (lf 61030076801067)) (node (node (lf 6241394717) (lf 17046839422) (lf 6241394717) (lf 6241394717)) (lf 105016045559963) (lf 51132995510293) (lf 140203773485287))) (node (node (node (lf 1613957) (lf 3162383) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 126458467762266) (lf 125906229502117) (lf 125906229502117)) (lf 5033746499) (lf 123709890977949)) (node (node (lf 3422740499) (lf 3211615) (lf 3422740499) (lf 3422740499)) (lf 12685025453) (lf 40136872591368) (lf 55531981545509)) (node (node (lf 31338296188949) (lf 14228185172) (lf 31338296188949) (lf 31338296188949)) (lf 279253966913945638) (lf 14832738501) (lf 1941613)) (node (node (lf 1302559) (lf 102266661453876) (lf 1302559) (lf 1302559)) (lf 4094074925) (lf 6308945942) (lf 7382859856))) (node (node (node (lf 368657) (lf 3277083) (lf 368657) (lf 368657)) (node (lf 127005875298467) (lf 128658296356966) (lf 127005875298467) (lf 127005875298467)) (lf 46734412161093) (lf 1826911)) (node (node (lf 46731190542357) (lf 1106053) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 119311039013001) (lf 61029808365639)) (node (node (lf 7969822190145161576596) (lf 16912539772) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279136309) (lf 14027448523) (lf 68726792429613)) (node (node (lf 12819095707) (lf 119858981978166) (lf 12819095707) (lf 12819095707)) (lf 1135011022429913260) (lf 119311441666201) (lf 8389492796))) (node (node (node (lf 918828892453732484) (lf 3244331) (lf 918828892453732484) (lf 918828892453732484)) (lf 1044936280432230536) (lf 8412670170696942895236) (lf 140202833862871)) (node (node (lf 7822230218758660702340) (lf 14362001413) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3691421747) (lf 120410416455883) (lf 136904835916005)) (node (node (lf 102814874558611) (lf 14362484822) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280857) (lf 123709085573325) (lf 8523735147)) (node (node (lf 1008894837821472912) (lf 136351925076026) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 69823216705591) (lf 9150593986187843141784) (lf 17114718399)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 138552693194836) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 4228325425) (lf 51133398294557)) (node (node (lf 270353) (lf 3293515) (lf 270353) (lf 270353)) (lf 7315234859) (lf 127008023060679) (lf 6913040483)) (node (node (lf 100615985488019) (lf 1187975) (lf 100615985488019) (lf 100615985488019)) (lf 103916265447589) (lf 7315529805) (lf 4058770143806306730026)) (node (node (lf 3394471143134332141588) (lf 109961363914776) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 104466222637210) (lf 50583239688212) (lf 140203773485231))) (node (node (node (lf 319495) (lf 3293455) (lf 319495) (lf 319495)) (node (lf 56628540137507) (lf 139652607492186) (lf 56628540137507) (lf 56628540137507)) (lf 13356277955) (lf 123709890928845)) (node (node (lf 10403094675) (lf 3178861) (lf 10403094675) (lf 10403094675)) (lf 15906349229) (lf 119310502125765) (lf 55531914428452)) (node (node (lf 252219172996677640) (lf 14630838362) (lf 252219172996677640) (lf 252219172996677640)) (lf 279253416822489110) (lf 1695823) (lf 7315742765)) (node (node (lf 6375612447) (lf 119858847760436) (lf 6375612447) (lf 6375612447)) (lf 8389107741) (lf 14564384919) (lf 7248412720))) (node (node (node (lf 368669) (lf 3277089) (lf 368669) (lf 368669)) (node (lf 15637733541) (lf 136355146301546) (lf 15637733541) (lf 15637733541)) (lf 97926090784102505085681668) (lf 69825364451407)) (node (node (lf 83418980732527781374738436) (lf 10200743941) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040468655) (lf 8560262138234951729288) (lf 60480052543558)) (node (node (lf 1269787) (lf 10201735192) (lf 1269787) (lf 1269787)) (lf 3825639449) (lf 14966972619) (lf 130307900350637)) (node (node (lf 14966841503) (lf 128655075131446) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 123709622493337) (lf 16980484285))) (node (node (node (lf 385055) (lf 3162431) (lf 385055) (lf 385055)) (lf 10994520702001000833058) (lf 47833655337027) (lf 122610245099727)) (node (node (lf 47830433718291) (lf 1835013) (lf 47830433718291) (lf 47830433718291)) (lf 3959873587) (lf 129207314784459) (lf 16712016103)) (node (node (lf 120409073901723) (lf 1835153) (lf 120409073901723) (lf 120409073901723)) (lf 33539064487979) (lf 1008921229322190992) (lf 7449927759)) (node (node (lf 2885984291) (lf 117661166649416) (lf 2885984291) (lf 2885984291)) (lf 69823216672799) (lf 51133398212635) (lf 17114833145)))) (node (node (node (node (lf 1089541) (lf 3211529) (lf 1089541) (lf 1089541)) (node (lf 12148056227) (lf 125358687682646) (lf 12148056227) (lf 12148056227)) (lf 34088887451680) (lf 68725718556701)) (node (node (lf 1319057) (lf 3244369) (lf 1319057) (lf 1319057)) (lf 4094009381) (lf 7896134315035445444742) (lf 7181492323)) (node (node (lf 7895918115861830975622) (lf 12080701492) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103366442524820) (lf 3984911095072614334532) (lf 131407546245323)) (node (node (lf 14832345243) (lf 15033630744) (lf 14832345243) (lf 14832345243)) (lf 4094124085) (lf 14832804037) (lf 1144045712696983726))) (node (node (node (lf 1368199) (lf 3227925) (lf 1368199) (lf 1368199)) (node (lf 11745419427) (lf 16644833400) (lf 11745419427) (lf 11745419427)) (lf 1630403) (lf 139103322218653)) (node (node (lf 1269907) (lf 3285391) (lf 1269907) (lf 1269907)) (lf 3288719399) (lf 128107668906183) (lf 128108474179749)) (node (node (lf 101715631349911) (lf 15301927012) (lf 101715631349911) (lf 101715631349911)) (lf 104465954168998) (lf 7449747535) (lf 68726792478797)) (node (node (lf 4228112407) (lf 128654940913716) (lf 4228112407) (lf 4228112407)) (lf 103916399665325) (lf 122609976533143) (lf 16712016089))) (node (node (node (lf 1286289) (lf 3309861) (lf 1286289) (lf 1286289)) (node (lf 15637815461) (lf 139654620758136) (lf 15637815461) (lf 15637815461)) (lf 125907840311491) (lf 12913148743045081579550)) (node (node (lf 117108525670547) (lf 12214255621) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 50033081294923) (lf 131407277777063)) (node (node (lf 50031738740763) (lf 12215001142) (lf 50031738740763) (lf 50031738740763)) (lf 12416639157) (lf 16040845519) (lf 139104127590573)) (node (node (lf 2214846489) (lf 109963645616186) (lf 2214846489) (lf 2214846489)) (lf 8523341883) (lf 136904298930377) (lf 69826438225983))) (node (node (node (lf 1302673) (lf 3195205) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 56630687899719) (lf 140202699579599)) (node (node (lf 30238650327059) (lf 15435874309) (lf 30238650327059) (lf 30238650327059)) (lf 3959840787) (lf 129207314768067) (lf 15638241481)) (node (node (lf 981886983818403986) (lf 15436226662) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638576115739) (lf 1745043) (lf 69826438324327)) (node (node (lf 3422871587) (lf 126457259802696) (lf 3422871587) (lf 3422871587)) (lf 140200551866551) (lf 50583642390554) (lf 139654890193120))))))
set_option maxRecDepth 524288 in
private def p2477275 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac44bf86991226234406c86f912ce2d94228896b0bae170c4ab896f06aa03f4543833305de16c444184a705321eda543c0fd1226234404981f50b62129c25487b70f5e04cc09a82990586062c11e805d150e218206cc443041a028c050809d04d609c411980d908a6259c2f085c709aa255c4b7847516c703f42d8488383f20bdc17d821710b2202c404886b001210ac389882596c61c6a40bc29f0532109206cc96b0692244c46885d30bae170c4b3895712de111c07e833303f20bec17785b1001212a44048133026a202c0f0883b01b1203e4c186990e621db4106891311a2028404e80930d661b6436b87af0f6208cc0fa84290a26129c29d829904ce20941a4895b042e0dac1af885910b6217c4ab895f1016203c40b8b7b1012207c4418009008e115c418c0c50265209648988d10142027404986d90dae1ebc3d882330852144c253853b04ce0d24418880f101a209443f800900ba115c444c2f501920c3c0ca859290630afc48980931062218c444807d0476121c1f1810517130bbc1984b878e3a1c5428884e6970b1dfc5964b83819a0c3a5c0c0d10b292dfe1cf841e96fb170c4bb4b7b9226234404980f501f229e25bcc2330db12dde1ac8b7585e20e7c1864b73841a1cbc5634b718ff225da5b7c73116c92db637c86e496d709241a34b69904601725b3c0d10b252d9622986b296c70b2413b4a8d90162a325b0c47f0b592d7e1d987d096bb03441874b5b8e661f32448c8c711210f4621c852308e10f3e1e88069079d2d66124826e96af14bc2354b558a5e11c254dc63515352d4e24a86e496a309041a14b4f8e5e1b0a5a6c2330dd92d2e23a86ec9693119c2d34b4784660cba596c3e50fc52c9e11986e6962b08cc1a14aeb87ca1f92096caeb120e0d740964ad184661b72096cad101fa237c09680f3164e243c012802311ee2cb45828b1511b52cb61ff8b2d11c52d1634f8b3388fe1b5a596c3d70ff21fbc48583a50f9e0e1c397873304e61ca44814b2795a200940118021160204dc4758b2d062a10545934b2d95a22c0447588db01fa237c0798b0507ae2c9e3f286530af623ca58ac3150ff20ecc4854b0d8a7a2cb2456c8c7115920e645a881b80fa206c41c4aeb95a203f446f80f315d62c32588c3a907092bae5888b13159e0f5c1248aeb11fd2c461ab88da961b2b4407e80f311be23dc3fe890b162a236c5898acf07ae2c4257ec7890fc104b60968afd1666241a57fc4670d852bf60968aff01fa237c0798b2715fa03cc0968aff01fa2c3446f4b438eea2d0634b86d6967f11fc592c6970db52c36592835711b62c345674b3d960223aa59dc6970eea1b6259cc2490dcd2cde1ff839695ff2bfc0968b32966b125c3724b3386ba2c92598c24915e92c9e1eb8b1311b60d5c5924aff920e2c9c477812d01e62bfa597c2df01212bfe592835715fe236a57ecafd121d2cb629f87e09657125c2e04849918e2122594c70115d92c9e46f8351025a2c960118021026d2c8e0eb841096431f942a587e2963f01f40b28831109723244254b0b8e862b1a3d6c5ad0a921f82096cad101fa237c09680f30f5a10545854b1d87860e5a58dc36706812c2e1eb802500460c545854b15804a008c58a4b198efa1f8a588c7fb121e2c361248ae911fd1eb658688f715a203f446f812d004a008c588890f07fe238c3fc890b074a0c543e7841d11b61cbc01380210f5a1d0c25988fb11ce2c5e11686ff0d892c3656880f302ae04b407e88df11ee2c34588890e962b0ecc18a4b1386c60d02588cad1004e008c3f286530b2a23cc2bd88ea961f0e943e84b0d804a008c3fc890b161a238c1a08397073a0c541af88da961b00945658b0b960a236a584c75f00dd2c1e32787e0960b0d7c1a04b0384920d0a580c0270046165257fc8cb003e2b3c1208a6e95fb1fec47b4afb804a008c57cc2ef06212bde1b3834295eb0d7c1a14af391f623fc578c697004e009435b4aef95be236a576c36d0f8d2bae47b87fb15d2243a568cad111dd2ba63ba87e295cf1d0c47d4ad1804e008c5684ae588fa1b5a432c8c510c92b8e1cf838295c30b343f14adf804a008c1884add88ce136a56dc4850b5a152c36b4ad9892e1ba2445c8c511152b5e32884850b592b5623a86e895a711d436b4ad18af216544754acf86c60d0a566c4850d3e1e0436b4871909e22fc4384acb85e20ea41864ac988a61ada563c6970d692b1615e827695871b1c362853108d52ad62ae8ab495831e6c2ae8090957f0a1c3964abd8d321cc438a4abb84861bdc3744ab9841a0c8a55bc6990e721c4a55ac2e301212ace29382ab00dd2ac6119820a955f1db451d4aad820a040c53c4aab933e03444dc4aa98182164a553c20d0d912a9620186810fe92a8e23a8560954303f41984a9f8dfa1b0a544c009042a2a2254ec5890b0e007254dc63300dd2a661e38a80952f1ca439682b70a4e01ba54ac83115270174407882495231db436c4a8f9016032c546c80900112a2e0048a8980ba2024543c8c710452a1644888c711352a0e23a85ac95031d6c3ac806e94ff0fbc3f14a7d8e8629ee1d987ce94f308dc11c8a77801201f440688c9106129d6418807c94e710e43934a7186ca054a537c5830b0a0072536c2430dd129ae12486e894d308b43634a6794c608b4532c349063a298e1a983591359) (q (ReplayFast.packedGroup 6 0xf4091446b805e11aa176c0a105d907b604f81ec84a700fc1294471805e11c2236c02f08d911ce0178472846300b41184c2b8a4630aa1e8c02f07a132fe37e87c6997b03f419a823311061baa404c6970d421a8c00482191012231c42c4cbb8f720be410b86b499730a941764cb78356193465ac06d07a932ce24e86ec996313f43934caf968e1ba2656c4fd0f221c9a655c4fd0ac132a624b85c709a1329e0248154994b05dc1cb4ca38ca6282a650c4650d95327e3aa87270a461b0a64ec1d1072d326e13f8394905f20bc03e4c9989e21c9a64bc2ab05153256150830c99270eec3e84c91859e0b341974c8f83260c3a415c05d116620aa646c6530b59322e39786c899131ccc3e74c8785de03f41a68332990b08cc079833299071a5c507480d901a0022440c8c51101320616082bf065d31fe142839498fb227443fc8c910fd31ee3988a1298f3081c1184c778092052a63ac6110fb531ce104839498e30a2c1ca4c6f88ea1b92636c0490bca054a635c0fd133131a602484da98cf0a9c1ca4c658ed61fd2631c2370d461b62630c5730d29317e3bf87e098bb0a1c1ca4c5b88ba1b0a62cc39d0f9d315e3a187ce98ab1194361476387360e540ce8a968ec31d840368762910f231c4434c5384920cfa628c2f707de0e12627c24f068d103603580690ec9102e206808b081516ce23f85b2989b0fdc625c65d0fc931261fe8ab4988f0b741454c458c8619040374c438c7a18fc0374c4184c6098426d4c3f8a7616b261ec06b00da0f3261dc321063a069c0764c39874a27b2561cac3005e1b1a61bc2f7186b0f641974c3384421b12597c03f165d30c617882ef138d30be30784410a0530b634b8699149d20be463882e985710e42814c099786302245dc8c7117530a603e8107106a22fc4234c2787ae1fd2612c2f10619308e1ff8346953b2f0c54e4c2185de2a8260dc7390f99301639787cc953b0dfc60d8a9c97d3028c04e847508fe2fa254ec98b00be018c3268c13153a16a4051809d122e020c308868f0ff630844b38c050df6136c26c845d0945308654e897f131e1dd4609847f0b621b743f180f304660cb41eb834712bd2a764bb8c2106fe028c04e88d500c6184431686291316308c4b385df09b2136c2488a9d08e1308e1bf862d131618a44b58c210c22307c4bd8a9d91aa245c3e68b5f0e5e256c54e86c498430dfc30886ef0dea25ec4b389770c5225ac60fc4530b212a761138a9c9827304c4b74c1d86fe306e3148976983308b43644c178f7a1ffa60ac6970e862d92609c58106fd3046229897a981f1dd45964c0d87ca257a5e1c37f0c9718b44bb464787ae108a1bfc05f00c60dfc323864b0ff21f643ea898f17861f8c0418063178a2ff6220850086ff2ff41bf4bc58ed62f12605c57912dd0dfe1bf8c0992f6262c3088bda980f05344ab4c0597b625ea5ffc6f714df090c373437f86fe017c031864b0af229ba5eec6ef0dcd29be1bf898b0c2229bc4c78bdd161e258a537c37f0c222ffc5374c03979a25fa5ffc39d0fa2262a537c96f12e6194c5374bcf87ae0f7c5e74a6f97861f921bfcb710faa1f645ff89730c22263c4bb863912d61644221837f0ca625bc5378c018fc62f0e1eb8bc294df235448b876f13061ca4364820714dd2f0e1ef8963177a0e5a1bfcbc30bfa1f940ab83d706fe2f3a56ec0a3013a2b725ffc7d50c222ffc4bf8bfd12d62fb4221859097ff020402f808300c61b343d28bbf17fb18e44bb4bfb845a2fe637986c697ef0f7c3f14bf58f1e03625f9c73117dd2fc600b801b0b1503664c1873101b22fbe34c86b497db1bcc3614beb8db61ee41974be786622ab41974833906601f25f2c47f0b612f765f287ef0c22020c031805f13162f9c3258b5b0f9a260c3978bdd0e4d2f9e5f287ef1316184448b88d50c062a7455f8be697d3134c4b34be597ca0e5c3028bbc97cb1f641ce8be497cf2d6c4c14be5931618443e84be3841a1ad25f0c72f0d892f7e1d487d097bb15f42804bdb8e861f325ecc0e702a92f5e1d2896297ab027c04e811506d2054a5e9c76d0d3e1b5a5e8c2ef06192f3e1cb8962979b1dd43f04bcb8e5e1aca5e4c5cd0f8d2f1e0688310978717e43dd87e109ba1c343b58bc2978b1dbc5e1c72713052f061cf8384977f1fe43234bbd80fe017c05f817c977703f42d74bb980fe245c05e811e976f017c46a80b901e12ed6050809d17670d9c5ac4bb18ede1f825d7c58902f52eb612786ec9757093c3744ba98eca1f6a5d3c77f0dad2e963b787e297470bdc1984ba186c60c725cfc47f0db52e76050809d0492099a5cdc77f0db12e6622886b2972f03f45cac3d906612e4e39787da97231ce43e7473b8d321cec5c7c4550d652e36060832096fb0bdc3dd480f873a0c7206cc20d01420274407897f01b2261c37b87c304e1036606c880b1305208e3b586e490171a6439886b281b3203c4bf820d13061a6448988d10142027404986b101b2257c124826b04ce1be41a4835f06ca259c4ad895716ca11442238213042a25ac5be896f171a033402e88231016202400480c30b6212a62548132819b07840668130971b244c468809301e603dc00488091016208c02e81e10762107c1eb834681b303644bb4b8b8012218c406c8c910192a5654a807c96f70a7c543c2990839220e23a85b081b3) (ReplayFast.packedGroup 6 0x56c3098a8a951f2a3c5b44db7905229d4458865f152636d622786130b2136ce3e4880287570eac6d8c74b0f9d36be17f83849b5b10e4291846c9b571bc457f4d3f841a34fa6d4c6a51021362623b85ac8e1736240f1420384061c2a6d3c56b0f6536962f2892e9b471b1436486fb08d5368637787c69b3f1bd459a49338bca24ca218c43109113676054838a9b37034c2c94d99906e09e26cbca570d3229226cac5690e6a1eba6c9c57b0af233aa6c8c27307052e4e1ce8b929b1f17f428786009b1b13a43004d8b84662d2a6c4c82910ad361e12886ec9b0b03cc0994d8384960cfa6c0c19b016e03aa6bfc00509190e9e17883a69afb1bc459a4b1f85e20c3c1c28383019606f458f4d7b8ea61f6a1d3c3a7191d35e628e8a929a2f0d6c0688d169aef1d4c3644b8385e20e9c5c14d7584e61ca26b9c3ab0f9e0a5c1c14d7187e60fc453a4d0d85ee34326b7c44f096535b64ad8011002a004c4644d6b8eea28426b4c1b9015a0592454c621103222a26b3c01312292bee57d88de9acb029c2d7470b8e1609e2010c023004204b40994d63815a16ba6b0c70f04f11eb632d87ac9abf15242d64d55905e355453a4d5d8eea26f26adc76f137d356606781369aaf114c2574d5596d211244064d538d3a1a6c4064d518b2614642ca4d4f8ede28f26a6c0ad0215352e683849b1585352610482889a8f0f644ee4d4588a616526a1c157070935060658592889311242c84cf78662324467b81089a7f110c3644d3d88a61ae2438c16510e209e269dc8fd0ea61dbc4824d398ede291a69bc699144534d617883a71a67034c1874d31802a004401f4d2f8e2a144438e4d2d8eae1b2258fc2c9163d34ae34d84e89a531a8c53b4d278f0e1f8a692c61319e9348e3ba8a3a9a43110c2ca4d1f8eea29fa68ec2070d91346e4be89411529346635287ba9a2f0e7c1874d15841a2dda689c115068121f6443887c9a2322445b44d0f888608343634d0d87de0cc2685c69f0f7534262ae849e9a0f1bbc3724d0581ca169a681c813108134060b08a8a92e725cc00a80110026229267fc4590012221267ec6970d3228443c78a1299f71a5c34c8a2f0f1e28c267cc2f10f7533be677816299ef21144194cf588aa1642679c811112933c6511878f144133be4258a7499db20f406a4ceb948628ac3298a1c99d30bdc1974ce78cfe1a0400a4ce5850e1d8a671ca2314421db438a4ce193ae1ce44e94cdf83a205f266ec4690d91336e16e82e10415336612686ec97371a7c5cd4ccb9996335e1ef87e4999f333c66aca5b0e722932669ca5b14aa33463b68712999f296c6638a4c999b30b439c86b299972bac4e34cc991aa22fc663c6990d6533161f787e49987022c3434cbb805a00ac1904cb9811202143434c7983aa047a557caaf1479254e3998743148d253e4ce80fd139d252e08c8340928f01ac0bd4943808200fc376493f8d2e1eea49dc72712561da249bc5d912671bd43e3492f8df61f1a495c72705561cb2493ca7308d21404393492385de32ea00ec8f10039247e476892a92372384491490d921a249a48bc8f9123d2456484891a91eb244448b48d5920a2452465c8e91195232646e88c8918f236446348c59202231245fc8fd117d22ce47288b2914b23d4452409191aa024244bc8d5112d224e4698892807700a401d4031919a00c243dc01f10f5233e0168c7885a30b4465c404b8052012a022c0950089011e04a8046808b00cc02240478066011a048c8cf0121005600a80908027004c04840118022024200ec933003924ae497801c9247248c00e4927929e007248fc93b0039246e4a5801c922f254c00e4915928e0072465c92b0039232648f801c918f246c00e48c59286007245fc93f003922ce493801c914b24dc00e4897922e0072449c9150039021e043801c810b021400e40418082007201fc03f003900ee01d801c806300c400e487b91960072044c089003900f601e801c80bb21ec02e400990f60022434c87b10d101f6459807c902b22cc40a488d9166225a43bc8b3111920a645f8828903322fc40c4813917e204a408c8c510212176462885c908b2314422483f918a20fa410c8c5104121b646488a490d723244494861919221b242dc8c910b520f6464883c9087231c43b4837918e21aa41ac8c710c120b6463884280fb20dc03e4829906a01f202ec82d00b9209e413805c903320a402e40099032002240ac8150011204e4098008902320440044cbd86aa32f2556c035155929e601b8a789013009440440cd86ae0332660c76d168931260208c4898db0dc46364afb869e2bea560c0411581042601a810883c7025c0f140d78046035a10bc025042d086e012821a8433009410c410b806a042a083c035020d08f601b823c847700dc11d44878072121a246c0390919122e01c848a891300e42444459804e116222bc02708ad15ae04d856a808b008402240478042011a06ac02301a931e61538c789973028465c4bd58ba22f525abc02f16ad2ed637b8bb496ab00bc5aa44a38082128a24fc041093d128602084a088df00bc2374577814615da2bac0a30ae903ae01580ea81df00ac07740ed805603b2078c02b01e107ae04f81ea83df027c0f741f1813e07c2025c03b00952b161488ac4956b010455a411d807a047208fc03d023d048601e81208247))) (q (ReplayFast.packedGroup 6 0x340078ea7121a37f446c820f003a3aa407983309d530ecc2e5802b00523aa2755c00b001a003c753890d076637f446c820f003a172c47082ef069600ac01483e5066203cc754c14d03b6107a753c8e10ff224441f28dfd11b2002c007800d041e00742e582ef069600ac014833101e605340ed84231902234c46687bb0fc62c8419783f70da220cc1008ea590ca08f26dfc2e308212e4e142840107352e3e30a8b5e8b170ecc20e420f9b7e23b44708dfd11b20bbc1a5858b0bc223a45c989111a663a8c10783e11902108c0f1885310aa20845c74ea385de0d2c748c3e3020a0cc2107cdfd11b2162c2f088e911a62334107881f14ea11ec2d6853d1cb30114258420f91c20d2c1778dbf11da37f446c858b0bc22e4c4888d3311d2234c466801f171e2074410882f08f616b42d8853d020612b42278445104e20341d7820f061934ce1d88d32971f003c006800b171e0ecc6b7c7f912192e3e187830d0196234c466801f1ade20341078045171d35be2228477008a12ba69dc65b08f616b25c9c00b001a003c4708dbf11da0d2c1f28e6505de0cc40828d3b1726243269dc8e107ca0bbc1a588d3119a007c1d987e314f62d7c1868b211922187472c4b9391c20bbc1a583e51b7e23b41988dfd11b2162c34781050bc223a47358d3b05d2397c5c9841c9a77399446988cd003e29d4417881d10a201140f1841f075e2e3e5498e671add162e6df88ed001e003400588e10b5237f446c82ef0696234c466802b0052007c2c58e9112220f941988e6501e6040c082814d03b6107c211839d07660ebc640890d0c5a1f6c3978e6b14ea2a4c73387af171e34ea748c30111c2019c032800f001a002c3348e9107ae0f643fa88b30ff20f541cb839502ee3a72748cdfd11b223841a5830100ce01940158029001e003400587f9121a0f541d9841f1d22076c0a64b7f86960f645bf4e9d85ba02443ca828a9d2323842d482ef0696003c006800b01e6048c0e6833103a60f641cb88b29b7f37f446c800f001a002c2c685d71b7e24347488dea9d271bdc3e34dfd91c223e474986110016003c006834b05de3a744868e99123e15e447880fd0766234c466801f1be60c341988df9066607d46f585b11776174c6fe88e91d3f37dc4064e9d8016003c00688e1069623e4749861105de3a741ce87db0ff224441f2833101fa00742bc88ed01a23a7c1884ea18fca2c8441c4e9f9cfe34ec3f14e9d85de234c466800f001a007c0058b5d123e37ac2bc85d311e223a407e8df3061a0cc46fc83330b6237dc5dd81f51d3720346fe4e939d262d9c4764e9987662d72749c00f001a002c7498e978af62292749ce931d323a5c4884e9995d62382749c00f001a002c74b89110ca63a4a74bc8f9001e003400587f91d2b2d7c4864e938af20072748c61116bd3a3e3fe890c9d1b0bbc1a58b5c9d171d0c3e94e898ede2af23c2c785105d3a1e2aa86ec87ef0fdc19881c10fc93a16054816287730ee46d84e8387ee3a0607c833090eb206443a4e7f8b2a39f635787ba9b7f002c007800d123e175c6df4e7b8c3a1f3273cc5451cef10ac2734e758e5e1f4a739c6d70dba1a845564e71808e04ca737c0d11c05393e07981151c9d39b630885929cd71dec32d87e8831b108c0c6841c971f354c5c74e698ff22442733c5130a2a1642732ce61083e063c731c18b0b2539860ca81910b25397e1748c910f6139761d287ce9c6b00bc0168e349cb708541d7830c9cb30a8454a43f587ea32443f14e57850a1ca272ac3e5065d394672887cc9ca71abc2ca4e518f761aac2c84e4f8b5e23c2726c69b0d3a2a32721ce431219392e0338029005a3926136827105a60bb2723c357118d39163df86949c871ff447c4e418ca6244271fc6e70dda1bd424f4e3d8e021f1a71dcd41042a084c71cc0d31c6f11542268a8a9c6b1cbc3a186c911f92fbe10a8bee9c671d5c3aa806e9c63039c18f4e2f873a0c8a716c483090a29da715c3c9079601ba20ac415026138a621b84a29c4f0e5c154839a9c4b0b140fe82769c470e5c1cc82db192d388611686c49c3f0edc0f084249c3b0cc46fc83e3105d386e3e787cd076e0ed428a8dba9c331ad470bc7b9061938561ff83949c2708b43ab8755063a0c840d3806e9c2325dc0098011122d2a261098a889c1f0ee43a787ce9c1b1a74705c2f30f75381634b87751c0a1b5a704c363067d381e01c8e089c0b1dd43f085471c0e00e43f18e0503861a5c3a18dc70f5e20bc44d86b30a8e144c2b54e09952637f2703c7750d2e1d0c3d784a70d6538161658b3a9c0718542c94e018f321fd26ffc1cd023937f62a38dfb838629d26fcc33105960cca6fbc4770b6137d6124836704d937ce06182f5061d37c637f804909ad2a4634f8a909bdf004c00a803c9bdb195c57e4deb805600bc2d34de98136025425989649bcf195c3f04de58ca6287a6f1c6390c5228d26f0c1f7052609e26efc1fb04312f861068be09bbb03440994ddb8e861eba6ecc2e90839375e1ab8b5c9bab1a843dd48399072197a6e9cd530f75374621e8dcf8aaa127a6e6c7e117621dd45274dcb913615aa6e4c0c10b29371e04d80990f6937161f88b1896131d745844dc3889e12b26e0c753005a00bc3644dbf805600bc47686390b4d36f601c80350b6136ee2b5805d114136e630085f902c2) (q (ReplayFast.packedGroup 6 0x164a723c53108d9390632987e09bf71a643dd4deb8a461402544c2af05d924460ce817a920b0a9c14448ed801623b2480c19f02f923f61a78bd091e314f46fd48e991d223c247cc78f0dd923c600588f1123600fc01e8af491e323d459688e900161dac01f804111ea1dd437688c491db1dac3ba8943118923a63fc891691bb0db418f48d98cba0fa43f448d387661f4a466c455089a2a22452c2cb1d35083e2d885470b5d024607d85af036e04c2033c00b007e00f417782f11236308c459406584260bcc188402b81fa04c2005c20f0056002c1b288d8803f1e4c72b400b8056083c005835f11b9003e3a7800d876a1f3a005c00b001e003400f891f1d8e2434107857911e2019403383471c8e23e2033c0911202092410740658016003c006801f123e3b1c486857911e203cc005800f001a15ec4528e4111f100be0e6811e8053194c5d8401f81a2241447e806512120244480806501a2241447e802f0052003c006800b003e0c4469982130b2a1154229844d1196233437c801d092e019a048c02b00ca241447e820f001e0034005836506be231c46488e911da0344484801f0622002c007800d041e00ac1af88c906ca231c47488ed120a23f403280d11212007c4828e7f11f9007e068890511fa234c00f859508aa114c2268091103a2da402381e1026d233646988cd003e2da45498a8d103e03dc7384909875e085418a48e991f2241447e800f001a002c107802b06be232434b80651d2a15e46f588f10ba623a423f8b250dae0b3474b800d0016003c464820f064e234c4668ad716c2194c32a891110661fe4432890d121208ea74ac00f001a002c30886391d293b161198e4f81e60d1a725c0fb1c9507160af83dd0389392e32a85ae832f078406781969977046c1a34c778c2a1642545c77f0fc52396223869b0d6d0246466801f05ea0bcc546402b8056392a033ca8b09ad00b632985ae805700ac0168ec500ca003c006800b1d9a32ec4768905041e3b24462870300ce3b2c19f890511fa1a5c107800b0466091436c8b3b0ed624443fa864f03aa393c048867f18f1019e007800b001a3b24462890511fa083c033802b005200b41eb8ebd04ce08cc19e8b3b12220ffc47282f1073e2d7420f88d903b631da764c20f00ce00a40168ec89d9b003c006800b11f23a3c47c87fb1222241447e8e051d9a2402734c0f307ae0d0265dc579001e002c0068cbb119239a44868ec7920a29f447e4eb387d22a52734c00f001a002c47888f9041e15ec4528e47068203cc720c5af0ff23902723c00b001e00342bd88a507ae39a4721c6530fc924261d98eb080cb003c006800b0692242448f8065122a32ec75940658692003c006800b197623247238065005600a42ee815502a237ac0e4869103d9242676389090692392c48288fd001e002c0068ecd118a1c044748c151c853b361078029005a37d637b8df49d970d041074ec98492314c75e82669d8f0d24015802d06b23b1619088dc9d871a8435188109d831e5433d87f49d7f06d40db87e49d7b0b541764eb386b22322482c9051212083c1b386fd1c9537063b78bf69b7308cc1a34c8b85ea1eea482c00d0016003c64588c906b22412645c20f005600b45fcc35f06412416007800b001a2fe4462802b005a322c1ce832311920ecc1d783b1073e24346e089050d3e1db436c800f0016003446289050d3e22cc7598db91d7707fc3dd4db9841e0c9c6dc8eb990c608ea759c20f00ce003415d82cb05161f8c70a89109b73234c00f8861152638946974c8b805e00b46458db89c6b0b2c71a4eb183fe07d41864e35857e10726dcc00f001600345fc88c5041e0c9c4698029003e00b43e7890d1b8224143b6869f0f5e1ec438987150db20b9c17482eb03fa08cc11d826710ca142c1b2835f10de209c46388c9170638925fcc02f005a2fe2545c5c711f1238617d87ba841f003c006800b1d6623e4007800d001638d44708db91d62083c46e802f005600b475c8321064623941ce82f70662107c1b588c701fa049c00e85c30b8e23b44748a8b12022fec6a288fc951736e4758800f001a002c47c88e1041e237475c88e505ee38d4198802b005a0c84191839d083a0dac46380fd003a170c476841f024e171c47480f503c20bac674823711a6233400f85930b2a14642228a8a9c6b083c46e802b005a38bc007800d0016238410788dd07b222cc75c8e35121936e6005800d001e083c46e88e11b720bdc4598eb9121a00ac0168323073a38d671a87ce9d7300ac0168eb787860c8a75ac44d0b2136e647c88e11b720f94488800b001e00343fc8eb3921a38d410788dd005600b462c83229b7336e4758c20f11ba0d2465d4eaf8a3a1642756c6150fa136e64708331065e03cc10788dd11a623340158029001e003400f800b005a0c8c1ce841f083a076c0a688c701fa049c00e857911da3ab448683c311ca16042c98595114a1eec1c28383040210b42fa85f7052236e2756c00b001e003400e8e030b022292755c40107292a1e1d78a8706193aa67528832841f083c47c4ea7850a0e6a74ec85d043137f62a386d6841f019c03283011d4e0f5475589110016003c006820f003a19bc6fe88d91d5a3aa44708067001e003400583d707b222cc1ca8e9d0fe93ab62e5802b0052079c089814c9d532384177834b0016) (ReplayFast.packedGroup 6 0x304092808100fe020c1928d6d06b20c2c3858b9d18193c66144872c9e2f244c04988d112ce17844ab80f701a22d9c2ca831500ca1134466880d031e207c02381369e2b1bcc5354f138dda096c3724f119e1e1f6a097cf0f0fb61df43ef854b013e3c3c051864f0d2a25ec4898093073a3c4409285cb0bc2175c4b7896712d61974229882f0b2a20744288045025e1eac2594f119e1e25ec489809311a2255c1ae8f03083a107c1758ed303c2216c549857b12d611543598b81183b1ae434e82168cbf197c5e7c57b12d5197e04f8f0f01462f0c3278695131e0204041865f13061e8c3b78bc512be307439787d71306020403f80610fc62fdc1eb8bcf12c605e41ca827305161c54639869f1e2225fa60ec983178a257c3b7809f1e1e028c34a808100fe020c3ed839d17ee258c1e185891ada0d6469f89570b9617844b78967198225fc2c38897093e2eb25e2c76f1659197e2f88f0f131e244c049808100fe020c3a98d7b073a30744af835307ca107420f82e9036e2cb42a58775103625fc45a86f30cbe38845e28d3f1ad930767878753013e028c3278695131e020403f8c1d12c6103c1ef87e3010201fc030876b0eea1ca44bf82891a92005c788cc4f0b020cfc0a1811e983b0c9c7878d7b073a1d4c04f80a30c9e1a544898093010201fc04183c31ada0d6469f89570b9617844b789670cba196c5e2870b07ae0f9c419886506ca314c4bf847f0dae1b74351823a8e17244c049841d083e3994174870a978b196c32e891301261f7c3be841f1cca1c2a5e1c98f0106018c5e1897b183a0f7c4b18bb113061d4c3f0876b178a1ca414384410a02162444b4d3f81a22e0469f83149e1f18b41bf4f0b86be0c7260ec7e5131d2f0e60e8bc312de16b423a87e10ed61dd4411897e97872f0c2e585c70b86255c4b3896b0fca020403f808307ce0fa47858f0d8b0225ca785c4531226024c46887e10b2a16443bd80cf018a184c53a8d5315261d1c5b24bc39786028c04f8695065225bc57587e50fc2257c1eb877512fe16ec5b54f09864202d461d4f078f521082782c29d08393c0e39787a90fb60e7420e4eff868e096c1a04efd83be107a77dc7390d693bde040807f010618544bb866912e5374e3a186b29a7718543e64c858ed61e3c3d88c098e66260a5b8c5a9064e2d3c1a48329131e020403f808306d635b460483b316e2262a637c3d7168d302617780a1013e027447e830f041a03041358c8502992d3e04f809d00fe3c02325c0a1013a09241b2826e86533bdc4bf864b0de60ca226dc77d07ce1fa2194cef712fe25ec6048add09b6259c5a787e50fc20b3c3b581bf1226024c69d85ad14ea11d4194895f1047092437643299226234408183291ba5192e26d89671dee25fc5a785a90106192c4bd8c0915ba208c4b587e10ed61b942be849e983b2bac4af482381e6027c04e84530b5a165423a80c1029a255c07e8a6b12bd192e77b897f0c962b743f0876b15ba208a603c49f0dc9208e63785ac8c97192c4c58b4f1226024c46886110f9a1f4415188230fca1f840df82cf0ef630743a48a7512d6398454948238c96262c5a786110f9a1cbc1bf85ab12ee18a44b58efb08861b0a325c08100fe020c411875313062ec43298add0c9625ca411c4db1dee25fc5a780f30b52020403f80830d86110c7108d6d180e25ac230849f010201fc041857b12e6194c41187e0980f027c04e8595018203446034b4f9dfa25ac77f8b4e9e0305540a980b502452d3e040807f010616bc0168add12e625dc3088c090c5a16444c58443169e1f3277fcef712fe1bcc77f4efd983a3bf277fcc091dfb2b742d744db9dee25fc37c84db18122b74051809d1506136256ec0a3013e193c34a897689b73bdc4bf80a3013a1bc456e84d909b625ac23a84431df7028c04f85ad0c9e25dc34a8ef98c22164277bcbcd12ee01fc04080830ca625cc04f864f01461a54314896b0c5a262c308865b0cba244c04988d10b22110c5f485930f9a1f440c8851b05462a4c53a878b0dba0b2c3f14e2989b238a426d4ef580fa3bce433823a9de30e944e34eef87860e52776c7310e253bae143872a9dc70c8418e81a71dc53ba618e8ee7877e0f040374ee586420c7436286c7034e14c4771c2b700dd3b8640d88c285830b0458c4edf8dee2bb2097c41d0842062c09781e2875b1f343e88749075a2da276ec5890b0e246a76dc533035601ba2a2c5f90bfa1f942a281bb015206141678829106629d442788111aa6058c76cc2fd0f7533be30085f9037606246774ed7848e1b9a76ac95f0026004400a891a9da71f8c5908ebf058629d2768c9f1186a276a767c027004a1ae2766c8e105f22042765c6ad1c2d2d361f78a7f065e1dac5a64c79817a31e2764c9570026005400888c69d8f0bbc1a5832e9d370cfc1a181d3023d03be05c80ee9d2f1db44df4e95864202e461d4e7f85d62a5272bc57d112d38ae21485ac8017002c7154def801637ba584c00b161138ce0058e329c27002c7094d31801634c2672c00b19c9021e00580869973002c65c40858016021201ec00b007902260058088807f002c01f4041801601024a1c00b128531160058c449887002c621476380161d8a61dc00b18752a6e0058a9a9567002c559406f801601ba54bc00b152d2a060058a809533002c54c4e3b9c76)))) (q (q (ReplayFast.packedGroup 6 0x11142d685b10b2603cc0e080a70182052c5da8adb0db629e41b2895e976b244c04988d10d461f446d88a8d1cc22da256ec6c304c61b22422c5f90f9a137439787268a8b104420dc209073502862a28957025e262c2c6808100fe017c04188450c2a25cc20d89870ff6263c050895f08222b844ad8add073a0e944b18397072a05e40768323040e161c44b4add8f9e1cbc3a1897b15ba3882570c35105de3032050c41b130e02845da897e814304bc4c5841b130e1fec4c787751c0a25ec2a280a1013a0d9c37e8cbf04de177c119896708fe1b7220dc95706ba04bc4c588450c3a185430f854512ae244c04988d10836257c07e8bbb0b62083c5eb83b500ba2da441388b51c3a1ee47668483180201dc1f0866115c20cd2600c093122623445b48e1d05f220ac4338e07047a0cd25ebc0fd041e2eec097898b0f9e024c4688bd7053a017454988b5180219840ef83e3083d3006489809307ca3b4c20f4bd79226024c20e83e107ca0f8c5dcc81b110b22d4330441b8a8a04bc4c589570f7a01fc0408083108a18544b9861d0c3e18442d4858d0146027c04988d117721ee45eb820f0f5a34fc079898f0cd21a546d885ed00ba2a4c4138885103e106c6af87cf083a1ccc1eb8c011305357e10780f31a7e0ecc3e5895b0f66357c535c53d0b59106e25287b9008e106c3e787431e2e25ec74f84750dfe29aa20dc41308363c4278bc7430e6625ec4c186d70dfe25fc3c78b389e2304dc20f80d1074a256c4b1835f1e1f0ffc1a04bd78a8a04bc4c589570f7a01fc0408083108a18544b9861d0c3e18442d4858d0146027c04988d11e1e19a434a85ed094a36c4549881f17ae03ec0ef8047026936c61da8db097af01fc040808312e619a4097898b1226024c44e8a750ad60ba45eb87b494d729ac4bf4bd78ed60b3c3fa841d07fe2f5a787c12f0f7a2002786c0d106293a7e3dc891311a21b5c36c848303fe116440880ab0b290a6e3a587cf05361ec25dcc545025e262c4ab8e9912b62ee410780f31a7e357c57a823304921b744bf4d5f890a2cc44bf4d3f8a96357a5dcc12f0f7a20044ab812f13163a644ad807f0102020c422861512e61634030805f1772258c1e983a50f9e1d0c4bd85890b0e03b444b8c03844e0c8a5dcc58d0f7a15142d4809f108a1844051807f0102020c097898b0c2a25cc33486950bda12944ab809311a22f3c3fa876b1772260c3998e1b0f5d2ee62c485871772225c1a3828718e60e6c1ce860d114e1caa600c5a90fea1dac3c7897f0db208cc5dc8346979f0f5c1ff8aa112bd2f0e1f3878b0fc52e762c3846a95bb2a743df86ef15ba300a422c957025e262c2c88b670f9a110c4ad872f0e8630644bd4545908a25ec4b7812f1316244c049808100fe23440418b9d0c9e19bc332898f12e618542c985910fc211342a24b9d982625bc097898b0146027c040807f01061a542e3896708a62e7463b8972973b16044b7484592ae01fc0408083108a25bc786812f131618542c980d112b616442218c18914f1cbc09787cf13152116397896f025e262c040807f01061f3430a8f0c8e17161407683228cbf14f42a587ae825f028c04f808100fe020c78787fd0ff2261c5e1898f0c9e1a54097896f0b96170c2e3895712d6259c385897b0cbe25cc32b8659108a1f5c3a989830ede3002422c7db06ba244c04988d1073a34fc4ad83c312c60f7c6e2841f108a1072385c7fd130e1fe44c7809f1e1e028c5e1864f0d2a04bc4b785cb12ae171c4b385c312d60d74489809311a2114c3858f11073a2e044ad83c312c60f7c6e28b21083e10740db884583c20bac6db470b88a6255c39787d71a8a1ae406080d1041a3c6a097c7f91786263c040807f0106194c4b98bcf013e3c3c05187fd130e1fe45e1864f0d2a01fc0408083131e194c4b9865f12f6196c32e8913012623444538f11025e0e745fb8963078635b41ac8b9d024a1784385896707ce0f942298e0d14ea20cc2ca88450196041c74f4b9d8ffa261c041808100fe1fe45e1898f0ca625cc32f88a71e22027c78780a30c9e1a544bd812f17ee258c1e18d6d06b20e742c685a91226024c46889570bda37cc0688b81094a3c5c18a48a7813e3c3c05187fd130e1fe45e1864f0d2a01fc0408083131e194c4b9865f12f6196c32e872f0fae2e742f0895706ba229c78f88a70ffa261c04f8f0f01461fe45e1864f0d2a263c32e865b00fe0204041865312e6197c4bd872f0fae2e742f0895706ba1294489809311a21acc35a820d063a3c7278bcf1711993c7e4ab858d010201fc04187b91e3e35b40688f219ca62f1a78fc05f063e162407648a78ffa261c04f8f0f01461fe45e1864f0d2a263c32e865b00fe0204041865312e6197c4bd872f0fae2e742f0895706ba229c35a87b9181a257c1af8bc71ad930361f28aa0914f1ff44c3809f1e1e028c3fc8bc30c9e1a544c7865d0cb601fc04080830ca625cc32f897b0e5e1f5c5ce85e112ae0d7425287c91226024c468820d181a16542c98455089a1abc453895f06be3c766b687bb05ea23341828f179e2e0332453c91311a20f947328aa10c4a3b344534c0d8182034478d4b9d8b1a261c2d489670bda114c5b28d45024a1ae434b80c1041a25fc5ce8349181a3c6e191895a981b244c04988d101960c2c6a9870b07ce29d25cec6b9041a) (q (ReplayFast.packedGroup 6 0x153c29085769c0f091419f4dff84e61cb26afc7a90839353617187a09a97017c0098015002224326a4c4d709b214a42384d318e5e1c9c4a94ce783a62ad2666c04904dd30861708bbd80be2ef2608c05f0d02339c00980111daa00fc01e8346969b0bdc5a64b5d86b62d72385c5790e1530361a88c0c97df1bbc608479f8e0a33321a6c34d18411cf639e8bee8f3b017c0cd806e8c931e74047879e8c8b191403586489a371ee476648cd804a2332642c0391c59304e1ae8e98982335f46a54c0b91fe346a604c6991dd92e9e34f8ba696df1a645b748f1813623c214bc1b91a99080e14b820298030b646a44905840e24125fac0bb1bfd2f6602f8013002200544624bd1983e27225a9cb53179d00be05d802e979f017c00880150026250a597c05f165d2ef60098d30976f0da46d24ba39c9e16c25c5c017044e30ea5a7c3b315a70d2c5e8498f887615e4235498b81860c424c3c5d106de1f1a4c1c3ff067d25ee08a8361068503ae00b80ea92ef0ea4187495f8dfa257a4b7c0e712d70dac190496387521f3a4afc5dd12b70dc43e3495787ca3b1a43ac3c30fb50ef643a83bc91a32b4c26948a7850e1ca244bc10306651e2e120833e8d130f645d145c385de0cca1bfc69d03ea1ad2194cee10f1908c65c5823a825f1e2c3f182cb012503663988be28147169c2be846c80bf017c4bb40a1895604da04fc29d0546109204ec3e90fc9024e34b86d881070da408f407f8e721a645c886b5073a083418e40638e8e2da2030c27104de0814118405f825e262c02f8963074a018c4c788a700c21f3a031c07f130e0274097898b00be258c1d280a112d6024c46883df0106018c4b74083814225ac02f896306fe028c04f85c30d2a193c66b4081831e107a030c07f130e0274097898b00be258c1d2837f014225ac051809f0e661d0c4c1897b00c21a542cd86c9041a30944ad857f044e395a030c0a112d6020403080830fda19a439489271a3a0a2203fc0a112d6302c3fd809f06fe028c050896b0baa1a54041807f0d11018e19485d7083e1f3c4ab81e1161e390c20e851d053a22a202fc0a112d6017c2eb895701b2263c3fd8987013a2edc097898b00c6020403f80830af625cc44b87ef179e0ffc5a787b912be260c5dd8b5b0e6617cc3894897825e262c050896b0af615fc2be8897177a0e5c1cd839d050e30243e7405f81b2263c5db837f014225ac051809f0d2a017c3f68b4f13050276050896b013e02741a4835d06b2255c4ad85d717b11a262d4857b0d110366031837f014225ac051809f01b225bc2e18b070d292f561d982ef061d036603180a112d6020403f80830fc2194c2bd897280c72f544c1806300be25bc050857912d5017e04f837f01461a54097898b014225ac03f805f0652263c3f886690e661f3c1ce857f17e9018e097898b17aa260c050896b00c2018c3b3873301b21f3c4bd839d0afe15ec2be8bbd0b36225c68e839897eb05f41cb4be98ca62d825eac0a112d61dac5a74bb7814225ac4b785c317d12d3e04180630af615fc2be8501157e225a54ec19311510dfe050896b0c520dfa4bfc3b70c97187c3e840b58c3a113c2c840a1825e192c400864b131e02842c680a3013e027403f8083153a178c34a80b506de055406d897f07ae0f941ef895f12c62f5419f86890c16161c1cd8209112d25fe04f80a10bc6192c4c78a9d01461a54489c64f0fc902d61b8809f013a017c0aa8153016a03c2442c3690f8d192e0508125025e262c051809f0ff6261c6008b4f0c22187c30a861d1dee1a54442897f0c9616bc2d8820f08ea244c0e18bb70dd21bb43798bf512f52ede119824912be259e1a9833492271f74097898b1226198464288ad0fea0f5c5db464b825e262c0508c010ff6261c5a78ef70c3a187c092809311a2192c3b58d3f0fea0f5c4b389131b62206442b81e30842108c1d2835312c60ffc4af4bb7825e262c04988d110a22da40f183b50841244e489809311a22ed61748e7e92cf0f5c08281b312be0ffc4b183a51e0e1f3a325c88512fe04bc4c580a11802027c5a7861101463bdc34a85e112ce185430e861f0fba049404988d105362da44138819115a208442b8bb50b5a11d423d8bb7020a257c32586f3049225ec5fa86ec976f04bc4c589130126078c41782e9190a1ec43fa87cb07ae10825dac1c10b5619842b38e58910b04bc4c580a11802027c5a7861101463bdc34a85e112ce18543ee891311a211fc5b085b103822edc36b8bb50d461a842ca84ad014e14f40048884976b11fc2d880f3182a25ec30e861f1226024c4688445176a257c0818c63151a2f5e6d88b68976f244c0498d3f0ef22ee25dac443013e02741b2814b1e1e16344b183a50f9e2edc5b8c72f18312d3e0508c010ff6261c097898b0b22110c5da8b4f17ae25fa5a7cb4f12be192c37c86f31822259a5a5cb4b0b612d3e2d4809f013a0c9c5b88b4f0b2603045ad814d130603cc3c785b108ea096c3764bb581421644221812f13161a2c2f0896716b6114c4c1897b161e2ed44b1897f0f1e1fd41eb83ff12be020403f80830de62fec3738d6d04663b1a600c96f0b962fa25dac0a108862ed45eb8be98146027c4b78c130cde1a525ebc09f013a2fa42c985b1018203cc0a64bb5814204bc4c5809f013a024c46885cb0bc225bc4b3847f089e) (ReplayFast.packedGroup 6 0x33c62bc857f0afa0074510824f1b26289c2ce89e3074a1f3c644872f0e86288c6788a1f0e4e1bb46d58dce9d530a0c0094d939f5615e42ce89e30afe15f400e8f8d1452364c4da82f1073e3e1c7cd82730415364e2bc859d13c63e345148fab0afe15f400e81f312da24c47d38cd717ee364c3b787750c72288c5108fad1d5227327d6c5790afe15f400e824f17f215e42bf80e701d23a6c54083190fb53e9e2bc8fa69f5715e42ce89e3041a3eac5bb89b49f5715e42bf857d043e00727d4c22307920c8a7d3c34906ba0c84073899a9f4b090c1054fa384120a340478cdb1f431bb437386f1093d3e7e34f8cf89f370f7c1c14f8784660f7c1208ec7139933767c383c9079633727c3c323158a168458487da99c70e640e7817c99bf0d0c2084ac581d20c8a2cec579158a287c2bf857d003a15ec6718f9b144e08847c3872f0f9e1f3450e839d0c223e7c3638fa31f4a01ac3aa852d1f420a042ce839702fa337c04687f50de61e822cec5790afe15f400e857b1f420a0420180130ce629ec4da832301ce16740f586949f4b01bc3b3828704160e541cc8e1504660f5c0cd89cd06463b1c4da4fa380d209ec7d0c3950732100c0be4f9f8e5e15e451385a306463e7653d89b49f0f15ec2bf85790afa00745628a1f19c63e6c51382210d9211a42d18f9d14461ccc6448a7b073a3e1a7cec2870e523bac3ca85009f373e346714f998de22d4a7cbc6c908d2167c7cac7db1f170f1c1e2806e99c715e45628a1f0afe15f400e857b143628a46718a2317621dbc6c987e31f1609cc103827b1f2e3e545134f9796b61ccc2f987189f2b3d6c2bc857b14362ec432b86590ede25b449888ef19ba06041e387db0e5e1ec438c82c105d63e3e2708a9499bb01bc5848cdc9f170f5c2bc857b0afe15f400e839507360e740ce817d039a32245138b091db611a41f286c9139a08141a34ce38af228a42bd8ac5143e15fc2be801d050e338c1eb87e30ed61dd455f872914421d547a582430dd9338e00e8287072a0e6c3b1839d033a05f4719808d0116073477587a51bd6313c36489cd041a089c47e89b4958b0dd42bc857f0afa00740f9857b143625b449886a919c63e2c5148f8f158a288c7c8876b0fc60f5c1cd819d02fa023404581cd0f4a313c7c9c3e513992b1634c873117621dbc38a86590cae1ec415e8a7510c22b127c8cabf0e522a6415b85270ed13e3e2bc857b145215fc2be801d07320e540e783d702fa1f8c035876b0ede1dd45118a21157e3d2c3768cd9049e10427c5c5791f16289c7c6c5791f193e2e67185790afe15f400e857b0e861f3c1ce8399072a073c0be819b14fa26d4700c21f0645338e7c485790afe15f400e857b143609cc140828714461a647c58a291f1e289c5c8873918361c5438d861b0c32287427184e514461ce434c81f312da24c44778ce30ee61ad414f8b69105e2a340d780131c020ffc4e682fb01fe38727c7c5791f1628a47c6c7f914393e2e2bc857f0afa00741438a230ede15e42bf857d003a0a1c5118273157938063398e009f1315e47c4835313993e262bc8f8906b226d27c4c3490af215fc2be801d04820d0c74d80e71ef93e1e19189b49e0b0a8c7824edb82fa01bc0e783c504f60e5202fc05f1db53b8e02f8ee29dd3017c7744ee580be3b92005c05f001537be02f8dee9613017c5844e3380be38ca709c05f1c25339602f8ce48027017c009401180be004200ac05f0029311602f8c449893017c6244c4380be310a3b1c05f0ec52a6e02f8a9a9583017c5604ab380be2aca025c05f00952ad602f8ab480df017c0374a9780be2a5a540c05f15012a6602f8a989f0b0e641ca8901839e24027c1c215158e0a8c18646eb892a1baa7c0ca351c8629827bfc05f177a004400a801300821baa164c2e905921eca7bec57d0afe0c8410f803c9df71a6477d4f7b873606740be4f7986ca344a7bbc3571be53dd615a83229acf017c00a8d669ee7017c1168ee49ee31ee41994f6f87ca0cc27b6c3531b313b9e02f8ee69d5329fc3ba8dc5198a152c1f782f719d20fdc7544f6b907a214a7b4c3d91b313d9e02f8a810e513d9602f83c7078a0e3c0378a9b09ee183a673c05f06861ba467386e69ec719bc4034f61845a0c827afc5c7100d3d76200839505ba1fd264ec1d719393d6e02f86370c7601ba7acc3e50fd13d5e02f8011002a23a27aac72b0e4e0b741444f5380be004c008801511653d461ec8f4f86a62f9a7a6c2db05113d2e2aa843d0a013d2600d84fb05153d1e37b86e695b31be456c4f4582320d1a7a1c22119b53d063cd87f49e7f1ccc4df4f3d88a612b279dc3a5135d3ce637886e69e6f05c41cc4f3586ba2642799c35513593cc64e0835313593cbe1d28eac9a07340c06a4f2d906a2162795c3b505d61072794c3b701021f4a793c56908a212b2792cb69104e20bc42e89231cbd3c8e40a885e9b330e9417b8b0f1cba0eac6748385070614740c4873316d238d40fe8d989e3f01242f54e858bfe17e40de8e84866f0fbc17b8336816302c40b14f1d84e61c5278dc24304d93c5e12886e69e230f541ca4f0f99ae26ba783c47f16813bde4d782f713593bb61a58b949dc301a43264ecd8e8627a274fc74316be26ea74cc05f002237ba74bc6970d6539fe74b89bc9cb3283430a8a2a9caf12ec25e85349c5b))) (q (q (ReplayFast.packedGroup 6 0x12e4840c437093d332605d811e99730dac18f49478cee0f444a38cc920661fc484087fd197142064a383d11992420433b844320661fc482e88050cce422265cc5870b02162465c4cc9a10219dc664508b8b123ef4486902111e9422600a8011210f235440588be99930f4482e8443210600540088d4b11aa22fc39c8cc8a10b0d641a589d8a0c30d4c4e5494787a2417433b9081081e0f4482e9083128e4182841c5870b1202224a3c0150022251c23850818cee41ea83fc7e520d541f61068266a09b02dc826507b8b0e1624043507992a61f3a667cccf14c111ce262852908e541de035806d07a541d625c843708dd41ce1d989ba8cef15ec33b506d94a2280c52b905b9982289281cc95320da292a33bc6770036416c81c86bf20be41c4009817703ae183c61584f7050e11ac39486f10f4941c616f906f8502082a82fc4010806004a81cd05b0cee006c22183d108de12e482f86f9207141b63988a58a073075c009840105022cbc81c506b949a202c52d503987ae3bac81c820d0415417e77583d70c1e05dc1c98013165e0b8c200820b19b2083481c505b8cee417c37f905aa0d3348c3f1506593de27845ae8994a0c70b8c16d8728a0b719dc82f84b90036110c23883d120ba01ac82d801305c61c9c8318cd920c9419e1d28c88a0cb08341eb9039985a1adc81c8a4ca0c7005c0bd90618fe2183a82fc01b08de11ac35f852320b7416c82ec1d7039e183a82dc013165e0b6c1055059880e1014009504f811a023c207504d833605ea33bc57b0ced2c461788b108cef006c826867709de413a82bc15102a6068407850558d3e1b62829ca130d3e284233bc677011e0234207904d0cee023400d8017208e41460bd806b209f1bfc235504d8cee023c046801b002e11c41e8806b02f6411c207504b8d6628e2823c67b0c1d40e661687e30d6e291c3bf8a448cef15ec33b503186da3e22817c36d063919de81c902f07ae411c37d86ef2062193c33b8667147641243ba87e8a09328a45038b6114a9411e81c801b208b1c042374c2d985a291c34f8a44a08738144dd503f8c921582818c5810d7e40bc00d846b2062148c775860f0c920e4c36f820aa07340bc81f902f20722002820ca5917e6292a81fc667100940f618e832306d603b281dca1f1016288a81cd03309de3e52819c60f071e1f6a817c57b206640ba81bc9bd136a26fc66089b0a06b0bbc19750338cf61fbc2c086ff20631afc00d846b0a4614a4307856107261284370820aa05f19ec00d87ef205e15ec238846f0a5212e42b0502f8af60f42816ca591016292a815c9bf101626ea814c3c700dd130e26190278a5211aa812c349069e0d0c76a502394f20cba810ce05117d407e29987269e6f3b9c79b501d83a607341cd501b85be104280cc1cd0176048a1f6ca530c2a28ba1f5c3eb07da29d280bc6710cda3f9e0098fe6a02b175c4d54f1b843e3c6a809c2ff0f7540463c787f4a01f090c7f5500d8de61b92805c6f320130884561500784520c9243cc87907f1401637986e69a03056c680500388a616744e5500187a213527f8c4070cea1fd27f4c1d107363274154828a98233fc433f87f10fda30442dfc251068e3fa42df8cd89fe3161480087f51fe2313c2c1803f068d400620284070fde3f5c5e7858301113ffe1d48c889ffb09141a34ffb880a101c00a4ff9848a0d127f9c3651fe53fde37c86ea9feb101c08b83468dd71e643754ff3880e04441a24ff182363f127f4ccbb068e3d147e28fe9007932ee2038cba9fdf0ecc20f4fed893a31241fd83fd179d3fae37986e89fd3126c3764fe78022005447a4fe58abe075c17180129ab307846ac4fe38f261e4474c4fe190ba209a7efc11b080e313c2c1858501093f7627f8f549e3b3c741ca4fdb86be314a7ecc49b093a00440204fd7849e004c3cc8cb29fab068c0f54fd3802a0044009801c9fa3109c2744fcf84de09b415682ec9f9b1e543fa4fcb86be381a7e4c1a3035615d434a45518aa2127a7e3c22706413f163cc879b1d313f0e24985c09af329544e28bfb14991e1e1ff87f4858b07d416282931af11e163c387849b87399c6e14fc18c2a17fa796c3b31c6a0c345438d79847a3cb410c458b8766162c20f8a7b16be0a74769818f1af13efe396892b18013ef62c385891189326e1e28c9a9f771c042ec8fb986ce1f1a7dbc35f1dc53ed61ae835313253ece1ae89a49f633a6c120803e9f5f082c18e8fad85520a327d5c1e7080e04440ec4d9384421b1a49bc3df0af2364c51383a5126e3e6e39787ce926f15e43f18d93144e0e9449b8f9a9f4f1dd45104f9b8fc61dac3b78a231b9f35d41c149378ed615e42ce8a250afe15f400e82f705e227344da83630ede1dd45118a210e4e093c49b8dcf0dd93e3637786c29f13087c18e4d938af2167451287fd143934263738d090dd133c611386c88b3b3e242bc8cf11452364c513859d13c615ec50d896d126223bc1d283df161e397420f841d0c32186c7828a931da533c62bc8d93144e15ec50d859d13c615fc2be801d03e625b447783a51f1236ac4e68cf10f9e1f441d58c890e861d2430d88271056217443288731f0e0f5c0f9821904822b2c19f835f13693e1e20e82e90f5208ec13c86d91edb1ee41c14cf18af223bc4b6859d13c6364c5138dab19e227326d5c3d91ed9) (ReplayFast.packedGroup 6 0xc6433b8ec10dfe41fa0bac3191b321fe42bd87db073a19dc33e86df0dfe428c395860f04e6055c0ba912aa293359406a512b93ce44ac4e8429d8f6a0a743d750b9941a26e45c0899e9b330c6433b90b90cfa1b7c808857b0b0216243fa876b0dfe366287cc389070a0b1c13c4d9986321afc33b844308d6428c03590770e56183c81e827302ae05d477b8d9921f227ba6cccef714ce366487c89f09b333bdc6cc8595229236f487c89df135e27ac59980cb22970ecc14d88091c2d45264f1910113693e8e392827d0c1e05b403746df8cfa022c04686bf0af616042c487f5010a1e8437886df08d6082c0368fa2a17315ec85c5147939227544eb8cc1139945166b380131ea6352c76a887b112636aa8a1c9c916c2275285cc319100e19a42c491432172183a8a1c17b00d6066423584c9098a1a526ccc96911d627844e591391b3145061258346a22728445048b6113e9441e51e8a911475438e66d907aa0ff428c828912700250c6688390e30af61624238846f08e60f4403584c90632444c83f8804a27f41944d7507f8632022c883857b07a241fc39589050b120214104827321c611cc238806b08de132488981f3099a14243ed839d0cee110c33e860f187a2a240ab81750602099c1a4836b0042279c1c487b905ee272c4e9895d226e44f635b86b30e8e44ee7f08216a2730f644e551378b2a064c2c8507fa20e438c2c4857b08e60f44238806b08de132418c9113100a022c04686770cfa1fd437c87a0863315ec238806d00d60f442c4910721c60c64393872b22523d5218cd1070af60f44871858908e201ac0bd860f0c9e1f6c33b8443063219a43338c3d20fe40ee1af90f286332014883857b07a2438c2c4847100d605ec307864f08de133426487db20ea160433b84430cf61fb40f68c3d226240ec076831921e63c0289ac2f713b140ee81d85af01e6053477f9099185a44ce5be89d0a2632f3c66c8942a25f426466b8a29225b27745dd89aaa13342644e3512b85ee0f641c0507fa0d641fc89583ef13d2202c4f6512b93a6202c4eb5107a20e15ec2c48b5508e211bc23983d100d601b426487270e563d548948807222719ac889512982f63aa42af860ea24f1c9c16e872aa24b0d3c1ad8992a24727a453f89d2a04300446a58bd9002640847f35121847e082a88fc0111a962f6400988bf223b1d0c74b511b942e270c5c089a8a2330874105511781161e9288ac74312c5441e221857b0b122d54238846f08e60f4403584c90df230b488891130c9e19a488351138c1e1a540e3817aa22340e482550f1a1e23326122833f068e0d94664510f8f36091c376510d84520c72885ce0513a5442618f82630645441e6e6906aa20b1564615510387ca271a880c3a9071143fe7548728a1fb09f43954175839a05d41a38209010941368268322a1f7289c5298b61140943e61c4838b074a43de1ec89da9def30c477b50f5868e0cfc1b08c78a1e70d0419f803d04963a62878c0111bde2ef41a350ef86a642144d650ed93e20fbc4ed4ce193a6275c6708cc6a1d70f7c4f450e987be27aa873c3df13e143961ef89eca1c718c45aa50e194e61f4460d8c38a1bf1dd43b78a4ea1bb199c2b046778b0e19da86dc591141e202c50950d984fe1caa69bcd37143d435e51389c313b643561a689a88cef15ec33b4cab8cf61e5465550d3a0c609fc394872b09fa1e92868c73313ad433e5af90c48cef19dc5aa8b578dfe2d5a866c27f0c061caa865c27b2193164448f50c78c5e01ba84ed0c7213a1f32860ca1321822862863cbdf218b2d6c4df50c386460c741b080eca1832a2c50850bf835206ac19150bd94b228145138cc114a542ee400862d100942d62c889e0a167082c04350b186c20c82819c7ef0ac129ce58789e8928f1bb461647f38b22285a33bc57b14e619dc1eb87f3206616244a3845d2161251e81981d7128e418c3f9867707ae428c393855f002a42ca3f9c94720661fcc3048726a06740cc4a38a73216a42e637f90a2a16f3b9c1914a738af640cc4a3867707ae0f4482e8589216a29cc39387f30abe00548584a7385c629cc04350b58c1e0e4c39550b3802242c2819c57b128e40cc33b85870dfe4142857c58901094146851905108d540ce33b89470af640ca855c9f3138a0bc418750979492297c52e8e0514a140ce1e8905d2066420c1e8801508e241460368f54a0670b8c39349478cee251c84b905120f642ac3ed83c5078e01bc291846508be40cc32787f1215d42ae2bd90aaa163244c47a50ab928e1bf433b894720a21afc35490ab100142be2c085890112429400e88cb16c22312855d097080242ac33d8669215b005470850ab87fe100484b83d70886162484790830c1e3b5400a8d4b1ace0e3c1a9891f11aa165406083231ada0bbc1d98ec71a163ac47964fff93de295c52e8fff138142a652d8a0714aa330451450a79912284a852c7a3179d356e6ad89c4a147148c21c846aa1431dd44f55051a12e19dc828907b081d427e78483428043008446b509d8e6627b284dc73314b541462bd87f120a142664f18bbb1329425e0468c2b20b92f061788bc0a12b270c849c2f11a2d414633b90510b0e162483d8085081142460478408a0a3251c33b84070b0e162484790510c1d251e2bd8946a11f30ac21c8088a11b27741a789c4a113)) (q (ReplayFast.packedGroup 6 0x2bac4eb47c591fa246a33bc3910e551336120833f04c6082a239c3e513ad0cb60bb839a84bf156c2af86ec84bb09ec10540f18af603c482286fd01e105d634f8a3a81e305d426687db1b5215ec12e83d10b1203c4393872b22de1fb419640f19b5209740ba857b20ea0f4423985890f8a19dc221908701e22014324917721ba45ec00988cf04be095c17240f188861f142c4825d1b5205d42669087185a1f6c1ce857b08e201ac078846f09920f4433b87f922e241fc0f6839b0c161fd43b588c7041608341318983194e40ac65586b711fa274a463c233118d32ae50a8b81134d231e61686d9148a202c52744cd9b5215ec12e846f099a132483a83d108e616243e281750cee110c6558b5722de1924463917721ba40848bd8281047e097c1724cab8af60f442c4844319c23bac8938cab223d33862bd847100da01ac221907f1ce630b4788917b011e19ec81c904b0d2a07ac1ea82ed18e6099c1b2902b205a1eec1778ce09e23233c7884e738b1223247de80671a1623526d4c57b04ba1be423748c7a22228e235fc08701120214852425d8de609722f3cda91065130e3b78a6084bb15ec12e84c9214616042c487c50cee110c26188c9007e232c01e887b11263ef400e847f068e3b741778d0b095a2d845f288d50a7a1c9c3b58e72898705d435f825d099215ec26190a30b02179c46391772171432e1f289d4a17315ec85181751dd61f1489848c78b0212848bb85890ff242e212ec6f304b90cb61c8860e84bb1afc2c485810af61f140ba867708861bfc23590a300d603c412e90cb22ee452c48a803b123e232401f88cb007a021c48680891f7a007423f8347204a3b741778d0b170223545f288c70e4e05343b581db0dba0ecc196841ea29715ec85181751dd645dc3e2846b0a5244c62c084a1088645ec86e876b206e41b485e9155142625145008a4f2262288c59980cb06b2452a8aac3b31911432e2c489170b0215ec37f90a302ea3bac51e8a1d147633044fd425d8af61bfc23585290b02128485186bf0b1205d412e87f922ee42e68b7864921ba45ec465917d1f7909762bd87c50b121bfc235806b01e2110c12e803b123e232401e80850b2a03440f6814d118d097637f86bf0af6428c0ba8eeb0fb61f142c4846b00d603c433b8443100a41fc8b881ed0416096c12e81552171423e143839a98cf3b9c63390b68f8b15ec3e24def843e2d56121906e8f8b05d433b84430f8a18442978b551dce1afc1ca8397064605e4865879c8f8b37bc264846f0b021f1437e85e68f8b37bc264846f0d7e162484787c50bc630ea847c67702ea423c6f784c908de11ac03586bf00da110c2c085ed10ea162481e836b12d603040a3916922a945f600e8cc111a945ee0099179847e41ba8aac39d22a945a67759127007e0bb41334defa2d211bc3808deea0ff05dc33e907ea223444434c8a3c9bdf45a423786f91bde05d443a8806a23f021488f517387ca27626f7c1750cee423c8bb916908de1334238806b10ea41d42398589088637bc5ab8eeb043e192486e9172a2ef05dc335860ea2e741bc11f90209bdf162443a86690c1e1a540bb87f503d60dac6f79173043e45d683d90830f4145ce616903912d603043598595141d37be65591271dd637bc48f8dc902a145a637e9168a2e30e44140907f208e45c28b4c6f322d141be8378012a2e319f4009516982ea21d48b48800a2df3bac044916d8e4e449c3d2516982ea19dc847858910ea1bfc35f846b00d640f41ce85290b0212848b4916d147a3224520516d9956449c775916b810a38428b4c677211e162435f903d073a21d422186690c1e1a540bb839103d61cac4b580c122ab44c46448595142d44c62ca8a12a11f148c1e88ee70d7e0e541cb90b702f21e7413f827b211d40ee8a7811e9987023c6614b57810e022404290208c5338144f441758af605d482286fd02e90c66191831d06de03b20bac31902ea18a43188b568c9b0f2481d462982ea0c64314857b0c99444e3e883a516be26ba85ac3a5076626ba326c52f0d7e110c3268611216a1fcc5ef90bf137118a60ba83190c522d5a828c7d10f9a1ccc61c503b8b12430a0bac3190de605d4828913102ea414418c91130fb61bfc33b857b0c92428c2358529187a160425090dd215245541af858920763bfc0888fb0a0a30c64379831902ea1bfc2bd90509de7238c492896113be27ac4f18f530eea11fc15d85ad0cb6197459985b10dba01f435086a3155a3bca8b3c76b17ed457e07e8d0ca263290c51e915f2261459619f813d068d458e1ef89dea2c3063c212515f8efe28ea8adc7e522b643928aecbbd1d320d128adc77f21d1456639987b0a2af0e740608322817702ec01e4d479a8e27ca8aad0df228e29fc84cc9ed13be42644f5514f83aa453a8a9c9f314c2426c72e514f839a183a898cbf713cd44a61ac89c4a0a3428c23590510e4e1cac893806b002e44a404687a4a22705d440050999982278a844c389070606ec0b24d9994762ccc4fd46df80960dcc1334175863236643ed86bf0cee110c2bd85810b1205d436f891120fe193c33d87ed211244c437f846b187a40ec8898595228e03044b5909905ee453c3dd869f22a328845dd89a2a29f288c5dd89a4a29b0d1c5de9141007d44164f38a3b13723e7c51e507f8fea441430746df8af6) (ReplayFast.packedGroup 6 0x1f1438184a502aa30b486f85f117961cbc6a18a4f245b202c3d787e10a2614f42b587131136224473b4d438e5e473a0aac8010f8a1c0c0aa8a511a8648b4402522f8eea4882916c7d70c5a1dd407891bb1f1648826a1c155100a29443ba88010c5a2f2c540922102e24654333866b1ace0a141cc4bcb900218b43ed4155900a2f2c1ce914b100217c40aa872f153215ec8e7922e82ab1f1438185e117960e7485d8049229620042f880f123763e2c2bd922f0eea48b41e681e9034e05540a6836501e62fdc4d78d43138d48be4be8941137a284487489eb06b20bc418780d317ee1f945908b1ea45b1dd434b82af05662bc46e38b3b168608cc133858106ca2fdc4d789e3138e476c24183e5155a48425e5cbcb1009350e1f29210979742ec8a588010f8a1c0c91481e90fb61cbc5e591cf137a43a44f58359073e0bc418780c11a8606b28e7c7c50e06178402487750f5e158c4684bcb83d201ac2f0804902e2465432786650cce19ac8e7836522e5234634b8775179623428e7c1531e023a641fd91cea4572fdc59689c6a4532a043ed522786b226f2911c5811f6144be2c0820d225d48865fb89eea32320146539220a29720142bd88010c5a16043e287032322488c86f92270786452c1af8fb0a44f437c61687db0e5e103435a820d1e16452c912d03d002e05e471152238f8a16043818801232218b4910806b23a61cbc79b912f041a087c5638fbca25f0f2c785912f0c9e03762c3806b23a60f2c18e832304b603740cd88e90c1e1c8c1054f378c5a01ac8e983cb00d205c48148f37232a0b6c14386670cd63d5a8c8c36b194e488461692230016464400585730092178431684d309e61f5c29a44f389de13cc25152238c5a1f6c3978be3063948863168a8101e248843ed4ca78bc20dac07181e9194d4886316800b0fae46ee2b991baa43b48743ed521f878621d490eccb92437038c540477f8efe317a90cc7cf12fe1eec1da882703f2217410b521786121ada90ac05d242722ac3124fb18b0e16247d84ef58fc61eec16581ff1de948461a78b88a41f0a1c105520d932a2c3c4d4520b9c0a285a904ce05144d481e5b49013a0262a32902c2330125422600182fd03ee4222901c2db072d2ebe5d7860ea403005c07651ff906e38928fecbf713d147ee4b48de988a637a28fcce25170d479640f91e4a3ef0e7c1ac841ca3eb279c17889b8a3e72f044dc51f184e60e228f7c09b012a25b423f84b0a3db152429f8f3ca3d726fc1d489eca3d30c143dd4fdd80363f728f3c21d04fa0ae28f2c0450965478e58789eaa3c32c3c45951df89ee3baa79bcf3700dd47762c58eb387ce3aca8edc789090a1b5a8ecc3fd07f6359a8ebc0970132108a8eac53b0dad40a68e78c9b2051474e00587daa3a303440f151cf872e0e540b891c2a39b144c74b51cb99362a6a8e4c1b70845471e07981308fe7285c22a87f3238b147435951c384fe01ba040c3b701021f428e0c039006e1b6a8dfc581136946f61f387e2a37713dc29a464b8776192a5e5c443179603c2759c97f1d6546c62a18e768eff1dfc0498ba715162e142a383e7038601f44338ebb9d7608ea8c8c53101e1462e0e3819903d5337e712871c99573edc83b8f0a8f8b1f1452f8801232e32ac3a98cdf0d9227cc106894b1de72ddc4e24cab8f8a46424a5d1bb23791f16400919719561d4c2c386c90f8a08848c247c5a32e200465587530d9208342c391b10dfe08b4110822b04c62a6c6bd839d237e3d5427e918b0ed635743948f4d05121f14045894b16ee3bca8c5c7e307ae462a8dfc39d0816462a8dec22f153635ea8ddc2b30ea6089c00584f71ea946e654d87daa36f2fdc4f051b597ee26ba655d1b11a224394874869f0dfe458c65590df0be2070c59986d70db200e423e82cb1b8e20e28a5cbf7229546ce046866b185d46c64008cdf16120f1c0b887531a220f5c1cb51af8c3e18745b451ad845a384c36451ab821a00f28d4ca5308e31dd423851a78d7a1d5477151a581c60c928d1c6a10dad4686364872f1cb9467e4b18acb0e5e2a9a8cec3a905e20e0a8cdc3b3061d46662bd8a10a32f1aec07851958c1e1c8c1cc51738fca1f843ba90ca9a23437c3f144338e321c54219869f09ce25f468850c3a2e6297a1dfc0691c4e0efc0bc90c2a327281423f8a268c0f0acc86986071af5464637f85812151337e07886c919be463e1108587230946361fe83fb0025337e40080f10d92461c10682210456095c1318a9b0fb60e742c3918b0b1242bc043803d19bd462e2c487c58112021404388c922ba1f128c4c011122d461e43a822f153546162c48914a3072f4c52c518182e2439a6b3c0111acd45fe2c390aea2fb0d1c48d517ba0c631fa863c62b218d13e627c80149dc301b47705171872e0e6416d828aa1cf0acc1ea4b9d845e1b22238d0e70fc503c6078852f0af62e742c38470a2d30ecc4e0515b87be351a8a5c9ed13e627ac5c289c6a2632a6c88fc6051c4d0c667738318973b1bfc5ce50c9802643225cec57b01e214bc5ce511196be26fa87bc6490942158470850b9a1ee27c2843c69f0db5181e86c86071c4d41fe020803d0b8141d65ad8a3c81e3161c078504d991228f2825c55f0f454116488904ca0570f7c4f14f11873a41e26d4c51d0f9d33861ec89e89957456c3f048c79762))))) (q (q (q (ReplayFast.packedGroup 6 0x554403837714e61c9481c8c2d14e617c491a905109ba18442c0860f15e2161c6188d4d0f42022c8784c319fe243843fa4a73948a407c4f5472582aa201c2bd837718621fbc3924739a2ba044477f47258f2e1f742f8858115e21c9447d897913d2287c5078a73075625fc30e805d0b0e22d439c81af1dfe03cc91cc5af229f083c33047258f2e1dac04982330b0e1ce419f8eff1fea098c01e820b0e4a09f4863914e95e32bc491bc8fb12f227a46d589d2986305544038377186148be0e581d302a530c63fa8c3111f625e44f48dab13a6161c7f890e1880a1ce2618c5f115e32bc480f8aa314fa30c280fc7431cb930c634b89611d9a2c2c3e791991d2d1ce67a987391cb92a8e3e687d1074a3b3239cc01100261d0c45f44bf89ee407a1bbc5f10a6e48bc61690390af612fc3b5837714a6292c52c8b7d205a2a4455e88a50fe630241938e7703fa08ec434889886ef48bc0aa84bf0ab21fbc3b59039185a023c04685f121c241443e79083175e30e403487bb0e2a0a341bb84cd13d225846188738897f055438188070ae248bc81c8c2d1546438491b8571011a15848238baf097e066434a4aa394a6292c52c876d18122f4c26e8aa2a46f137491a87cf074a27aa91ac7cf19a230e2870c61121c12df64f88b7d13b548be0aa84fd0f2a0234917893b246701ac2998baea4630d241a1522f89fa05543ca8726a45b27ec50e8b61147548960e08bb8a443418c90cc729120a1b22909c3a51cba0e0c3978d74a40f10146b351cf93da2df44eb479f85fa481a39ccb910e723bec3cf8ecf233146ee4be91ef12c9466628c829f032a486445451918026005445f4e7998361e7c5c887391df6009c28c839d032a0a7c1ca8b6904e6224438a8e790e35452e53d89b8a25f1b6c19587baa1770bbc3dd50ab9c762dda832c9eb13c62d844ef4f379cba27a277ac58f0d6d33ce2008ce5010d334e008801523c224325e5c9fb08a628e2087c10f007923361ce87d11a9522963bc8093057e1ec20aac15510091f1606588cc82ab1f140aa8a4d14aa1a5c4a8898d10021c0c25288a514b61cc43b68bcb19a6271435a880b01261ebc10985130f622f4c17484291de9334e2bd8a55149a1a5c2f88f3713e6160450c8a4d14b61cc452a869712a2243c514906b08aa11345f987bb19a607e417f8adb19e6139a79bc40d149a296c39883c30d6a08349124bcb94b61db4398869712a2263425280f10af628645e589c50d6a202c04987af0426115422687b117a60ba477ac53b0ad6226c41a8887105e08ec75184869797296c3b6862d1dea474a452c1550f8a293452a869714be25444c688010e0622943978a8103022f2c4e2857b14323c866458dba979720043e2870302aa297c4528a810e5e18b45268a550d2e464479b912f0d69229652a862d01e246ec8e989c5225215ec50c8a4d12a2243c4c687c90be222944f982f1073e2ddc69a8f832156032c6dd88cd0e8a22ae02e88ab0c4a16425c2c1b303c505560aa87c50e0620044028a450eea24f44bc8f21185a291c5c289bb0fc22e9c5488a8b0a8e070c5e58d0a970b2a445c2823313a60d7c5458b8507ae0cfc4e9503b8ae6134a790c62d148a1dd45fb89e9114a2a0454c8171160e4652452c62d01e246ec7ca477fa1d62ba20aac80502aa1dfc400862d0f8a2294790840d14ae29442c08a8b07ae430c2c38589122a3bfc2668ab320753c863bf87c50e06200445280f1100a29443ba92210c5a295c52887750fb63e2c77ac5730a6a13746044dbb8d2e2b1c46686b2914b20143bf8a51229627040aa8801114a15ec54081810e5e269c4c289070f9217c450a86970d6611541ab80d116ce242490a48a5900218b43bf8a510f8a1c0c07891bb0fb63e2c917477f8f8a17c43bf872f114a25046dd8c2d21be293c35987af0f6230245d887e30a262c341608e7710d623c26ddc801114a1dfc8a58155150206044de89a311fe25044be872f0f9217c48cc835b01a2350c3dc8f209a871ad435982151b7522963e28703229612943bf8d4321be3bd43978697114a01340298059158e3a5c3d887af23822d0c59d8213057e14ec2b58429113620d44438a8d105e08ec24382f517cf0d4c1f18be69deb1a5c8324d438f8a1c0c400914b0efe1cbc54081811a861294452c77515e22b1c74b8dc70f5e2d0c10a8513114936ee22a88cd00ba484c6a04d439aba236c4ac84a51a8615ec4d94d438d2e1ad474b87b10f5e2d0c22a8299114b14ec6dd477f82aa452c40087c50be2350c61690df21761dfc4a088ff137a293c398880b0f5e1ad43f085130a7a084c60487bb1cee10ac17a8cf28eff437c2bd90650fb60e7486f8af11b8e47045a18b3b1dea0d6c7588df30efe2e042268dcd114a3442832c9bf0e621ad410685870b122af459d88c9156309cc558477f8efe284a77ac77f1349350e0788155229620043e287031a8626f44d1835b1dea20148dd857b14222e047ca89eb05e233e43578bc69deb18b451d4d438f8a1c0c400914b02aa03c485d85811a8646ec4024d438d2e15ec8e087db073a3e2c3ba8b3b1b8e46d45fb89e320ca23648ed8bcb85de3bd2468c2d90412094a0aac8050f8a1c0c2528155185a437c2f888d1149e1cc491648d18f8a1c0c2f08bcb02aa437c0248801239e1cc44688bf70ae63e2c4f64bcb900a) (q (ReplayFast.packedGroup 6 0x397452e42318c0612fc49d417b900e3fc490387f481bb05541bb80dd0ff205ec8cb8231227a45d439c8a9b0d7a29cc11390e30f411af61bb815501ba1fe40bd9197046245d439c8a9b0b02161c71d806b1dba183c0ab819d0fb61fbc35e90e3051a1bfc2668ab08e731d7c11286c884630ddc0aa80dd0ff205ec8cb823111921fd42c485870e7208b47a886c90eba1f5c6c88c2e91932a6c3ea8b9c846305541bb80dd0ff216043fa83d702f6465c37f82311192426481b8e3b02ae2ddc0358069185e083404790831ea20a34120820aa12b2ddc4df4faf93ce2ddc4dc4edd8ab2140a6c8c7db16121af46c84e3b96121f6c36482b3079936460cd8322956342648a383d9119124461168bf8919342645e0903684632a6c3af919704561b220bdc0dd06ee05542c4857b046205ec89e910522ea087c84a417b8af616241188587185a05ec39c89e712221eec17b89d513a63b743b68a91157a087c55847399bfe1ce401e803f15e91ce61af821f04823eba0bdcc2d02f63bdc3dd417b82f6279c30784dd1c763642118c611153618d4147823104520f2481e4231a1b630b44648739064e08c467c8e7ea0cb0f248324231804e30b4118909d1c7626ec4de891d1366024c2268bf30e6207d48d3901310b142760138a47130225144df90ab142542465f989e89f470d4c4eb4f578eda2882488cc2d239d232677b8f5682f7232405f891102f610343ed4f57985a1eea7a8c08d212138ee6168cf89bff10143fa4d91937626fc73f8c089193101c3fa4739804e27a4492896113c227b44d78e3b17e508c64f488e3124a27ac4f089ed135e1db43988bf3114a164410980931a82113411847039ada2ddc7a940dd86ee03748cb87531f061b247ee820d045a08842c488b316ee232206ec37702aa1fe40aa87030f2e1e541bb85870af616246c88dff0fde1ce47908085043e0374540903d23a60e7427b860f0e56055c139912a9e43004c7ab47398b020d7c39c8fb09bff05541bb87030f2a1e5c2c08d910b12161c4f38f2121de38446ff87db213a2a026ffcef70e0a17c41ce87bb23420e0c91a8e17070a0a4c6ff4f218f2a3c84540871f0c1e05b43f790f09e431e5c3ca87db0fde30f477f8e99007a3e8c2664d918af616242c38611153618d4301875b0e5643f448282a91166021443d903d1ada36445bb4dff861a0c3c0fb80a9030a21c620e841f057a06c44384d91802a432445f889300623d42381c15506ee15ec38185870b121fd490c8d911bfe2a04474821f01b937fe8e984f70e4d364690c83d71e423bdc87790e11b222a043eb8dfe9b231f6c394839d1b2141f628c91c49e4348641eb85890b02161c202840724421cbc540875b0fae060475e8f211bfe0d241ac8fb1137626f4024869720f937fe8fa87bb1bfe48d64dd869713793c864f4892513d625844f089af0d2e3c8283ec9bb11921ad4120907c9bff0e7c20f830f03b603040d681570c1a37fc1c052218fb61ca45788ea905520a2290cca9b0c0624aa8d3c9bb137a085c56351a1a1c20f644ea893f13a545161ec8ed4a1c327a449f89ea8f3f11343cf506584523c2a7a8ce3b123d39ce1b0811e94e716242ac90830c1e089c822437786ee29cc37f90e114e6419489e83770dfe465c0aa85891ce608b47a89095a08a438c30785590f4139ce2c090990b0e4254739513d811a022c3d0506586ee1bfc539906521c3294c52c8a05198216045134f518c223d42832c3770dfe29cc8cb81550fea41942c385810b124264042909584424682832c37702aa41945398b2f212a0b6c859d07b0442082a84ac587165e102474c801315ea39ca832c377232e29cc046808f0812420c11082410d92082c155828ca04b214c0f14cb19c661c7c317906495e31e546584a7386ee1bfc403857b232e05542f88f83218e161c84a858115e2294c5028a2708fe16c487d81c114e61dac36e82330b122434110820b0e421b22539c9f1131225343ee87f514e60f5c91089db0e5e0d4c67482390cbe2ee2578c155100e0ddc8cb8f830dfe431c2c3857b212a16245788797204a021411086c91c66427638f906582da183a812cc211d323d4c8128d6d15ea4512812ce99204a467a578c58902aa201c1bb91971f061bfc86385870af642542c087f507ae488439786bd15e23fc482e80850e46082c119825b234e397477b90ef065e271a578caf1030248843aa8b2f20ca3edc20482db216541968dd83d724421cbc72e88e3124a27ac4ef89e113c63d4c83289af016a2f9415d81c10cbe0d647958a94a12b161c8cb808d011e14dc3ca84fd243216242c0872d0c1e2ebc3fa872f0d7a1284139815703020f5c82285610ac642544f889c305e20e7c1c050959cba238c49289eb12c2277c4f089e320ca26bc3db8be5016a07041ac8f2b05d22a527c1c22b1a593d463e6872f0d9208b484e4f4f844e0212668c69f19a130c627e892a95e338cc91047f389fa24ea392c48315590dde3928a5314961a5c0aa88070af6285c1bb8581144e1fcc56d8a530d2e27c44c4894d121617c4578876b0fde1b5c36c8483046635344ed8c310f4233e47e589c298631e5c6188d4a9a9b0bdc7a84c319fe626a419f835f21292bc634b8989129a242c3fa83d714e6276c17b83531e9e3994003844d0b2244f47c1921494e73fc42028d4a8e4b) (ReplayFast.packedGroup 6 0x48fe51d89e7231e49fc91f927f10054a2e4d08bbb13a549fe89980ef0cfa19ec4dc8363215a10146c1907aa47b302439d84e6a31f235c8c7923d0cd227bc3278cd714bd48f646b8a3e9ff30d947fc48d7a31e193c91e8669251a235c926d28b13d5235e3fe88d6a09b29343a98a5a91af19a4327928f0c9e19a446b8cd714522d8450348d78d2e193c334927f0f72335c5308a4d0df649348268bb711ad4a368c7923d0cd2193c946928f93d6335c52a528da31e48f4334864f19f24a2e5e689f2a513375c4d5527f99ae286291ed27f247a28ea93dc75324de2414394523da4f648f45215287979a290a93dc7f7141a279c520893911ee25d493d52818022005494052858022005400988caa5073c0c35952818026247a93fccf913cd49f60099059228149de2e186d30b61463e0778a5101ba49f493b86970d3e292452b918f24dd49f6077927714ba03bc52889ef142a25244c2890724f725fc35186a10d2e0eac1cf82f116be187493ccb69104e2a3442e80cb04320c4a93bc0ef19f227ba93ac3dd1781408e3a38215158d0eb61d583ac82ff005c0bf4c3b8b0230ea2dfc4050b7d3fa60eb8fe89f0f0cc4082810320453c967828f869db73b3c7924b1f8a962c7a70dc09b1c351936034864c9da70264769417f9db605fa491cecf124533260458cc8a043005481045bf8f3616fa7c8c2871f213fa60458fe8996319ac6584c6780da319a805c01b201549ce1b2814e92ef0bc44bb4eed85de3bb2679c79719e542ae36690aaa2030bc48804fab8cea3eaa8d8c5a90b39456e1ba915aa02f14348d84f498cde405a73bc08f1e9131e62868e768b7716ec63c4deb887237aa02fc2b700bd08d65498b6914ea08d45465271812e0264212526f8ea61b1211ac779046a1b62936c7791c6a1b62935c77714e949a63c1823920a9499e05490f89c231d4c3618e110d8949961cf8ad2a47b48f451d52638ea6252c3624fb18b12161c7d88ab1044200f41a14fb18b0e2b0a077c0ef0ffa279c07787fd1f6249861ef90689f633ec490380ee99431f5c650800aa2a345444ea525f941226645cb89caa4bb08bc362525b84561b127d8c7f701dd31ae6358a0881df16040774ee58a4e1b0a238c22d1e1506961138ee481df06940778a530ff611c23bfc56b0f69069606e877f1f62069292cc4831399495e2ef8b28a4a31cbc7104fb1845a0db477241a581ba03bc0d2888506ce3ec2926c2f1143241344d548858bc622120d2d25101de49540d288ff128225f44de8a5513aa43a492741a5834a48ec4e241a5834a3bdc06e904d11af495c1ef924d1326235c48c8955249d495e92689aaa4ab238c4b0892513e626bc4e3925387ca493a928c7fb01dd492e1a5835113213a6e4d789c715c226520d2c8eb12d224b450c89b3139644e492740ef948228ec3bf80dd034a03bc1b18f7281df03743bf80ef143a26e44fd847f17a628f42c38e9b15854136068835712ed06960d2877f01ba41341b78f72a09b069407780dd0bd22bb20d2c9e701de1dfc06e89b913a20d2c2c381a49d3729ec39786c31c23428c1e7d127120a1caa0d2cac3041a2b2a077c80313ce1dfc06e80ef074a2edc2c48587034a2ac41b38e9a834b3e6c36240ef8efe0694497836d06e203ba0f7cf510fe906963bf80dd0bca1f0c7b980ef81ba0e942c485870242413407783d70fea3b043cb9145010a08843628e330e3e05b430781a503b103be1d2904d01de161c2c48ef7079e0e0c1c2827302ae07bc3fa8ec10f2e384477b83a5070a055c09080dd03b202140f881a50c1e1c7c61941ef8fde1cb439486031c6606b40e581ee9b4b0dc46d2477f8efe294c925847188e22982925c7fb2495493e1a5858a8eff493c522877f2495493e925901f13d61fec314524d8bc6256a5cbc2f706a22e5a905ca11141e482c3fd8a18a48f0f7c923524b948245d68ba8a38a493482c507524786ae162a61dc5890b0e3a6c5588c3aa48702dc0cd80ec9fbb17444ad40dd81ba3f743fb9242a48b26ec39889bea487037437e80dd1fba1ff42c08a3901ba1c0451d8a430eea49064fd8f07143948fe3fe8a43247b279c91dc77517ed48865b789faa40f1ff452151cf8ff628ea7eecfdd14a627ac06e86fd238b407c5225189880e3fec82c9188a34f1e5c3f78795068204448ae51a18ff629028c8c7fb13cd461600888bea2eb407c4f34ccf999e2932877d0ef149544ae3ba8a60a2471dd45265117811a445a877ca0514c2289c870c7751e0d14ce29987689fbb15ec7ee50c9a2462932855d0df0eda296a7eec0dd0dfa3f72567c03d159d3f762c08fdca133114c5034fdd81ba3f7484c8a270ff6292c06e8a610eea3c1c3808a04999f28645038453199d42667ee80dd21321dfe3fd877f149942667ee80dd0ff6426284ece99159d426606e8701182b381450c8c15140d18a631489f29fbb290406e87011fba28e282dc01123213f765068c1513f538ee1068b8c973b0c741068ac89563081401f4915811a01ac31584ef175d12fe17b893e81bb037425f891514ae1bfc501858120b6294248ac4bf232e037448a87530d923e0c1108fdd2309245625f919701ba161c2c4891504421b24397837694e72a6c301875b21f91f1606987c4919320dc6f044bf897e03740aa86bd8ff228fa25fc0dd149229743a1837793de))) (q (q (ReplayFast.packedGroup 6 0x2b846b6401d83da1ef400e80ef91ae03ba2a7c27f1c661caa00ec01d0c9e153c8b990488a9f0074327854f0c0918ae1a689aa8c0b3734824454f83da007433586670b12161c30592d0846348245104225934638144d040838b0e16248b7902f0c1d007611881ed0ffa007404192cd044a4b3c6674225a1de161c2c48b57050e08946df84110e5a3e443069202844b16242c3908f18ba18341ce8f9b22dd020e0f687fd003a43bc11882250c92333c2c3858916ae020c1eb8d1081071624041860d0c0a153a041c39b04122c6c041833e8a9f161c25085890c1e05c446290dd0ade01bc13d8f11072908960f687fd003a161c2c48b57050e08941eb921f09fa1cb43b587e314aa28a45038f07149908962c48b57211e31740b8860d22de43dc1208e08803b07b4391854f07ae0074863862b0b0e16243028fbd04f608941cc805f1b45153e0f6801d0633447c863401d8e4608c42c4801d07ae3ef418c8411044241c218cc1ed0b120f5c7de8587094219248c6831902e2183486e856f08d601bc37e92c6863316243fe860f2146153c277876700d209ec11283991b460c6487b476780de1d9c36186c91c8a081c0d183989f7b161c7de88d5151623d200ec587094216243918649046207b43fe801d216605c430690cd072a09ec140806f002615bc86e50cd8b0e4a4c1ea90e721ee01b46d150b38c1e389c1cd90a30502081c00986c909de1d9a462d0f3229a0da4017401d91aa232c462801d11ea406e23f8ba68e4707b4391862f218e38cc86647238b12161c39181710c1a38cc8b74723959e161c23585890462183c27e92d10e46406c208828521651c8e1cd8723153d4b46968918d06ce2e72968d08f007a4532963c6c7056a1b0a118c1ed0ffa05dc96390ef0462333c86f9079073a0e5c1eb87e2a59f437c5964231a58e023404587a503da1ff48bf82310b0e05dc2c4905d215e3c3c7c88398a59b277488589d4a5970bbc1a5830ea1df43bc52952c99a3a0e6a963c5870dfa2b0c962c221215d4b0e2f192c186e232fa95fc74314994af64de89c52086270a95dc06b00d21da254ac903128a260454a52b991f624f44bc8a949c7b173471e52b794a6292c34b8ac8a407480c1cc52b582363a622bbc4d909ae14a42bb52b393ce28344cf89b9073e375a958c8590431069637e836d03494abe5de8fcea55b0d9c71e52ab9482496e51e91551371488651c8a3d2442283278ec72f0fae3c72703c3fb1c0d488e3ed85351f152e261a58b888fd31fa486587e918be11ca31ac63515362c2492d41ed8b0207b290fc3fb07fa40828c3c2d704dd43de15b83d4a09b04545a84b9d807a00fc1a14acf959e2e72817c1711c652e763aa84f7210645b2567c75523bd1796116902e83db179450681ed21ee40c21dfc3ff0f1507b62f2836d159e488c3de909d209a30b41df90f7205e0c7c114918722e201ac0bb9019248607b46368a39173a27ea87bcacf244641343fb9039073a2c4a878c7cd14812c4e3e78a40877f1ef484e83ff1f962c4c14582a7077d2c4e3de909d07fe2c4c1cd901d210643c2826c80321ee17943de904d213943de40185e5159e43da3f4d0df0fd143de3de909d07860db4817831f04522a6c8c3917110ea149c921852d0f7a42740bb858720f6182c67990f6959f1ef484e8acf02f24a6c951508b82f2004c82f917e959f488c3de909d0bca2b3c8268802982b3054508504d878640c2567c7bd213a1794567858721152b3e56783c3243e3adc18e836f2099487e56783c306da08a418f8a9b243e41369218b1d0b0e41ec8264acf8b12161c01f8acea54b01ac0348766a4474a4c2f251b9844e483a8c3cee700de05c48b8504da15e10427d8cee71dd20c7c11780e300dd181e3a9918701e31b2407886c48bcb28ec2f287bd213a3ec430389b90eea488c5214c23977a3a646118ed48c0f1fdc3b586a90eda1dd4855904d0c0e1c9c8518a9e8c0f1d4c3fb86fb24de1b0c23286071f1646e27d8c5e513721ef484e8fb114861fdc911ca41254a29ea7d8c7e307ca274437e83671f62488a954ce2705154a9e1f082e90845468e24191a2a54b1cbc3998a3d02f22bc4951d29d21594a7e1f08c849f632edc7d8522386ce488a2f2ca3914764a7c521877524821c0483483e513a20d9c3e385e524454a7e3fb929ea5430ba43d8529f937213fc520529d880645fa27fca7d147105e627f8179172545fe0bb908f22fd4616200905f080600548c24cf38bca256e380895a89ff1e5c1428cf309fe1cb294dc4fd0f2a3b8655f90828a673b84299524d8fca1f841eb876b19c949263e2830c9e1f13fc1438084982b492450c40ef81de19a43278c15249918a63fe89eb0c5227c260acf0f2526305294cc6fd1c414a5e37e8aeca52b177c497529386da1bf47b94c15982a47143fe8a52982b3c3c3fe8c14a413482450f4c1581de193c66b80ef0cd2298452692571829442e88589da9e1f03bc33489c50c9e3c3a948c6ff1ee5427684e8a3e834b08b40d2928ca51f1d4c4a59263232e1b22946c27104da0b4c129509da13a28ea91fc69d1c9a20445b4884d074235a4628509d93ce48fc34f8697231e42744dc880314721bf49318a3ca13b26e43fb80ef0cfa19ec94683630b12161c8798b2f080a4272946c69f0f72274451e90ad14820f6493fc7972425) (ReplayFast.packedGroup 6 0x461a86ec7431471435650e90d393a2279c5cb899e8bb3176459450cd88fe2d8a859c7931dad42963c887f2a0e309241b3902999ce314a7c8c76f183e2802704cccf087a38a265bc7930e590cb600e825f065a023433e840302ee40443fd87f70b123e4400d83970736160465b8209078238240f8904903d93e460bb84031c7d0cb612f801d205219e433d832d0dea3e4482bc01b0026127c3cd8cd8865b097c814867b003a0cb47c8504986de24ca196c01320be1e6c1964f919f22097c814867b20f642b2814c25f003a410c2c486f72051410e2008f40a05340a4009846f003940a612f801d0a663ef42a88f4100293ef63cc84990dc93e463fd825e9c7f022c6a7460b87ca276a2adc55b0abe1b9212fc25f007e00742c385810c163ef47c8808b03ae0e6c84782090f4638fa7c8c01305020e6c2a882e30dea127c66c4d4fa5520e6a69cc2d705a61b9a636ca1914b629345b78a068a8b0b6416e86e684bf00fc00e825f011e0234841860b049e151246bc9bb071f287c4e9834d134100fe00e86f7071e007401f846f848633321c7d083007d09862379082807f007437b801d007e16047de801b071e37bc24f85df0f8e1ff41b682431e8e1e8c16b8cdb1eca098446b46039a7229321c7c01d0dee007401f8fbd1a9e0a1c2c0855107fa05dc1cc86030ed631b41c791df1dcd31b600e85510396074c1eb801b002e3e4463687e30c553e460f6801c8c070a1c6a7855102ee0e640e5858100362afc37286e71f22180c24f82050d8e177c810c4b50d29353e8bf8d4e9f7b007437b87c1003932de65b8c2f196b01ac65a4ab593a23b1c4dc446f89fa3ef201fcab5007e023c046846f003a104412786f719993ef63c88abe8c6718cc3074f7f8ab215545d646338c662a6c7c58b2f84f60e6255ad083007f00fc40147c18b0e162429945519c522cbc55a86e6807f007437b846f003a00fc2a88f650f821b9a7b2c2e30f451f0600e846f048600fa2a8cf6514e60a1c3ed839902e22a0201fc5890aa2161c83d803d007e021420887c1068518165b1899e83e304840f881d88aa3161c299c03f00821ba2237c58108dd123e9258e5488df123c00e846f092a16242c38abb011111be2478605003a11bc3088533226240e48784533995a472c299446f891e181400e85891efe161c044846f20421d848148fbd0aa2155429a8ee7206140a6302801d091e3dfc3b0858708de16240448fbd0aa2155429a860f02e201bc13d839521ce090c12e5021803a123c2c48605011211bc81085510aaa488c37b9028a05f26ec17789d2a05333343eb8c72a043162424780891f7b2aec00e4f7f8b121e442c38ce50111123e24788029bdf1ba437282e10f45353e672879300251afe3b78a128cef353c521432d8dce0934104832d1efd123e898801d1e023a3437b85890cee161c35f82430dce1e8c04582d71bde123c5218a1d13722744570899e8cef40a43ac84f70fb619dc3074f0186ce314a746ce8d00393b9651c873114793a362c4858703d938a63748c210dc907b637b849f157607b2302c5810c0a200a462c49f118a2b0a302c01d0dde181466682432105333e2ac85550dc93336373855d0dd12b3e80590828c0b00743778acf0c0930ae8988b1b8e0205c458486c312b61f6a567c635159e1c040bb812321492b3e3a98d7b0d86256e2328f8a918b2ac437447018c1e30bc2918ee48c0b0074377900b0b12161c0f6c49f007e1ba200ec01d0ff607b2247c70106e23332077c3671c0d00762c081ed0f7a00740774225844a26a2041c69f0e29007604181ed24ae0072041c01d03da020c302848f118a181404183d703da1ff44ad862a918b07b400e860501060f5c24788c51a2218aa462c123159e07b404186050ffa007424788c50822023433581770f4a2c6c3978757218e31648ca4b1ba1a6431c58d48c594c223144ed448f8bbe01241b8922f0822023c2474253802a004c008915511a9020e041860504a607b43fe8c15259a30ac53089c513560ecc7464c2b83da094c3fe86050106256e11892cd118a08941f2834d208626f2129c2530116023c302801d03da123e2ef870100920dc471486931e01094e00e870103da00744ad87fd0c0a020c2ef8ccf0c92094c81086670ae216242478b5718560e5c1ca918b04f6431c34a4c2ba0723f5434a861118563c3e3e68a6098574b3c96648c587ca2312247c571091e13e486e42538bbe023433581770b1204840ec86910d26183c8d98c2b04a5333e0f687fd010645fc81084fd0b12161c5ab8c5d211e333c775495b803a07b42ef895a8c0b07b400e84f38bbe4ab2041c08302471624045808f0b0e021c11f822120dd020e00e81ed0bbe4ab409187fd0df6020c27986052106391411092a5176e1b1c639846504ba01ba722cc3321052ede95290f689e71bec2ef866b02ee162409081d90d221a4c8d9917708ca094e27984d0810745fc30286670105048e091801c810713f4041862f0a9e431a091cbb70df607b42ef804906e2094c04585890246415a129cfcf04a608846398a8904e10e3e773838f00be149c3074da3850a1d8a667c17121ed2c6e0bb858922ee46cc787872891af022c04782dd18420e6c1ca918104d518ae51489dd0c562712462ca270ecf43544e147238b120a042c380868c0b3f4c7f38ed51d92)) (q (ReplayFast.packedGroup 6 0x2444cf4ff783e23fda898c7f50ab244c48ae860ea2d7371c58087b10f5e399c5da515d9c8a05c45844ff7947627444dc864d8d3e42ea1bec1f10af617c41be46358472024a1beca85141907c651f837d1fee18d42c481f10cf6161c326908322d519362bd824f044e082c326828c827708b409d4ff39e2a09243cf8ff315813fde1be863503e205d433d8ff7011a498a7fbd0ad0f321e7e124900486fb18d433d817506fa0d741ac915d080e1e7c91289be8f3f15ec3cf8ff7244b2cc49698e989fef35b44dd8ff716de26c28aec3490fea1e648ae8fdb25ce26423cfca0f13662fcc106813a86fb15ec31a81f102ea19ec91290ad13ce28341be879f1479492e088924a8f3f18cc3cf8a3886fb101c1be8a3ca5cf09247f9437d8fea1dac51c8699157a0df43dd52258af6489431a479f9cca2c048eb869917e6202c39d87bb16f61e7a969c57b0276087c8415225a4423fde1248ff682772cc41248bf91e160d7c784813b1512099a82bc82f151a040c107463583e2415c0ba867b03de42b493186f30c6a38849128700a4c71bcc31a870102da2c24969922ea44b05b45845133873e2ddc162c2c50705415e0f88cd9947a28e434c8acfa266279a319c039006a16c449843d194de1f020f8c1750af619ec0f883270f0e0ffc3cc8c2302ee2cdc1cd8d4f1f161f5c1038c4f0c66148c07986c924421be41e884750b6228720f8c67b0af607c42018cd90fde2f3c7cc8ace99b307c4201867b20ae48943cc801119b148960f8840320ae19ec37c8b5298571e6485648c5841a030475b41f182ea1fd43cc88c503e21bc461541f1918a16240ba87f50cf633640bb8e3f25ae0e6c1cb82ed040e08241e381f10df24b72462c5890b0e05d43fa87990cf615ec82b88c5232e42b40bb8e3f07360e5c10387d70d91415e2bd9220a00311ec2a64cd98f321dac56080150026416c8a688d50e62202c3d784430ac6336278fca0308a629225e5cbcb141919ee2c081750af619ec00e8f4105be15ec00e879b0116023c83d86e70dea415a716c8ef12da289c4f18dab13990f461e88e2d20023c7c26850e393ce0f644e8467b8cf6160450e4b7d94b21a7c5be432b8b620cac36d467b8cf6201a84eca1713c2272c1d282f724264b9a58dc85b042d2a166168a39147a2dbc542467b8cf62c6c87185a90af642740ba80dd13ce4894931926f1a2a26e2912ca3b0b5215ec84e89e712ea23dc0459105147a441c5e9823325e21014739c5891ce5438e91e867b0b5215ec58d909d057605d43ee85f121c61e5c6ff921f9b7a2c0451d897513ce28e497886970b5a16c456d9224a1c7438c51e4e73867e39cc1a350e3a47a19ec58d8a3b16022f4c3b68dc70b5215ec84e817513ce28e49788bf31bfe08348714b1ba5de05d490f876b0cf628ec0bc8175147a023c34f8b1b1b314bbe91e81790cf617c461692ef0ed628ec5998a3d185a2a1451c52ef88024bb60ba87f49a9b468c6a650019c5a400258dc6ff0c6a2c6a974c483090a2ab42d743818742107414883809daf475c5da8a930742107233ec3a1152519ee2d481751e820b7c33d879b011e161c76b849e8cf71e6c37641758cf619f40ba90aca2732bd46b64cd98df21352474c035185119e637b90b282eb19e450e857b0c9e19e40ba817919b2427447485f1227216bc0798ffca2731c1489c8a1d13ce28ec9748039090a120c580897525d944e65048a1713c2272c1d2913906a60bdc0408d7307060e1467481fd1ac621c2976cd4d13a123a691e8cd902ea4bb4474864f0cf22874202857b02f216bc07991f51ff24aca976d2ef0cf228742bd864f0cf20aec0ba8179213a25d49768b0125e300e451d89d1090a120c6a652ef8c9e19e497452ed91c627ac4f189c70b5a16bc0818105190a1a8c17c87ba91d3101433c90f50b12161c12588e8a5d739744f0472594a61c944ed52e98b5a2872973ca13141e2e4450b52e5943a3cde4e88bbb133d05d633c8a1d147a33643278f3702ea4b9279bc5af01e6101479b8346a5cb336491e864f12ea27442d685af160228ec392cadb0e4a2a4266cc679143a193c3cd85ad08ea336483d51b3a366279a91ec57b14192a16405844d0e7628ec5578adb247a3a1c542856aa5c728244fa8cc114211bae12486eaa5c30a2c70a52df88061fd296ec04904d545062029140a5b70e944f3438f871e26ea96cca4b1682294a892c20d216d3cc68428f309b271bfc6c94ffd880a3ff2799d1251e66264292bca5919a2294a755d13d24ad1c8e3918eaaa5af100c0bb8e26a5ab12ec1354f75a3a6002c7ba4ed78df23b5a670ca590d32292a1c7c9d319c20e3a969cc3d0fb54b465298a4b0eda3a1a967c9bf258f32244e152a9a53a359a59fca05144e2cfc5255257839e1fd2696c22f1a59472e4f591cb13a9492e1b083409287250c4e1522f961201bc3ed82b30d89487e20087f4a4130d648cd51df86d63dca8e5c8ff12fa36ac5294f378466441a55bd039239641e461c8ab71e6d472e52c8c09149546ce61b89d09d0f1cc43d74943978227c227cc4f909ba250c82b82430f323a1a4a1d08311aa250c3b5905b156e352a123c2472009465621e86e483df1e640f751879cba45544d741f182ee07c28c0c8d3137145de1248fcea2df00bc1a3514d8022005401d511fa28a3d4a879d2af1842) (ReplayFast.packedGroup 6 0x1e646a5817725ae0e6c86382730e02183c81c8ce109ba1c5a2bbc57b01221fe450b8a590246276c2bb876b0fde1e646a5817706320df4525902d089a338481c894d1216498c470892305f23c8a18cc0910cd20c643804577824602443fc86690fea100c6a583d70af6285c4ed835314b21c8c7de8acd05de270c5a98577208a2812566cb27065d1c8e04887f90af6285c39187b9151f1bcc37c903914962d9450247238de6498a091c581024505d64758c2a824715ec04887f902ea048c3918acd151e463c4e04a8f8af62df47168a13120625144c089ed1872293c4df8b5f05e20d6467c87cf0a3a187c1878db10d421a8c5474e2d8e66461a5beca5913e2294c7cf89c2959b02443348dff05c210140458e728e47024433481231bfe0b742028cc90735048e04887f90246295c52e87330e461c9672e89ee8e47048c52b80910ff21c8c52e412382ea15ec04887f9024638b45668b7d23961c944e390d11cb91c965808377130236ac4f6412381221fe40918a230e46289a091c0910ff219a42f8857b02ea3a343b58acd0246100461686330e4a276c4ae89d71cf2274a392c7251e223d72392cb01185a262452c8a5314964b4496c8b6f23462b6c1a9873b0e4a15ac44d889f1a363872746c401012219a43fa4be78f761a84351905700f22f9a391cc89073a1c8a566c8eb142e284c50883778e6633043b687af159a386a0bac57b01221fe4047866920861e6c7a08dff07ae0b7c2c38fa1207205d41bb4c2b92d227846d589ca82eb427481c817513b639744e3417582ea0c0481c867b18560bdc17c88e312c227b44f4909106a602045ed8db10c3a44ea615c7cf074a27b46fd89e88cf727c417b926282eb40e477b92630f9e0e948398a7d135d02462bd81750cf6024400e8c2b0f1e3a34683904919fa3b82824c57b003a12548244ee18af6024400e8c2b0f1e3a3419681752022161c33d84090dde4252746c5810af60244196867b02ea007461590110f1e3b8465684090b0e3a3437a90958dce417612190ae995b404467e840709fa32b491990a49d1b15ec0488175003a30ac3c785871d1a127c37b86e49e5b3cb476350498af600743778fbd199a2b0c2c48ab09d1b15ec19681ef003930ae2c080910af6007461586f520e230ac77080910af60cb400e92ab2092435221ec43d093d30ae0488c2b011a15ec7464c2b8af60244196867b185610243f7801d0b0e16245e78089049e3d1a822cb6f14953ebe60f89de985702442bd801d0cf605d461587f49dc31fdc0484d43a4be2782048c581012132f684a89ec98230dac1344a9b864e3042455c9d121c60cc2048c091147d20c69248590875b0eac8d783ac8c6b1de431a4091900e024441888ab0ea62bc2455c0911dc220c42bd8cbd141a18cc4f38b010cf62a6c3e485f1147625d451c8faf13721a5c10a83591a6a350c3a286b111552a6e27e8795011a30c43968589153624146a4d045208d32f604888310f2a05d477084fd0fea0f5c046867b195a1cb43ea89050b12411c822815723e6279a48bc20d24c920c650e809102ea3b8433d8cbd106215ec67e928f01ba49bc10687531c221b0c22e92c50e0522be4f58b77137920c665e905d0fde15ec04881750cf632f467e8ee120ba1dac91e8633160246248d180dd0fba17c451c90ad24821a5c04981af0dae2b6c11984751fea161c48b81f3068e0cfc0798111069216bc2f5899f0cc235244578043106220328c4c1750cf633f451d505d82ea19ec8c487f499fb40443c78407179d32f604881751dc215ec33d8cbd0f1e037467e875324de3844361845d258a42b267ec091197a1e3c7708cfd0fba17c482e89d099fb15ec3c7876b11d625a449689e1139628445078cfd0dae12146a64cbd9dc2024433d8175247a32f406e927b13a217c43ee8ee120bb487c51d4cbd81224bb433d8ee10812417427b858707ae27441a992ef0dce32f41198ec719d226bc4ca800b0b12486455887db24360c8a977c353236608cc37692e78df2127a82ed21920b9487e4f390e3243e0bdc1a98239065d0e0617b83310206204c82b884f02ca0e02951c32707fe3b048bf8c229dc3024477087950cf64a8a770c17525be024497384fd1dc14b9e33d90ac84c340443c7840304c22f3a969d05514b12df65be8a52a5931a6485d5057904e2da44089057020637e2931cce10f7530be0b283888e031c043078c2f232e149c9648d4ea44b00445ce518586b226e28a6c407249544c63638227210532961af8f72950b05dc201839691974614652905a8aef15ec56182270f8107c670d87ae8123201c50e857b03e202445428a3b0be20c9c0ba867b01ba15dc29b88ca9ff7030465c40098f760bfc17e8008919723dc49c89e7147a2abc34f87bb05fe0bf454891a300132034004886311322e1c13a823a8aef1e843fa840720b23fec7a98011229a010446a8cc11f3e232c6b68577173a0d842f54ca1845a32847854a85943a07c4048857b147619ec0ba87870f421dac1ff85f1141a28f4542869f226236628aec2a7051544c637f91308123024451f4ff7845a2b3e1b5831c812328f40f8809114761a7c56740918122287243bc87710bd0df617587370f6102467fb81f106fa0f0c533857b167a0f0c51d897513a22abc883869f23462b6c470822d14f23adc18e80c106d6)))) (q (q (ReplayFast.packedGroup 6 0x274c0ae87b905fe0bf456d8a8d09d6120c361844308690576456883710921eec35086a3151a43e46b48d6302ba453a0fec17503fa0bdc1c041fd86a613e41d283d9075630d45ca808107060e140fe80ad10e113e60ba838191c624944b089e3024627aa195c9db14a6289c50b8989121625344f883d906a60bdc7328ed1066208e411b8105020632142d68bb91a7e197c8d1838104c3146c75741ef8b02002404887f9027619a4808858707ae1e3c13081ef138e484c72e8ef70e5e1d0c18c89d283df024400487f90276161c0f7826086331bcc71041ef812219a480883d70f1e15ec1a981ef05ee0bbc17d82f91dee2784471892512c2278c6d880810cf61e845b4882701fa2a3441f80d50b2a110c2268bfb13d107be1a980910cd240442c383d70f1e07bc19742618f1e276c4f8835305ee3b440f7c23311f24b9c373413b812219a42bd817904c2422c94e8d4b250200540088bd91daa224c43d80310b023f4c091cdb1027500262c0800903de276400480910ff2297452b87330246455472e89c113de0d7c33041f190e609da0f7c009120e26142bd8a1514ae02443fc8a5d144a07bc5288d0b05f20bec4a48c890cf625fc1da8b69151a120c5e941ef8012295c04887f914ba1ccc09186690f321fd40f783ff0e4907be09181ef08de420c09141ef80122764048866902461e643fa8f510af6285452b87f90de61be45248a030d32307c3dd861105de13e44e041238012295c04887f914ba1ccc392800901221fe452e81231ace1c0452b413b86a619ec19540098b0202442bd8009024619a418c81ef1426240c4c089ed187236ac4eb9079027603744bf867b075a0eac413884910ba1aa44f685f1194a07c2219c0150022004c46a413b93da240c4c0857b142636ac61c87c90be21f3c6d890390e861d244bf83ad104e212442e813b03e332f484482188277275c2bd813a83df0c6400481ef20ce278a0f7c12300120c6421985370e6617c44a287cf074a0ecc79d88e3124a25848288a8f0c2227a40f789eb0eda07c20f7c08d012219a40f785892106089c7bf8d48928b1ccc2bd92ea8e473d4c4d78995229a271a219c57b0e661f3c6d883b7074a2784471892512c23d4c0d7867b16d210cc3b884498cbe30fc3d74433976a20bc3b991588633002418c84490866293c39183490cc23e8a391c57b1426288c0488981128a240c29b87c90cd21f742f8897f1b6219ec5b4832b115a275c3c3876b03e21cbc81c857714021bfc722457796c215dc5f241f192fe07c48b58b6103822f9233dc7491cf50cae4bf882717ce346c3dc8483065510ce0048449063214dc2bd87c90be210cc477896d1eae1ccc8aa8c890b0e16248418a8f0f5e0e7450f8e1b094a2a12330c3bf210515de0e086608867002418c8537089210cc1a483530aee0ffc4c18c89073a31cc84145778e66275446f857688670024399857b063214dc22487230be236c43e7839d076e2c045ad861d0cf61dac3f7839504e610ca33dc57b0122002418c853708921c8c58087330cd21e1c33d914713aa12943b681f08cf702443348c27063200242bd8b5b0b12420c0f987330f9e0ecc2c3853708921c8c30e863316020edc1ce8db106ea1f242f891d7151e209c432867b150a129470d87af0f6e1db43b98bb5047a041419a4a85a06e089c561831d232e2b74952903c8cf72c04522876d0cf62f4a391c8eb14221ccc2bbc76d198207c2224c3190f32024433487870af600242bb8a13120625144c089d714463e8c3cc80910cd21fd41eb8e650a6e420c0f987a101fa040c39187490c3a11242c988d31a051c8e7958a9310a62a122bbc31900121f242bb87330f9e0ecc5ad89b50c2213e22bbc0090aee18445ad4577812219a418c87990f0e00243e4857714c613e6091808d0b12420c3cc80910cd21fd42378243043e1bcc37c820b09f20e4c8234577863218cc0918009210615ec3918b5b0c3a32247308b010f32024433487f507ae1e1c29b808d0be236c48eb8a9310a62a14547857713a52a3e8aa8b5b19121ccc34c8bf32332331a542d1d70f42041407e8bb51197078c21147a18b62362c19a47238f32024433487f507ae1e1c046857b0be223ac4b489cb0e660d4c7948db116b622a484185191016283c2bbcf9920150c660488009024619a42f883190f424b7c1ba8fd3002200540098c2317b221ec01888d50d3e1db436b8db10cf50c6600481230aee100c0bb83190f9240e462c8a848e0332241ce8a848aef004400a801311aa1ccc3e7839d179e1dac3f7839504e6325c14582a7157a03c4465400981221fe42bb858114b2294c3b6869f129a242c4c485f1144e1b5c24284830db21c044f88d4d00111c0652c8a530eda1a7c36c823306fa289c36b894d1216024433485f106ea19ec4ed83ff0f0e260c2c4913d068e0d9408f467b8d3e1b6424184850f76346c437889523f115de09185770b0202443fc89f10af6285c33485f1144e19ec38087ef0e460bc47ed89c28e4715ec50b92631fe63f6c4d48d1713851c5e1cf8d3524f11c062f880910cd215ec50b8a270cf61e7c6708a8f167119ee4f886cd14b22534485898913b607bc1a9867b05ee0f646a586a90f7606bc35286a7172e2e547688e65020644cc1c08a8d107603546a84577824615dc04887f914b219a41ff87870ed6) (q (ReplayFast.packedGroup 6 0x440208bbd11f21ba421986f30d3222fa747cad716c211fc5f2865515592d5e0098011002a42b474787c91d5e35b477080150026004401d836d255e1bf437b8b569d5f3b847f390ad002a004c008889310f600c43fe8d4b1d5e494c76a4eaf86ce3aba770c7fb21593b46199833505f60be494f4ec18ca62f323f3c3d70fcd3abe00a801324493a363298aea9cf70f5c7634e7981ca07a40a64e7386b23916391891a9a5301a413f8f669657171c5954aad82062ab436e86db0ef234a2630c8cf05a2099a31bc63718c138ee76889f105ee276a299cf15093609243798ccd0f3e3d142998c4f1e864ad2716c367197d37fe00280a91f8217f46c5c54309d1358e12a8bee9aa309d41c1467d874619f26a4c32d146d301e8ca8ccf180d351e2c387c1049e3422681c5870b1214cc1218d0899fb006c6844cd5941a2f2c2c84cbd9de2276a658c399072a073c6df4cad87ae0e54635cd4722b6440a61fccd514c130d64a78a1a9863380c2ca8c27940a114c5254be7939631ac19a4bcf87ca273a5cfd15b19d12e564f48b4313d52df6886806e80c71d140314b2784922b62578c47908fa29da56ec429090d2ac656387b106fe0a6489d4a8fa50e28ea542c58315620c724c5ce59148125163368fc2922b1a9c3dd48f58dee41c246ace9304922c0c37b81411f9d22be71d8594915b180c864489d999e140a421c81b111e16bc2d68c29000a12223d0c59514311a1e0378b0918a91a0e34180090d0d055600481548eff16c4392c23114511c5e10f824104d91b061ad82f5131519a677d869923d22e42330c6f10d8513e62be857f11e910262ea8a4287f30f44749801c87a30db44e28a1906ce27741b889ab01a2290c3fe8a6103df0ecc965417b863e3ba407482b500dd05e63778ccd1f4105760da81b3066104ee29c871281bb286484c8a4c81233c7c50a400981221fec04886690af6002409d81790f2a4a6c3fc89150b02057406e918f09f227020aec00902f24a6c04887950ff219a404787f5011a05720bcc13b01221fe40bc89ef14ba15ec004866903de05ec0fe83810b0203746b3918f13820fe41d28c57149107be2c081ee86570d444d341ef812204ec3fc817914ba0cac33480dd03de359c4f789d905ee0f642bd8009231e270490983d107f332c471043d194a212fc524432b8b0204ec004878f03de359c1e880090b0e1be424f905d11f107be09d80910ff205e44f789d905ee0f6452e927f001105e609d800902f24aa209dc009027607bc19584091cb90cae004813b2536024433487f903de0cac06e83f9135e29ec204c72f15e10cae047929b011a024433487951d8205760ae840883df160494d80910cd21fe4047808d1d8210240f780dd0d8227c419582f10cc11b0604887f9253619a43ca891506b2270c27cc4f90fe50cae2bd80910ff2023c94d808d0cd23b0420481ef14a6289c06e89f1142e0f5c195866193860fe61fc84f9a53602443ca84fd011a2bc461891310b121b048638d4887f302443fc8669253624543ca87f2865725341cf8dd7061a0c3c8fb8a871352083406582e710120d941388269009208cc5cf8a0483df4a6c3ca808f012219a40aec79f195904ee2c080910cd2002409d83810ff207bc0fe80dd0af617c419583f90cc21c5c0ae87b905e20bf427c83490e463fc4203876b16f20cfa391ce99177a44e227cc633074a0c9c3828e5d075619ec4bf872f0e861c8c7e989b509f2287a391d27124da2c0456d882710562da44328873105e0f74792415d8e2e18cc048866907021c143ee85f10e460d641ae815d1fa626d48a6899a82bb0e943dd8e5d12fe1a5c397815d12f238844ac47238e2e18cc1d280910cd20e0438287dd0be239741d5897f24e21cbc3a185870e4606bc0ae88ef143e0eb4424883709f226d4187830d019642240b290f882bb0eac580815c8e470eac319801100263f4c43d815d82ba0eb238bc0910cd20e042bd9281080e1c5c1ac835d1366492c4cc47178af625a447585f1161e39741d5851d0e5e1d0c4548a0f074e13e44d94661812219a41c081fd01ba15ec5088bd90cc20bc472e89bd0e5e1d0c27c8a448cc325f447f87bb1cba0eac33d897f0e5e1d0c4138a4510ba13e46ef88ae87f317c42bd80910cd21fe40f7832b070207f406e8a53144e285c6a58ff10cc21ee41fc466181223fc43b584070ff225344c486d90e2e08cc1ed82e91fea161c8fb890d13860d7c3c543f98ed6468c34b8a4b196213e44e1835907f2198238bc0911fe21dac20381af0fba17c456d86d9177208cc380ce4f0b5d19863b5894d1216262434b86a3149632c427c89c3073e0c3438b857785d60a843d844f98b0e16247a786c487f3399c13087ae86570e040fe832713c2238c492896113e2278c4f58f53065606bc7f8876b053613e473283f90f7219ec56d8b3315262ed444e877e89f30d641ae872287f3468c14d8e651ea606bc4b0892511c61f7433d87bb16d21a8c4568a8d247203dc053919b0e450e063cb8dfe8657258447187dd07ae1fd43b587971ea606bc14d867b12fe2da45498843115a22741fc807b05d215dc3bf41fda022101467e41ef82f24a8a09dc00903de02443fc813b0cd203742bd85f10b021c143ee832b03fa27344e389d51242237c4ae89cb074a39741d583ad0cf625fc39787431122) (ReplayFast.packedGroup 6 0x27ac4ea8b97134524064f182f7139923b61b08d12919b0bdc3d787b10ace32041f58e8114e922fe40688b388521652375c405080e1bac00848a38dfe477a449c00911261ca43938f4d00da3d2a449c0090eaa1d5c7a58f4d0e5921ee01a80370b8624823f3c6ff15fd1c264ee8e4113991c0e3d48424866b101c0084253a516287a0d4cc450b423ea209ac08f082103b607685850ffa28741e180ed026a02e418f413584a61ff43fb813519d60d8c79b41358fee15ec12f40ed8fee1ff412983c3035221d409a833506da0c7c0769243081a0e6439082870e120cb438187bf0b0610fc37286848e073a4c2c1868599d62a3a09ac1a910ea15ec09a41a98fee094c1e186851f0a06a462282a70b420c8a0d4c1a90e051c8e21d86c28e0703b446e46858c62097a0d4c1a911b9094e1e1836f063e036c18e8e31065a038c0fd82070e120a9c03787fd0fee094c381868519d61c8c045828b150213d4393876b0fc11c8e0be920308220e5a384c089010e02145ab468586de0c7c06d8e31065a17442c18089010a1a1483f41fb878607ea381c7fd0fee290a129c7f70ffa290c1e1836f063e038c18e8e31065a036c38182a700de081c5ce87fd0fee094c67580ef05162a0490e84f50e4e1dac38487e7072d1c26480924b02f91c0e1e18eef07320ff40be433587861792129c36f150a25ea0fdcce31ddd04d61e1836d2062443418f817b01c203a43ac8e2302fa022c0e7828b1ddd019e684843f0dd1010614991f705d23784439886f102a217434d8218807727f43988a00806331ec50740158cf62a4a008c013002a00440208bbd0e12416c7f58bd90076094c45f88a31fce0054009801100ce2d5c6b38a87060200c409a81fb184622cc381839f17821eec18780a9101104d60098015002204d4786891e83f700ec1298ec70472228c7f380150026004445f800912e6224c0188ea315ae20bc47681fa80772ef4009801500220104384905b1fd62f643918ed51ada08b409a891f00761bfc942896f1d924334786403b8e463b54384905b1ada08b445f8013002a004409a891f04a6224c01d887b177a09b4135836b05ce3b2421181df0af23f4c07e8f1104720cd245fcb571ace0054009801106a639ca384c8a31fce2d5c6b38015002600446388d4b0e12233445f83531c8923364518fe71d5e1a5c5ec48bf91463f9c0048973002600540088c711a9622fc43d87cf076a094c04088930f9a1864413885d1cba22cc61189230f7522fe63887431a951c261ac8067076629ec76587ba88670ac4176413591463f9c0048973002a004c00881350c2a07ee6b790ac826b228c7f3800912e62d5c6b38253002a004c008889310f600c474c8bbd0e1204d448d8c2311661c8c57a835900ce0e7c2c980d30f7620c42c88703150e17e421681fb0a1a49e209ac0150022004c09a88b305ee228c7f3800912e62d5c6b383530e12094c449887b00621eec2c88cd30bfa17e4757842d19d213742868bd904021a5c34f8d0120b610cc14787531ea904d65ab8d6706a61c244518fe7001225cc00a8013002221ec0188375121a019c17d82f90b2603042c888cd0bfa17e445f81850856114c68d8813151a2134420881d02c6035402381df037204d2486c0151e4235b438480130022164c0608591119a22fc22992851ca224341e18cb91d922eec77048cd9ada08b475b88cd06453c867908b5f1a953c864518fe71e521f244518fe706ea2d5c6b383530e1200244b98253002a004c008889310f600c469985910f7617e421686a30d2e2a1c2868f2124f11c26009801500221c24638890c9dc33f4c77090ac9e43164c0c88591112621ec01883bd16d2019c7638d410f7608042168a8c8e13228c7f3800912e600540098011112621ec0188e030b2225fc8f08b0f0f9a1f4461182a30a362da4413884911223a1421585431a3613a438487ba84a7228c7f3800912e600540098011112621ec01883d718e2352c129891f0c2a3ab44bf91e10f9a16441ce83b51846146c1cb8b6907c20f8c0ab882f0bfa150c7e0425384a63c362bc8fd298e3228c7f387f921592f5e584875f0ea60f1c6384253802a004c0088253121a2f5c7908d6c97af228c7f38013002a00445eb88b318460f841f188a31fce0054009801100ce3c34794cbd91d5e1eea786c8a31fce308c00a80130022019c5ab8d6706b200244b9889310f600c43dd86a10d462b5c53a880d020649da5ebc3d71d322ef41a3914484a7228c7f383d716ae359c00a8013002200c474c8bbd04a622cc88f83a51cba0d1457a872306920d9438180671d920a843dd8df31d5e20245ec425391463f9c00483d718460f841f18bd704a6004c0088d6d1a9e05f403483c118e12f5e4518fe7001225cc009801500220104449887b00622ef447c8bd915ae20bc5eb839d076a0edc1cb8b6902ae3bc630c85ff0a221f325ebc011002600544518fe7001225cc449887b0fa2186c30c8bd691db224c43d8b5f00ce0ecc53d861b0c320c341508b689147005400980111d322ef477888ec8c43228c28e8b690c420a847864f258ca633bc2d6842f09d123b60098015002223b43f14f2386b2162a788caa101fa0bec17c8c850b613bc61eb83e522f90a96152826a9dc3004c00a801100823a645de85c70b82193c7a48ad9179a2f62757c013002a))) (q (q (ReplayFast.packedGroup 6 0x177c62783f918d61f8a55dd03916251f062ef804a86370c6c3168c61063618b4004857b04be279c18d862d07be1f0218dc581063615ec00e8cf3113b1bdc681431b8b120c6a3e0cba514790f361b38e9286370c6c2bd801d0dde00243e086ef00364024110846f04862aec6c98f4709761e8c69c826a863715ec00e831b00121ff41e6840d0fb6067430785810b0e330c042904b17fd0f363fe831b0af6007437b800904be16041e687c108de090c3d18f468a4f01ac20691d2879b00240458cc3175d0c6e004857b003a149c18d83cd0ffa1f6c12f8c3d0b0230ec86a45278af61bdc00e43cd8af6007400485270dee0c6e18d919511390c6e2ac87a31dba022c70442b3834e0acc18d83cc98c300245214369847e3a9c1b4904c8ba31744366823f18c215e42c18ea70a8a0dc482689d10ffa1fec9664c618ba231843fe87f7181e290a630c5d10af216047408ea70b0615e436685450ff64af46078af794c229f452645d1847e174409285790b063a9c2d485451e820dc452289bd147629f434247c3826a3aba2dccea7157616d474945458dfa402211fc1ef137207bc2c08579141a267c068821d14820b545e58594843b39645af41ef8b9208742dc8671047e1ff463d87c70af2160c753900906ce07ba11fc21d0cda19c400885bb1d4e1bdc37e823f15ee1f0a10ec545043a318437e87c38ffa07be7a28579182a4af40f78e5114c107be966857903dd15167a28c61043a17242bc85831d4e1ff43e3900907a24b340f7c1ef07ca14167538d110fc60a1c3b58eaf026a1d8a0f7cc15044a4af406892cd03de46a210ecc610b923d142bc85851d4e141437b87fd0f8e090c7a383d10ed608747b287a30a8a34247e48395245508767538c610b921bdc3e382431e8e1dac2bc8f4507a2012c10e87fd0b0a141433c82ed04d6081c7e487c324553f2665a8fc921cd416e30a91128a0b02342824c6191ea17247a2804b0af23a9c3fe8367048238b4630820b182a083482d92b71409416e95e8c15044a416606883b306ae0c52112c22513553f9e8b389ae9e8b15e42c087f70ff63a064c589b916be29026c1cea71d523aba324c7950f2e00422b0d059093a2eb2282c49d023a1702247cfe713750b562c182d5091e131e1208ea6891f1bf43fe905b05aa08cc7ee81a513a226e417787f7091e290a16ac57920b61bf47ee87fd098e0b540d28ef725650b567ee83671c7a012c1378fcf05aa360c7a28084834b1bf47ee81a506da3a02263c57920b6007437e8585010a0884105825d24de1b1c56186c505a20a0471e85cd0d0e11943eb826b0fee0f4428284bb098e192482e80110ac2193c6e6507f9422020c509505d82d632741cb81d30b812b66805824315b1416e82d8abb1d4d416e24b85792093402c7534f8f89c63e3a823c2db1b0e10f465b504587be279281ece431369409e0cf8396822f27cc17889c4807b045c01e4ff59442194c5174de59bca28b26d7c67d1b5e20320fdc7fd13cd02de1e18eb7073202dc0cd81fa9fcf26c45b789b2911b150c13b8873111a01f432c90169fa71a8c3dd81ff0db53f0e500916317493ef61b591a49f0b436469485591bd53d9e025872386da08b418c827105621c8a7a7cf4f0f8d39266728ea68e4708b4724410d821a1c8c0424f5787962c227a9c0e306c20c7a5dfc009177d3d463af925c896b12d48134f378ce63cda7a7c5c910053d0e3fd85c914323b045044f418dee3f7279dc01b08823d5279bc6750021339e1af8ce71fb513e64f984f9044249bc3628a610e5e0ea43e78a609e530a1c3618ec91bd63baa790c19d211d3c661a48a4d12be0d9c4d589dd0af213e45148287044203f410582330b853c46484831100ca0c5417a83b11c6d1b0606887470b2a03441ad80650d621b0418a81951c6d07260e581c9068d3c363bb91d50f5d3b8634b869d04790056795897f002904d604681349dab26dc765cd3b1365112e406844b15253b2639485590e5532ce3c88cb29d5f160c2c08bf58e521cb429385008f870e541cc88d5039e2fd4008867f0f2a1f0c2e085550e593a9e2c285830109344e1fd8ea698770d8c61d430383fe1a5c30986171562209c71b88650d6e44ec18283029563408c3a38ab0860707fc89d82ef060649b411d46859d261aa43fd87fd14c21c944d48a530eea1f8c1eb83e51a26442a322c32d0c8a03b434289b89d0338f40254685941a184419686450fee1a147408a4306e217447498a3b0eea1f8c1eb83e51a26274274cc3090b2d1a16196864501da184434289b9141a3a065b3899e91ab0e641ca81cf08211a1619686450fee3a04077868506e22352740c32d0c8a1fdc67589d115d6290a73dc40308020042739c6810021037e06f80849ca300745c78a369c8b0a1c1cc4d6f8012267430a87f91351359e1058395046639ea6a5cfcf011643ca152c57f0afa02142338d92843b0874152911885cb00441268ea90f260b92684c24d19b61b9a671c1c90d29334e36286c3045e11a40374c8193561dbc4d24c7b8ab638a2638c6f31ee5308e04787911e312f6676788fa977b1e443c98010973b1b9412b86ec95ff185450d4af58dce33343d14a8f8b1202262c38084810f28b45f98a30810b02140448087002117be2d385790bdd2a1650c8615146d247e50a86151465246e3298a34921b) (ReplayFast.packedGroup 6 0x14e423a86cf0daa170475380f303e61b444f8878712ce276a368c15f202610bc30045398ea631941eb82eb05d2004c51a87051fa609e429c89f102be0e1c20c8db68a731dac3c389db06a62fac11986d10f760bbc4e191b91d4d02863a98989129a242c71981810d521cbc52e8013146a0bac4138539176a1ebc2b1805d1142226469c87050142193c0de8a410ad637c46d781e90d2a18442c88e790bfd36be327875305d60ba44d4835d1b5d02863a98989129a242c71981810d521cbc52e8013146a0bac41385390f5e158c02e88a1113234e43aa8705148215ac3378df10fea0f5c76886110d2a076c0f489a906ba0282768c5910bf239e622284e88a731ebc44085670cbe14e429d86d70d461a843008459102202a42ca4d39946a26244a6890b14c244ac1268ded1a721ec2466c753142e004c51a8989129a242c71981810e5e2334530912b049a37b43d787b107d2010c5da48cd8ea63d7c3a98a17002628d44c4894d121638cc0c0872f140a36d46f888cd0cde29026f8c76b0f2e1e543d787b10022159c0d78bb4919b1d4c52e8013146a28146da8989129a242c71981810eaa1cbc3fa880707ae172c4d4835d1be21ebc3d8856705d62ed40ef80a1883e23344e180d101422e02466c90b13122a4c4a6872f060208b47db83bd119a276a6f8c75314ba26a41ae83d71be2077c6b3841e9be31d4c3bb83d7131225344858e3303022ed420e8d67873a1d4c3ab87551b6e0ffc2c289db0b0602141108e45050e1e746b38323138536de4f8839f138608b465589db1c761a2436a86d1225d36be3a989a90fea0f5c2d48989129a242c71981811b6e06dc0e0841f02620e7406080d1138630a61168322969315e4020450b9a820bbc6ea8cfe8087184c289859080831d4c513850514ba010c4d48013146a294c719872f15ae01044ed8355177603f45f286550b6228144d480fd131225344858181054a3b4450b86d522d501063a98a53002628d45138e331d8229844c4894d121606043978ad7008216bc5f285b10c9e195450282a5142e45ac3b587790f0e29d46f889f080831d4c5138043135203dc07d850514ba004c51a8a5315ae38cc4a6890b03021cbc382850b07ae3e041ff89f106ba30a45a489c3073e33e41788b7707061a8c0204c29931225344858a1722d61de453a8ed71be2016c3098fd31aa92d2671980e91221142e3a98a27008626a407b80fb01e6004c51a8a5315ae2ab44c4894d12161cbc7608a6116921ebc3d891a305d229d440686a316661b5c2d5881b1142142a5a4cc651ffa3cda285c56b0a1614542fc404380862ab62828753100d29c6047808b0d060e02021c753002628d42828a5d008638ca31dc0e50c762d22021c1e9144e294c0c0872f14e2039431d85d70b4e119c502847f008603cc5f2404381ca175c31d85a7088639e402184ae94e304945138a53142e3b045308aad13b630a42d790fb01e617840248a709853276c56b8989129a242c327865522d61dac3bc8c650f0e29d41eb89f11be216c47e98c29000a05840538daf0c26164a6f8c4830d9e1eec17e82ff10192ab65138a5315ae285c4c4894d12160d4c749916b1be22ab42d886d51da12ab656b85ab155a1a848974df1942e289c2d790fb0b5a03cc2f08475009237c40a68f2188863722749c655020a16ba282c0130ea61cbc949857f0a0a32b4749860c9e3328dc5c78a189d2729ec76a4cad8e5e1d4c009857f0ff6262c8784aab9556164a282c7530a0a2904397875300264a4c2bf850513164602282c6fd0afe4a4c71987530e5e1fec2e48f4f1c5a0f447538edd1d260a1c65685049dbb294c757d12b0c161f8a2bfd2930ea61cbc2bf87fb22962902749d0b50f9d15fe37e857f0afa021411086c70b3632fc71685792526004c3a9872f0d52183474989c509f33c6427c4e939f3a45cc3298e5194f626da704c7e119ae42826a5c1a30332391269cc3e9176934260608e028c17182c5304abb957626b2656c3d71e4232b2661c3ff19c932de5b089f8995f05ac8474121817a048263dd151228616bc5b080fd132d305e2bf857d0109301e3298f9287db28441f687cc8c1b29845138a531d8228d22c4c3ed14210936530912b0fc505e68598c7a80271d4c0048013100505b66668d4a811300243a98013182e15ec009801d147d00fe110912080271d4c00488010b120224009803f1c6605b42bd801d0dde183412687911f7e3332009c757218e38cc2bd8581003a1bbc657860f09fa1c7c6038bdd1a0e05e42ef820500261b1c0f29020995f19ac3338609049b2d5c7548cb682f3006c126817889f313e44e2403f807e15ec196403f807e38cc0b88caf0cd6199c00886090c4241ea657c0090ea61ffa310d08f1fca2afa01fc0090ea615ec01f8800813f18741d991dd105e027c428862103c531ee008879116a525162e3894498c339b46bd4c3b8afa1904622875b21fa09f4764850096e72dcc1054bff8af600725d7c7d51a0a2c222a8c6f5092e32ba0ebc1d70aa12c4e24b8bab1d4d2aee1f289c483db15ec0f6489d8bba161e1b88e9283db00740f68371126600742c0889c83db16240f6425f8012200a0f6c587003a0c6c37b800904be021423782430dce1e8c7b2808b03da2aec96d8a4083db160400e86f7010a090c373876b08de002412f81ed023e)) (q (ReplayFast.packedGroup 6 0x23c8bc50898ede30225acc6f916b1379e04e882f0f0a379a841c7c904bd41ee06b800324cd10b623b842d1bee04a4257505d8ca219544194eed8df22ce2531c77b1bcd1b7e23086c887b31d1c35a437393a22ddc1068a6306ea3bdc1cf830f0f7a0dcc1ec8eed16fe30dc8fb812704660b9c13486df0df21bfc51d89a120b71a5c67c504b8c9e4042810c7f913713dee8df89b69d1315e44da422b845609aa4c3ce8914b10fb62bc85c9258217444c386f707d91f0e3b586859d4e0a1c3e18ce487db3dec2e887fd06de04943fd8fd7259a3f241f2868507da291489187e2a0130e748188ea687db0cb4702874307d93f265308a4d14aa037488e4f7b8ba21ff41b787fb02da3f247eb92cd05ee3dec5268ffd927e29527bdc16d1f9217441b7801d024a0f7c34287e30eea3dea7ebd04d1d4d1a163fe85c90b521a145254fc98ba21bdc4c34fb98afa0e6c00b80be9f5f1de49354f9d939e18544e54f7b945e3cbc5084f45a5c6284a786c99d01a2282a768c6f7167139ce36d82cd0dad38c61b08e309c7f19fc7394c938c36324a71cc45318ed37f65d68ea68d030ff4340491585f22452536ca6d1d4d358e6b181cd002d358e05d81cd00312bf65098d3b146125865b48063042a1ae23c4cafd0f1237f237ac05b0a3a145422591e48c531bcc0aa434f869e0bbc1fb45e58f122b92279c3e51e45027632c809c860b1a5c3dd8b0b060a1f3a0fdc5930b22350471c416d93ce07ec4e384f313ce25844f089df03f6271c31485e5183e27a4377888500960d9c124816d167107ee2f281fb12c2278437a89df0dde27a43148c1e83f707ec4f88ed11c7e46447a785e513e60c9c4b0922b0ed6358c5ee4e3f92c2278431489e91d9a234c4d78e3f1f5d3b464f387fb12c22784768899513c60c9c0fd89f106a227cc6358f0c9da33b444d7836f1e8a1f1a768ced1060218a48894f458bc6279a4b0cf7b132a25844d785e513ce17543fd83cd13e6271c5708f449ef722742f24f6387c6077c21149619ec61792492c1d3023d18a62f2862913c2279c2ea83cd13ce238c4b08925138e1ff43fd89f113e631ac7bd924f135d3dee2f2862913c23d8e4f38e9b8baa3b7a314c5e513ce18a474d85df1dbd3c364718961124a312c69c8e6b1be13a6e2f289e70c523b7c1b686f70bc61ff402589f11e36185454789e49be3005453a46298bca1bdc4f38f0d0c5217444f146298c52178c7868df10bca18544f2800913e61b4474d4629935e238c4b089250ffa27c430a89e5001227cc7b188850c513d8e7dc8e9a9e1b177c3fe89f1255a18544f2800924a918a64e38c6b249d1796786801d13ca27842f286151da117964f38f0d003a27944f085e5073a3ab46f845e59ec617943144f63935e07ec5af89f09ebf385c5994f458af2278a786c9eb1e1a279c3fd89f30eea48aa786c6291c5a17544f3462993ce46443144ed183f627c2757c3cf01e117762ee87c69d571ee436983329cf3152c161882e9cdf13d40524e3f8b9a2ca26f8c7fd13e136de2fe85f91bfe058c03c84e89b5f08ac6214cdd99ba089c60b4d6f8ce2044c5954d678c3e354606785929a8f1d1c1d782151c31312e1f48c4a9a731df48de4d0385ea032c1884cfb90ce08f2225cd530d6a1acc109844a99a738cc6694c7b8eda020a2f3c7190e361dcc3b885e687d70bdc408880d10660fac6a84c3b99a217cc3e64beb894e16425a8c24f182d2d2601a923e846b470411a4b1f9a6a2c7a558c05b156129ce2d48c7a92871a5c78648cd83a23aaa45ad1f52565151600d85448dab006c80443f980120fe2368c5811a8d1af62c08d028d0305cc71f417d82fa30ea2c2c78f0e4d05f65398a8e81c3002467d408581c202120b7c16f010905a60b4808482e705cc04241198232021206dc0db010902fe05f8084817302e404240bd817a0212052c0a50109006600c817c802f005c0be411d802e047208fc017023d14e682883a513ca18544f0450d9d4e14345a844938926173c2e0450d9d4e1614004811b0a1a0ffc4c182091ef631ca286c50d1d4e15e408a8b8b0d5214e44ca89af13c203442c9857913c200244f2861513e21fe44f3453982360454753878b1d4e07cc2bc83d7080a3f5c29c899913220e7c4cf87f91ade1f444d445398a72424c4dc8009136e1fe482d89c28a7326cc1cf82f106b224b44758a1119f20c3c35080c3151a309454392b08a1b16dc7538579022a2e2c28689a7142a27040048a331cde1af452e450d925e0da2268c22104ce09a437f804a81431704340867f1b05010e7578a6080831d4c2828a5300822d244668013146a285c2d48989129a1cbc0508613008636d42c887b70f5e281422182e90ed61ddc3ba86ff100e14342688d83035e206c45a866289a315c424984d08a1b184c2c8850d0bf102863a9850514a62d2450b8041119a004c71981810e5e34e405087b10a720f5c7b18c648a731d4c2828a5d0e5e1ec47198539083a1dac02087531c66141452e853914a61b447538d6719c91b466db8a528d9f089c753453986ba0d4c1ac89a913b6270c071891081431cbc3a98e330302004c52e8d3913122534485875505d620ac5b4887301421dac3bb8bb50d9e193c0e181bd038214e436a8ea70442259c4ed8fb70f0e250a367c7530ed6004c51a894d121629043378c6507ae) (ReplayFast.packedGroup 6 0xe74818857d010a23720ddca430ffa0c1453041938442305a0c4c3890812450c1d482f112c61f4464483b90a3a06ec2c681930be2186c0c48c250626008c549881910562104439907b06b6252452f9145144a1eb46b88e428327064c101418992c61d0c1d487d1077232240c442038812258c397874307521f440dd858d0a3a0ee48a182f1120e28cc52486290d8a083454e83128377450c20483a7120e0e2450a83ad106e21243258a5f123e0ea44b182f107e20c4c06581bb0f76080c1c243a7923e064e4b1874307720ea464487d1032606261f8818922020e9c0fb8e9d10dd0fc60128963075217dc3e841bb8c96258c17880cb0f7605940dd892683270ea41c487d112c614741dc8c8922860bc41808c2506260d241ad8023032620644158827109e2104439907b01961eec49383d7040625448468c531d862952101c3f107e6080c6174927a33a2c448868202923f0ea420487d112c614741dc8c8922860bc42f88ead0c36247c4758819105621044398927184a0c4c1ad907a924f0ea43e8861b12c617de28e91431fc10e9e1d482f1070a44041638de087130ea41c483590fa20e9c4b1851d22860bc456f8ddf15950e2684283a90f9210243e889630a3a241c0048a330c36450c1dc8a931f560f744a483db14ea14dc48f874314920c041ba8fff105621cc8aa872f05e22b2c8cf8de108ce249c1c4914514061dac2fb85f5144a40062b39000a10b10241d487d1001228cc30d89630a3a450c48383b9105621cc40c884122aa3ab4178835720f6377c1894fab8f92102400489630e86292418083751ffe1cbc5f0919d162209cc0ab87290e561e543cb8deb0022467c1ab90851f56269a8a2c579123d44563a18a0ea1bb283c30a8a2c9ae71a5c50f4a779292241c53b4be187522f8447b87d112c6147430d91431ae62b2c7f0c2f11bbf2f7c3dd4d7388120d6451f4be1801228aa204c59b0ff6102486e896297bf0a847f08dde8b3710246b9859a953f2a7c6b983a917be28dc7568a1897bf2a7c3e487fb17bd2a7e2048d730012166e88a8a4c8813166c0048d7317c20ea417884091432290c2f192888ab71fec51541d78ab6075a2cdcbe11ae60ea42cd8a3714863ab42ea8a188b372f841d487c90ff6258c3e8872f1316166c54f4be18dfa1f1c1a4896317c22b2a886c07702c92f7e4c58bde9ae72d7c1ef8b11031229ec28e919d05e235cc8a183a9221a008c054882b104e2da442f8873107e212453e9145184a0d5c06b8f2f02ca01dc10187baa28b07dc10c510d862600940fb882b14fa44328a1c3a9012e02648a18985228a26348a3c7fb12e945161ef8420a287026404b83a906b2109289cc7430f6d44ce69086ca9bbf1ab46ef4e7588ce174c2d386111cea1b22898c61b0fa144ae7428596a24323d400e511f86ca00ba88ecc031d4d21f6244887d08ad446634e8ed8a21b217c10c510b85e638dc2c848258d3220ac4138873102210ac4128c08a2072064413884f102210ac74250fd80363c3a6f8c935179e23cc4b88df0980f1f8460387e29bcb1c946f28ff50ca643ee7028a34980f301c5e750f3946218545094ca39946282278ec3d71e3943c69378753079e1b0c6f5846508ba023c4828f0ea1cf110c6bb50d194320cb47568a36a19321540f150c794320cb471c8a36a15f0a1c60b50ab9e0e2952852c1cf002d427660b8287152e3912787c7290e5615642804dd7914215aa66dccdb0f49367e1ca8cb111aa0b7c3734d49872a0ff41fd80108cef480c008407f9a9219dc9038a6114b629341b6807e9a93481c5308d4914b519de52187fd14b6298433b8d49a2aa271233bc6771432290c2ea9296979703ec07b8a768cef290c33b8a5b0e661f242c68d4886df2bf41b787fb14b62f2c3e487331b3e28646a4cd491e1d367e57e836f0ff6429452d8bcb22aa42bc4e24d49a2a618546a44d078baa0f325e5cafd06de1fec33bc7fd14c10dbe5e5836f0cee002451e8bdd1372176472c8b5a9903023c045868320852fbe3758fda9797320452045dd93ee282460f8a1e86df2fbc50e86770fee290484e8677001242943fb8d0717ba26e41b785dd131628342c8844317f62f2a683c6770fee290433b80091456367c3b5909d147a27444cf87730ee224e447b897516c6392c23a882f1a0e28e45c88c1b076e0ed430c8b689b3f1dac768909c97df4274852876b17de1b942da87c697df4274852876b1902375c00487fb0af2262c75386e71b3e08145f78cd49baf15e46eb4f91840a3a9a6ebcafd07a132063fe87f70ced2f768aa8a3c95fb437c5ee8afd113a1afa57ecbdd0b1a1dbc8558a5919024b0481c81ed15f932065ee87dd0bc619da5eec76f2156296486f87dd214a28f45ee86bf19023b7c2ef8f670c0607b47c88615215932065ee86bf0ede1f7464090ab14b2356c863861514620cb40b691eb05e2375a863c7dd1ab61dbc8558b5f14b142be2ea8aec97bb42943b78a3d0baa1f1c1b690a50ede28f42ea87c70fba356c3b790ab14b20ecc86f90a50ed629ec83c872f17ba095436250ad8ede28c2457c8af0d6d42ae3ee90aa838b03ec0e250ab8ffa19da852c6f7213942868558a54a13b427486f90a0a13b427485550a194aa42763fd8aaea133294c3b68a58a12b44ac529509393ae2f4c4ea50918b9217142c08e58a117)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6b2019c033006a25246de859c8073125c6be86f10f323f7c7144033925a14bc4a08dbd126200dc494803300723a9c8058632806f1be424b8a6c806b24e43148921006a24a43fd85df12a200dc594891c806f00dc4ab46298a5e250401a89291272177c1e64035806a14bc4a08629113a2462314c629123a24e401a852f1d362502314c629126200d42978941006e321c4908d07127100d60198039125a00d4319cd57127900d601a8919258624e201ac4a50a5e2504092804b006a18cc37783570c8d18ce319893c806b1294092804b125a14bc4a08633127a1bbc01a86478e46247201ac033006a3772319c92d006600e46ab4629927218a449e87fd0b9225343a1852f12823b7c53d891c8c5314bc4a086ef0c5218cc589836306d118ce31483490c6621ec48e46298a5e25043148da08bd70d94826452f8a5e25242f5892106a6191a2f5cdbd126217ac48e87c7127a21bc48c8911018214bc3f98033006a04ca437c35f1fad1fce4a4834906ba3f5c48c47c7806e00e45924647806e00d47b891c08bd717ac4a88009126a36f44988579125a2e3c4a687f9127117ae01b80390eea1b72297c5eb127a14bc4a88e05129a1ff449c45eb9b7a24c42f5891d0c674a5c314c5c9127117ae6de893105aa25343668579125a007449a861505aa2d7c4a6452f8ff624e2295c6f1092e1ba47c886c68a17413c20782e3208d135e1248ce68963287c4d08b6313a510f6201839504fe0e5c0b5806f0a1231740b98427075a073464e901100122a04393876b0fee1fe41fc8611188a14ac2978a3b141a31747538593018210f475b831f1ff617ac1168c4119a910f60268591004e18cc5558371143a274451589b91d1e318c285869721750fe60b5922887a31fe43fb8a3e875b0a1c13f817302d613d403743a9811602346a488d486e30d941a042d78c2a286c4e7899d06a2312c6f841379236289a04dc6e50fe610f449d4099812e29f486e40979d3e1f3203acc07065a48aa038c7f70ff6290437b80090ff61e3c038889d0fee262c1b8893300ea327c3728f4b180a161204ac43f158501d6004898b19a901ce5e889d280e31fec3c78ed113a21bdc3c786e704863a9c3fd8a1d00e203f444186e480e31fec4cf405180da3002027c61d19e901360268971012a261404b8bfe809b25d40388073009e01d40268051012e302c04c896d012a26143fd8ec11319026604a8985075a02544c2809906da25641a483f8813325d404a898500e201cc0278075009a014404b8c0b0ff61ff42e4898d131232fc70292b8812f02643ee8137100602544c2809712b21bdc576807500e601c4028804d009e178c2ef8f6707a24ae204bc095130a1bdc04b895d06ce0f3412489750bc6177c0258bb301363f3a04bc099026e262404b83e506963fba09bc0950751026e16b8ed08133263404a914713090256027805100e201cc03a804d012a4ae404c809b0f6e1d0c4c481370962263209bc7f912e9025604a81370c8e135c31489811b8e1dac46887288c5301c4039804f00ea013402884d7181602541198a9089af191c18c895909ae25d425883f90c511c5e3b687ae8c8f1cbc04c809b0f6d181e1eb903488133a9c10286c4812b02540388073009e01d402680510812302a258c13712ba135c04c809707ca108a204c4d7096225b44ba8099012e371c204876b131a19bc32387f48963181c4b2807500e601c4028804d009e16a404a91ef181502563038965012a026c25884750dda1dac6e3467981e62caa303c4d70132026c4ba860713121edc1fc872f0e861c5c4ac4607826e257433c83e50c0d1c5e58b89788cf3135c8eb43f382de01ba09bc13712b2135c1fc898912ea0fcc3034155867e447c1a3413786be04dc0aa89748bef3c241c4c21f1d4d04de4aa835f09ae025404b813701820c7c26b838889f30d7c94843f387e6371a26bc97509ae0d4c4ae44d789ae0d744aa44d7869205541ac895887e71dac04a809b0eea25f412486ed167211d437c84b112c905567eb896d0f7a01d4039807100a20134027874d09f217dc2f092912572135c37c8c0b02aa0fcc4b889891d82181a26bc0490e2e036c21d843f09ad17de2fb89790cf23dca3a6c96f043e305a33cc6f3237518a64c486078ff2263227ccfd712da01d4039807100a201340278911257217dc27c90b08bef25a46f4896489f308a410f85e10092329c0a8806f01e646ac2b9845b1106134a204c7751b8d0fe61d9927087e7026404d913887e349bc1f88f510ea61b0c1e790f10a46428c62291d287e3181c4a543a9875226121e8c9650baa47ea1d6c98907531ff44ba43a782363f8a1c4c39d24e10c4e3768fe30685080e753843f093e15544958c22837706ec30d8619105506ee3e887cd076e1d34415407f948601fc2ef81bb240e2984189807f1486177c59489c480ff01fc10192931389080e52181bb240e298410189ab0bc60c4e1fc8f188407481c53083b303762864068835721a225dc4f9407f83760f4452187fd14c206ec52687430626012c4d5820300fe23d44ee86790dee281c7e783510466431c5cf89f28627080c52185e31dbe29ec4e242038376290c3fe8fc88327064c36241bb94861ff4530807f0baa06ec57687c7138a29f427c8a4c8377290c3fe8a610dfa1bdc5268a550e8606ec4e287430f9e) (q (ReplayFast.packedGroup 6 0x35c46d28d73a342182c2d290d69ae332b46b4ca4106ce4a52656d1a11dba298261dc499201910e621c86c295db004c757471390c221ea038d08304e233ac0388a3b0e2628e437e8aed137208b43918bdd947a1ccc61d4aeda10633ac138871314722f745c7855b1419203e0ce8d628e4732b436247138e2629f44dc47138e2608340388b0b14751c4e1b6880f18ad01c66b485a500e228e22d2c22d0b4901c684182710e2617cc6758071183628f2389cd69210633ac0388a3d06de1f24391822d0e251c8e6b4908319d601c451e836f0f921694389ca3920721a6438945a58dee2bb439186c70b4a132c0a34d69a10633ac038925a9ac3220c42c4d578196034c5b44cfb902a33ea6aac4f71f7d354e934891e988b3cf43d38b6496e73c1c23f876b164a1ca41198b7297433e147c14631849e0f5c8b245a18e7203042d086c90fb608341ce831482ff190462286311f1605fc59745e386ca46ac1a142ad8c3621ba137c1c7039a054a136c26d055a09ba2bfc2711001027e625897f0f5a2d7c4c08a7b07ce027a16bc77b10f509c66a98a3505a628b43a1857f04e2262c3fd8ba1145e01fc505861f0c3a23cc6aa89b70bc63b7c84885df143627e40258c4b0f5a253469e87b1041a1df46fa82d69aab0b4c5168a7d14692e862bf827113161fec03f8a3505a63814516457f85a628b451587fb0baa01fc3fe8a350e8638145178edf1ca109c6138857e8bc71fec03f85e305a628b476f87fd21f628ba2bfcd53146909c61698bdb1459051e2a2822d252e09c4025814712d5156e37e8071032715fc0c942d385a6156c03f494b9a7206ea169c94b252626da138c22d0dfa0db4136827105a61c8c5448ba12519252e4a592c10bc628aa4a5cd5513f21bf46a98a350fba23cc4ce804b12ee273c1b38f4f1436252c0b680ef22ee28bc3ba847f0b6239a43f14d559aa628d44798d57136e35544bb89ce9aab0d9c6aa4d5786da355694a8a2a9aa71ff451546838aae1a0a6a6c08f01161a0a68dc77314fd341e419886504753406047879b1f4122e641588b90ea106a60d48c1699ff087c5fc4cfd86d6401a67bc3ff22de2cda67ac0e706c23f1c60b4cef92d221ea66ac7910e5933166cf828705561d9239cc5a7188a1ce460b415181ce0dac2ed80491efa054265fc86b10f532de60b8579049e019a64ec0e706d63d82642cc85182d321e3b5879e85632e5c4fb422b856208aa642c24319f916961168edf06da2fec2d28320829b043c0a64335880a0cd25cdccf1182d143e1e786c889cf20bc6e541018202220a15fc5db0b4d000600082958eea197c3f0400197620afc57481c31036226443d877519a2020c3e787cd032a0a5428785f310de000427342bf8eea1ec415f8b9a85831dd416087b097bf0dbc5ef4c838ed61e7c86f4c0b98160042617c5191845309614f8c23832a22a2605c3fd1a9d09664a987cc829f053c12c814c97ff29340498a5497bf1dbc52b4bd18ef24a8239fc7410e7e20225e5cc63123e2d025dcd12f0b612ed665b8a2e921b243451048139026213a5d9cc8314212e7e6b98a2096d3220c4044b4988a62b2435982a112e92b861f28ae11c8626da58fc99915c226ca588cf07145906ee4178808806700cc68d404d809a06ea53bc04d14ed2bc60268bde95bf0134019910a904b01340198824959700cc026910289e700cc02684f2956300cc026905c8deb00cc02686f4955700cc0268bca92c301344b04a9d806601347504a93806601346f341fb809a00cc0fd4a8d806601347d7409f809a00cc04f43eb806601341f545e7809a00cc2f34a7f809a00cc7c7444b809a00cc2254a79809a00cc73c488d806601344464a75809a2ac245fc033117d19f6026867c860700cc02683028d8300cc02686c080c701340314015809a00524c6c033009a2bc24c4c04d00663c424c2c04d00663a3a194c04d00660ca24c0c04d00663c8a4bec04d00663c92421c033009a210a4bcc033009a38da4bbc033009a494a4bac04d227525c602692e892db00cc026905692d300cc76b4965806601345dc4831809a00cc4184963806601346a6495d806645aa091c04d0066048a4acc04d1f0d23a602688e892ab01345a44235809a08d24a8c03319fd2536019804d1769252e019804d248d252601990128f8b013401987c49283013490a493d809a00cc6dd4839809a00cc41c493980660134759493580660134680458b809a00cc2c54933806639323c2c033009a1e12498c04d1b5524b60268f68925301340198eda877b01341de492780660134677492580663b4a478c03311e1248602680331c39247e0268c84923b00cc6a9491b809a00cc58f48a9809a22a248cc033009a355246ec033009a33da40ac0331029204e0198812901b00cc406481180662042441c033151921ee019804d14e920ce019804d106520be0268033105d206e019804d103520a6019804d105101f6019804d00f92066026881890570134415405d809a0172413c04d104d21be0268a92901301345b447f3806620223e3c04d14f11496775852521f9191e1a18925067d18ce89a89ee82f31be40bc43f5809a00cc17b8a7f198a0fbc68683f507ee152c67b807d015a21cc3dd8c5107160a546b04629911e1222297c90107ed05a61c1838b030e35a206fc66d0ce2004201ac0df02d2) (ReplayFast.packedGroup 6 0x2cd480286e5048e3e64121849103a6072c20180b904aa0dcc024814a84ab124415286f114d208b471088a3088612d425b83230fae017c6a18695131616420a5c14b029e095425b86c686e7100c6d587f70ff2279c4dc839f1dee44fc1b98a3e9b57100c00483d71d021fec6a190d71dee42d489f81891d5a26da6cfc9d10c0b18142ce4ce383aa338a6b9d0af0e5121e603e88789aab34fc3b9887a97931cbc7198b278f9e03a47174aff8d2e2c947398d06950b274454281370026272c2ea8edf135a2bfc53e89d295ff04dc00989cb0af22a1437b81370026272c570c2a519092a1654289d1026e1fec2ea87c9259a4a5c07889ac950b272c009813713a1207e11c83e1065d16262c486190c2a23ac437458991e6282c30e886e8437027c3e7415d87c6057420f409f84e228cc505861f0c3a23cc3e4872f0f961ccc3a587430436027c879886f145a16244318a9f103e26dc1168e210d921bfc22190a315c2273c0918931150a279457eceeb1d4d2b866e48910903f23f41868e1705e649b411d86d8813f086c505861f11e618743a5886f103e1d0c516873321e61cbc1388a330de638844db88fd1f3a3c5404f9059062a11d44fc80450b1e12ba04fc271146623cc5938b3914361e3c04f8a368437282c30f88f30c3a1d2c413885d0e86086c5788e0b04312a7e3d48a8d036b10740da84248e7f0a6c36c882703ea3a721adca0b20b209c45198a0b01a2164c30f88f30c3a0ee4413885d0b2a0d6c003844d04310d6e06885930c3e18741ad83b910120ecc1878df303f2220a0a9c1530c2a187c479873e82a723ac0a98a0a950b2bfc504454b876e45822a4c7c91316152c3bb877b0a921dc42c48a850b5a43cc808866f143525de4379024925f1e9c29f87cf105e0ed440443ef83c610921aac9cf133a27941aa915f07de0bdc7418a9c902703c409b46fb85de37e22f5cf8b1af636bc93745dd89c2184c2fc44ff8bd63a9a247cf0516f62b1a1b1c28718ba32d487e40f1832603c453e8a4481e303c43fd807f03261f242bc82310af63b04138421d92a629ea0f6c1ed0ff601fc6e685791bc9064e3fd807f01e21754716821d0dfa064a10ed15508e634420a9c61b0e7d03c6009801d142203c40098a0b0ff601fc0a989cb1e8638b20a9c01311d625da078c0130f92482a03ac09d1bda20ba009c01300ea1604138407580ea004c8048eac802703c40098a1f02a61d0c69d8270802701d40098363091e0f5c1a080f3043a054c138421d843a1fec016807e891f08743fd807f02a6390c1384073814e0cc2009c21d0ff603c4009858d00fe054c13886150bba3a340394153843a1fec2c6807f065a05b40a98afd17ed054e10e87fb0b1a0cb40b6801d002603c43e4807f17ee1dac04dc6f71e8e355404d40f180262f2403a409983ce04440a9407581e201d42c6848f065a0262247cd7301e301d44dd858d0e863b541968e5d02d9025e24789be80eb004c2e8809700ea09c410e87fb00fe4b0c57040978dfa004c2e8807504e22e3c10e87fb00fe26d47609071137901d62c6832d216a05b400984ff0b1a1f2454f92ce8027163410e87fb00fe177c04b892f255a1bec138801d0b0201d43b58afd200a004c12a80f08df708742ef87fb012e2ca4956807f19e61bec2f8861515c2444c3e68b5b0e5e204c8884ae18be22e3c4da899115c226b204bc21d0bbe2ca404b816d1b3e407c4dd4d9f812e35ce0b6858d153d025e2c6821d0bbe2ca419682710c2a025a6b8c0270046165a576c00709d23a12391d2431c8916fe2df8e3e8ac31e3c80885611d4d028605087ed0b8113fe00e832d09fd097e054818502c508766d9825f13721634004821c84bf36cc004858d1cb2097c57686fb045a169439190749ad30bac4914aed947216348418e5917b5204e7948ea68ecf204c0b144ff80262bb48518f8c85a7371454e425f84be36cc004876704e1097e4dc84ff0f9235a412f82d29ad31d9c5c789b88ecf18544fd8767179316340a34767983e28e20f7c1ef1475183605a85910fa22d6c2228191104e202440888911bfd07be7608a1c826f1ff4021c1ef026e173495681ef026e173459489c32342276c30582ef0696010c2a88a52826f35a43068137144e4484306832d2342298487689db03de177c5948cf30ecd04de8d08a61026e289c8d0827114c22bac72089db11ea42522c3c173072d151604e84db10f507be0f785452342161c1388a0514c223d45298a4117d20fb451345458c1a285c2a28c2713522f245c089c2995b09049074bc983de23d40f783630c1a285c2a28c271496294c34b88ae8b0f183489081ef948232b437b81ef0b92161c35e8a348b0f289c8d08a610c16390a0f7c1ef0b0e32b2401c80303c507be65681ef1dbe270a0f7c3012342182c52081ef21ad18362bc860c900720a442b460d9ad21754513860d100626a48d08edf079a270c4ed860b069922762b5805d114118362bd91a10af21832401d1a11006151444e91a119e60fb487746d1826a2fd22a2cd710dde2f246cf86d11b5615146b98d709b574b0c5204d9f9b3e151451391a11f01367e6b891a107ae3c043054d71a34215146b8801d0c1935c62a291a10af618326b4d1a1100515165e485790a8a3a9a5e4c6fb1ad22f248d0836714c2182c02187e314a61dac59a4d699ad2))) (q (q (ReplayFast.packedGroup 6 0x4660a98a371e6e046450d8ddf0fda136451787f9146a168c4f28da306ef28d44798377146113666ef84d902a628dc79b82510232286c327870089b3054c51b81191436193c4e784d913f22d8433a8a2d0a7e1a2e3fc8a348ceb193c3f6811902a628dc79b84d91436091c5da44d984e228cc4e7835302a628dc33a8f370232286c6ef864f11e637c451a892d13ca08445168bbb133a1a343458dbb141616b423a84d89b77305c31d82811f7113662f08dbb009228b437f84d89be3054c6f4c7f9146d379643f89b69227339460b415382a628bc3278bcc82a7054c51a81191436377c3f6864f0b5a16bc489847501e626dc37286ed173a3bfc12d831d0786332a489c5ad0b5e11d407986e50dda3bfc1198957139d1e161b08b1d24863ada122cfdb136d054e08c8a1b1bbe1fb432788f319ae2ec43f287ad13ca28c46728c17141619ec6d889388233091451a866f146e19b406f8ddf0c9e1f843f28bcf07d2411448989b716be29ec6f28de7050a0a0451881190f0a15f40a94de79a92203e407839a9bcb19bc51b8ddf01be193c3f28bcf068e092c75349139bbe037c3378a370c9e1f947e58bce848b19bc51b864f1bca19bc51b80df1bbe193c48989cf048a0d1c2b28285215a1f82489c66f146e0f944894ddf8fe2377a6f2ccd713c9377e51b864f1a430f5c3f24c7984e228cc1a4821b06b20d7451a89b7133a0f0c18e820d045a08a4621921d010d2c1e4db80a913c91fb63b587ed160e28da62bd1c31e1d30d61eb8ba4964b1e2441c496f859620e21f9ca311bf628b21d6c28504fe0eb400884f11cee0fca461c4750db628ba11bc81910ad086e10d8237141621fe1388a3306ba21c63a6899c816b114c3a180b50d711d8e06083219a421b2211bc21b069209c45198237145a08b419080c106a60d744e7899d1fae13e450d89f91ee61bcc2ca8a2f088633048d68a30846f09c4519823704e228cc3b183491fae00323b1c353139d08de1ae899c843709c45198359136d08461388a3306a623cc3a1853f0ec61a5c003823705f23a5c5638c63164a084419783e3151a21fc4618e8b043641f4438858d094e115a461c3b7082621bc28987b690e31d0c1388a330f5e1dac3db8ac703f20dfc34b8871136e08347028a370f92407c4f288c3139e0d4c199832f0826086c4b7893b8af230d2461c35f0f0e381c5fe48718e86084c35a47638a7e381449d454987c621ea29fc27114661d0c479893113ca28bc29f87b10a92376c5ed851510e115261388a3306a61f241bf82f91b9639541eb8413146e2e44518878f0ec6404229fc27114660d4c3a188c30a7e1edc62b81f31b960f5c2098e8b182e152262bc8c30ef624ea3b1c763050a2ff679b8806927728dc3a187c90d522f6c438850920fa145434b869901c21ebc51888c3127614dc5fe487191e609c4519874314f61f3c1da835317b606544388e5f10de218c4ba8ac7047a0cbc20983e3125f1ec449787b690e31d0c3dc8bdb0f9e1ad40ca8870918709c451988f312620d4c193874318ae0edc1da8c79118634e45e78dcb1bbe1ee443886b49bbf0d4c19783f71bbb3a944194dcb86fe0be41974c798e862d6c77d8cc70d321dcc28c8809106e224463c871b03ee09da461cbdb06a6315c1da83b707661d0c46187b905f21ad483e897491871d0c72f878d0652230c1f18869065e308e1bf823c90e30a7c3a188f30f7207e417d8bdb0d6625e4133d07d1845031e174820d11e621c405380c701862f944ce89f904ce1a5c1528a2c84cf012417388f30db21b5c119848525ba099c37f8365145a273c0ae8921129a018c8e687ae90e3468c3f986d90dae07d448f880d1d463ae20b2c32714163c3406583651ef2314c50d8a2f0eea1fcc36c91db02c915961ca839b078e358a0d8c80f072902a61ba8189146a02a48228a370ff228aa0b2c1f51a0d02a61cf827114660d6420f82f1061e062c20e8a8716ee23cc1c18bc103ee06c405482bd10e20594426884f10ba206441482190aca1dc47434dc78f6a1ec4150851710dd36f6351881091a718742c8851b11a5345e22686af00661eea05ac74311e602d43e784531a8a2d9414f913706161a744ba400d8e86286c72e89e51a2e013c479800d10121f3c3e683b3136e163472c898b146e34e462587ad105d36ee1388a331a2e1d0c02788f31b5711240078d4386a620ac494885f12463a4268bc61f1cc23a2a224cd3f08912f261388a3306a616341168321063a03041ce821b0b25262e00487dd07fe0d7c703833f18a60d0479b8233116603cc3fa8be50ed627e404992910df5168e0048271146623cc49889cf00121f740c48e5d203e26dc39786fb045a1b2448884430182168c2ca8a0a917f00241388a3311e6048c505822d0e9a26748668bc90fce27e2459ca55001228ba37dca2d00122932363c1c30b5d0dce2ca913701a90b863d6867b0375095615284a5143209542c089dd135628a407e89c501a201fc52f8f330d9a18ac37d912d041e16c40e18833111622cc2444255938a0a9450c89ab01a201fc52f89dd1e66243c36684a5146e095451480fd225a392c37d820f0b622ac443d888b0912001400388be84ab1bc41778d7d092e1ba411982e1066603cc5218f491655052e3f7814a83af3bdc4ec89cb135a264c68b89c682971bc40eb8009054a) (ReplayFast.packedGroup 6 0x1dac3c78a2f08fe2f9476286dc84cf021c6f440e1810e28dc07089e50b461a2a070c291145a021c51b811911e61fe451a874317b608443e789cf076a1e1c07082668523282c1388a33010e28dc3fc8291145e0b0c4e7859d146a22fc1bb42c3852228bc5058087146e00d44fc87f9146a168c4f281190af21e1c50d876b06ee11fc36e8c17046646e2148ca0b006a07962bc86f3190905ee7738469173503961388a3306b23792043c035010e28b407289cf1416060c5178ae907d205ea0c1c6f3196d05ee1388a331a7200d44fc80e514161674061c7750f5a11fc59986dd0d46341a043c0c3010e381451740c38306279404386a903ca03944e78a0b182e0a1c12780c3073a352409ccf7f19a9030e0c189e5010e1aa40f28a0b182e0a1c10d80e5139e23cc3e887cf02721cbc1eb8ec91bce0d1a043c18313ca00d41388a330d5203944e78a0b146a021c4db83591a8e030c7c5817b145e06dc51890ad07e61cc440587e121121a6438a8d3905e622320dbc759182e32dc77582871efe4634266417b806a27e450586970eea2ccc17240c3810e26dc0c189e5141628d46f180e5139e030c106817b101606dc518417b8306279451a8a0b1bc6021c4db80c3041a1f6c07289cf0d5e05ec0dbccad182d05ee51890ad1e3a2e92061ca0b0fb61cbc1388a3306b200d44fc8d470d5223cc70c88e50d6a1ae41d887b90d321a742288827062228c440892290186028c4ce4087830627945058a351bc603944e786a910ea0f0c1af8f0b02f608343ac8086830700d44fc8a0b11e602a44db887f030606dc1d082c305222164404845100c6307435942c398960b92148c3df1642371441741b787be2c8466b8bf7083e10740db8925058620bc54e886b10da0b9c4048b7b1e0a0a447b686b485cf1144405901f0f561ea479386230a3e11dc2764183815226dc505887f07be0e8c20f81e110e103961388a33141623cc1a983e505ce28b41088a351bc62e9451880e5136e0fe4540922910ea474c1ce89e50a12107c20e8c5105ee2c841fb818312990fe61388a3306a60b9c5168327006a27e450588f3030215e450d83f913ca332c17b8d0d0b56040c3dd8f270d3625521fcc2e7145a084451a8a0b01ca26dc07485791436378c03591d30e5e00d40518eb7133a083460687b90d6903961388a3307ca0d4c1738a2d174a28c45058211146a378c193803511e602a46a38b8913ca0fe4914893b014701ac2eb80e5014513665c482ef083e0c3c0ae8127014e078c225885287f32e24177839d1f16107c187815d0a12049c0c5897685cf09c451983e506a6282c47982e7136e02a417789e513022e9451a8de314621d4c6bd839d1f160c342348aa685cf09c451983e5141623cc26c893113ca0b9c1ce87e30ed642b429f8e3301d20fe229fcd73141513665058cdd14690fe66018c1685cf09c451983e506a623cc3e8813982723c143e74139810236a44544035941600d45178139139e091451b87f909b228d2172c2710b3a28ca122cbcf15d104e601a8a2f14160c9c1728a2d0d2e04e417382450c721fe451b923b145a28c43988a37052a1db44f28875136e0fcc2bc87e101260b041798a1b0cba341a122c24514690b9e5168a2f064e04641738a350e8638144528a371286168c4f287870ed6192404981af06fe341a173c5d3145e28b409c82e71eb61fe460b8a370fb648ec4f288751f160f1c1438eeb08c62a5c2ac85a7231a1e940758de71ff10b9e036806905ce28d46f1922923a60f1458342e78232381451b85a313ca1e1c1ff827f0ed61e546f381c99b72024a09cca2d027207243ad82b7055628d470282e6839304e451685d30232072451a87691c0a18dc51b85a313ca1e1c1ff86490e42071c1cd41c99eb61cbc2e987591502305c0e485a708863a5a0e4c79d034e03a47228b068273174c08c8761081a18e41fc87650c6e118c2d38c17048207240f5836502720d0a1fcc2b705561fe451b83f90823411457443f9872a0f5c57442e7946e168c70a89e485cb0a9450542458d5223cc51882591df62e4483e8c2483cb28b40078a2d11e628c44a98259172230bc663403583ca282c1528a2d048a0b9437c8249006a27940548ce7136d00d612486f90ba6046401a8f8b0c6e118c2b981c918d23f5201ac6f909ae18e417380350fb50b9e12486f9199900d612486f90ba60a9408c8d4905a20aac46792dd05ce18dc3b2806f02f215f4143803485cf07248c5920312e50b963ee857e848b046451b87f9146a168c4f2878707fe1e3c51886690489079637c8a0b03ca0b941528a2d139e1b3429f8a351bc60f5c2e981190ff228dc2058ba514621f6c00f8f8b0822072c31b42e5854a28b44e786cd0a7e28d41eb82e50fba2e942058a3115321d646628c1685cb1b341528a2d0a7e37a451a41e5941609c451989cf06a60a9451685790d9a14fc51a87f9146e2f3c0f280f320321a245c489e5163a26da0f2c271146607945e782a5145a273c1a98ba514621b3429f8a351bc615cc2b8856302321a4c346841d05ce0fe41728c1687f307640ab8c5113ca3e2c1fc468d873a1f6c39787af0ed619d65378c1683cb09c451989cf06a6174c08c8675146a378c34a81db0ff228dc5e78ba5083e28c41ce922903ca05e233ac9cf09b30a941088a2c82a7286c479897f05c1)) (q (ReplayFast.packedGroup 6 0x28b42298ef9006a2dbc518800d0b521fe451b80e310ea1f6c4f29045073a335c5fb82d3037a1dac072cd75070d038e3fc8a37006a09c45198b6f14621cbc54087590fae34f46a2820d018234e47de8fb71d6e0d5203dc035001a00dc2c6822d17f61bcc80587f90d8a49bc7a88531012a1b946238a37215a3edc05b922a801b03944db800d146a059c51687f9146e038c284800b00f600d45d281531461059e07289b7001a28d407185090016016c01a8a1b0e8a11542c885950c22145406087af0e761acc35c8d3f14621ee434e820d042e48a4785832510b23ef44e78349129e2482071c0e5136e003451a8271146600d40718a2d046e059c1ae899d04ce0c8434c8a310eb2002c90e432184e228cc0068a3501ca26dc071816706a6273c11b872f145a1ad4148c20d0fae3c2a0b3c2370e5e00d40718a2d001a03944db807b11e6399414881670d6a08345bd8941171a164a0b3c0351436038c11b872f089201ec7328a2d001a28d447987b90d3a1a6c3fc8a371a72312c414883310f625344278857102225a421181e3018a03dc0b380b285cf1ad45b28b7b11390a461388a33006a286c07182370e5e112403d8e65145a03944db88f306be0dac4e7899d1542350c3dc8b7b07b108de11b829085cb20cc17f881085230a4401a8a1b0c22164c060800d146a03944db8c43079218f413382291e1642dc4e7894f0d122792148c035143601ec732800d146a03944db88f30ff221d451b89e51cd637146258cee846f09c451980351436038c516800d146a03944db807b06ba267463c89e504ce1fe411b8a3713f239ac6e28c4b08a61332133c6111886164c1e480c119f908de1388a3306ba267407289b7194e01241a989cf18f227941a4800d146a01ec3fc8a37174a2fdc518876b0eea48a454b8a2f05a22d62071c00d146a03944db8271146600d411b835306ba273c4ce8911045a03040718b09064108de07289b7001a28d43fc8a3700f600d450d88f31cd62e947328a311896253420e839d02a735ec3088c430b22110c69640e5801a28d403d8271146600d450d88f306b239940728237145a054c31e875d0ff21f6c51b839d1cd6107c20e894d0cba06ce0d985ae846f03941388a3306b200d403d8e65001a23cc6a389411c1a07ea072c0e5139e09c45198359006a01ec73288f30a12399c0a98a2d0e8a11543d7859117023a5c2ca876b145e032c59c86f50df227e20a9c0a913ca003451a8f8b01ca273c03d87f9146e2e945188d7b0ea618fc6218c5704fe153c27d8d4881cb09c45198359006a01ec50d8e65001a28d45c48ea3069a03947338153170a21443fc8a371cd620bc174877d0f69054e1388a33015227940068a3501ca14247c5803514360d6403d82ef150e2e240818ea31cca4a9c0a98a371cd62e9443d8a31046e35ec3a98ba1188508de4798a2d0e8a112a0a9c00d0d15039601a82711466286c1ac807b05de2a1c1a68ea31cca003451a88f310de214c0f18423129a39ac6f4400d80f600d42c688f30436399479580e5139e00344db8b8911a60d6c7f78237170900361388a33006a23cc50d80e5139e0034516807b17920dac4a789670b6208cc23a81231fd628ba072c0e500f6086c01a8a1b1e5628dc6258d3902a50396072807b043600d47958e650b1a046447985a313ca1e1c32481af04ce26dc469835b12ee3fba133c5a313ca262c50d40e5806a286c03d858d14622e948aa8c89146e26dc4c5853880f700d40728a3500f628b4006c00d0422273a03dc6a904e200d450d8291058603944008a350b1a04642d1826713ca01ec1f082e9059e0b2c4e787b522b21ec43c38e671462027c3c78591145e468c36e8beb08b231f42b542c3837e1b1a133c26701ca28d413888010b461f7401a8a1b05221634479809f0c3a112443d882f12ca21e44288bbb0c3e25342c483b507dd099e0728a35180a039451a80350b22110c5af8c19136d039601a83d70b1a1fe451b8bcf208a0b0c4db80e50c2218fc62186910d1e164c71380c11e1a358c93940e5858626dc3fc8a37208a0fa41f38bcf07ca1f2401a829111e60b941ce87d7078a3e2c1e3850905ce28b40728d4702ca250413342e794360fe437982e6899b164489b887b10da18921fcca2f018627e41f9c46506ef1bfc36142e78d0e092403342e58ff228dc1f4803514361f6c39780e51af62c2485681810f5a2572072c2c3136e1fe451b83e907ce2f3c01a8a1b05220f5c4798a2d1a8e1124072887b1cc2104c4378e670f6d0b0e3fc8a37208a0fa41f38bcf006a0f5c1e182c30fb60b947ed8a2e8337066c75b42e58e5e00d450d877508921ebc417895d1cce226c0c0856b16122c42161c6111886164c0608c668523086c51a87f9146e31e482242678b26350456f883082cb44dc06986b11311039601a8a1b1a8e163447984491c3220bc419821302ca021a070d2170b29031e2c789091281021e2c989090b2a146422688091112204201ac267146a03844db8a0b01ca45545188291139e08441778087146e04642bc8a1b006a28bc8088c1707ae07cc796403584e228cc01a89f901c226dc1338a350766282c0728291139e0bbc0ae8bd511fa021c5b0881f12ca159c3bb87b50536031a148c267146a03844db8a0b006a27e48aa8a31015227940438a37023215e43c383ff1436) (ReplayFast.packedGroup 6 0x3bc0a387c901da04dc32288f50fee14e40f787bf005e0b5471e8fdd0096043491487db00d210cc030410d878a2a24030402f828e1f2409b88f5065a1fdc29c81ef0f7e043419e802f17e22ab462d80bc805f051c0868cf3067a00bc3e481370c8a23d419687f70a7207bc3df80ed01de0d9c006853f07ae1e2c64d839705da01847c58a990996133c0a0922316ae13d401e453f80fe0da67218a1c867b051c3e4813711ea1fdc29f807e82831f6c1e28f8b151201842b684f10996488a086c1470f9204dc47a87f7065a14e40f787bf00fe03b407783670bd214fc0a08fcf04820cf464d82ed00c22ab408641ef828e1f2409b88f50fee0cb403f800d255a0da40f7453f86ce0d041eb906886d303b41b44193826e28320a3c1470086004c077836703261fec60a83cd0dee45dc44287c08327010c0098a0c828f010c00980ef141a38b402180130bbe064c0a389b283271bf47168367110a177c0c9804b22ed14e603f87c9026e14e416a8ceb1b9914e63e4813706ce01fc51d8a3d18be33ac71e92208a33008c012831489f71ef43fb84cd0f9204dc2f888f50af233ac69187e081d703ac60b44f382da27ba266c07f14bd124e27284e116d111668bd872b0e5223542ac8d48882b0d6472d44118ee64a821fccc8b123d042e1d880cd1eee042a055c1151d4e313c7f68bac80e702ac03943f580163d4c5be400396420bdc1fa800311b90fbe34d848c870f3c2477f435b91da0cd408a867f09250d5624684ac8177160c05d432186c20ffc7a98b371ac60d02138c82712f220fc1b94267915e44642268948846f039c65c421b854234cc49f88b883cf3aac2d841dd85ea20420bfcb471965053e36c86dd0d42121a08cc8291161044e3a0829f0f9d031e75382871d9102a60798c4e813f190c0bf407b98ba423c0e88035833a005a006ca2b001a027c01a8a9b013e1a2c0068035013e09c4519807b136e02a44f281191d4e273c177835922aa2d3c518820d202231bc907403584e228cc03d89b70152279404f800d06b2046406389cf03ba26742e587f9146a45545ea8b4f1462030410680350fea192408981e7029e483c7534035806a01ec4db80c7139e09c45198359013e1fe451a8bd501962d3c1778a2f07ae3cac3f987ba83bb01ec4db89cf05de09c4519809f006a304c34540c7813e00d403d89b7001a16343fc8a3509fe0d6c4ce409f84e228cc01a807b136e0d6405489e5001a163408c8a370436273c11b809f145e1dd41aa832104ce076c4ce8f0d238d027e0ee8237013e086c4e78271146600d403d89b706b2003408c88f31656125c08a8ea7133a2d9c5c08bab0a32031c3788a2c86ab077400682370b8e28dc04f821b139e00d403d89b70152279408c88f30eea0c844ce8b671702184428c86951282158c14e42678b8e099a190c5c7022a099e75389450b82463423a8ad1068d077600682370b8e09c4519807b136e086c4e78a37006a0d642d481191a661ee469c826703ba078454e899d07ae04541a38b2b0b8208cc461426784e228cc01a807b136e0d6451b8d331a721ee41d88237001a16a420f83e9006e28bc5928bcc846f027c03d89b7006a09c451988f313f2091411b409f84e228cc01a807b136e0d642c68b5f013e29ea122c35900ae0ec469980d3062a0bcc17a859508a6111444192b0846f00d41388a3313f201ec4db821b139e003451b83590b1a23cc1698a2d048a0c841a380f3022a267478681310a66077c517834d04ce08da1a6c7750f720bcc17a8d39131a1b5a190c07b136e0914006821b139e28dc05489e507ae0ff41fd8ba512e628c45748cb3145d0b4e1ac8d4701c5099e1388a33006a01ec4db8359001a16340798115133a3c3420a8b5c848b086c4e784c7001908de51a89f904e228cc03d89b70152279410d89cf001a28dc01a835911e62e945438a3101c628b43a98ea7050e3b24120918d0aca0d1a10dca3704e228cc01a807b136e0d64479832709e60bbc1f28a871a66086c1228a2e843700d403d89b7001a1634479803713f2038c8248a2c81c7114c5c085950b22032c37a8940816f3a9c12782871966352203dc00d006a163405b822d00f60d7c27f8e9480f701ec51780e30ff2091451b40b781c601ec5178a2d016e1fe42088a36816f01ec517869701c60c041388a33006a16341e182111d6e02dc785831d0182273c532836b0c6a267492180b5163a0f5c247821b158e250c6e58b1b10f5086e397873110ea28c413f8c428423083411486b518861cbc43a40e380f628bc08c8a3501c628b4108901f1c0a273c4f28a3706be1e1c4c1876b2409038e01a8a35045a038c4fc86ff24a239744f28a69088611946e490b681c708b401a8a3504361634071872f013e1b24221859922ae1f42071ca3500f628bc72e815304ce08dc0714267806a28d410d826700f628bc0a9867b045a23cc3d8894d0f9e0e74785831d0646273c1b580c1016a2672133c61f076e1f4a11bc9e5001a1dac3b68a310eaa059e4538ea681c700d451a821b1cba279403d8a2f17a219ec11688f3216e3ba4060835f06d6273c4ce897f016a253407141538ace1ddc3d740e3806a28d433d88f3125d02d60ef80f9026101ee00680350b1a00dc4fc807b146a02d45168bfb063214c42c1846a816b02d401a407b806a003401b89f900f6)))) (q (q (ReplayFast.packedGroup 6 0x2400690cf0c2a1ccc83f41d58026201a0e8c3ff03aa0d1c1198a5903a209445488a5283a30ffc0e8810c865b006405f41d583a203cc3c3864f0b7604542d78a2683a307441ff81d5065a0d2c6a782dd07350d2e0048d6300d206746238e14865b1dac1ff8347046630843cc92d314a507560e883ff001200d410481d5068d00d61ca8035073507560e88fc514a61dac52c827303a90b561e081ab204e005c59b41d580120ffc17689830d3e03cc0f9890b001a0d7c1b289c313521c741be80cd1a160bd424941d187fe0024046808b03a207540e68de702361e1c605839700be006c176913d1512403c3798fdb04d6127c5db84bb0d9507461ff834705aa1e1c7f481d108350b561ff8347227a1b8c78a424b82220dc211fc635179507263b581c883271ca41d6872682db0ffc6d1810d80262ff43fa40ed80262ff4808409b8b22164c067897880ff0924814407186b23cd2021c013147d00be0098800803b00240064013803a01c4009807f008616e4017926102d9004e3fb801d002601c2021c0ed024a0db4017801d00e215e445a40138086004c04d4071803a064c51d823f0496043450e801300e228347dd8b6113f5092e0c9802f02da01fc00e9260847f007450e80ed024a00bc86941a581e62c0a0c9c01d143a00bc076812511ea434a076c01d005e05b44cf80ed19e6069450e81930dee1fdc03f83df1c861af400641ed84662ad20c9c01d01da00bc0c9816c834b03b400e899f005e05b47a081938fee498403f4137831a108c590809d100503b600e899f008600740098a0d12be28e4017901f02d9026e2bc8a0c803b04dc00987c90ff601fc017816d0f7a03b41ef8193136600742d28edf0b92177c5fb87e50ed62f7c04d8ca2803b04dc00987fb00fe007400683c5026e004c3e487fb252e30520c9c137005e05b43fd859a81db03b42bd802f02da1fec03f800d01e30f7c72140ef9c860c6a076c02f02da1fec49b807e80f7092c06f405f840e4572017c32d00f6064c35480ef00be00bc3fe81ec805f03b450e81a501de00bc07680f1008601c48a585d90e9a29ca0e5c71304ed06960c986a900be08fc81c40f18f7a03c40e5419381de1ef40c984cd239e1ef40c984cd0ff603b450e87bd032613343fd81a51472017c15289fb08fe2f4c51e41a58f7a064c266807b0026043203dc7bd032601ea078c0ef005e2a141f2906881db15e407880ef01da06943fd81370f9230520d2ca0d01db03c40178a8500be03bc61690bb0026010c09b80ec81e315e4077802f05aa0694021801301e226ca18dc57b001903be07786f706363b7c2ec85c519090c6e0778579005e0c6c3fd807f00be0dbc1a58c0686c71b941e08e28869715ec077431b86960c6c021805f12a6452a1a5c0ef0dee2b8218dc0ef00be0c6c3fe857906de1fdc1c940ef81de0cb60098043047f1fdc03f8193805e2a1402f836f165903be0778192821b1fdc02140ef941a00bc542832d001a0f3402f8a1322aa3b7c4d9407b821a133202fc05f00f60d8c077813700261fec03f832d001a00bc54283e5079a36841a4823f165236944d98b1f05de1544504423f80be01ec1b180ef0dde0d2c1f6858315861b3c11f434b805e2a1402f832d001a01ec3fd807f07ca04dc009834a879b1fec03f83e5026e004c1e2c5c9069503be1b1850500f604dc009805f253203ba1b1c07b026e004c3fe87fb00be30540178a8500f61fec03f81370026017c1f2836313663b1c1198f470ed61f8a1b1c07b026e004c02f802f150a1fec03f83e5065a00341b685b90697390c50441cf885200ca03dc07b0086004c02f8a0c81db03b44dc41cb8fee13320e3c721196101ee03d805f0fee0cb40178ea700fe00345428e8d14390506081891c80f7017c196802f00360a1c03d8a9915023174722816b0fee0504368407b80be0cb45f8828701da00bc54290fd1dd6229c7648deb0a421fdc03f89b90ba20bbc1f2834b0b9a154466d8c411c79017e01781cf0ed615e42bd805f0fee301c03f405f8396305c62e8043073a3e6c02181cb182e423c0ab857b001a017c2bc80711dd61374300405f8396305c847857b18ba067400b81c700be01ec2ea87fd0d2a0d8c773852d0a423baa1b1d08f18ba06741b143c18abe154c34a439380fe33ac3f041cf9226072e60b81cb072615ec2be90a500d63c3c0e7802f02822fd409a87f7099d072e1eb857b182e0a1c722857900be0f0487e8eeb114e418c76485210ed63f94008905f039601fc1e28ceb0fd50f0660b8e45153215e41e083d721ee0f3426584cf8ab64aea265c04300e21f9403f43cd982e391454c83c121ee352c65a857b00be006c01787fb026a140431083c525760a942ba405f850e017c29243c187ae00bc60b8e45078242743b5814108061f8c03f43c58baa1a520a0c6491b7d00be017857b02810d9e034819d25c105060a08367005e0efc60b41ab83560f521b1d0f706c50cf62bc811e85db08244078c72846328f451d8a1d0d3e36620a0c02f0282010c27d800c83df49346e641419b6600bc2ea83cd005e1754716802f02821f240068a4500fe15e476082308283050403f86a9005e17543e48e05079a204c7fa92bd1b9a305c0a3c21f195905062bc802e81e303c4506410d8ff62832077c0f11365018621f86e1017a0d1a017c32d06ce) (q (ReplayFast.packedGroup 6 0x21bc44c82ad0f1a21ec6ed86551c3616bc6c481b91b190ab64dc82bb00ee3cdc4948787135902be03988108113408404489bb13861d0c4de923511b600745ed86b50c2a186430d89b30d661f3c1da8809055a111c22b88830f7602bc5f28e8888af02244dd89c30e8648d435a81f90f750ab6413888108ae001c2cc41f1892618020b6c69f0f022b9209fc9c30c2a18ca044c9bd11b6022481089c30a9626bc0b689bf027e3cfc34f92c70e2e26b43e683b7076a145441587150822318c0f8416d8a9626bc81089c301120d9c4de88db003a05b44d682ad1366048c30a8ead136a1f341ce872f07ab3a9c0638e7b18b90ab61b3801d0b3a236c8d18985055905b62a589af2042270c04488db003a0ffc0b687950c920a6c2fa89b30afa305c62e8caf196a0f54719850121b117d61ff8705003a1854756897f0cf60e744048b3718ba22440ab81730bfa17fc2138d8a8a9740844e1801d074a152c75689b28a970d9c2ce88db2042270c00e83a5258e2c3c30d8619137a0eac415887301120a944d88b6108fe2ccc2fa8fd30f7243e2156c2a5136102264dc87f91386188432789bd0ef21ddc3b588db003a02244da865510f60ab44d787870a4a152c3e687cf0c32186c1da886e8a971ea43a5874910de0edc2a587d0855b39741d58b0f0a3a0ab2044c9c30c42193c73f89bd0ef21ddc3b589b906ce1fd41eb863702da0e044d790b50112357c72e46378ed6193c3fa83d71386236c00e85250af226cc30a80150f9a21ec3d491c88c5f185442246218c4239fc4dc801d0c5e1cbc0208d3b0c670a944d9462f854a26cc00e83770886164430a862d8ff2270a310ce7f0ed626f44d8862d0c421c9c394857921463474753462d936239fc4de801d0e5e01045b089b50af23b2a310cb611369183e35089848a2f1ec428b87b485bf25ec16f88ec8bb307a42ec869480ab015c02a46098f722ee20e2c1df038917c60368f748327229c0c940018e6600022f7c7991875153e034854e802f17c400b40198be20062283c5f117e114062f8850082e317c4283400d82e200320bbc177001917b6304800c8bd319ac00645df8cce00322edc66500191766317800c8bab18b400644fd89fa0032277c4ef001913de27b800c8ba32a3c00645818b0200321cdc01d07351736012873e83571ee40d545c980462b2a2e2c6151b6d015602a8a748b7f00946e3444b9d9e112a122c6151bfd014e0298244838b19540e245bb86b2351a2dcd1cb06790d4691b832c8643400c1d6400980120c8205ac351016915862df85608b6f008c6ab45a5885221f2096c12d1555168e1a88f628b37009c4bc4599804a25d22b2c02712a10fd61b083f4829715940a5458f8af232122c4c6f917dd15fe0128af08af7022c845456d8bb618ea2b2c6f90dd5157e2e986368ab72bec1f645598eae49720bec17d182d154e913833c8aa33e8c1e2453fa252133229ccfb3078912d621b84b481cb0124072426d8c1e0032072c6f901c906962928349034a16ba072c24916b209b475e8c5281130224292835d132214fc27f89b50a72489c004800d1e6e1e1c3fa83d70aa242d44d789b116c21f4472e85f50e5e03922a8c9af1e5e407c4d982a513750226044853f06ba26442928349234d02263b5852506ba264429f84ff136a44a43f18bf71c820f5c4d7800d22fe35b427e92bd01123bac547453f8a72489c292853f138a00d485a92ce8a7f26fc79f80008a73270c1ac839283af2f3452940138026075a292c0131e61148600985ee8a0b004c31944fb802629da26ac0131b2d02460098090899f004c78f44cb80264762260c013218512fe0099168897b004c84b449f802641b220dc013227d0fb60098906879b004c40243c58026295a1d6c01313b10e6e00987fe8727004c52e43918026280a1b8c01314490dbe00985ec86db004c50a4367802627021a5c013134d0cf60098a50865b004c524432b804e164447540b18bf217fc0de80b085db39ec3fa42d593ce2f844dc428b9c7e1fc463f425194a6276c25f8a4a83571a6c34e896c833f004c7da832b13b1055652c8a4b142e309c405403587fe002401a808b02aa0d1c8a082d9072a0b541cd4155806a002404783ff04a2379a01ac00907fe0a2c0d58009006a2cdc0aa8d62806b0ffc3c583650b761e1c3b58009006a09cc09f839d2072067a0d8c01314ba295c5c88a48833f1f3c52c8ce10e29055600983ff0f160d942dd878700120bb401a8207039a05548c5819f20de16dc1e088068357353c0d581b085170ffc0048347049209046a788cd017e0d9c00c41c99496072452942098ae6135209fc3ff027e0d1c1048c731c2a2cdc16c8c9700be1b2421d80be84130ffc09f83470516082416c83911a9d0b560ce832c85170ffc1cd819d027e0d1c004824904822334196413f87fe002409f880f072904fe00483ff027e06ac128c2dd05b2260c3c383650b75074621d86c88357353c14580691ac504fe1ff8009006a0a0409f4035a03a00d209fc00907fe0bb44c1835f027d050e59b9243180504fe0ea8f370f0e09ec00483ff05da260c0d58111027e050c16a8010835709cc0ea8f3705a21e1c103827b03a206ac89e833d04a106ae00483ff05da006c7e287991fbe3fac3798cf7093e09ac0d584bd0982338a128c76b00120944879911084a3) (ReplayFast.packedGroup 6 0xd744cb42bf88c60afa2bdc3490af61e6e2bc8c170e9a191e12086468e7b15e41b8457b8e9a067a06cc1171bf5027e52686990f761c143cd8301022e0bbc4ee82f5149a1a6406c8c170482293439e869906361c1426681f30af21674487857b041609cc04f838d0f160d1c1b280f31356047c066808d0b62124c23a871d0f463c4c850479b987e29ec530409f8d320c6c3828c1703e613342ce890f013e1f6c39787150e361dac2728811214210445d68ab115051e5e2e98639182e296c0958a4d03b61f6c3978e970d72295410682430df2082c39086e683b713341808c17073a076c06085a708c63e2c4f9811716ee1eec106869714aa090c37c820b0dd20b4496a41db86020c3c18a811705de083465689dc82570c0452d853f0ea604ac50385d308ce1682095ca5b02fa35ec1ce8753060214fc2668c170b3a1e5c25684af0b5a16c42b1864f01e604ac20f83d7044230cc77f8f9718d504ae0ed812b202a1a523cbc47508fe403c52a47818d2e1ddc57247698e0a1dc48548e870f5e29343978bec8cdb281c2d490a914b60dd433682c30ed21dc42718651200119b652d82bb08220f84397866d13b91da62668cc106b2243c419887b10f2219417789151a321d5e4068103047a0cca3a0c24f0c8d1cfe1ce8f8b083a107c284871383c2253206bc07301ad15261f0854888c328f44058a38845703a418c86f317f611a4230806f010a090c11547019f12021237ec2850f2e1ca2350cc630dfa1a8440846fd98c61b6436b823913191bde11086f58486483a377ceeb0ba10b5e3be82d68dd71c9c27b806e8dc71eb4626887a8dc31acc35c869d053e166236accb304863a9a368c105020613ea367c00d1c8a1742358c79b048d19a629685748a53127453644efa34604b2078c9db006a27c2034c04300d20e4c078836d0ff213342bc8bdf06e2390418d4457823e313a078c72f0086115c0348393078a14a41b880f10ff2133419e84ef0baa1f6c33484f31f160fcc66083908cd30cf43b68bf689df010c0348393078a14a41b880f10ff2133419e876d1c8103c639780430cd2115c03483930a5213bc07886719e2a1bcc84086c281e31fe437886610d8a119422e8671186617443fc84f3099a03c41b8467189963e2c3ed83970c42175431f8017017d13be35884cd17be14a4338845700d20e4c02186cf0ae20dc42778e410ba913be279872f0fb63e2c23292231c8213ba367c6b10d8f13345ef8bf68d6301a41e883928ce31cbc3348457011e14a424f866d807a1bcc33245298b1a115c03483930cd2010c1e2872f0ce21ac478a86930cda3a9c11086c92146263c29487f9207d1ac623a849d0ff20cf45d384cc8ce31ac4338407b868e170403d8ea68ce319c4021866900d20e4c3fc84cd17be115c3fc84cd0b1a2fdc2798ea705021b54008811b1dfd19c6021866900d20e4c3fc84cd078a115c1eb8f650ce237f4545833c8d7b08b41af909e8d63115c39786938dfe30cc753467188ea1fe42668ba70f3e0cf2140cea7050200fa2dac6710b6a1a52348c3611f611a3e76c89488cd71a94335468d8baa21d2345c8750cff1844621863d045e2aa485b466b8d4e16da334c043078a01a41c987f90ccf13342608ba4807b1bcc619879f04923c543618799086e2b0419a803d068d19961248af483970b1c0e5463b8a1218ec697464599ba0f0c18f831d248618b2321cc1704423e5a31dc2731f160e5231bc7370e6a2022319c6df010918b61cc920300bd1886045805f075118361e18b1d248617d61af831e8a2b0e0c1c5867d02be21ea141c515207107260e482830ff2152c772458f818a166a2a5c08b011e1e5c6c14283a0720e0433781d48393044c2a581c91c7e007414187871d9a15e43a18f2f141d0a0e2a582832071152e397827d0a2b1fe4772427d84fa0a0e32487ef02362c1213ece3f0fea1e1c19a8ec91d4e1c9c482827d09e201bc85f91d2839338fc0308113207207243ca87870af240e43978ec91d4e09f41038c0112f60d7c74a41c99c7e0cd400887f5023607220a5ca230e66289a030c06105061fe451e828302960cd43cc87f90e621e7c51c4457878a1cc4196440594461cc450f428380c2044c3978319207107f632380bd0685064e30a87cb214d052e7ed811280d31ccc1e240618e5e044c3c7872900d23c5c2028d870506018209fc5ad144d01a6397878f027e01441ff8193163a0752028c78f0e52161400e81d50ac21104034833503fa140402890f480d31e3c39485850aae3f342788f7f1e9a474c60b8069177d04fe397878f0e5216143fc8ff11e6e03b400887870aaa3dfc7a689050dda0aa419c831c8227022446d801d022626ec3799021138604fc4d8814b0f1e0ab43cf900507ae14944d6823304863cac19782f9182e26cc30a860d1c05052e08989bb204204fc4e180890de6007486286150b1e26ca09fc9c301121bcc00e814b027e4314156d0b301d9044e15689b90112044c1a485250492260c4d787f91cba270a089c9b9003a1fe44e18bdb0c2a26cc2bc811313690ab64dc87430c59044e00e86a91372236c15689bf248a202c5f98dfb089210440fc8101042e044c316410190b221744178ab10b5e38ac08042ad803a26e404486cd11b61f74382878f0ff2270c5ed8db1203e1d0c02686190c3626bc22488c100ba))) (q (q (ReplayFast.packedGroup 6 0x4ae00580a900cd035e06b89b481530c6c60b859d01ae0da47218653005a0f5c05481ee81af271401489be819b07ac11b40678ff215e403383ad06e21334746831a80cf019c06685d70016149431c80d7138a04ac526838f0e0a062e0ed87972452110c682412b8bae119c2b68b090b41035e3f583d118d6118a033c06709821f02033c579019a175c00585250c72019c38280d71af60e740c58ef708c2271418780c10e72110c09544638636390c2ce418b8ea635ec00585251f160c6c60b859d08d2229c3b585a1138a26b43298f5881af019c0668125001614942c68461138a2774177846318d627cc5c4839f16fe0c3c0c58b851ed6035a231c5d70c72028c9148a81073a0c3c06085a7182e36b477544618016149403380cd024a0f446358ccb0fc60c6c7218659139a000c4f143d187a20c6a1f5cabb2079019e00584610fd627144878a5b13ba28a41778ea300ce31ac18d89f30f7634645c4802b073e1a9c08183ea80cf28a4854831b0cda3b1c11986f300cd118600587eb071f27141b4c09f14b50afe32788c6819b002c06683ad099a1cf41b382ef181a0d2a066c579019a0a941b48705019a174c00585250c720e3c4e282bf01d703ac2d384430f2d0e3e005831b06d2149431c83d11dee31ac1c7922b15de08dc72189b5139a278c2dd8f03073e2e0c26c43d18b3a305c329924c81d736041e881a701d50f467228c1686d30334005831b054a0da2066c7d30af20f4418d800b0a4a18e401080cd1af60e7423089c51356281c4ee8a290c5637cc07e82ef00560ccc6fb85491d622032230c39d0ea6002c2308ef718d648ac721876b1b9e278a230c525004212a2066c00b0a4a00841e8831b08c2118c4e28a4d1356277451482bf0c5616ec725802b01fa0f847c5882f019a14244044463873a149401084a918d60e3c7218463136a273402d80590e8a1362254c39d1f162a64284846300563e4c28483750e0a39043298c4b0ed60b3c16b924d10d625f4737872688c708dc59081ea88c3002c1e88705063618e491487db03021cbc254846108c631aa254c525138a29344d58a0713ba28a431585bb219a392c01583e112520ca42b487ae88c7060423083d718ba305a230c8d7046e390c3f287e3136a273432c82d70b76484407a844a87a30c6c1e8857900161fbc4e28a29057e19b431543d18636002c2bc83698fde27145268a5b259227720e5c1cb1579002e3a6823f001503de07b897c83d710740f5841e846f266c72189aa83d7077c389402b94c6281c514847b0ca216b2005c02b078608dc3fc802b03d60c6c005850907960f0c2bd857918d600841b482bf93560afc4ee43698fc62c84721876b0efa278c4808a9705cb09cc28a42378af243520f5c02b078607ac2bc8369063507ae01581eb046d0afe4f98b97145107ae00586410796118c2b98c170636006c3eb853502e2155c04681eb0abd08de2bc802b19ba0f0c2bd831b035300843ff8a07135627cc51481c505c900ae0d4802a83fb1404396402b83fa00ac66e82370352039c15f87db0be21d9211bc2371c02305a11bc1a90af21f6c11b823f86be1e6a11bc2370ff200ac1e88cdd13a21184060872f185a2f6451c8a1d133e28ec3dd80b5155e0bec11f44618df2305c6cf824315a908de11b802b08c20f3431c85d319ba305c2d38fa908c62ea2230c57908c10ea613d8b2f0752005a230c3cd182e33743fd846118d618e4015831b182e07cc07484a507a215ec180860500de1f6c284859d0e5e12a44568ad700422b1c74b88a516f61482302c639182e0f44230831b0fb6088c635872f05563e945ec8d11121a28a44ee90a113e62b5c4b1446181d2188423045a5a31a313a230c57b07a218e443a8cdd0e5e00ac60b81f301d2129418084610eca142418d859d09521b3456b87bf0042296c526906b21421044563837d0a43040410b44a98b1a1efc83589ab13ba03f422485a50b61118613d8b2f0752005c18d402b835200aa1b4cc6b06d2290a015c02b03fb1fb460b402b805633743fc87db0e5e12a471881fd153611820feccdd0e5e118460b801b049e0d7c0fe44618a421182254c02b0fb633743fc83d10af61d342544521947a27ec51d8bd3094f129c38b44a98a4203042ce89fb13a2267c230860501fa12a2172ca5b149a41ac3988dfb22321124223841105c900ae2bc83cd00561f6c66e872f1006296c52686990fe1200e015831b19ba149c31087ff8ffe20065118dc113c51ffe721802921c91ff600d8e230032022c64b83a88fdf1efc380402b879a15e42bd87db0e5e33743f787eb13ba29344d5890f140e41ac52d8a2901fa11445f98689041a27cc75b80c1005604cc05a81e109561ebc3db877112991fbe07385d70fde169a3f5c70106361efe32988c68e03288c5e289cc8d8f293474b8a548a9728e474b8a3a87a3152c1e183d0857f039c15f43d187a213cc26683df0f7d152e36387eb008618e49148c1701d233fa13ec54b04f91b1e363863900851b1e3f580430e020f0c27987f90d8d1c0666e87008ff7087c78547018ff213345ef87010fef2fdc27947018a4e18863fc835f20ca3c2c10f831f0e0245c4310801906351fc65f18f0a8a4314843f7c43b1c8d1fb691480e91c011fae02187f90fa713043fc87c1899a1efe2bc80ef06e11ef61ae89a08f47) (ReplayFast.packedGroup 6 0x34805917081d70dd400587c901d609ec04b835918da0e3c150817d16020a343dc8d371a4a194c3d68545082a34cc437428d851a1eec01d8ac906123512150c09706b20a843dc869915de2804509805305a50e3e13d809718da23ec52389fd143e283c3018d9518961eb4162cd3900a60df40dd42a1851a00ec0188ac908a6009415090db0a3a0afe0b28940851b1ad410a8213039628045b28a1283972ec45d2876f0cbe070c0e5427b865a0f141c88b6f06d903ae1e1800b01d618442ea90db01ba1fbc0be8e6d018217d20beca1300522822075c3c300161f6c29380eb04f60d840be831f0ffa141c05c427b8a4e0f0c3ed81450be905f61b0831d0293087c2e84145a402490c71140eb87861f6c397800b0602019c07587b91a6e1a6452d8a0108e6284c4eb8d450aa20cc472f8e650dc62a840818cec81d7002c03383c30fb61cbc35986b501ba08343f7831d1d6e03ac15f852707861f6c0058149028a1a5429685750eca023c2e8827b11a9052690085d081d705241b74067948e29345e289d28017019c02180eb054a002a04fc5552019002e146809f02fa002c089801d00ce46148fa89e713f60e7c187830d039a0b6c1628a3b0af2375447b8a1d0f7626145f28ad70d46029c09688e8858b03ac1068d7708d21d4c36f8067013e0074005817d23ea044c8c286a90d9a161416285011efe305a146c17d0016019c882828d02fa019c4f3800b23ea03ac366809f022646143548b77041a0b1436f86c90af2167c5a88c170fb6082c6808fac851b002c04f811302fa019c4f391f501d61b348c286a90ebe2ddc10682c50af2305c120801b0416340414642c593ce0e7c87182c5236505f607582a5013e002c0898067230a03ac4fd81e514760e3c3a98c170b3a05f47cb88a70fb608343b5839d1ebd0e3e03380eb03ca28ec4fd8aaf147a2d142ce43698e5e2c2438a81811c4a20dc40441dd85e607720e6c15f24e903ae0e680ea85b70f6c6ec41cd80ce28e40e6800b05b6019c04f811313ce416c51d434393a228ec8718a1d15ae37544ac42db80ce28e404f82db0016019c0e683430f1e044c00e88f723ea279c1cf8e0d0f76092459c84150d3623e437c89fb0af211d46e88f270e5a24d48f843438af2002c0e6809f1dee1b3403391850226156c4f38a1d13a21eec45591b31c1a0e7c34d81031c6a33ea16dc0671472002c03381cd23ea37ec51e41ed820633ea0e6c06700860b6c60b809f00ce07340f68a38839b0ffc661908f0c920734120834683db027c0338c1705b616740f683430b62274451d8697225d0d0e0058c1705b6019c04f859d03da2bcc08981f313a228ec75186970c6a0fe20f6c00b0f1e330c6728abf07ae39ec2aa81ed0dd90b6e0338043182e15e404f800b00ce16748c28375022600743ee88f7147228f477282db1bf61124208899f05de392c4e8887904821cfc67b42db822628f46fd82ef13a20d941df426982320f8c0e092108233046433142378762018a0f7c7451731076e70683f8800b00142178926831700341cb411185962ffa075c0670085028e27a8726813f0f34033c7f90af2028c15280668117045c52a8d0b14b5019e03383710636133432981ef00ce0dc408884cc80cf002c18d80a300ce167404580eb0316271429f8a4d022e27cc1cf809f0f761e5c3578e168317194c0728e0881d7022c2ce800b182e0c6c051806703b608dc4e28a4d022e27cc6fd8b771cfa1e5a045c0a30ba618e4005808b01d6271429f8a4d06d2027c0c540eb8b3a305c18d80670c72194c92680ea81cb0d9407240eb8ca6174c6e6824f071e39042d3876b175a12e4373408b8b3a305c18d863900ce028c2e9800b03b6022c4e28369013e03aa045c653249a022c6e641db8692191a045c6f90cca022c1fd84568147028c26683710636194c0ed81ef99ae13ca0edc11106e1060e870833c82230c6c60b86531c8249345ef40cd9d820c6a051c0670146305c066818306ca09041108343067e082c088904f05b600420c1c0cd0bae028c0338c1706ca0904110833f1f2e097475e8baf0d7609a2066cc1703e6167418d80a300ce002c06681db138a243c29f8a071356045c4f9802b038a0e7c6f9830f03de1eea066c31b064e002c0c186430ea603320f7c42d101a21ec17483db23ed076e05186390ffe07bc3a98d7b0ed61c9c3948dd1055230043768e090fbe06a2085cbf70186278a066c0d72152437c6e681a91c82195c32c83d711de288c4cd8a211a722a4c34f8829108e18ec1be810b101102a60068b088147019c00580cd0636305c2ce80a3015208dc52681170f761a5c1b2824114aa1e2c1a181b78222142a054c31b01ae1ffc1b440a38b3a305c18d863901520a1c0ed80a307a23e2c54b8a07149a06dc3b590aa871f194c6e686311c8503360058067019a0c6c60b859d046e2714487853f140e29344d5811713e610540158e4b17060e7c5bb8f770f7624cc356891d101221ec2b482e90f6d08de0f78c8d0ca61dac23a8bad1c1107be720812ba0561f8a066c12b0016019c19383750636305c2ce828703b60e747c583c7152e14240db876b1c8203320edc28718ba35241eb81391c86281c5268b7314a90336579853f145229344d58a550056392c34b926d10f203320d4ce4315d22882095c00b02560c6c0d487ff0a7d)) (q (ReplayFast.packedGroup 6 0x18f490e427b957e17420b6c75305c61bbc27b8f8a815b02742c0403b8f720bbc17c907d169100a600580290076296c50089ed142643943f18d11015a320c5908d390fc61f94481855113ae343417b83f710f606640b68003089e07b633e81ea833339942d58dc312d102b669c8903148e025c0568a23148e114c3f1876b1206092427f853902da3afc21187ab0f523cf45b28475128d05b65908d39153a21ec6da913712d102b659087e3120615444eb8d0d05ee0fdc001887b01ea24743dd409788a62c8469c8c4b226e165403e887b105e018c4398d3d16ca378404ac7b91b3a247201dc029001600ec04b84cd121e27cc50c8a07012a02b41be8d95033207b452a816d20aa08cc13d83d707ba0f6c43d886f00a627144768347067e26ac0798349019e0784098427b921e133427f89ab0d7a0d740f5839f138907b600580290076025c04a82c5033327cc4ee82f70332342c52a4199899a09ec106822d1de502b604a8097005200ec3b590a1058a13344f989dd06a6066461b4095812e281c014803b001628644f990a9145202b41be8d95012a07b2171c5d50fb502562668f150de6329404a8d15138907b626689f3121e31ac4ee835305ee24547488e651a3225b2056c6cd0ed61dcc3cf80ac836719540d940ad945213344f9890f13ba0d4c17b8915186e1a2468c81ec812f025c014803b0ede02b43fb42c58de61e7c29982e30cc909ee3798529012a37ba056cfc3001602b20bec6171aa102b63b791b70fc248ac69c8ba503860f5c3b78b2d0b5213fc29990e90d3e179482a883904661af423140978052025c3b787f6812f002c014803b0ede3f0c3ff91b70ede1f845d281c31b2a0f7c1be8d3911c6278c3d682c510f626bc4378181226e1744584844319e100ee014800b18da3f0c3b78ba521d62dbc8db4029801600a401d83c5012e16040568367099a2f7c1c883c500d236543d787b10722159c1b683ed013a2534075c6171b3502b61e184710ccd025e01d800b04f500ee014800b0076240c52d8a011426025c52385811b6a027469c80ad137e0d640298a63105220cc4a68a9510ae0ebc21281e317022d7422281dc815b160404e867f10ea035c3978b0921be37340c087b10cae253204bc00b0076284c5008a5b12061f2404b89bf00a616ec1698db5013a298c4a54097801600ec5098a01183e351430880c110ea3adc397820d1a7900ee014800b0076025c07589c5121e14fc50c8a0700a616046da80ad13ba05f41be8827209229545e98d0b08f207721c7c7db188618fc1d4417d8ed64284753817d175902b66da8053121e1aa42d482ef122a1eec6858d1914aa02b41be85b7104e3a7457c40ad921e1dac3b887730e1a1c3c38382690c0202b42e1819984664012056c0ad0372179a075c76f012e00ec014800b01d6066459687e1174a34e482481c313fe1a7c3c49055071e1eea0ccc00b0332160223bc4ff00e106660cc83272092118e5808bb10cae2e940e1876f1b2a34e416289bd20aa342c1c7c1ff1a0d06665808bb10cae2e943b78d95071d03ae3b788eb13ea26cc3f08ba52092070c5089053069a1eea04bc00b18da00ec1ba800b08ae066404b89b101d627f204bcdb5012e2c045d886570589115e0188a0f136610b634c83698d6a085410981ca807700a41ba800b033200ec2168a19140e36d433f88752092243c8508a5506fa1a7c1b49054885b0f0c3b7842d165a11c44e4442d885a1dbc6da8b010cfe2ec443a86590cae1cbc58487b103022532216c76f0786002c5968471139500ee0058c6d0052002c3b7842d08ae27f401d8b2d051a2722230c4ff0f45115e0058b6f174a019c1eb843f91da1832216c76f001600c45078b2d051a272a1dfc35d06c713fc4cc428d8d320f0c35a820d063a30d43c241998b0200a20bec49d0b7a1692075c6990519035e00590488053035c1e284cd06e200a406b84cd07220dc41e2876f077e2d1419e40d7833203ac00580d7138a243c29f8a5b143242a45038a2900a60d8c0be866d1b6a0f444ee842d0caa16b4217c4751e2910b64a68423083a0e741d7886f10a635540f1895d16ce1cbc63a43d185de3a4c48a8d19150e25b21b1ca29140e11ec2b384ad08861da20bec3632151035e005819901d6035c2ea83bf1e8a40dc86f835902fa27dc5118a2111de365434f85e5058905f67a28b3d21be23646888d3907ae0f940c587db1f1614240be8a010186293a0bec7ad11b234e4419887b06fa0b1443789ff1a66468c0ee40d781ae05f458087ef00560f444fb8a231b6a0b121e8cc831c810efe005836301d50e3e55d82c597622e940e1876f0589062e58487d703150d8e80585d0861321ec065880c854317442ea8b090fae00341cb918d0bbe3dfc136419981d6002c0cc84cd06e22f7c1c883c50542406c19e42a19c820a820ccc0eb00160d8c50c90a90cfe21d4503800b143228a41848a5b1982243c1e1872f0faa10440cc8a6713ba1124749891510f620cc432838f0f721a943ab438f88221eec1c783be8333141c0cc43bf921e27742248e93006620ca1c7c44509ca0dbe23b843486c703ac1b183c31a220f5c1cb80a908e21fba054c0a90d190d8e075830900161fbc0be85070cfe06661e188751612388c0b7816b03323d4c6c8843f06de0d8a184c00b05430f0c346875f1612) (ReplayFast.packedGroup 6 0x25c3f090cb10721a5c2f241ef8016272c64d8c43088e26cc1ac81ef08a305dc72441ef941e16ec4fa88eb14222ecc2f2809303de21ec4378d0707623ac20bbc7930f22004408d8b6a82b300a4001802d07ce0f7c1f483d70e0a002c3b5877b0fbe0b5c417884b10d6056422889e911c6277c22985811b6a05da228c02900060f5c01683ef8ed639220bbcd45226e097c03186011a562d920acce4913c100b61f283e707be0fa41eb800b02b200b40bb89e913c6238c1aa89de82ef002c1f7817711ce27f44fb89c91c82175404a89ff0d2e2b6c8d18833088e26c40ee87ba888f0f0c3068f53245105de1f78c9b1886111c50f8e41012a030c52240958f261e440bb8094888f114c1df87e10c9e025c579835510721e0451043ef87de111c4fb43ef99360fbc50f84479c82118a1f7c45304f60efe5808d250fc244dc32b882f129a018c3d8435588a61eb489b8321905e07b6031895c805b002c4fa8a0f141246dc7838e41005a284404b87930f2205de2f4801082b30f5c3b587750ef61f7c16b882f109621ac016817703da27a44f188e302b2277a0f6c3d70e0a118c0f689fd13ee03de692884301ee16ba0f6cce51b6a07b439384dd1ba21804064825f1a8907b63828a8115320e5c0ab816f1fa218020bbc9d3139a272446f815988a6351489b8d6500c60562016ca0913c2272c5088463191a00b423a80f31e260d02001c0290016000c3f187530ed61c9c39490a31aee081c75387530ed61ca439390a31aee081c3ba85d11c862fb4510400380061f8a099c95d129a1d1c056c89d0f69025e2ea8463012b1e4c3c8801102ee09b427b871f1f29000e014800b0266025404b80ab015a000a055c35d06a6268427f89d280070b5c00580290266025404b89fd0eea291447d85a90efa1dec3b580030192126c24e80ab13d22a746da867d03d613fc4d040ab91f602ac4d0873f1a920a14143801107fa161a001c2d711f616a43be877b0ed6274c34289e9153a000c6da81ec812f02b404b41998f561ea479e83ef16c9025e3be877b1052215c41782d70b521dd43b581990642025c1ae8359153a0d542304097905e16a404b88e713be0e2654e83639a4a19f44b4841f0c2e398a190c82910ae20bc190835d06b2118c1aa89ff01561e8a1aac4531b6a351489b802300c6078c4a686e108410c8640d88a1105e16a404b88e713fe118c05589971a4a07ac14b81951aa10a5e03181bd8ad625343db41998ef61df4419888b10ca208416b883d105e16a43ba8199037a0d741ac8353008a272419084af1afe0dca0dec5a9012e277c4e482f7097106660cc83490a4a0f0c1c4831c83331dec3be883310ca20bc16b85a90ed6025c47389c91a52310c25c87b900661134941409788a62a745808db5226e21bc0318b7b1a790256005802902661dec3ba876b012e025447d89fd143e390c2318c4b13d20b5c66b80c908ea37442d88fbf01e648c40cc40c99046291204ac029001604cc04b87750ed602540d783bf1896278c5108cd70a1606f45e08fdb1369025604b800b0efa1dec3ba876b0e0a1f2416b883310da20844458355012a0d741ac8045052e114c25984af0f4e15a45ec8b651a8a164434d891d01921894721848c852f27fc4d88fdb1662074c2854095852e21844178b3d1c863994031836313be44644b4805b08aa09e42ca80950d650d8e42d82d316ca34f434e8b7b042d0d561aa835908c6390c4fb8a21136a351459c83c3018244221aac363052f0a5c4fb409780161dec3828355030e0b5c04b88fb13d227f450f89d305ee335c1a981991edd061e2238353030d111e62589cc830f313429740978efa1dec16b883310ca025c4ef89c905ee0d4c2548c36812f061c1a989cd138e237c04b4187905e0a5c59e8187012e271a1aac76b06aa0d8c50f43558ed60d541dfc09d08c50d563be877b0ed60b5c1aa89f706c7390c231435586aa0d2429283c3063e03046a2435588a621b441787c9052e2cf473285911c86061c6a282d300c618944d680c11a7a1424892429788a620bc4778a9d1b6a44dc4a6896100c61b8420e4187967a39946a2806300e6056648e8b64826727d450784471396056409989e1015a0efc2d4877d0ef61dd416b88331116061c2b481ef08a21a6c1aa418791d619f40f5836282671dac3ba8a111396118c6948c4306ea16a44fa88eb0efa1dec38287c9015a0b5c4148833105e21ac423888b015626641ae847b0d36123479381eb09d204cc0ca81870bfd04ce1ae886d1096189c031886f129a3a142ff85bb0f6e0a5c37084ab026511ee1ae88eb03de07ac23d818107622a0443a89b288f7018c4378b7b0d6905663ba8a1113ea23ac3bd876b0e0a1f245048e4308c6278462582d708f61364035818102b20d741ac899907ea26ca0acc15903de25a226cca810dd50566436886b0f721a6c48e84ed02b201642b4874508a2188c28f41598cfa25a40ac838488f724ac6e88822888f1dd45088a0f13ea23ac3bd835308f616a422389e105ee2d341fb847505ae000c79381ec888f283c4fa877d0ef61dac69480ad188620cc43284b911d61ee40198447250512e619784a99dc21eea23dc35311d61dac5048e4308c6278417b8d0d18961eec081891d05ad118e694827b84f613dc7c586cf00dd113e0638ea705021e9445343a987ea))))) (q (q (q (ReplayFast.packedGroup 6 0xec0158a5508fe370c5f28b6103821d4c48780dd0886428c3d08591226e12b42578727014e04a430885670ed635ec4a68b3323460e7435184211022432206ec0031452002c50c8a07005200ec0158a5508fe370c5f28b610382243c6bb820d045a3e0c4e2853f1886014c5bb8d7b13e60e740b681c7083900ae005810b1452002c50c8a0702120b0c3a9890f02da36d406e87a10b2244dc3088d7b10ea0e744e2853f1702032c015894d084a078c428885310aa20b441783e1059e041c2df8df703ba0c32084c00b0212042e3798e10821328a400587531432281c487816d1b6a03742c891370c2235ec43a839d0a7e107c20e802b0366253206ec75308862fb201dc03b021631ac001800b01ba293450c8a07121e00a408485811a4a351489b80c102b2271408b8961019624cc3dd410993e60f6c1ee8c6b001603745268a19140e243c38287a1226e03040848d2505a606644b0802b105d0b4e50c91ed0155042e001803b13e6002c06e8a4d1432281c487810b14aa1b1c34b830b05a62d02185c697121e3114169c479226e1a3c03142a786a630da101c6971e0e11fc622410b800600ec4f9800b01ba293450c8a07121e00a438286cd0216080c4ee85811a4a351489b80c102b2271408b91f7073e2ddc4b082e911920e0a101c90f06a60bdc61b8d45226e44643dd80730d3624cc67d80631cbd056667f8ea6821727cc00580dd149a2864503890f0f9228a43d091370182042c0ac89dd021234940cc91f7039a071e015894c833328644f991191a4a307c30887a1018244dc514890f138a17c428381990f6234f4175859883331cbc3a380631e763d5441380a509ba2044499836e82b344dc1a982f7172e01cc74881591a4a00ac4a6911912ba47dc3a3827082b344dc16987bb06e624cc41d410b940e293450c8c1f0c2203743d080c1226e28a436689f3121e1c143b591ed012a27740848d2502160aec17491f7138a17c4283828904061ca437287d7221104265268a07121e1f2416989c519fe174204ac35305ee324474883288077002c00180dd149a2864503802900760a9c366809507ae056404b8d2508a2002c50c8c1f0c2244dc6a285a9121e27740cc835307c20f8c4e282ef12c22e04065882d106a24cc0848ac9066607d411e4159812a00ec00580dd149a2864503890f14521e8460f913705860304308802d1a4a071c4ee8159138a14fc2dd8b8112c2032c01588191266253442b8ac903c60c2c21241c787c200ac1904095801603745268a07038e0252153ca4d140e295436386971682024c3a38745159211e410681f51a8a03042db8eb71389071e0058a19012e34940e380b7138a2e040f7c4ff1355071e0058a19183e184489b8d450b52243c4ee835300e606644e28b8905de25845c0882d12660424564830b02b906661e18875038e1a1204bc5db012d025601d8375001603745268a19140e243c3e48a290f42307c89b8f070182184452a802d1a4a02544ee8159138a14fc2dd8b8112c2032c40c893310ae2b24185841f0366078a04acd2506a600ac749894d12ba10743a383bd03560c2c564402d812a00b201dc00b01ba293450c8a070e0a1dac8f6803b07ae339475380ab859e28644878a29226e0b0c194882f00c63a5a01dca07001629343b580dd007602ac0cc86c70e5e059a0ccc5a9001628648f6876b121e1b342318d251a8a44dc05b89c50a7e2584065888712660664564830b083902de1e180b68157002c06e8a4d1432281c51480ab140e29340058a1901ba1e840609137145200ec8f6876b121e1c14366802d1a4a042c03b82e902b2271429f85bb170225dc2114159878617d2085c78d065222f445d8e4b0caa20f44b091488077002c4ee87c3149a28645148c1f226e00ec055ca550d8e11fc3d38f3c80770d4c8f6876b121e1c14366802d1d260ca401d8c90805b34a404b84d90bd2177c1e3800d0ced000e014800b00060f5c1f483df07ce00b4055810b13c2384447189df18d605643f081ef09fe26541ae85811b6a195c43d8281236a014c1a680d1129a16fc188428186be08b41c341ef8a6627aa0acc7530ed61c9c39490a31aee081c753410b815600a4016875300060f5c0b683ef0216031c7538281002233940bb911682170f941f383e90016272c4e488df0fc2195c414887b105e215c3458db50a4a2aec0298809129a16fc1d78158815700a4016800307ca0f9c1ef83e9001602ac70889df03de042c37989ea83df1d4c3b587750e4e1ca44f590a31ba21bb46bb82a7180102ae005875307ce0f7c1f483d702da02ac72087e113ee23bc50486571b6a326c414887b1886215c6bd8875073a26d41ac8053129a16fc0acc42523a20c52055c16d0ea60f5c382876b0eea1dec16b8ce50e4e34a443590a318861b0c6bd8f8b0de614240518a21014a25f2016c00307ce0f7c1f48029001600b40ac80ab13c227a44ef8453077e1602055c3d707d20f9c1f2802d03de002c2308c9b1886111c2c087e101562c0432b89fd136220cc40d882f077e34941ac88a1089a0a5c0ee8d328157326c2c0800b1886111c2d487c91c9205dc579847b091a02ac4dd8053069a36d453180751012253443d83af0b7e0c32246c4530f020efc41c87e088f729144de845300a60efc16944618b520f941f383e913a6272422983bf0bb6) (q (ReplayFast.packedGroup 6 0x342c00381dc81bb002c001802900ce00dc1ba84a521be30b42d480dd024e291c52789bf0d6a024c10988a50d662d0c4a18c0f089a121c11d8869111d049e86f8c2d024e29143d787e115d20b0447888610e2a0df471286d8824f437c043c7e31a720fa43d7880b161a1154273406780520f0c033800b000600a404390df185a16a4252800b024e284c5238a4f0d661ebc5a1894308aa04f656e856b1116227a093cba500160f5c777843f04e6020c86540878786021c20681271d6e0c740a2813d1ade25145aa8ea6824f021c20682b500de15cc29881098df232a2033c72f00cd021e1e180678d1a0e3c75340298006002c0148067080a021c52d87311499021e014800b0006019c034924506b200c40438a470c061cdc39a88d90f5a34e495c887b1cc234cc069885b062a0bcc10c408796021cc43a3874502ca1eb469c8c4b1529019e1ba84a500ce30b404384cd06da0cb41b88367078a2f7c19e829507da236469c88330f76331c22681dc810f30b4043890f14b628645268a29214229544e2853f20d6024c35a844903ea08544528126810f042486f8c2d167a1ec40438a47148a26ec20888d9174a1b5c36c835907f2104c758406786ea019c1e284cd065a13541b3837106da42ec1d68c4b0d66113436684a5174a34e43d683d710662dac44580f3091216c2033c067121e296c50c8a4d1452271429f869920d61ad4224821504261044093cdfb021f113417a81dd0b3620cc1618e6480cf019c084ca23143e34dc1b489b480cf12940438a47141e180c4dd83590f5a23640338ba51a7220cc1eb8821094a03944d08b6b008e03446c24087810e03743d887af11b20ba4733810882172fcc6fd81f90395037622b8a12810f2cf435f8d5b06b201162dd877d0ef6383462582d7106620bc04380d30196112a016c3c3008900a60148c2d0602002c01688750d1a1844621832b051e037452d8a19149a28a48508a550b221cc45f986d71bf607e424288a50a41037600590df1c82288c202810a805b0f0c005840d01ba00a4001800b21be1cbc252802d1446042e50f8b2d051a2732016d0df081a1cbc01683d707d20f9c77782ab00de14243d781098892139a016d0df21821ebc3d888d91cd6399c17484e68053000c01688750c22310c005802914b628645268bf3041a2aa475b402980161be411484d71d6e2aa4014402d801610341e1802d01bb296c5268bf3041a011675b831d06d60512016c02d000500ee44d8296805b10341e1800b0df2135c01681451d6e087c38087bf0ba100b637c836b1972012418e8f1b0c5a0ad406d879d0922116c10440298d7e2cb44e540038006133401d833d0eea1fdc0018029099a00b401d804506e21d4c22740978786025a022c33d0eea3b040b687f6807700a4016800b0076042c00580dd2146011206ec75315f900ee014802d0ea6000c005803b09822fb485187270f2219c201dc371099a042c721816c805b002c00184cd072200a4196802d00760f5c26083e907be0f9c2798c9b1886111c1b380dd067a1dd434b8b410f7611f423c82f305ea13ea083cae9067900ee001803b067a2ba4266409790ea310c13f8458807700b4001832d00160db426786cd007616041b3810709fe2e041a5403b807600b4001800b06da133c014809702123a9c127897b021e0f2c9008cfe821f3a9c3ed8c430c7e088c385410989e61334005836d0a0a3be43ed839d1b9e1dac9154097805200b43ad8a810eb2310c1e58ea70486087c659820b06463b8c33487211d5206842da8f12807700a4366802d00060cb404b803b020e037608480dd02ee059a084c4cb0f2212746fe410786ce13341d680b785de1eec34e8b211a7202746ee895680770f0c05b86851d4e0a1c658402d80060cb4266839100520dc401683d709820f7c279818300560374720876b0e4e374401d40dd95022a6462e8397072a05ac0b78721050a004424c803b9e26314a016c00307220dc419684cd0306000c1b884cd1c86000c0058029099a0db4267832d01ba13341b8802d09e60d9c17887bb001613341b68371005a0d9c1b884cd17020d2c01d824906ca2c0c0db833e80771eb401d83ac81bb0dc401684f301ba0f2c1e4916709b103761968371005a03740a48f0a81bb1eb406bc505075a1eec01dc69b0d3a13cc6258d3910661b444328ee1066d00b6721802b8baa00b2001c0290016000c50c803b005604241eb80dd020e035c0878e1118d613fc4d5828117022712087c39d0ea628641e18f8b138a2e044d5810f1aee083456984ff13b9043e2e590a308be1c9c893916d1dd6043c06f855d0b81042601580290076002c0018a19140e0374083904914aa04244f98595024e271429f811716ee33e40658a870fe5049e060839d122208b44ee83530d1225ac20f8127135504260058a19020e0e74487816d226e0f0c6da89c50a7e2e0420e841f13560bac27f881913ba215c5c28b88820f3be46bd40dd805600a401d84431aee088475340458ea62fb2015c03b0016000c5038029145200ac52a8b6117ca11fc0e080dd02121e8425684af014e04a42b38107103a0112083c82d105e0f84083410981ba0f5c0058003143228a45038029007600ac52a8be501e61d4c4878443088a35dc361826304ae0d1463589dd130a05b206ec0031452002c50c8a070052) (ReplayFast.packedGroup 6 0x35c4ee814114aa1a5c0bb8165138905de3bc8697099a28a469f85bb021f28a450c890f0f76383408792170f4105961e182111e1505063b58eec81af243c06b8a550d2e1de4018c90f0f7642ec47082f90c12271448f8e930061035e1ba87050f921b340158e931a4a0ca417483e1059a324420e818d1d8e1ee41de8087853e0f62033c067010e13cc06b8bf682770ba4953818d1709035e043837100ce035a095cca7033d035e3ba876b065a035c19e8eed0005035e3bd80d681bb216c732806312d2016c22a86b30b2a1ae434e891d0196085a043c0670006021c8fe800b01ba04ac5fb8c4b0fc634e43d689eb07ca01f434b88671d761b6206ec12b094a46dc5fb8c4b0fc21f8c471865b07ce20bc40e889b03da01642b587b5008e105c6ac80dc810f019c0018087143e448c3be877b13d21dac625807d10ce291477689d305ee0a9c3dd80d9840208f2043c0670052000c0438fa7001635ac59e84a518963824329865b0baa1dd43be82d710b603641ac855306ba0d4c08489a313aa060489b83f51502110c0bb40d985ae216c32d877d105e1f7c7328063008a0422043c76b00ce000c0058087141203641a98eed139903664f183df0efa1dec477876b01b203de1c482d681b33bb40c3408798961b3401487050006129400580870ca6335c26d89e10ef60b5c43580f6810f002c59e8c4b0ed6000c3bd877d05ae20bc06c8359010e04ec0224087810e278206ccc4b0016000c01482d710b61df43bd85d5167a1dac25280d9028204240c0816500e203942924109905e226c031810882cb2a0426c806d23a5050600180d9189617543b58003094a3bb43be877b105e226c16b885b00162cf46358e651e0604260de84551cce1ae4359869d0279036662582d70016278406c835d06a6266407289ca81b32cf43b5808781b20bdc34481410f75019e0338371010e04241b3800b06da0cb4014870507da39040158165067902b628b80ac833321ec417886f00c6115474b416591b2390469c87ad10f621ac41986971c1a1eec1fc81dd089a10d4359851109d50426084808780ce0dc401480030ed61dd419e8087005505263be877b05ae20bc425803b08aa184c6c7825f0b2d021e19e8e431dda1302033c0290e0a1f2404380670292059447d8a1f13760d64720802b148a468c46c87ad1a7221ec41981dd0f7634cc351895d101a340c6a0851d043505960a48067010e00a400184a502ca26d41ac88ef0fc21f8c69c8e0d07d20f940cc8a21173e024c3c48d06833316ec366802b14c621ec40d8833111e122c0c187b9123a34cc68180cb10de1abc309859683071eec0ee844d086a1adc2f98e9882cb000c252800b167a3904015816482ef15cc0b5c4f70a69059646c87ad0fc634e41f2807d105e20cc433889b03da016489b856b089a1ebc35587bb02b2077459d89bc82b307fc11d4149810e0426014800b00621f8c1eb83e519361c24621844680cf021c014800b11d6283c50480671366390446c802b1766284408486d6824f20bc683837f046e3ac2084cd3903b5021e1ba8029000612943b587750ef61df40438109024e287c522802b0ca616b404e8e43000b206c0028628824f1df43bd8775024e288447f8d5d0aa6312c022882f0277059403141278efa1dec3ba876b06ea1c14252802b013a0b5c03e886b10ce03dc4da8e0d1dda08f44ab89cc81ef0274721865307ca03da084c00b14122844015865315d6036677689ca810f00a40058031010e287c32980970faa1f941eb83e5088e274a043c067005200c400184a5012e1cbc54081810efa1dec04e882f17b200ec22a86130d7223142cb4067805200c40058a09012e1f543298e4315d60f5c22389ca80630f0c2ea868d006248a4390800d073100c6346875b04f500a600580030052019c018407b824e1332033c06714b6286452689f30e621a64043807b022e271429f839f20d61ad43e2830e80f70c045268a5b0b521294835807b1d0e110c2b18108810f00dc850406780ce43ac57480371489019e2528067010e439401b8d10810f1cc43b7808680cf1afc8db40318052000c005803100ce296c06c8a4c80cf049c033860323f9019e0338a13144626fc4f690e506b20e7c3f2865312362fda018c0290006129400583010062243c52d8a19149a27cc398869917e637ec17e906b0e7611344a48859113604f42b58771027504f63db82eb042d00c60148003006204f486f806717ee27b2033c4a50e62019a093cbdf0fed00c60148003024e10140058031167a1eb469c8c4b105e052409ec13d148d0526398806321ca056473241278052000c0058301024e240c5098a47144627b487287e50f5a446432e8dc510f605240acc55101ca14e20a4c85b1cca25a402d8455042e1ae2093c127027b43ac5d24127894a019a06ed22b17ee03944ca40678ede1f8440587af0a7a144c2b5889b21121ffc44890168053000c252800b005216a40338a5b14322934398869920d6115401b90a114aa1ebc36b8943027901ee52a90a114b6293434c87310d6a41ac5ff81f500aa1b5c4a1821710ee2b72033c0030052171c0058067006e30b486f80dd00d200c49228af3024e291c5278b43181e11d44eb8145134a04547538945231a01ea0a2c6c116cd049e5798731165a1f8c69c8a4507d21b643c488331a0e))) (q (q (ReplayFast.packedGroup 6 0x3a4c90883d1150e040c39a84e10bba184c73387190ca2246415e87b281b31dcc69f8d5501a720cc406888b020610c42d840b78d9a002c01486a906020f0c6bc8443185203043d0400d8052000c37889dd001628642ea806700562c243eb89c504aa00340f481ad01822be46878594806300a40058031016e1fbc01540b7a1be02a438088d90fd22cf48d1865b01572ba469c8473157620cc0ee8d0a8153432c3f1402b8baa0f0c054868d072e480c0158e2280631fbc001802900ce1bc401886cd00b22cb44eb8ba507ae062a033c2e312b6198202cc76f0ef61df46ad8a2313ae42ec62680479066219406c8956806317541e18f5101521a3458e9171240600ae3ae8b23026a006c281826c805300c400584cd000600a40158047012a0cf43ba87f7065a025419e858100b20d9c49f832716760bcc04e8ded1a72341a02cc3c3087e132c4a2811506763a9c391831e808f00c426084cd000600ac3f184cd0eea00dc19e4031808e000c015802900160d74018847703de025402c8775016e2fdc27f899480b313fc4d14031808e0d4c014802b0692000c4ee8525025600dc54089d50eea48ac1e1887500620c72023c003005200ac005804700ce286452680ab012a295402c8bff0b0208cc02a869713e6243c88c87bb022e0bfc4bd89ab0606026a02cc067000600a401580ab012a29540238a4d0016286425285810ef21a5c4f9890f0b52034c88c87bb138a0bfc02c81af01ba26ac47682df081d03761ee81df1a4a123c211841f0f520e8c2cc8ac6812b025406f80dc8157011c03389f3149a000c014802b13ba0bdc3448c3701e608cc7fe8b2b0156037e3c980de8157125c3764067808e000c014802b0016019c05590eb0fc62ba43b58095148902ae0058d390b5212940558bf70fc246dc3f188e30c9e0fa406e89eb172a151c41c883301ae222c30b8add0b21037604a83a7165502ae005876b0eea1dec04a89eb15e635ac8748581013a02aa033cc6b199648ac574864f00ce27a44e98a450cf21a22033cae9164234e42d4806713d62bcc6b589d505ee0fdc07b40ab86c60b5a033c76b1642125c59586ed01e61604119809d12ce0b5c4e589c711be0d8a023c0030056002c0238067015629545268a190b0202dc4e280d38d2e243c3dd82f503de05145b38617127902ae0238a4d00ce29540158581001628644ee80ab17fe318c02a8697121e1eec47082ef0606026c4e289ab0786084456740ab808e2934001802b0016019c52a89dd143216042d484a50c6a1a5c48787bb11c20bbc17c89c500b20f0c1088eb7063a03041b580b5135501663bb8a8d0232035c4068617089a17f40c28596808f00a401585810006002c2d48705094a298c04e8d39106620844458067008e01645078a4522462ba40a783d7046610fc1a389bb01e604544d080d11ce101661938af31a72298c04e883310ca21ec25280590fc21f8c1eb843f01ba02ac44585a90916034a06ecaf3176628444d981270db101665798a631a720274419888b10f621ac1ba85a9094a1dd46b5848b01ba052402c86170bfa17e40c284e9089a165a06ecaf3016e034e4de8183123a340c27f86af1702268a05bc43f07fa0fec0088945022a0cec2fb4047808e274c6078a44808f002c8b98d3914c602744198865008e1f8c1f290cb01571a5c75d8b3a808f1dd46b587df13aa011c05b89bc808f2bcc1e1877514c634e404e88331042011c180887b10b6042430b8d590b263fec4d14095892e37f2033c003006e00ae01480030016019c2668a19149a00ac1a4853f06ba0d4c4d589dd0bc2039402483f514aa18f42b987590d2e22bc221853509a613d4069402b8056019c0058a4d14522864001809500f2112410787470e8a03cc05580dd14aa1a5c56d410f8a7629aa06ec4cd121e039459889ab028a2712055c9f3121e31ac4ee8e6505ee06ac3dd40958052019c526802b012a27cc0058a291432243c00184a5021e04cc0d783dd1cca05e452a86972346123c06e835f015622ba099c90f094a028c69a91371cca271422183d707b620cc4108fdb008e29546ac8b41135611d42f083f5009240ea087c9f3121e31ac4ee8e6505ee3a44051c1330e8a257204ac00b1452286438280031a7e028c04a40d7905e066402d803a814727cc0a08a550d2e286448780a307ba399424780d701bb045c3dd40d78d2e0d7c457844d0157115434788088147050452a87791452286469f876b121e1c142528a8d106620bc41080dd008e02ac22184550076060469a8d59150227144d585e107ea012431e8573014614d426980d389e2128a04ac9f3099a243c63589dd1cca0bdc04a8e911922123c0cc402b80ce1334014802b0a7e0d741a983c313560ea44ee40318452310a015c0670016293451480290006035c01889dd005629545ff8a2900aa1a5c56d89dd121e12940b289c5021e01961748e35076202b2015c00b1432243c00184a50056034c6928065026614dc224820f0e5e03cc00f801107fa2daa032c1af02f100c600580030052019c52680d71452019452a86970c6a00c2032c375001628644878003094a00ac7498d2501a604cc3288449041e16b4397874700c6040c2a08481012e06ac4248883138a058c10980651dea17ea069c02b001628640c086171502164c04b80d31389035e5148a191a7e) (ReplayFast.packedGroup 6 0x202c10b82ff089a358203dc2f705b60e140b08cfa80d3446434c8bf30d1e2164033c89b007f15ac09e4031914e1742015ceb5006500a63dd860911c224546a940138b26097c2fe400380060f32006c3e907ce0662003c2c310f20b3c0884005889a166c40889350c2e2ac42fe40038016000c0148005000e13340098031007e0cf40358367078a01a43ba836d07da160427f834b001a0fa41f3806707ce0fa46f6802b1065019e1ab808319a234cc5e3829314fd00ae0ee84e519a1004e00384cd098200ac083400d95160f12003c013001a00140148003001601ac00380318ea61a4a003c6a9058a022c252803121be16a457487e121ca070c34f84ff0db21e24003896e806343a4688401380fe003477b800300520014033807b0ea6171c00586ff186600c493786c3073a30f43ec82b3041a117491781a3011a106c009808f11fa347c4e2408f942226f45ae89a2811b01240a6407f800600a400680670dfe0fc203dc7531afa1bc4295879124de160c2c084650a020f3a033c00300520014033800d18d634444ee8a5b14aa27cc17b8d0a80cf171c6be86f1092e1ba46f78ea7081202344a2811d0ebe2c2462181e9078100360148003016e00a40028003001a160401f86a9094a002c06984ff000f001c50c8a5b14aa42844e289ab0d3e2e045b38d0b0dae184c17982f508521592003c3270b52437c0338ae914c60fa41f3881b111e053c68380070402121c36b40679422293c47f89bd134603442c986170c262ec469c8a930c6e202432b889b05d6369a01fc6f116250036006802b007e277452d8a550c9a271201fc02b21be003405487e9181e237c4eb909315222e942a38d3907d2341c00380aa80631f6c6d786c48057000c01b8004801b000c00285c7005200dc1e1800b0dfe228c1168c2924862c741cc9203026a2c8c16888d1002209ac0e985c10976364c71186ca800b00a4001800b001a00140188067005601ec266803f09e501ee005800300520034018800500ce00ac035853f06b235748da406780f6019c035853f06b2437c8da406b8dfe3282018c029000602dc00680290006002c03f84cd06e200c4035833c80ff001400680290006019c069855306b226d429f806b979a194c047406786921bc403f403fa4760cf2018c6f101b2019a002c00d0052000c002803113e600fc37f84f924de27141068b74805701ac015403f800a00c44f9800b143228a4487800d064e000c2528a5b01ba428452a869f1522342c56d91a306fa0bf417f803f101a0ba475c40dd800a00c40058a19001a00a400184f913e6045c4e2839f01ca4a22018c00b000a00340148003006202de3a986ff18aa17aa018ca19145202dc48784a514b603748508a551a16468c5488ad706fa00c401f40dd8de2036628380dd1e2a312406c40dd9e2e1b945a984910d0102de48784a502da019c52d90a114aa1a7c8d18a9115b60df401f80311a15025e733889c807f145c3da80ad0ad6399444d82c3059620ba018c1ff121e0c9c174815901a6218c4e282f5101900160148003000a00fc018806b03523824329902a80d71d4c378866124de119422e83cf199e1402018c02900620012015c5d50ea600ac17186f10cc249bc91783cf034617442f68bab096e12d434a403f8052001400180b70ed61f8c1eb8c9b0dfe1a1c03585ea800b00143ff8005100200a4006800500061eb46258d3910f62184435803f21be34445fb90e521d21a7c68591a30db20df45c381ff04ed00fe01f89ed19062fda01fcba507ae1bc43cf8f150cca2dac16e8491007e02f2002c375001a00a400184a50016025c0028a230ede12941ba8005064e027469c87e30fc20f5c32b883310ca0364510869f1a16056436c40d99e2a2dac28384910179034e1e18470812f000c014800d011f019c68883d703160b8c1f98f8a80cf0a84033400d8052000c00685251146067a006c00d099a0dc42608ba5078a390c01480318ea6000c37f8c330ba100ae2b9846502d500360148003001a00ac01889dd0dfe27cc1f8926f122e2712018c02b081631ac014800d0ea6000c9158ccb0ed6193c3938729006206a4378926f193e10e4482808f0a0100c63a987290e4e0b8c27b84fd055201bc2e883770346067487f820703b249bc09084c509921762015c029001a1d4c38286a90006129400587c902da025c015803114aa286451489dd138a0bbc6998e91103e2b5c417889b116e02dc3b5895d04c21d442b5829c816f1d4c6948c4306ee256c6bd405985de42ec6ea86a31022040c0f34031801a00a40b6802b06ea000c2528005139a303c510402b80521d4c00186f10cc211942f540058ca62f342d687ad18961f9469c8004801b00a4001800d18d600ac4878a5b145227744f982f71a16346448a8689186e2e5c0818811101a2154431813b047900ae3ff922b18d62ba486f876f0ef61df402c86f11206288c4eb89ed1ea2313417b868705ae1eec0c0884b10c225a43448c3702d2016c1008278801b00a4018890f14b628a44ee800d2142295434f8bd30db22b6c9348c6312e200ac74988e1123d00ae4ee802b12ca3a8c4e2400d801600c450c8a2913ba296c487837500061294366800d1d26245405b89c505de42ec6998d1901b2037406984e30ca2083c30081030ecd034e1f080d30a9103761778d33122a)) (q (ReplayFast.packedGroup 6 0xa408982ef06b202f442a883300b62d7447e807783c6205c3f9405b909a03640018029022600741ce839f075e35ec0b188270c22137c2ff403d80ee00f4045805b147900f606c80030ea600f202dc00301b200a408983590116023403b8a9b143a03fc00e80f701be016a07fc01d1c963fcc4cf40f7821e194469f84e3085e153202dc7bb0d4e346458080eb01ee016c39a84e10c26399c6a089190592179a07bc94d01ee340c065820d0b2a0c3c22183af0d9221bc3978d5512b903de40688831aaa18dc3d840df80062a6c06c8029003a002c8fa83ff1902141c5eb803c80ef000c00e802902260d64045808d160203ac06c86cd0d521f743e489d105de01dc51e80df143a3a8c05dc0dd089202ec4ae40dd84c222e41d78c9480ef000c014811305de00741ac808d160203ac3ee891501ba01dc03c83e31d2609a41988a87037203fc0f840dd811a000c00e802902260d6448a82ef1a321eec58080eb01ba138c3b8837d01ee35042fc88830c6e197a07bc003003a2c04014811301d6036435486130cd6209c74e831081bb000c014811305de00741ac8d19160203ac06e80cb1a820c3c3088613073a0ebc3ed88090e5e397c41740e1922a0bbc68c8b0101d6038444180dd0c6e1122070c2ef019635041878613075e25b206fc0d90006002c3a9878f0b0a35f48518bec81bb204444188330c6e397a06cc043011628e4046808b00524614001811301a700742dd80d181d602dc70680bf8f760bd42cd80e0817b37546de87ba8177324419440b78f72349420a8e0d0d3602ae2db8e53062101463398f37066a3f2a014c0290087022c021402b942637ec507402980060074005802b005201443a9827d011f141c035c911045a074405c4051800600ac014805100bf0d7c2864051800600ac01480510ff2007450e8a3b15ae017c00187f913ce007451e8a3b1a160bf450e832700d608c44fd922d0f0611fc32a8d07210d017e00187f900160f0c1ff80091c2a2cdc0a186450f0a017c7ae82d91a9a02ec1a34051805200ac01fc35f18e100a60058003003a023401587f900521d4c028803f07e22c0418c89d11476279c87182a705ee08b437f82390f7635dc4fd86d30886428c6da84ad0e56159c172405180060074046802b00521d4c18c87f900a22c044e889e706a60bdc1a14051811a00ac0148753078621d43088593018230a201fc3c307a900a6014808d007e00ac2c88593088603047538c031eae33c2014c051000600743fc88f7147a274450e8a3b1d2600a2028c00300561fe44e88353147a23dc366801d011a00fc2c980c1011e279c87191b31cca0142047c7f90786320475b8c030c5a017c05f808f1ddd014617b8d19122a1eec03d83a100a205840af893506f6124c39a85e680a317fc388838a807f000c01587f9003a023430b861311ee28f44e8891500a200fc5578a3b220e0df434f8d0b1012238417b88370926337a028c02b000618443fc801d011a274451e88f70c2628747498051147600a634f802880a3000c3fc89d106a628f447b86cd0156279c8718051236502ae00187f9003a002c1e1887519021d7c584850722e22f5c0b7808f8bde39ea028c003003a0bdc68c8353122a01ec1d0867d126a218c1c58275047900fe005802d95b23a9a015c08b14720234001803f005a00ac04585930182307c18080510ac2072413e8a3b158e1f5c55c40518006007404789e7223216442268593160234943828a1d00a228ec34b8adb0f76252417f8811112a13a42fc85ff0caa061401d403f8056022c001802d060200fc2b081c904fa28ec1488ac6807f022c001802d003a0234015808f13ce446447b86130c2e0c0450e805114761a5c1018adb0f760bfc039834906ba099c13888591136018c01f83d880e71a5c0348e970d6e1d1c2cc4069889a166c44182eb074206d401d4051800629c4047801d00161e3c02885070eb60a243968441017a2cc2015c08b147200ac045800b00d228340018073003902a668b883280e723dc4e889e721c60d4c17b85910b261eec22a844d0d2e1a74153807300f624cc1d183a1101101a6015808b000600b4382801d0016184450686170c2623dc4e889e721c60d4c17b87bb0d2e1a7434d82a700f60e741d087db126a2024397838b106e397c13c402b811628e4046808b000600b405483c3087a1924015828b00d21fd41eb85910b26030418f834913a228ec34b848f19721eec4cf82f9019e163a015c08d0116000c016801d0152307c47b89d113f6287474980ab14761a5c31a8adb0f7600ac41940ab8786000c21e8178815302340168003078610f4324808b0e0a00743ee86110c2e184c43a88f713a21cbc1a9807f143a0a2c03487f51476152c1eb8697091e372c470859a80ff3a4c224895d129a1edc03f83290406035a03fc35307c232443dc82e680d30f0c21e828b1eba00440348a8107a901a61e18cb31d4e08140cd8e44805b022c001800b005a023c51c8a3d141a279c00e911906020a0c34c8b6516023494405807f089a1dc4034408f8006002c1e183ff00121832016c08b1472022c51e808b19b2002c0468bf3041a3adc06085930c22149c0168874811b002c506808b8ff2000a03fc7b1003a2c04692830105d601fc045820d0b322fe430b8aa881171ad469e8c2d0b12280203fcbf31bf6) (ReplayFast.packedGroup 6 0x305c6618c5d211e1e540b6819d0a02076a0c7c703153e063c43741ff9b1617120fdca63016e06ea0f8c60f0f7507be28d88b8804b23f42bf87ce8047008c0128af911bd07b60c489ea83d306cc63280410dfa38fa0edc54f00dd076612084d083973ab40e541d7825e044434f80be8397072c4d9407580ea21ec28d8511109644aa0eac11103a72e3c50841cb822a06244f0413f802212641894003800604fa0a5c0030295071e00181d68387000c85c41c1800609420aac00302a900d600180348363000c0d8410d80060432076c00301d906fe00192ba837b000c8c941b98006261a0dbc003098506d600190948367000c84c41ad800608920d4c0030499068e001860a8343000c618419b8006309a0c6c0031979062e001877e830f000c39241858006460a0c1c00325a506060018ce082f3000c59f41778006495a0b7c00325b105b60018cb482d7000c2dc4169800641020b2c003156d058e00192cc82c3000c952415f800630520a7c003241905360018caa8293000c25e4145800642f20a1c003205905060019038827b000c88d413b800641da09ac0031c7504ce001890a805f000c017412f80062962095c00313b5049e00183928243000c4e1411d8006075208bc003135104560018a168223000c529410f80062982085c003140903fe0018a2681ef000c1e940c98006292a046c0030ec1019600189f0807b000c046806511f6292c4dd8a45077200f400e80b71926209c437907314f62a7c0648a1f01a3468c0ee87bb0afe0c3201ec00300ca292c4dd808d148a0ee447d803d149a34e453d874900ea0c6a064c5790079019600181d5011a034408980ff01ee00f404680d1022603fc2bc80030b762bcc34b8a2719f21eec05f8e0d13e20bbc4ed83ff02123cdc0868c650c923c1c36c92d9035e121403280c882130ffc6648b9281ff000c53e8a5281a3000c04680d114fa4af207bc743060903c63a787cf053e1ad2068c003011a294c34b8a611386242c0978789212a2ba459d87e103860f9409340c98d2e0fe485d8afe80eb01d44048095876e44c2046c0d1012a02340018a4b20e61e3c08986cd007a06243e789e90e5e34c40698579003e374407688f901920f5c11989d3205e0cba046c0d1012a023408940d1812a044c53e80d081c709244c1836519ed034e00186f902f2100c15640d1812a044c01e80d301a2038c2bc800308ea1e3c0898a271ba21cb42d682730c9e40441eb80f113e22afc60b40f185e22b8a071c0030f1e1be477682ad13b60f5c1778acc81a7000c67080bf800602fa068c00311f2443c119824901da181c4ed40bf8f7633e417780f0812b000c007809515ed02ae0018a4b14b240b44c3908917622e941638543202e070c65f4095807a0c6c0078a630156324c1dc80b7017e23ec04a40bf815629f400740b78e9218643e640ab807a167400186531c82390c2d6876b0c1611d44114045863600f2007c003138a26ec4e1803d0e862f6c3e781950636000c46d89c30c32003c69c809d10de011204ac8091a720274417403d800600f4196839314fa0d9a045cd3b0039013e60f8390808b21ec16b8b0d1bb500f60018045007a28e4001804f007a0e6c029c61517b5013e0018a41007b000c01e80459366283c53e8a16807b000c01e8a4b137641cc1ac8003149601145c786fa808b000c52588fb0fa2187430a858b077224e43d68581143d00f601e8045003a044c1ac8b8f00060074529902301a1011600192bd14fa000c95e835915e642545308a5301261f8c34b8bc30f120f941f48126807b00f4089835901a500f601e804506b2013a022c003007a1b345308e0d1a7201144ed860b12ae0d3c5908ddc808b000c1ac808b14b216ec48580ab008a0254502805316ca02dc0714045800634e44858a27008a1eb462583550f5e206c7338dd681570d642dd87450006383448580d1057e07ea045cdc1011500f600189c30e86271446d8bdb0c3a185430f8e5d0f9e003c69c89af073a21bc01e80ab135a1b8c7bd40ab8ba231741438139231900f601e89c4809f383c055804f017d03d60018a4081571ee405f404f8d3a1a6c02780aa81bf19743f281bf0b6503661dd8c8f0fa102fe7068e0f0c9602fa059cc4b05c10236001821d1495022e398842c80ef1be459a405b923a1aca021c2f702c203d406280b2807b26fc6ad924517e61ec414c810a8053148c280400b8e2a346c38d4003808600f4014800302260d6406c801d0016023404588f7141a28ec07580f7147a1d4c06f80ff0f76375405e805b035e073432489e70f0e1c9c37e8e3f0d05016e42a86a311062034001802902260d64546805b16ba01dc186405b800600a408983af00b6202443d82e90a2d03fe06c803d1476002c014800302260d64506801d01d603dc51e875311ee0c9c3dc91f50dfa03fc9368109143a041c16181b3083d042675380c7198600443b58b791975041e17987b915ae0fe441986db10ca056207fc00301b200a4089839d060e318207bc003003a23dc01481130d3e342c7cf876d06fa2a448fa82f505e60ffc31d8493101247fc38e408d807a00a4001811306b2036400e800b011623dc5068a3b13a20bbc3dd8d0b147a03ac40f875301be02340d78e93039a192450e816713cd037e00180d90052044c68180cb041a439c2ca408d8006)))) (q (q (ReplayFast.packedGroup 6 0x2c430a8d7116b6005475686150f9a0a8c4bf8593103201744208899048a0352058c03d09fe05d2056c0d1007a00bc00e80e1167a02b430a85930b223ab433d9051029e478c3e680cf018a110c39782a31032209c287884f017a13747e08379016102b601e80eb01c22cf4017801d094a28444f08a0913320e940e28db11cba2c3c05b8ad7031e186c4a680ac81d7003c017801d007a034402f86ff02ea185400792510f99039e30a8ead073a2aa488e40e1801e228c06840d9942227d44e580dd1411034601e802f017f0074551861513c202ee80f8a0e807b00bc00e80bb017e00f405b8579121a008406883ab01b22c3c72e83a5125a063c16d8993139a2ccc5f291a315ae1a8c09640dd85ee07c206cc99705622722068c99513be271c86689e2807b003c64e803c817f003c01e8cf50af202fa065c00f045a2444065814d0c6502fe0658c1681770a9401ec11d1546184405d803d06a202fc3a187cf031a407c4f5899513be43342ce40bf801e175c07385a708861d0c74b816a807b02ec017801d1546186c30c861115e6047405f80d9075620248e280d1003a037480f8a1f074a00f456b82db105d037600a81c91cb9036600789eb13d23b3458587cf041a0e7478540bf801e175c0738e310b4e04ec21d846c817700bc00e8aa30c36186460b81f301760d4480f80be8177305c05d85790195034680f89a08197003c1af8646817f00544f589e90d2e2c2c078859881770544007409f962e003a044c35b001d01c617b8ce9066203e43e3405980be003a023ccf5001d011669d89e0807b0f7477e4023801e11a43aa8b9a802b0c04007c00f024e0224266801d002a0db425f8eac802b008c053800f06ce0374093400f804600f408989c5001e149403884ff136a069402c86530089003e01e8113138a34e4007812111b6011c4da8c4b0f5a21ec02c8abb07d6005418d89b280b300f408989c50f5a048446d80230f3e1dac3f1829b1c820c6c4d9867b1271011e011803d0226003c37989c51a72048446d85a9008e2aec3f180811e562c843f2876b048e40345378fd9035e07ec41c4047807a044c4e280230f3e027c7f3403d80b2036407f80bf025642ec023835900b2032c08a80d901fe02fc09582ef1a663a8c099803d0d52008c366810f003a038405d40479d46008c36687ad1a72011a05fc05906b2036401e80d1021e007407f80230f3e3c547f980eb0f1e11d408b8065025e02fc00185b1073e0b6c35286a70ca204b2068c05906b2036407f803d00460344075c79f04923c546248475174503660118359007a032c01640d1804601946438bf680b3032c1d98359007a008c3e88a7b22aa1cbc017801d0c2a072c509878f0b0a007c02c40cb80460d6401e80a7854a0792050c78f01d5027e3cf8f15189214ca044c7dd005d0166076809f1cf5009600e802e804700bc00e80890046049c0538023005e02240508127067a0eb400e857906e229f425f83ed0a4a0ee453d8b5f19261d24413885d004a0e4402c86a304322b4a02cc18f16650096011802f024e022453e82a50659008e0508525005e022400e80250266044409582ef103e008c07f8ad71d2201644194023805e0284292803d004a04440118115011204a4020812b05de37543dd811b0d460bbc09988fd02ba0c3c065880d0fe62a342bb4025804600bc044801d03aa00bc04483b300460284292803d0d52007405b87d10c2a186c47589cb077229ec5a7818f020d008e0508525007a00bc044801d004604cc088812b05de15e407f81d703e201043f3810a804700bc04480a10046275417783b30a4a007405b80d9004a1eea011c02f01120ecc0508525007a1aa400e80b70fa2186c1dc8a7b0046209c0c7857901a20c34083c57f0b9903463dc82ef03ba496436b40838eda1ccc041926918c609da050c0a1024e00bc044801d01a2029a075cda30219034601780a1024e0224068816d01bb29f419640d18142049c01784f303120222053cb8f06d902860178089003a0d6401e86a9014e03440998111022a04a43828041014203fc56b80eb01ba0e7c1d7806507fe1bf4086876b0c92092c0d7813d03de257206ec0d1005e0224088801d014e045405080eb01fe2b5c0948359007a010438281330d520c9c0c1806507fe1bf4086876b0c9206bc4ae80dd0f7249b40834183805e022400e835905e233e40e682db1baa0c3c3518308814300bc068808902520d6401e80410142046e1ce839f07aa0192050c02f01a2044404480a7022a04a408e866f06b200f40c1806507fe1e1c0f486491976046c11986d90dba1ee423a8b5d0142172c08b4183805e034404480a7022a0bc45ae84ff022d04a6088802f011206cc0c281830da602fa068c0a7005e022400e812903a600bc00e808907660d6405b87d10c2a186c50488eb077229ec413818f01a104a601780890766029c00e87d10c2a072c50683ff006a19bc3fa8649098e32ea053c02f01120d6401e8327003a05b42bc81db0222019407f839f05e20c3c0eb87bb0082385c0e682db041a1b242218467021606f45f284af15ae029c09488e883b715e4017808906b200f40b681ed005e02241d98359007a007405b87d10c36062416a87cf077214644f1818f104e468c0ee9209061a02f4060820d014e39d45f289de82db00d41ff801d0afa) (q (ReplayFast.packedGroup 6 0x4ee678800e826b11c4007412d9852003a094c691001d005600a81c880c3005403041219fee003a004c009001d047e00a8270823705ec00741139146003a083cc71001d040e7d8800e8203334c0074085810a003a06dc0db001d03ee00a859881f3244400740f7a372003a07ac96b001d03ce562800e81d73f6c00740e99716003a06ec01507790366773800e81ab3ba400740d19c26003a065ce21001d02fe5fd800e817b03a400740bb863a003a058c015042d02be192800e8133005406a408f862e003a03dc22f001d01de113800e80eb08b40074073843e003a034c361001d019e1b5800e80cb25fc04e8d3b1d5a0a8c30a8d7100060dd41f390cb1bda01d2021c5d1000b051c0074003801e000c1a48005033e010c116891108e205340d380f7055e076403540458c66003a021c045000600143de80650e86010a032c00f0af6000a022c00500060d7408b4043805e011400e4005801e0014001822d193a010c01c8115122205343b14043801e001464e822d00ca010c007802f003a185400183490fa20e74684832480cb003c002822d11463274238814d02761b240e8846a8087418400140058006001401c802f003a0d443a180ad00890016007802f0e9a13fc00280430192045408580ff040601dc0884043805e00740348072800b003c00a80430e9a00bc00e84ff00a204940018349094a162402485e1013201ec09980650192045407f81110d2e349488c8adb000a3a5c56388a5089a04043478066800b005434b87bb05fe007469281410e8e0e041388011226e15c4221800509a611d4739407b801e00bc3a680be80d33cbc05d4043a2ea03d201ec35d035900e61a9812a8007010c032803d005e000c01c80ff007e04ac09a8b970466045c00786f3063208b43588433182100e60078039007a000c18c8bfb0a62263a01fc03f001d00e601e8003005e010c378849700721ba41198134800700bc00e804300ca04cc01e86cd0192023c09582f7000603fc3dd911903021a6c09a81c30d1208cc03d810311f20e8c499881108ea018c72f8ab10b59000e01e8043005e000c0858065011e04d40e1808f0256032411982f7003a04cc36687bb2232060434d807b11f20e8c1d084750af23c9c08a8827015e3512001c04300ca00f4017808f02560bdc03487bb03021e3c37c8b6d159a11d41eb904b000501a602180c900ca00f4017808f02560bdc0348dfb025d023e54d80ff00ef003c1248fdb1662101c0798fc51695010e03b803d005e007402180b10089010e03b8043007a012c047803d017a01da047c00f007a023c03b404b801e0c645fd8c9d02c214c4025806f04560adc61440bd801e1bcc1168b2719a502c6007808f8e5e0c62044c319001d01de02180251546185403b80bb00e501de02f8077203e0d4203bc077004a2a8c30c861b1d9a278c4f48db10892271c749892880ef00bc01e8043004a2a6c1a887430af23974039c9df13c238e44f4407195ce2f62021c03d00860a94017801d00e2414430a8a1320ce2782038c00f003a1bc43c78559193e3ce43728c01092a12440fe404380ee01c40218953005e007483c87cd031a1854475807280ef003c2bc8071008600f4017801d0df2054455190791872305c121821f14de082c3b5827302ca2af42f9825280e3003c01785890079010e017801d00e2010c59e8aa30c2a30aa039c93113c1010e0178043007901c600a803d005e01a43c7801d00c21f3c8ba839d1fe201c4022ce5d008901c6007878f182e38c45d6811f092a49f2034c78f00ed010e37c878f0ce900f6007802f003a00f40888089022e010c07f8069021606f40388115040605145b180c9025601040474071808600f40888069037a042c044811701fe00bc00e8be501f603f40958ad701963f4c0888aff019101a6007803d0112045c02180ff005e00740888065026612945cb812b00d2045403980c9045a244437f814d018244ca034c117172e003c11f812a80bf08fc007405983ce1eea021c03d0112045c0888065026600bc00e8059021615e408a8db501a2017c09581c305ee010c6ea80bd00e2209c782815280bf003c08a805f01610166007803d0112045c0328111005e00742528579022a0344034805902560bdc37f8d0b025e01047104069802a007408881330192070434b8d25223207243dd8e9712860bfc03440d182b6185c1d18196811300f40888065026600bc00e808901fe03440858be501e6051406c804101c2039c06e812a81cf003c047801c81c3327400740d9801e04440e0817906c22c52068c00f007a022407f802f02220194099801d094a02b408a807311460322039c01515ae1a5c69291190f760bfc0398057074644dc16d80048113003c017803d022201940448579022a02c427f812b05ee0dac685812f235a3fdc09d898e8163005408880c9033607040e48e968113003c017803d02220194044812b05ee228c3dd8697019102b63a6800e807b003c017801d01a2036401e802f01c202c40568021003a02dc50889e113ea28244cc8e5d1b622c3c1d2847f17ca2b5c0c782db1fa613ba070c00f005e007406880e7001e00f401780d100be05d2058c00f01a200bc00e80b101b318542c887cd08862dc2058c00f007a02b40588b3d005e007406889e101b23974397808e816300bc00e8125016e) (ReplayFast.packedGroup 6 0x185430c88eb1422284c4e583b5105621cc0414005800200743828005004f185400183750fa216441db83b5004e380c3e6851b00ba206444c884f1d0a10ac0ff40058012000400e9115141e2ecc05b8bdb0d6a186c0184001801200144a98c2d00a2000483c87cd0d6a0edc1da861d01b500160048007000a2bcc0d68187007a057c4bf80370c2a1874021816301fa062c10780390f9e0ed4413880910ba248401989230906291201cc007035a4afc3e583e503d500de0af897f15e61f343e892bf04c20a8c3d68939163202ca002c7050012001c0018375035a057c57980050b0218547018ead0f9a16446b380c5076a4afc28d805d103201942e48899109e2c84576400580060014753401f8c36186400f403181e2036a004c02f003a15e4004800700be1f3430c861b006226845228a1f1c9636c45e88ad7257100c60038af3003a067c3e6861b0c3200c434b8b9f134627547258db1035500c600e87cd0c36186435a80f101f607cc60b401f81e2036c35a4001948a29340008a468013001c3a4874b0e86268447d8a450af2287c004801d1c962b5c3de805f13a612c407e8eab0906016417c82fb046a247c1748e1e80131d0c52280cd257d001e0038009003e04f4088401f8012038400381150062002403380750226007c07a810b01a203040978185094e1652018c72f003f0024003807501c21b2407a8f21022900260038009019204ac09980030062007c01b80ff00a63a34088810f015a04546928e93089200e438280d3033644dc03f4039819204cc0978169028610440544037803e001c0048039019204ac09980032362045401f8047022200dc0aa811d0f1e19bc36a82ec808f1a5c4a18ac71d2e1eec470844d05f22054406885f0a922dec058403f8062001c00f8009007203240958125021e068c04e8d3914c604dc03e82eb10be219c49184b8803f00c403380070012000c3978141007e011c02981110102007c069878f0b0a045407681a10e523744060838d173a02ba029c031000e03fc00480c9025604cc34b86350f760be417d8e930093247c30440478012001c018803f0006050439780c9008e1a5c088878f02cd011e39781410012001c018803f000646c408a80c90e8e1d140958133024a23843dd82f9023e44dc0cd85cf009100fe0038039024a043c0d18d390fc61ea409b4031800e002401c80c902560494001801d021e068c69c80ab15d21f8c590876b0062160407f8c4b015a20cc414811510ba219442b8e651846078c72a8d69084500c639780308013001c0298003007e044c088810b008e002427f810f17d203fa023c047000e014c01f81110226042c5e88327003a160408780ff01be030a029c061000e032400e810f0b0203fc3d680ab1a72312c419886500d2000c002805304920264703813f0bc5014e0238327000e06d40888093158e07d411d4047800e1cbc0298047022a01d43b180f880a7014c030c0070006002408784ff01fe194c03581c680a7001c00e810f015a045406483270266160407f87ad189634e4419882f10ca018c89b819b0d5603943dd81b5022205640494007804a01840568d3b0f9e0e740038121141d001e0128061015a014c69d800713961f3430d8b3d016e36aa04bc7cf076a0d4c49187bb1cbe24cc770889680a7018401281451a762822003c061004a000c00480ad000e34ec50c4007800e00fc01280530ca6001c035cd2101d5014e01280ad028a287c0298a0880c3001c3978089004a000c00380610e5e050495f808100d5018639780070112009404b865300c21d0c57589d2812f1d0c3978007028a022450f40618e5e001c00180610132025c84d92bf020604a204bc00700d2041c04b4103803e2ef464c8010812f000c0038099015a1d0c01281450282445450f8bbd0ca618ba040c78f1ae501465088a190002284a004c069006a0ffc1a0824b0c92330c08691ab1a2600240ce8018800f014405680970206051c04b80ad028a0074003818702be2cf404081231165040e04b814500060c9c0038103006a0ffc084824b0c920432081c097015a014469d815e812f01440a74007803a02b40288145030e057c59e87cf1cc2001c04086fb1166080c4a183b50832025c3db4007803a05140c3867b00a21f3c730800306ea112404086fb1166001c34b8b0b091e036e3dd81f901f5020602887cf1cc2312c69c83b505c10146028872f028a000c03380e100ea044c08180f50d920304221845f2146036c77585951e8901460a280ad222a0144040801d0c2a0cac3a18a1f13a6048c522408180a202b488a8145024a061c0b192bf167a0f941a980810fca19ec62687e31e0a202440c8a7910ae232a028c11d000605040a28043029a0ffc08480511f9a0264008414d828a061c95f86530e862f3452240438086000a0a2c14d028a053e62c8120829b000c0a2872f004a15e403380750242044c08180f5073a1b24399845f2146036c7758ead1425051603381450f9e0e7475380730175051e3e686150c32186c47589cb141e2ecc50883530d6a03c44a1886f01f615246e541458af20094035d1150c2a050438287430e921d2c47d806b0fa1012603380491d4e229c3ca86491cf609bc847413d80ce041a04cc3fd049501ae0928593032201744138899107e091404c400f80d6003a028c051001d))) (q (q (ReplayFast.packedGroup 6 0xc00084f3005e007402f8f2f06d9003603b8cac80170004001832d0122374a004c0030002052400e832d0e86017c003cd3b06d9001600083ec8007049c000c00700060004017801d000a004c0998117001204541ae800b025e00d4095800d01fe141c7258bbb01fa193c32885b1208611d4806817d0ed61e641be895d1cf6004439a86371a9e05cc4138921084e00ca009c02f0002000c0028007003a0024005800d0a0e007c1ce812d2486388c044400d8012001401680008017002401780010006001400e80150a0e028473d80890bde1d5405c80d90259002600080a7000b00bc00e8001000e000c1ba80090266045c0888005022a0d740be800b025e00d40d9869f152204ac009837d047229fc0bb871d23fe18da005c0090222001c08b800506ba00bc00e81330002010400580ff1c962b5c073812b01fa16c475580590906238417c87c7101a2a3436c400b800200240208005000e000c75380cb01d2096c07b400580120014004800d000600bc01a812b000e045c088800101fa2f94152810a8013000c017801d0032002401a8007003e0e74000812d24860e6413980c1033e008470189991396284c8298095076a004c399800a803f1f440c987ce80130064001802f003a00040038009033e007c09680c1248639141cb83d71cf614dc7538b3d1c0628444cc89cb17ce025400980b71e5608e40dd401f805e001c004819f0002006400e8003073a036475687d10f9e14243aa8a1111d626644e5861b0e96209c0c78075013e1b244fa90a308be004c3508eeb0149002600c802f003a000400180090a0e003e007875501b204d200cc01f000600bc0068579003a0004014812d017a01d415280310806100473d8f370032006c00b84a1165e0e6403784690ade04ec5599032803302f402280850032388a018c00d000600bc01a85790002001c01482a5006200740cf8095004201d409680bd072a0e5c13988d102ae00e45398e4b1de219446d8886f10f60aec01d825d00de11a409d872f17a21044527403b992e011201cca211446052c63d4031800e268c4d2899b1982265a014c39d0f9e1cbc08d401f800600bc00680350af2007400f8bdd147500360008003004e04b405e8023020238cc037807b04fe003413282b8804f008c06c401f800e4b9200ac0030dee3a9a004c007000615e400487551d4e036407480f706723172009c1df07c602d420f839d018204b2006c06d00f60352004c5811d4e031c00d813b00523baa000c0070002045c1ae800d003a00040648009022a001c08b8d250266000c1ba817d002604bc01a814102d2050c5b78dfb025607e468b82fb104a227c14c87b10f6e1dc42b5401380260034001878f002a14dc73d8da301d900560008009022a00340038117003a032469280130006005408e87050d9a05f43ee813306ea253400f80ff004e1d1c3d8807f065204ac15d83ff01d9009e099880901ba20bc0f582bb07ae03b200fc78f0006001c08b813306ea2a6c3378aa50256410c808801107ae05fc0f587b9010e037200ac007022e00740be800302660dd403c8e4b01fe2a6c09583e30b4607ac17580dc802700040048115001a032409980030222004c01a8141008e04aa009c001001200340038117022a044400e80c90d2e1eec0be8133023a004c01380ff15ae080c051877901ad004e00080c9001204540068111003a1a5c3dd811d004e04cc00989430eee00540b780930256151c2a088e1060617e2009c001001a002408a80310b5200743ee80c90266000c1ba882f10f6004c00f8057094a035a018c0c9114a18d400a812a802720a408c8199109e185c00940278d2e007400381171a4a000c0998375035e01e4725864901fe19bc3fa878707ae04ac24781eb11c20be406e81950135003600080c900060dd4087800d025e00c40b481b7028606e48448bb106fa009a018c3e71a4d00360008009022a001c08b810f019204cc69c800d013a298c692882f10f6007c252817d007500360008007022e0324004811506ba0034001802b80621742006c10f026604440da869716761e240d4823300aa0f5c0d1800d03c2033c7278130804f07dc446401f8002002408a8007022e0324099819b034244dc062806300b5002600080c9000e045c0998003004e002400e8037025e050401a8143082204ac2bc80ff177603f46fd8ab1039e16c2004c0270002043c004812f003e2e92004c001021e009c0048579034603bc07f402780020324017801d02221a5c0038117026615e407f805f1c9604ac3dd863505f20bec024401f87ae03ac0d140058af203fa000c00112a6007c0178003003a1f3c01a87cd076a01c430a8a0f009a217c4e5892300550006000801f005e00743828027000a283c3e783b711d6007405b83b5104e2174437886310120e7400180391412038c04b89ca8073000c0188ea6803f00bc00e8003000200dc4a980070f9a186483c81950af2007c4d08a47143e392c22483b508224ae200fc003000200bc01b8953006a001c0cf87cd0af2007430c9079032a007c3dc86991a6e26944eb8bbb08920ed472f8655152900de00e80810f1e305c0df8ce5213a100c00b403180e61bd2004c0030af2001c60b8287049e1d0409c920f011e3522002c0272229000600183750012000400e800512a600d483c87cd032a) (ReplayFast.packedGroup 4 0xc0038001004a0014008c36d0c2a0962002c00f0006001c0178001004a00142bc83710ee61dc4196901f183641e4279861b0c320ed401a8809075a20bc32a8105000216bc1b8400f800e00041e240078012001c3c7800f0de602fc3588c9f201a29bc07684371126034c60b846a801f000c0008009000e0074196800d006e0db430a804f0012001c069800c800f0004001800f0026001c00084cd0026004400a857906e213047214015801200040758249002a0f5c6598e4306e100560048001099603aa009c009005600460008003001e3974279400f80060024000872f0e86022419640098002000c007801106da022c004400f80060004007872f00220db403a86c90886002463b801c80130004004833d099a130457440118002003c00882a50af2127a008c0010022003c03a801309e6009c09680bb017a04040118e3300de09948f3804480273974001401180021cbc0078009075a0cf4070809f06960e442bc90cd06e1003e0008003065a05243a1801d000e305c0f980010006052400e832d0e860cf400783c50d2e306c83c861b0c320ed407d86b4801f0004006833d065a1a5c0a48c1700e6483c119800f0ed61b62007cc17003a33944538403037e005c84e400d8002000c196901f09e50026004802f002200d4006800e8023)) (q (ReplayFast.packedGroup 2 0x1c0018259005e001c000800d006a0eb400884d50016004c1b88005065a02b41a5800f004a30242f98bba80230094001800700020044003800304b200240128007000200340468611182e006c37c824300e611bc10586e904ba05c416881b104d60e7472b80f300dd004e0018007000200942bc8010800b) (ReplayFast.packedGroup 1 0x600240008025000a002c0048007001a012c002400d800200940018009000a0a94005c36d0c2a164422180be800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477275 : (runProg 6 (evenMask 217) (s2477275,get4 s2477275 0) p2477275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h48 h52 h56 h58 h59 h61 h84 h105 h122 h123 h125 h128 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2477275 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 (R (R Z3312 u96 96) u120 120) 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z808 1),Z4108,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1575,(R (R (R Z2302 u41 41) u61 61) u173 173)⟩,⟨⟨(R u71 Z302 71),Z3635,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1041,Z1757,Z2427⟩,⟨⟨Z487,Z3928,Z487,Z487⟩,Z1269,(R Z1900 u69 69),(R u84 Z2693 84)⟩,⟨⟨Z633,Z4005,Z633,Z633⟩,(R Z1449 u157 157),(R u121 (R u105 Z2102 105) 121),Z2818⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3353,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z875 84),Z4126,(R u84 Z875 84),(R u84 Z875 84)⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),(R Z2351 u48 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3696,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1076 6),Z1796,(R u57 Z2502 57)⟩,⟨⟨Z524,Z3949,Z524,Z524⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1935 70),Z2730⟩,⟨⟨(R u70 Z670 70),Z4025,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1483 32),(R u105 Z2150 105),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3417,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z926 84),(R Z4145 u48 48),(R u84 Z926 84),(R u84 Z926 84)⟩,(R u105 (R u65 Z1684 65) 105),Z2372⟩,⟨⟨Z421,Z3824,Z421,Z421⟩,(R u7 Z1118 7),Z1834,Z2586⟩,⟨⟨Z562,Z3967,Z562,Z562⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1971 7),Z2762⟩,⟨⟨(R u7 Z704 7),Z4060,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1513,(R Z2221 u123 123),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3498,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z991 84),Z4167,(R u84 Z991 84),(R u84 Z991 84)⟩,Z1727,(R Z2406 u48 48)⟩,⟨⟨Z457,Z3910,Z457,Z457⟩,(R u71 Z1155 71),Z1860,Z2630⟩,⟨⟨Z599,Z3987,Z599,Z599⟩,Z1404,Z2005,(R Z2800 u120 120)⟩,⟨⟨(R u32 Z751 32),Z4079,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1539 32),Z2267,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3317,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z830 65),Z4113,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1581 u96 96),(R u105 Z2313 105)⟩,⟨⟨(R u71 Z310 71),Z3644,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1051 u69 69),Z1769,Z2434⟩,⟨⟨Z496,Z3934,Z496,Z496⟩,Z1277,Z1905,Z2706⟩,⟨⟨(R u6 Z642 6),Z4011,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1453 u61 61) u157 157),(R u121 (R u105 Z2109 105) 121),Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3376,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z882 84),Z4131,(R u84 Z882 84),(R u84 Z882 84)⟩,(R u1 Z1644 1),Z2356⟩,⟨⟨(R u1 Z373 1),Z3746,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1091 70),Z1803,Z2541⟩,⟨⟨Z529,Z3955,Z529,Z529⟩,Z1334,(R u70 Z1944 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z677 70),Z4030,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1488,Z2170,(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3441,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z933 84),Z4150,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1698,Z2378⟩,⟨⟨Z428,Z3868,Z428,Z428⟩,(R u7 Z1126 7),Z1839,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z569,Z3973,Z569,Z569⟩,Z1375,(R u7 Z1977 7),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z717 71),Z4065,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1525,Z2255,Z3158⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3506,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u84 Z999 84),Z1736,Z2411⟩,⟨⟨Z466,Z3916,Z466,Z466⟩,(R u56 (R u32 Z1172 32) 56),(R Z1875 u5 5),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z607,Z3993,Z607,Z607⟩,Z1411,(R u56 Z2023 56),(R Z2805 u120 120)⟩,⟨⟨Z778,Z4083,Z778,Z778⟩,(R u32 Z1544 32),Z2271,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3321,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z852,Z4117,Z852,Z852⟩,(R Z1585 u96 96),Z2329⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3661,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1060 6),Z1775,(R u128 Z2477 128)⟩,⟨⟨Z506,Z3938,Z506,Z506⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1915 6),Z2719⟩,⟨⟨(R u6 Z650 6),Z4016,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1462,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2844⟩⟩,⟨⟨⟨Z88,Z3384,Z88,Z88⟩,⟨Z896,Z4135,Z896,Z896⟩,(R u1 Z1656 1),Z2361⟩,⟨⟨(R u1 Z385 1),Z3754,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1099 70),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2560⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3959,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1950 70),(R u56 Z2754 56)⟩,⟨⟨(R u7 Z688 7),Z4051,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1493 32),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3469,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z942,Z4155,Z942,Z942⟩,Z1705,Z2393⟩,⟨⟨Z437,Z3900,Z437,Z437⟩,(R u71 Z1139 71),Z1846,Z2607⟩,⟨⟨Z577,Z3977,Z577,Z577⟩,(R u32 Z1381 32),(R u71 Z1991 71),Z2778⟩,⟨⟨(R u71 Z727 71),(R Z4069 u48 48),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1530 u96 96),Z2259,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3522,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u84 Z1003 84),Z1744,Z2415⟩,⟨⟨Z472,Z3920,Z472,Z472⟩,(R u57 Z1223 57),Z1881,Z2676⟩,⟨⟨Z616,Z3997,Z616,Z616⟩,(R u84 Z1421 84),Z2042,(R u56 Z2809 56)⟩,⟨⟨(R Z791 u96 96),Z4088,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1549,Z2276,(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3327,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z868 u20 20),Z4122,(R Z868 u20 20),(R Z868 u20 20)⟩,(R u32 Z1598 32),Z2337⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3670,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1069 6),Z1784,(R u57 Z2493 57)⟩,⟨⟨Z516,Z3943,Z516,Z516⟩,Z1307,(R u6 Z1923 6),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u70 Z661 70),Z4021,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3390,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z916,(R Z4140 u48 48),Z916,Z916⟩,(R u65 Z1673 65),Z2367⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3816,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1105,Z1828,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z554,(R Z3963 u48 48),Z554,Z554⟩,Z1353,(R u7 Z1962 7),Z2758⟩,⟨⟨(R u7 Z697 7),(R Z4055 u48 48),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1499,(R u105 Z2207 105),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3488,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u84 Z985 84),Z4160,(R u84 Z985 84),(R u84 Z985 84)⟩,Z1716,Z2398⟩,⟨⟨Z446,Z3904,Z446,Z446⟩,(R u71 Z1148 71),Z1850,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z586,Z3983,Z586,Z586⟩,(R u32 Z1388 32),(R u71 Z2000 71),Z2787⟩,⟨⟨Z735,Z4074,Z735,Z735⟩,(R u32 Z1535 32),Z2263,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3611,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1027 u5 5),Z1749,Z2420⟩,⟨⟨Z480,(R Z3924 u48 48),Z480,Z480⟩,(R u57 Z1231 57),Z1889,(R u84 Z2683 84)⟩,⟨⟨Z625,Z4001,Z625,Z625⟩,Z1434,(R u121 (R u105 Z2093 105) 121),(R u56 Z2813 56)⟩,⟨⟨(R u1 Z800 1),Z4104,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1560,(R (R (R Z2297 u41 41) u61 61) u173 173),(R u128 Z3293 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R (R Z3314 u96 96) u120 120) 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z4110,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1576,(R u105 Z2307 105)⟩,⟨⟨(R u71 Z303 71),Z3639,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1043,Z1760,Z2430⟩,⟨⟨Z490,Z3929,Z490,Z490⟩,Z1271,(R Z1901 u69 69),(R Z2694 u120 120)⟩,⟨⟨(R u6 Z635 6),Z4006,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1450 u61 61) u157 157),(R u121 (R u105 Z2104 105) 121),Z2819⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3372,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z4127,Z876,Z876⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),(R Z2352 u48 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3742,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1077 6),Z1798,(R u57 Z2503 57)⟩,⟨⟨Z526,Z3950,Z526,Z526⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1938 70),Z2736⟩,⟨⟨(R u70 Z673 70),Z4026,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1484 32),(R u105 Z2152 105),(R Z2856 u120 120)⟩⟩,⟨⟨⟨Z141,Z3422,Z141,Z141⟩,⟨(R u84 Z928 84),(R Z4146 u48 48),(R u84 Z928 84),(R u84 Z928 84)⟩,Z1693,Z2374⟩,⟨⟨Z424,Z3825,Z424,Z424⟩,(R u7 Z1120 7),Z1836,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z563,Z3968,Z563,Z563⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1973 7),(R u56 Z2764 56)⟩,⟨⟨(R u7 Z706 7),Z4061,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1514,Z2250,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3500,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u84 Z992 84),Z1730,(R Z2407 u48 48)⟩,⟨⟨Z459,Z3911,Z459,Z459⟩,(R u71 Z1156 71),Z1866,Z2639⟩,⟨⟨(R Z601 u5 5),Z3988,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1405,Z2011,(R Z2801 u120 120)⟩,⟨⟨(R Z761 u48 48),Z4080,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1540 32),Z2268,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3318,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z4114,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1582 u96 96),(R u105 Z2315 105)⟩,⟨⟨(R u71 Z311 71),Z3645,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1053 u69 69),Z1771,(R u128 Z2467 128)⟩,⟨⟨Z500,Z3935,Z500,Z500⟩,Z1286,(R u6 Z1909 6),Z2707⟩,⟨⟨(R u6 Z644 6),Z4012,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1454 u61 61) u157 157),(R u105 Z2112 105),Z2824⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3378,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z884 84),(R Z4132 u48 48),(R u84 Z884 84),(R u84 Z884 84)⟩,(R u1 Z1647 1),Z2357⟩,⟨⟨(R u1 Z376 1),Z3749,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1093 70),Z1812,Z2547⟩,⟨⟨Z532,Z3956,Z532,Z532⟩,Z1336,(R u70 Z1946 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z679 70),Z4031,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1490,Z2188,(R u56 Z2869 56)⟩⟩,⟨⟨⟨Z189,Z3443,Z189,Z189⟩,⟨Z935,Z4151,Z935,Z935⟩,Z1699,Z2380⟩,⟨⟨Z431,Z3896,Z431,Z431⟩,(R u7 Z1127 7),Z1840,(R Z2593 u122 122)⟩,⟨⟨Z574,Z3974,Z574,Z574⟩,(R u32 Z1376 32),(R u7 Z1978 7),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z720 71),Z4066,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1526,Z2256,Z3178⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3517,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u84 Z1000 84),Z1741,Z2412⟩,⟨⟨Z468,Z3917,Z468,Z468⟩,(R u56 (R u32 Z1178 32) 56),(R Z1876 u5 5),(R Z2645 u123 123)⟩,⟨⟨Z609,Z3994,Z609,Z609⟩,(R u84 Z1415 84),(R Z2033 u48 48),Z2806⟩,⟨⟨(R Z786 u96 96),Z4084,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1545,Z2272,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3323,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z4118,Z854,Z854⟩,(R u32 Z1589 32),Z2334⟩,⟨⟨Z315,Z3663,Z315,Z315⟩,(R u6 Z1063 6),Z1777,(R u128 Z2481 128)⟩,⟨⟨Z507,Z3940,Z507,Z507⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1918 6),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u6 Z651 6),Z4017,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1468,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2845⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3385,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z4137,Z898,Z898⟩,(R u1 Z1659 1),Z2363⟩,⟨⟨(R (R Z391 u41 41) u137 137),Z3756,(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,(R u70 Z1100 70),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3960,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1951 70),(R u56 Z2755 56)⟩,⟨⟨(R u7 Z691 7),Z4052,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1494 32),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3470,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z950,Z4156,Z950,Z950⟩,Z1707,Z2394⟩,⟨⟨Z440,Z3901,Z440,Z440⟩,(R u71 Z1142 71),Z1847,Z2610⟩,⟨⟨Z578,Z3978,Z578,Z578⟩,(R u32 Z1382 32),(R u71 Z1994 71),Z2784⟩,⟨⟨(R u71 Z729 71),Z4070,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1531 u96 96),Z2260,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3524,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1004,Z1745,Z2416⟩,⟨⟨Z474,Z3921,Z474,Z474⟩,(R u57 Z1225 57),Z1883,(R u84 Z2677 84)⟩,⟨⟨Z618,Z3998,Z618,Z618⟩,(R Z1424 u96 96),Z2048,(R u56 Z2810 56)⟩,⟨⟨Z792,Z4089,Z792,Z792⟩,Z1550,Z2278,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3328,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z871 u20 20),Z4123,(R Z871 u20 20),(R Z871 u20 20)⟩,(R u32 Z1601 32),Z2339⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3689,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1071 6),Z1786,(R u57 Z2496 57)⟩,⟨⟨Z519,Z3944,Z519,Z519⟩,Z1312,(R u6 Z1924 6),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u70 Z664 70),Z4022,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2145 105),Z2850⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3412,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z919 u20 20),(R Z4141 u48 48),(R Z919 u20 20),(R Z919 u20 20)⟩,(R u105 (R u65 Z1675 65) 105),Z2368⟩,⟨⟨(R u65 Z405 65),Z3818,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1110,Z1829,Z2579⟩,⟨⟨Z555,(R Z3964 u48 48),Z555,Z555⟩,Z1354,(R u7 Z1965 7),Z2759⟩,⟨⟨(R u7 Z700 7),Z4056,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1500,(R u105 Z2209 105),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3489,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u84 Z986 84),Z4161,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1720,Z2399⟩,⟨⟨Z450,Z3907,Z450,Z450⟩,(R u71 Z1150 71),Z1851,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z590,Z3984,Z590,Z590⟩,Z1391,(R u71 Z2002 71),Z2788⟩,⟨⟨Z739,Z4075,Z739,Z739⟩,(R u32 Z1536 32),Z2264,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3613,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1035,Z1751,Z2422⟩,⟨⟨Z481,Z3925,Z481,Z481⟩,(R u57 Z1232 57),Z1890,Z2687⟩,⟨⟨(R Z627 u69 69),Z4002,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1436,(R u121 (R u105 Z2096 105) 121),(R u56 Z2814 56)⟩,⟨⟨(R u1 Z802 1),(R Z4105 u48 48),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1571,(R (R Z2298 u41 41) u173 173),(R u128 Z3296 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R (R Z3315 u96 96) u120 120) 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z4111,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1578,(R u105 Z2309 105)⟩,⟨⟨(R u71 Z308 71),Z3641,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1045,Z1763,Z2432⟩,⟨⟨Z493,Z3930,Z493,Z493⟩,Z1274,(R Z1903 u69 69),Z2700⟩,⟨⟨(R u6 Z638 6),Z4009,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1451 u61 61) u157 157),(R u121 (R u105 Z2106 105) 121),Z2820⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3373,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z878,Z4129,Z878,Z878⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),(R Z2353 u48 48)⟩,⟨⟨Z368,Z3743,Z368,Z368⟩,(R u70 Z1086 70),Z1799,(R u57 Z2505 57)⟩,⟨⟨Z527,Z3951,Z527,Z527⟩,(R Z1321 u122 122),(R u70 Z1940 70),Z2742⟩,⟨⟨(R u70 Z674 70),Z4027,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1485 32),Z2158,(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3425,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z929 84),Z4147,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1695,Z2376⟩,⟨⟨Z425,Z3854,Z425,Z425⟩,(R u7 Z1122 7),Z1837,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z565,Z3969,Z565,Z565⟩,(R Z1373 u123 123),(R u7 Z1974 7),(R u56 Z2765 56)⟩,⟨⟨(R Z709 u143 143),Z4062,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1516,Z2252,Z3098⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3501,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u84 Z995 84),Z1731,Z2409⟩,⟨⟨Z460,Z3912,Z460,Z460⟩,Z1158,Z1869,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3991,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u84 Z1409 84),(R u56 Z2014 56),(R Z2802 u120 120)⟩,⟨⟨Z769,Z4081,Z769,Z769⟩,(R u32 Z1541 32),Z2269,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3319,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,(R Z4115 u48 48),Z845,Z845⟩,(R Z1583 u96 96),(R u105 Z2320 105)⟩,⟨⟨(R u71 Z312 71),Z3649,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1054 u69 69),Z1772,(R u128 Z2469 128)⟩,⟨⟨Z503,Z3936,Z503,Z503⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1912 6),Z2712⟩,⟨⟨(R u6 Z647 6),Z4013,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1456,Z2117,Z2832⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3380,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z886 84),Z4133,(R u84 Z886 84),(R u84 Z886 84)⟩,(R u1 Z1650 1),Z2358⟩,⟨⟨(R u1 Z379 1),Z3750,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1095 70),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2548⟩,⟨⟨Z533,Z3957,Z533,Z533⟩,Z1339,(R u70 Z1947 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z682,Z4048,Z682,Z682⟩,Z1491,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u56 Z2875 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3445,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,Z4152,Z937,Z937⟩,Z1701,Z2381⟩,⟨⟨Z433,Z3897,Z433,Z433⟩,(R u7 Z1129 7),Z1841,Z2594⟩,⟨⟨Z575,Z3975,Z575,Z575⟩,Z1378,(R Z1979 u167 167),Z2770⟩,⟨⟨(R u71 Z723 71),Z4067,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1528 u96 96),Z2257,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3519,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u84 Z1001 84),Z1742,Z2413⟩,⟨⟨Z469,Z3918,Z469,Z469⟩,(R (R Z1213 u96 96) u120 120),(R Z1878 u5 5),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z610,Z3995,Z610,Z610⟩,(R u84 Z1416 84),Z2038,(R u56 Z2807 56)⟩,⟨⟨(R Z789 u96 96),Z4085,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1546,Z2273,(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3325,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z4120,Z863,Z863⟩,(R u32 Z1590 32),Z2335⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3665,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1065 6),Z1778,Z2483⟩,⟨⟨Z510,Z3941,Z510,Z510⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1920 6),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u6 Z653 6),Z4018,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2846⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3386,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z911,Z4138,Z911,Z911⟩,(R (R Z1661 u41 41) u161 161),Z2365⟩,⟨⟨(R u65 Z396 65),Z3757,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1102 70),Z1826,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3961,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1347 u59 59) u155 155),Z1952,(R u56 Z2756 56)⟩,⟨⟨(R u7 Z694 7),Z4053,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1496 32),(R u105 Z2198 105),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3471,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u84 Z979 84),Z4157,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1710,Z2395⟩,⟨⟨Z442,Z3902,Z442,Z442⟩,(R u71 Z1144 71),Z1848,Z2613⟩,⟨⟨Z579,Z3979,Z579,Z579⟩,Z1385,(R u71 Z1997 71),Z2785⟩,⟨⟨(R u71 Z730 71),Z4071,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1533 u96 96),Z2261,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3602,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1019,Z1746,Z2418⟩,⟨⟨Z477,Z3922,Z477,Z477⟩,(R u57 Z1226 57),Z1884,Z2681⟩,⟨⟨Z619,(R Z3999 u48 48),Z619,Z619⟩,Z1428,(R Z2060 u120 120),(R u56 Z2811 56)⟩,⟨⟨(R u1 Z795 1),Z4102,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1552,Z2280,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3351,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z872 84),(R Z4124 u48 48),(R u84 Z872 84),(R u84 Z872 84)⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2346⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3690,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1073 6),Z1789,(R u57 Z2497 57)⟩,⟨⟨Z521,Z3947,Z521,Z521⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1925 6),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u70 Z667 70),Z4023,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,(R u105 Z2147 105),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3413,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z921 u20 20),(R Z4142 u48 48),(R Z921 u20 20),(R Z921 u20 20)⟩,(R u65 Z1679 65),Z2369⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3820,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u7 Z1113 7),Z1832,Z2580⟩,⟨⟨Z556,Z3965,Z556,Z556⟩,Z1365,(R u7 Z1967 7),Z2760⟩,⟨⟨(R u7 Z701 7),Z4057,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1506,(R u105 Z2211 105),Z3052⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3491,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z987 84),Z4165,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1722,Z2401⟩,⟨⟨Z453,Z3908,Z453,Z453⟩,(R u71 Z1152 71),Z1852,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z592,Z3985,Z592,Z592⟩,(R u32 Z1394 32),(R u71 Z2003 71),Z2796⟩,⟨⟨(R u32 Z742 32),Z4076,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1537 32),Z2265,Z3211⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3632,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1037,Z1752,Z2424⟩,⟨⟨Z484,Z3926,Z484,Z484⟩,(R u57 Z1234 57),Z1892,(R u84 Z2688 84)⟩,⟨⟨(R Z628 u69 69),Z4003,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1439,(R u121 (R u105 Z2098 105) 121),(R u56 Z2815 56)⟩,⟨⟨(R u1 Z804 1),Z4106,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1572,(R (R (R Z2299 u41 41) u61 61) u173 173),(R u128 Z3302 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u128 (R (R Z3316 u96 96) u120 120) 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z4112,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1579,Z2311⟩,⟨⟨(R u71 Z309 71),Z3642,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1048,Z1768,Z2433⟩,⟨⟨Z495,Z3933,Z495,Z495⟩,Z1275,(R Z1904 u69 69),Z2701⟩,⟨⟨(R u6 Z641 6),Z4010,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1452 u61 61) u157 157),(R u121 (R u105 Z2107 105) 121),Z2821⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3375,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z880,Z4130,Z880,Z880⟩,Z1640,(R Z2355 u48 48)⟩,⟨⟨(R u1 Z370 1),Z3745,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1089 70),Z1800,(R u57 Z2506 57)⟩,⟨⟨Z528,Z3952,Z528,Z528⟩,Z1322,(R u70 Z1941 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4029,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,(R Z2169 u122 122),(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3427,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z931 84),Z4148,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1696,Z2377⟩,⟨⟨Z427,Z3866,Z427,Z427⟩,(R u7 Z1124 7),Z1838,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z568,Z3970,Z568,Z568⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1976 7),(R u56 Z2766 56)⟩,⟨⟨(R u71 Z714 71),Z4063,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1517,Z2254,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3505,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u84 Z998 84),Z1733,Z2410⟩,⟨⟨Z463,Z3915,Z463,Z463⟩,Z1163,(R Z1874 u5 5),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z604 u5 5),Z3992,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u84 Z1410 84),(R u56 Z2017 56),(R Z2803 u120 120)⟩,⟨⟨Z772,(R Z4082 u48 48),Z772,Z772⟩,(R u32 Z1543 32),Z2270,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3320,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z850,Z4116,Z850,Z850⟩,(R Z1584 u96 96),(R Z2326 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3651,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1057,Z1773,(R u128 Z2473 128)⟩,⟨⟨Z504,Z3937,Z504,Z504⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1914 6),Z2713⟩,⟨⟨(R u6 Z648 6),Z4014,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1457,Z2135,Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3382,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z889,Z4134,Z889,Z889⟩,(R u1 Z1653 1),Z2359⟩,⟨⟨(R u1 Z382 1),Z3752,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1097 70),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2551⟩,⟨⟨Z539,Z3958,Z539,Z539⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1949 70),Z2753⟩,⟨⟨Z686,Z4049,Z686,Z686⟩,(R u32 Z1492 32),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3446,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z939,Z4153,Z939,Z939⟩,Z1704,Z2382⟩,⟨⟨Z434,Z3898,Z434,Z434⟩,(R u7 Z1130 7),Z1843,Z2606⟩,⟨⟨Z576,Z3976,Z576,Z576⟩,Z1379,(R u71 Z1988 71),Z2771⟩,⟨⟨(R u71 Z726 71),Z4068,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1529 u96 96),Z2258,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3521,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u84 Z1002 84),Z1743,Z2414⟩,⟨⟨Z471,Z3919,Z471,Z471⟩,(R u57 Z1220 57),Z1880,Z2675⟩,⟨⟨Z612,Z3996,Z612,Z612⟩,Z1417,Z2039,(R u56 Z2808 56)⟩,⟨⟨(R Z790 u96 96),Z4087,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1547,Z2274,(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3326,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z866 u20 20),Z4121,(R Z866 u20 20),(R Z866 u20 20)⟩,(R u32 Z1592 32),Z2336⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3668,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1067 6),Z1780,(R u57 Z2490 57)⟩,⟨⟨Z512,Z3942,Z512,Z512⟩,Z1306,(R u6 Z1921 6),(R Z2723 u181 181)⟩,⟨⟨(R Z656 u142 142),Z4020,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2142 u41 41) u58 58) u170 170),Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3388,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z913,Z4139,Z913,Z913⟩,(R u65 Z1670 65),Z2366⟩,⟨⟨(R u65 Z399 65),Z3810,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1103 70),Z1827,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3962,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1348 u59 59) u155 155),Z1958,(R u56 Z2757 56)⟩,⟨⟨(R u7 Z695 7),Z4054,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1497 32),(R u105 Z2200 105),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3472,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u84 Z981 84),Z4159,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1715,Z2396⟩,⟨⟨Z443,Z3903,Z443,Z443⟩,(R u71 Z1146 71),Z1849,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z580,Z3980,Z580,Z580⟩,(R u32 Z1387 32),(R u71 Z1999 71),Z2786⟩,⟨⟨(R u71 Z732 71),Z4072,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1534,Z2262,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3606,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1025 u5 5),Z1748,Z2419⟩,⟨⟨Z478,(R Z3923 u48 48),Z478,Z478⟩,(R u57 Z1229 57),Z1886,(R u84 Z2682 84)⟩,⟨⟨Z622,(R Z4000 u48 48),Z622,Z622⟩,Z1433,(R Z2061 u120 120),(R u56 Z2812 56)⟩,⟨⟨(R u1 Z798 1),Z4103,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1553,Z2285,(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3352,Z35,Z35⟩,⟨(R u84 Z873 84),Z4125,(R u84 Z873 84),(R u84 Z873 84)⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2348⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3691,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1074 6),Z1794,(R u57 Z2499 57)⟩,⟨⟨Z522,Z3948,Z522,Z522⟩,(R (R Z1318 u89 89) u122 122),(R Z1926 u166 166),Z2729⟩,⟨⟨(R u70 Z668 70),(R Z4024 u48 48),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1482 32),(R u105 Z2148 105),(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3415,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z925 84),(R Z4144 u48 48),(R u84 Z925 84),(R u84 Z925 84)⟩,(R u105 (R u65 Z1681 65) 105),Z2371⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3823,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u7 Z1116 7),Z1833,Z2583⟩,⟨⟨Z559,Z3966,Z559,Z559⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1968 7),Z2761⟩,⟨⟨(R u7 Z703 7),Z4058,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1512,Z2214,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3495,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z990 84),Z4166,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1725,(R Z2404 u48 48)⟩,⟨⟨Z454,Z3909,Z454,Z454⟩,(R u71 Z1153 71),Z1854,Z2627⟩,⟨⟨Z596,Z3986,Z596,Z596⟩,(R u84 Z1403 84),(R u71 Z2004 71),Z2797⟩,⟨⟨(R u32 Z745 32),Z4078,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1538 32),Z2266,Z3231⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3633,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1039,Z1754,Z2425⟩,⟨⟨Z486,Z3927,Z486,Z486⟩,(R u57 Z1235 57),Z1895,(R u84 Z2689 84)⟩,⟨⟨(R Z631 u69 69),Z4004,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1440,(R u121 (R u105 Z2100 105) 121),Z2817⟩,⟨⟨(R u1 Z806 1),Z4107,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1573,(R (R (R Z2301 u41 41) u61 61) u173 173),(R u128 (R Z3311 u120 120) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477275 ok2477275)
