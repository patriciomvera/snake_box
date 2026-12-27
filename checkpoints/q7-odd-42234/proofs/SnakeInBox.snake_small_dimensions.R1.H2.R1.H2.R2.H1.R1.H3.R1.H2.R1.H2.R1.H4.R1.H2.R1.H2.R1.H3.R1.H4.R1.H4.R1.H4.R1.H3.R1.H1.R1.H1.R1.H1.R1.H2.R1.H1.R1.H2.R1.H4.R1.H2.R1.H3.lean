import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2108816 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14630920282) (lf 286725) (lf 286725)) (lf 12819226791) (lf 136903762043081) (lf 3326211)) (node (node (lf 927837191354318982) (lf 128657088397396) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228341807) (lf 811075) (lf 3260721)) (node (lf 10604478619) (lf 127008023109831) (lf 7449960523) (lf 3539297)) (node (lf 1368103) (lf 14027448523) (lf 1153054011731804336) (lf 475141))) (node (node (node (lf 1613957) (lf 117657945423896) (lf 1613957) (lf 1613957)) (lf 1387141674337476644) (lf 12765561280206010400794) (lf 3293453)) (node (node (lf 10109185061857406386195) (lf 131956831289446) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 1441185969646010400) (lf 13208364209916567371846) (lf 3506497)) (node (lf 10805813397) (lf 110514274869385) (lf 925741) (lf 3342701)) (node (lf 89464347826474012186542088) (lf 7583965261) (lf 141303956185273) (lf 16643981317))) (node (node (node (lf 6198790635083801870468) (lf 136350717116456) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3825639449) (lf 6241820749) (lf 3326231)) (node (lf 10256524826167014998022) (lf 4899512387) (lf 7047274537) (lf 3162443)) (node (lf 14966595743) (lf 58829979639883) (lf 69826438291535) (lf 3539315)) (node (lf 11678351531) (lf 51132995624981) (lf 2097372) (lf 13422878792))) (node (node (node (lf 918828892453732484) (lf 15435874362) (lf 918828892453732484) (lf 918828892453732484)) (lf 11584834534455803985946) (lf 140202699579599) (lf 3178789)) (node (lf 119309428007061) (lf 47834058006599) (lf 136905372803303) (lf 3473751)) (node (lf 88521290481808) (lf 630853) (lf 140203773485231) (lf 3441023)) (node (lf 3288719403) (lf 1761367) (lf 140754603065534) (lf 17046757502)))) (node (node (node (node (lf 9518817198302440767492) (lf 15704662122) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719401) (lf 119311307448473) (lf 3482023)) (node (node (lf 401425) (lf 119861129461846) (lf 401425) (lf 401425)) (lf 8523341855) (lf 6913024035) (lf 3473717)) (node (lf 6241361947) (lf 8486466157489772093574) (lf 109412288176132714901618730) (lf 3457381)) (node (lf 10846892702916925472774) (lf 13893198023) (lf 1153054011328954544) (lf 14227767301))) (node (node (node (lf 319495) (lf 131951596797976) (lf 319495) (lf 319495)) (lf 11363464596172608667668) (lf 122610379350219) (lf 3244303)) (node (node (lf 29139004497941) (lf 136355146301546) (lf 29139004497941) (lf 29139004497941)) (lf 1597507) (lf 13208364209916567142438) (lf 3490115)) (node (lf 14832607389) (lf 119311039013061) (lf 69826572574827) (lf 3375473)) (node (lf 6789194545579406164104) (lf 941365585509941392) (lf 140754200363192) (lf 1187847))) (node (node (node (lf 368657) (lf 14227767348) (lf 368657) (lf 368657)) (lf 66524279119897) (lf 14832853205) (lf 3473689)) (node (lf 14429708439) (lf 5704851525) (lf 66527500755017) (lf 3178833)) (node (lf 12819095703) (lf 12175328519692063703115) (lf 132507192090855) (lf 3424633)) (node (lf 401453) (lf 1531274456545771540) (lf 2089087) (lf 14362402902))) (node (node (node (lf 647199) (lf 17046683706) (lf 647199) (lf 647199)) (lf 11585104751532957843482) (lf 1144036915530088606) (lf 3375401)) (node (lf 7969822186296669536392) (lf 56630151012419) (lf 136904835915945) (lf 3391835)) (node (lf 6644129827) (lf 14832738507) (lf 9372026984762365821102) (lf 1105925)) (node (lf 3154468903) (lf 1540278906820018198) (lf 17249067257) (lf 11275477032)))) (node (node (node (node (lf 1089541) (lf 16644186232) (lf 1089541) (lf 1089541)) (lf 7583703081) (lf 977398781112287384) (lf 3178761)) (node (node (lf 1450129) (lf 136353804124246) (lf 1450129) (lf 1450129)) (lf 17114325151) (lf 811045) (lf 3391803)) (node (lf 4093878293) (lf 57729796874311) (lf 15772237994) (lf 3408231)) (node (lf 15503532199) (lf 16040714439) (lf 203417839222866) (lf 14630469637))) (node (node (node (lf 1368199) (lf 11274764328) (lf 1368199) (lf 1368199)) (lf 12819308711) (lf 120960977551514) (lf 3490067)) (node (node (lf 83418980732527781374738436) (lf 139654620758136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 6644359235) (lf 130857454854310) (lf 3227975)) (node (lf 4228128799) (lf 8560262142083443769540) (lf 62129856897071) (lf 3482023)) (node (lf 8560118009301034107016) (lf 5704933443) (lf 8523833451) (lf 10201653272))) (node (node (node (lf 1417361) (lf 15704342580) (lf 1417361) (lf 1417361)) (lf 66524279021593) (lf 14832804045) (lf 3195163)) (node (lf 13745439023113) (lf 117111747322053) (lf 7584161833) (lf 3391829)) (node (lf 2214846489) (lf 129207314768067) (lf 140203907735783) (lf 3539321)) (node (lf 11879686315) (lf 121510599237781) (lf 1720444884832075838) (lf 15436144742))) (node (node (node (lf 1433745) (lf 126457259802696) (lf 1433745) (lf 1433745)) (lf 4094124061) (lf 23623073872) (lf 3506473)) (node (lf 32437673631771) (lf 98531217785703672605851654) (lf 132506789159081) (lf 3277149)) (node (lf 2751766563) (lf 990906280989769924) (lf 7584211025) (lf 1089553)) (node (lf 7449468967) (lf 122609976533143) (lf 141304291852528) (lf 1187898)))) (node (node (node (node (lf 565253) (lf 10200973336) (lf 565253) (lf 565253)) (lf 1080961229026328720) (lf 1794139) (lf 3178765)) (node (node (lf 5570207763) (lf 131956025983066) (lf 5570207763) (lf 5570207763)) (lf 4228259873) (lf 565285) (lf 3350935)) (node (lf 10805813403) (lf 12101532530700077023240) (lf 7584178221) (lf 3539303)) (node (lf 26940786663461) (lf 5436465225) (lf 25233924152) (lf 15704342533))) (node (node (node (lf 79790579942186610048679940) (lf 119858042454056) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819161239) (lf 6241869901) (lf 3277077)) (node (lf 1237015) (lf 13624713411) (lf 1908841) (lf 3424585)) (node (lf 10551816850933027127318) (lf 8560262142083443769480) (lf 61030076833871) (lf 3391859)) (node (lf 58827831894059) (lf 5839151123) (lf 8255266875) (lf 1105972))) (node (node (node (lf 1679493) (lf 13422362682) (lf 1679493) (lf 1679493)) (lf 136901614182553) (lf 140202699612375) (lf 3408159)) (node (lf 101715094462613) (lf 954875284611965060) (lf 66528037642313) (lf 3539285)) (node (lf 2214830105) (lf 630859) (lf 140203773485287) (lf 3416479)) (node (lf 12685025453) (lf 990910679573102740) (lf 141304358887615) (lf 16107233392))) (node (node (node (lf 1695879) (lf 139651399532616) (lf 1695879) (lf 1695879)) (lf 4094074909) (lf 23622975520) (lf 3260715)) (node (lf 50031738740763) (lf 127008023060679) (lf 1080992019110232232) (lf 3440993)) (node (lf 3557105701) (lf 7449747535) (lf 13577312605488242360368) (lf 11274616837)) (node (lf 16040468655) (lf 122060220711062) (lf 3219847) (lf 14228267092))))) (node (node (node (node (node (lf 286739) (lf 15435874321) (lf 286739) (lf 286739)) (lf 16040452263) (lf 119311441666201) (lf 3350935)) (node (node (lf 1187857) (lf 131955623329876) (lf 1187857) (lf 1187857)) (lf 4228341791) (lf 811043) (lf 3375413)) (node (lf 1286173) (lf 7896134315035445444742) (lf 7449960491) (lf 3375461)) (node (lf 56627600613411) (lf 14027448519) (lf 1085498367650955440) (lf 1089594))) (node (node (node (lf 1105927) (lf 119856968712216) (lf 1105927) (lf 1105927)) (lf 1387141674337476628) (lf 12765696388745191374874) (lf 3326221)) (node (node (lf 1220629) (lf 136354877866086) (lf 1220629) (lf 1220629)) (lf 1441185969645944864) (lf 13208364209916567371814) (lf 3522881)) (node (lf 14832378013) (lf 119311039013063) (lf 1639371844128178220) (lf 3285391)) (node (lf 89464347826477860678582280) (lf 7583965257) (lf 141303956054201) (lf 16644087928))) (node (node (node (lf 7379382255801213173892) (lf 139649252048936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8120639541) (lf 6241820701) (lf 3375385)) (node (lf 10671562903) (lf 46734412128323) (lf 66528037642343) (lf 3195211)) (node (lf 10671579287) (lf 58829979607107) (lf 69826438291503) (lf 3252619)) (node (lf 1417261) (lf 46734814781461) (lf 2097340) (lf 14227767303))) (node (node (node (lf 253969) (lf 15704342586) (lf 253969) (lf 253969)) (lf 11585104751533025091626) (lf 140202699579551) (lf 3227941)) (node (lf 6789122479188201341064) (lf 56630151028807) (lf 132506789404873) (lf 3490135)) (node (lf 2617548835) (lf 761933) (lf 140203773452495) (lf 3473791)) (node (lf 3288719399) (lf 47834326425623) (lf 140754602934462) (lf 10200743953)))) (node (node (node (node (lf 1597573) (lf 16107044881) (lf 1597573) (lf 1597573)) (lf 7583703087) (lf 136903762026649) (lf 3514795)) (node (node (lf 663569) (lf 126458199326806) (lf 663569) (lf 663569)) (lf 69823216705583) (lf 7181459523) (lf 3506485)) (node (lf 2214830101) (lf 8486466157489704943750) (lf 15973834954) (lf 3506533)) (node (lf 10847144907794593103878) (lf 14966972619) (lf 1007715) (lf 14228168788))) (node (node (node (lf 581639) (lf 136349643374616) (lf 581639) (lf 581639)) (lf 1564857) (lf 122060556427466) (lf 3260687)) (node (node (lf 46732801155093) (lf 139653681234026) (lf 46732801155093) (lf 46732801155093)) (lf 4765294659) (lf 131407277777095) (lf 3178821)) (node (lf 1302559) (lf 128107132035269) (lf 62129856929839) (lf 3408241)) (node (lf 8560081976655523119240) (lf 1080978823360118928) (lf 140754200232120) (lf 1105937))) (node (node (node (lf 630801) (lf 14362001460) (lf 630801) (lf 630801)) (lf 3825541145) (lf 121510733455517) (lf 3490073)) (node (lf 963857191877664902) (lf 5704884293) (lf 66527500754985) (lf 3211601)) (node (lf 14966579351) (lf 129207314784459) (lf 140203907735787) (lf 3449251)) (node (lf 4094009381) (lf 1531270608053633044) (lf 210015244730478) (lf 14630469639))) (node (node (node (lf 647215) (lf 116561655005256) (lf 647215) (lf 647215)) (lf 1548349) (lf 1144036915530023070) (lf 3408169)) (node (lf 7969822190145161576584) (lf 56630687883331) (lf 128108608430249) (lf 3440987)) (node (lf 10699552938607316860963) (lf 14027432133) (lf 9372026984762097385646) (lf 1089543)) (node (lf 4228243499) (lf 188022327394326) (lf 17249067249) (lf 426001)))) (node (node (node (node (lf 73733) (lf 17046683665) (lf 73733) (lf 73733)) (lf 91882494582086001678942224) (lf 1117012018962530456) (lf 3211529)) (node (node (lf 1712273) (lf 139652339056726) (lf 1712273) (lf 1712273)) (lf 139650795946142) (lf 6644342821) (lf 3440955)) (node (lf 6241361941) (lf 57729796874309) (lf 130857655943338) (lf 3424615)) (node (lf 15503581351) (lf 16040845519) (lf 2039929) (lf 14630821978))) (node (node (node (lf 1630343) (lf 109962437656616) (lf 1630343) (lf 1630343)) (lf 1564839) (lf 122060489179290) (lf 3178773)) (node (lf 117108525703317) (lf 6644392003) (lf 127558852591782) (lf 3342663)) (node (lf 2080595991) (lf 7969930299079227113608) (lf 69826572574799) (lf 3506545)) (node (lf 1400875) (lf 5704933395) (lf 8523833435) (lf 11274616839))) (node (node (node (lf 1679505) (lf 16107044916) (lf 1679505) (lf 1679505)) (lf 12416524441) (lf 14832803997) (lf 3244315)) (node (lf 10330428900450345598996) (lf 918844288368394372) (lf 8121032777) (lf 3424597)) (node (lf 2214846489) (lf 981897982156300482) (lf 132507192058063) (lf 3187075)) (node (lf 11611234469) (lf 119311307415701) (lf 210015244632126) (lf 15704342535))) (node (node (node (lf 1695889) (lf 128656283091016) (lf 1695889) (lf 1695889)) (lf 33539064504365) (lf 193520221159456) (lf 3522857)) (node (lf 32437539397651) (lf 118210990497987) (lf 136904835670185) (lf 3318163)) (node (lf 3557072931) (lf 1695823) (lf 7584210993) (lf 1187973)) (node (lf 7449600047) (lf 122060287959238) (lf 3162371) (lf 13422362641)))) (node (node (node (node (lf 1122437) (lf 10201022488) (lf 1122437) (lf 1122437)) (lf 33538930286629) (lf 51133398278171) (lf 3195149)) (node (node (lf 1812127763) (lf 136354072559706) (lf 1812127763) (lf 1812127763)) (lf 4094107681) (lf 1603338648525766692) (lf 3375425)) (node (lf 10537361557) (lf 12101532530700077006856) (lf 876621) (lf 3391851)) (node (lf 31338833174565) (lf 7583965263) (lf 206716307046456) (lf 15704563818))) (node (node (node (lf 79791760533807327459983364) (lf 126455112319016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 104465954029718) (lf 6241869853) (lf 3211543)) (node (lf 47830433718291) (lf 13624729795) (lf 7584161895) (lf 3457353)) (node (lf 10805829787) (lf 8560262142083443753096) (lf 61030076833839) (lf 3424627)) (node (lf 58827831861283) (lf 6107586627) (lf 8255135803) (lf 475143))) (node (node (node (lf 1417373) (lf 14227767354) (lf 1417373) (lf 1417373)) (lf 136351858360472) (lf 122610245099679) (lf 3490079)) (node (lf 119307280507017) (lf 1630279) (lf 66528037642281) (lf 3359063)) (node (lf 270365) (lf 5436448837) (lf 131407411994831) (lf 3359103)) (node (lf 12684992677) (lf 120960776315028) (lf 141304358756543) (lf 16643981319))) (node (node (node (lf 1433759) (lf 117661971955796) (lf 1433759) (lf 1433759)) (lf 11658617006051033448476) (lf 193520221159456) (lf 3309867)) (node (lf 50031738707987) (lf 118211393151171) (lf 1117020816129196200) (lf 3473761)) (node (lf 3557138469) (lf 5302214727) (lf 141303419363561) (lf 11275378728)) (node (lf 11745452199) (lf 119311441764553) (lf 3227907) (lf 14362001425))))) (node (node (node (node (node (lf 548883) (lf 15436226662) (lf 548883) (lf 548883)) (lf 16040583343) (lf 136903762043033) (lf 3416479)) (node (node (lf 139273) (lf 136353669906516) (lf 139273) (lf 139273)) (lf 8523341883) (lf 7181492323) (lf 3391797)) (node (lf 2214830107) (lf 8486430125394151096454) (lf 7181262891) (lf 3391845)) (node (lf 56628003282983) (lf 14966989007) (lf 1153054011731607728) (lf 13422362629))) (node (node (node (lf 73735) (lf 126454038577176) (lf 73735) (lf 73735)) (lf 1387139475112755220) (lf 12765696388745191309338) (lf 3162383)) (node (node (lf 29138736029715) (lf 139653412798566) (lf 29138736029715) (lf 29138736029715)) (lf 1441185969377509408) (lf 108202919607636519910162470) (lf 3547567)) (node (lf 12684861589) (lf 128107668906183) (lf 1957999) (lf 3309935)) (node (lf 89464347826477860678565896) (lf 101553901283135817486237712) (lf 136904835801273) (lf 17046683653))) (node (node (node (lf 7379454313395251101828) (lf 475188) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 31339638497305) (lf 12839352759550854397980) (lf 3408153)) (node (lf 118208171548823) (lf 5704818755) (lf 62129454243913) (lf 3244363)) (node (lf 12819095707) (lf 12175256455500821782594) (lf 110620845065368920025317422) (lf 3375481)) (node (lf 3020251173) (lf 51132995510293) (lf 17181671612) (lf 14228185172))) (node (node (node (lf 385041) (lf 16107044922) (lf 385041) (lf 385041)) (lf 11585104751533025091610) (lf 1144036915530088654) (lf 3211559)) (node (lf 7969714099905612644488) (lf 56630687899719) (lf 132506789404841) (lf 3539287)) (node (lf 2885984291) (lf 14027432139) (lf 140203773452463) (lf 3506559)) (node (lf 4228259887) (lf 188022327492678) (lf 1153061708313116862) (lf 10201735192)))) (node (node (node (node (lf 1597575) (lf 16107315312) (lf 1597575) (lf 1597575)) (lf 3288703017) (lf 136903761928345) (lf 3547567)) (node (node (lf 1187977) (lf 128657222615126) (lf 1187977) (lf 1187977)) (lf 69823216705567) (lf 7047241797) (lf 3522869)) (node (lf 4093911069) (lf 1646665) (lf 15973834922) (lf 3539301)) (node (lf 11745435815) (lf 16040714443) (lf 1007699) (lf 14362001413))) (node (node (node (lf 1122439) (lf 139648178307096) (lf 1122439) (lf 1122439)) (lf 1515687) (lf 122060556427418) (lf 3293455)) (node (node (lf 46732801187861) (lf 136355548954736) (lf 46732801187861) (lf 46732801187861)) (lf 5033746499) (lf 131407277777063) (lf 3162439)) (node (lf 2214846491) (lf 128107668906181) (lf 69826572574823) (lf 3441009)) (node (lf 8560118005452542083208) (lf 5839167571) (lf 136904768684216) (lf 1187975))) (node (node (node (lf 9887797121271134814212) (lf 14630469684) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8120639529) (lf 14832853197) (lf 3522841)) (node (lf 1253401) (lf 97926090784102505085681668) (lf 8121098345) (lf 3342673)) (node (lf 14966841503) (lf 120410416439491) (lf 132507192090831) (lf 3473785)) (node (lf 368677) (lf 1531274456545656852) (lf 1720444884832075838) (lf 14630838362))) (node (node (node (lf 9961593105864873607174) (lf 117661166649416) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094124085) (lf 1144036915261587614) (lf 3424553)) (node (lf 7969822190145161560200) (lf 56630687948871) (lf 136905372803273) (lf 3490139)) (node (lf 1351717) (lf 14832771277) (lf 9372022478413690945710) (lf 1106053)) (node (lf 7449468971) (lf 122610110881991) (lf 141304358969585) (lf 1187892)))) (node (node (node (node (lf 172037) (lf 17046839422) (lf 172037) (lf 172037)) (lf 132503030849709) (lf 1117012018962432152) (lf 3227913)) (node (node (lf 1543675923) (lf 126458467762266) (lf 1543675923) (lf 1543675923)) (lf 4228325425) (lf 860229) (lf 3522875)) (node (lf 6241624093) (lf 12101532530700077023300) (lf 925803) (lf 3457383)) (node (lf 1035923583082487942) (lf 1712209) (lf 25233924200) (lf 15435874309))) (node (node (node (lf 1122313) (lf 116559507521576) (lf 1122313) (lf 1122313)) (lf 1564823) (lf 1810525) (lf 3195157)) (node (lf 85772108734596) (lf 97322144410151951708749891) (lf 1071984270166769830) (lf 3375433)) (node (lf 4228112411) (lf 8560226109437932765320) (lf 69826572574767) (lf 3539313)) (node (lf 25841543503907) (lf 6107619411) (lf 8523833403) (lf 11275395112))) (node (node (node (lf 1286277) (lf 16643981364) (lf 1286277) (lf 1286277)) (lf 16711622825) (lf 995415378645057692) (lf 3277083)) (node (lf 10330428900450345598984) (lf 954873085387358340) (lf 8121032745) (lf 3473749)) (node (lf 270367) (lf 1053955576194228418) (lf 140203907735759) (lf 3219847)) (node (lf 12684992683) (lf 121510330671253) (lf 1720444884832075838) (lf 15704580202))) (node (node (node (lf 1302663) (lf 131954818023496) (lf 1302663) (lf 1302663)) (lf 33539064504349) (lf 23623073824) (lf 3162411)) (node (lf 50031738724379) (lf 127007083520195) (lf 1117024664621465800) (lf 3375457)) (node (lf 29140078370853) (lf 5436465227) (lf 62129856716849) (lf 10200743941)) (node (lf 11879702699) (lf 122060287959190) (lf 3187075) (lf 13422960712)))) (node (node (node (node (lf 1220741) (lf 109961363914776) (lf 1220741) (lf 1220741)) (lf 31339638464533) (lf 50033349713947) (lf 3244301)) (node (node (lf 5570224147) (lf 139652607492186) (lf 5570224147) (lf 5570224147)) (lf 4094042145) (lf 1892455) (lf 3408193)) (node (lf 12684861595) (lf 119310502125765) (lf 876589) (lf 3178861)) (node (lf 57727649128485) (lf 5436448841) (lf 206716307046456) (lf 16107044869))) (node (node (node (lf 79791760605864921497911300) (lf 128654135607336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1515577) (lf 51133398294605) (lf 3227927)) (node (lf 47830836387863) (lf 111063963566275) (lf 8121032807) (lf 3490121)) (node (lf 10805829783) (lf 1663051) (lf 69826438324303) (lf 3473779)) (node (lf 10994736874783114616866) (lf 6107586579) (lf 13946306040904549089338) (lf 1105978))) (node (node (node (lf 1679517) (lf 14362001466) (lf 1679517) (lf 1679517)) (lf 34638710399019) (lf 140202699612367) (lf 3522847)) (node (lf 119309428007063) (lf 47833655337027) (lf 62129453998121) (lf 3408215)) (node (lf 270361) (lf 6241787981) (lf 131407411994799) (lf 3383707)) (node (lf 846773498580123812) (lf 118761551593620) (lf 140203773386943) (lf 16644104312))) (node (node (node (lf 1695903) (lf 119860995244116) (lf 1695903) (lf 1695903)) (lf 12684984476) (lf 843875) (lf 3178801)) (node (lf 10404224882845128286226) (lf 127007486173379) (lf 1117024664621220008) (lf 3490145)) (node (lf 88253503491431971867082756) (lf 7449731147) (lf 141303419314385) (lf 425989)) (node (lf 12819226795) (lf 136903762043093) (lf 3260675) (lf 14362484822))))) (node (node (node (node (node (lf 548899) (lf 15704342545) (lf 548899) (lf 548899)) (lf 1450033) (lf 136903762026697) (lf 3449251)) (node (node (lf 270353) (lf 139652204838996) (lf 270353) (lf 270353)) (lf 8523341871) (lf 6913024067) (lf 3424565)) (node (lf 1946378261) (lf 8486466154191170060422) (lf 61030076801099) (lf 3424613)) (node (lf 56628003266595) (lf 16040730831) (lf 9445818464106941382832) (lf 13422862408))) (node (node (node (lf 188423) (lf 128653061865496) (lf 188423) (lf 188423)) (lf 1387141674136010772) (lf 12765696388194831515674) (lf 3211535)) (node (node (lf 46732801122323) (lf 131957099724906) (lf 46732801122323) (lf 46732801122323)) (lf 1441184869865881632) (lf 13208337187768711561254) (lf 3424579)) (node (lf 14832345237) (lf 128106595147913) (lf 62129856929895) (lf 3342703)) (node (lf 128104447402121) (lf 132505178595529) (lf 140754200363224) (lf 17046741118))) (node (node (node (lf 237585) (lf 13422362676) (lf 237585) (lf 237585)) (lf 66524279119913) (lf 121510733455565) (lf 3424537)) (node (lf 14429659287) (lf 5167980613) (lf 62129454243881) (lf 3342667)) (node (lf 14966579355) (lf 12175328513094859710530) (lf 110621361574202983892762670) (lf 3408249)) (node (lf 3288703013) (lf 1531274456545771588) (lf 1802428) (lf 14362001415))) (node (node (node (lf 647185) (lf 16643981370) (lf 647185) (lf 647185)) (lf 11585104750433446215706) (lf 1004422578034032798) (lf 3227943)) (node (lf 7969822190145161576596) (lf 47834057990211) (lf 136904835915977) (lf 3359067)) (node (lf 2886000675) (lf 13758980293) (lf 8855513644349823500462) (lf 3539327)) (node (lf 7449485359) (lf 188022327492630) (lf 140203706269886) (lf 11274616849)))) (node (node (node (node (lf 13020217476) (lf 16643981329) (lf 13020217476) (lf 13020217476)) (lf 7583703085) (lf 1117012018962530504) (lf 3383707)) (node (node (lf 1319057) (lf 131955757547606) (lf 1319057) (lf 1319057)) (lf 17114325167) (lf 7047241765) (lf 3359035)) (node (lf 6241394717) (lf 44535120453701) (lf 130857655943338) (lf 3359079)) (node (lf 127005338443943) (lf 14966972615) (lf 811091) (lf 14362386518))) (node (node (node (lf 1237127) (lf 11274715176) (lf 1237127) (lf 1237127)) (lf 1515671) (lf 999920078253801626) (lf 3326223)) (node (node (lf 83417800140907063963435012) (lf 139654083887216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 5570617411) (lf 130857454854342) (lf 3211591)) (node (lf 2214846487) (lf 128106595131529) (lf 62129856897103) (lf 3457393)) (node (lf 8560118009301034123400) (lf 6107603027) (lf 1153058409375531192) (lf 10200743943))) (node (node (node (lf 1286289) (lf 15435874356) (lf 1286289) (lf 1286289)) (lf 8120639513) (lf 14832853149) (lf 3162395)) (node (lf 18143619768341) (lf 117111478853827) (lf 7584161865) (lf 3375445)) (node (lf 1318945) (lf 129207314800843) (lf 132507192090799) (lf 3506553)) (node (lf 499757) (lf 121510599237829) (lf 210015244730430) (lf 15435874311))) (node (node (node (lf 1302673) (lf 119860189937736) (lf 1302673) (lf 1302673)) (lf 4094124077) (lf 6241787937) (lf 3457321)) (node (lf 1269787) (lf 98530627489893313900199942) (lf 136905372803241) (lf 3178845)) (node (lf 29139809902627) (lf 14832738501) (lf 1974385) (lf 1187845)) (node (lf 4228243495) (lf 122610110881943) (lf 17249018097) (lf 475153)))) (node (node (node (node (lf 303109) (lf 92369177608216) (lf 303109) (lf 303109)) (lf 132503030833321) (lf 1117012018828214424) (lf 3326217)) (node (node (lf 1812111379) (lf 128657491050586) (lf 1812111379) (lf 1812111379)) (lf 4228325409) (lf 7046996005) (lf 3277117)) (node (lf 85837127663781805736280084) (lf 12101532526851584983048) (lf 7584178253) (lf 3506535)) (node (lf 1384489) (lf 5436465229) (lf 206716307046456) (lf 15436128358))) (node (node (node (lf 40134926082057) (lf 117659019165736) (lf 40134926082057) (lf 40134926082057)) (lf 1368215) (lf 6241869909) (lf 3227925)) (node (lf 116558702747780) (lf 13356277955) (lf 130857387475110) (lf 3408201)) (node (lf 4228112407) (lf 8560262138234951729288) (lf 69826438324327) (lf 3359091)) (node (lf 58827831877675) (lf 5839151171) (lf 8255266907) (lf 425991))) (node (node (node (lf 1417349) (lf 17046683700) (lf 1417349) (lf 1417349)) (lf 16711622809) (lf 122610245099727) (lf 3391773)) (node (lf 10330428900450345582600) (lf 954875284410613892) (lf 7047028777) (lf 3490133)) (node (lf 2214830105) (lf 5436448843) (lf 140203907735727) (lf 3277179)) (node (lf 11879686309) (lf 120960776315076) (lf 141304358887647) (lf 16107044871))) (node (node (node (lf 1433735) (lf 136352864600136) (lf 1433735) (lf 1433735)) (lf 4094074925) (lf 193520221159456) (lf 3244331)) (node (lf 32437673615379) (lf 118211393167559) (lf 1117024664621465768) (lf 3408225)) (node (lf 3020234789) (lf 5436465223) (lf 7583965233) (lf 10201636888)) (node (lf 12819243183) (lf 118761685827734) (lf 3195139) (lf 14227767313)))) (node (node (node (node (lf 1351813) (lf 116558433779736) (lf 1351813) (lf 1351813)) (lf 33538661720085) (lf 12765696388745191374922) (lf 3260685)) (node (node (lf 5570256915) (lf 128658296356966) (lf 5570256915) (lf 5570256915)) (lf 1441185969646010416) (lf 61029808136231) (lf 3440961)) (node (lf 14832345243) (lf 128106595147973) (lf 925773) (lf 3309933)) (node (lf 89464347826477860678582308) (lf 62127843418185) (lf 141303956185305) (lf 16107217008))) (node (node (node (lf 110512261243017) (lf 131952670539816) (lf 110512261243017) (lf 110512261243017)) (lf 3825639465) (lf 51133398294557) (lf 3277079)) (node (lf 47830836371475) (lf 1613893) (lf 7047274569) (lf 3539273)) (node (lf 12819112095) (lf 58829979623499) (lf 69826438324271) (lf 3506547)) (node (lf 129204361732267) (lf 1744981) (lf 17248788669) (lf 13422362631))) (node (node (node (lf 1679533) (lf 14630469690) (lf 1679533) (lf 1679533)) (lf 33539064422427) (lf 140202699612319) (lf 3391779)) (node (lf 119307280490633) (lf 56629748359235) (lf 66527500509225) (lf 3424599)) (node (lf 88521290514576) (lf 663629) (lf 140203773485263) (lf 3408255)) (node (lf 1433647) (lf 120960574849172) (lf 140754603065566) (lf 17046683655))) (node (node (node (lf 1695919) (lf 126458065109076) (lf 1695919) (lf 1695919)) (lf 1564735) (lf 876643) (lf 3244337)) (node (lf 10404368998033204142098) (lf 127008023044291) (lf 1925227) (lf 3514795)) (node (lf 11544076420) (lf 7449731143) (lf 1153054011731804368) (lf 1089588)) (node (lf 16040452267) (lf 119311441764505) (lf 3293443) (lf 14630469649))))))
set_option maxRecDepth 524288 in
private def p2108816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b40b9817b001217cc28d85f5148718640264a418ada161251fc0930122162251ec47f0126024428a880d0b12154425c84a1100928ee28a880c9473024c04885510b0528de200840d0ffa1f9451ac3ad146702ac1e44a3184921662517c3e5079628b616d82bf066923862fa88e094570b941f247258b2a02ac392874e94531334406472592ba0f22316c0ab0445151603685450c5a1bcc3924343836e06ec211841f01ea03ec1a1833f11b5289e14285d08d831d4c3604a2585720d9c16b4a2388fa11fc4518549115128860c881ae943f0dbc16b4a0f941e133c2688832943b12ec4454a1b805e00cc1fc87c89433024c2c44a1789ae21e250ac4d70f0d284e122803701ad284644983fd110d283e43a84d7107d2836505887109ae20ea505c4bf098220ca504c4330856113c08048e9889e23a2503c3ff07ed28162a8857e940716cc2e749ff848616624fdc9030b2927a630286f708e9277e3b089ab9322165235dc7310d75252e4a58980933b253c3a3494b8dae165c305874e852b26ac3ba87a1129608f414a85a9133a16aa385c60b0e150a5614a89df0f4a16d43c0497b84ae16aa4a5c2950b16006400b801512f612e44a5877c938f1b543048709093525ee14a858d0f4226ac3ba8019002e00544e3877d044a1a2c30586d70b5a102c4bd49df8bd21e824e3c9fb0f410a563d089ff052a26ac3ba88ef13be267625c80190026102c20684050f121e143c6899d130123be11e85a8852b27fc3d0877d11de12e411f877909d213cc27787950f0a1e744e887050c0a1cac2f487a50a5a0e8c2bc829513d123be11e89ab0eea280c3c685ad081a271c3c286d10c0a1bdc2f785e90f3a1e941d188ef052e11e2501c9ab0eea280620285ac93ff1e844ff89ab0eea28043c682570032004c2d484b90b5610344e38785133b1b4436a86050c121adc384899d0635271e20589c6940326ac3ba840513f616aa4ffc7a10efa005c00a85e90f4a08943c089fd8d0627b61428982933b27b44ce49fb9356095c3ba49f98b9e27de49583e493eb1d2c36f49f38eba1b6a4f8c3a30da2181437b847091df102c3c4898111de173a4f7c211034927b625c84e113d727443ca49e9897213a43ca89d10a5a1c242e686090ec5279e0a780ea93cb060425449e3890a130c4f0c2e5094118be22485c68c0701b4301862e8aeb0a942ba847893bf08f42d549b193620f324eec6d10eb21bda4a6c01900260e8c262894c93b710d42e045c5854210d413585c493b30adc18249d78a82172a4eac3a308f1274e25c85888ce71834339466d8e9619b24e8c019002e24e24e7c58f07c9273629689cb88fa12824e4c47d094d271e4c08788938b11f429684bb0945270e0c884b0938311844dfc5630bbd26f617c84ae9377172c4dcc9430de926de00b80150026035c11489b5933e19124b5c5e112d6178a4d5c15d135526ce100808093631b4c4d7c47b135b181c37c49ab935609043be48ef91de1d6a4d5c0150026035c32286050d0a26a6497877c934f13842d349a5933e1a724d0c64b0c1626824d1c3790b9526863a78598933f1d64342499d87461e724cdc7590e09266637f864a932f263c2cb499589da169a4c9c2b707ad264630387488c9f1d4c327498f8e921d2c34f498d8eaa19424c5c9830d0526262cc8987928a173a4c2c5330b95260e307875b0b9d260600c801512f925fe13585c292fb0eb41e5497b87961e22337c6090cdd25e622b834f086525de2a885e092eb0ff42d5491f8032005448f497387fa0fda49bc9370cdd25c622d83f892df1494258496d92ce0882346c60d0d1925ae2318557010125964b286d092d3183c3ad85cc92cf1a144b2c60512c71d1c2cc49618b361d1c4afc7590d0a08924aec60b0dad256e1e589598e121cc436a4957844a255636b89538dfe1a2a4a8c6b7129f1d64368494d8a5a0c6c2e689430d69252e112849b129323f434449478a5a16742e689458e8a250e3ae875a9283128449fc9130e8924f622c83f892770b8c250493988fa126a49bc7310e9924d63ad860f0e8a16623b4c7690022003a499c06d031618a4333c7430ccd1a3e307868e9263138c2a884b4925f005c00a8224925b0be448e46bd8c161af2495c6df0e961d82494c2f90965249e3a186b0924b12142c84923876a248617683e4923f0ebc1e5491d87f60fda48dc59b120324043424919875e1e2248bc2f909ce12ca48ac6550cf31c8c33c49138eba1c3a488c2c90935243e1b485c0921b0ff41fa490b8722081404049098bda177a483c3c705b60afc15e49058aaa17ac2ef49038e0a24063ac874691ff1cc438a48f58c3223d247ec6090e1123ee2c688f985920f1a47bc8ef0db523d6290804c91e7152c2f048f1814e0f22477c60f0d9d23b630788eb8db60f9246cc00902f62362474c44d00c1239e2f485e291cb189c2fcc04d0bf2186a471c527094523862f9800891bf0d4428848dd815a236e00488d9809a17cc3a9861891af18943a986c891ab0d3c22e842a91a70be41f948d1869a0af2467c00900da17dc3aa8626919b189c03648cb8e6e1d743a248c98572142a463c25301d5231606383f69187130c2cb48c185f222fe0c884b2917b13342cb48bb8986165245cc84f0986214a45bc8b5114612ec45648b5897a133445048b3803a046c080806f00c1) (ReplayFast.packedGroup 6 0x2b1e06380ea920f093c2cc460b80e601bc236806f00e6119c21487f90ffa2b1c3058811086a1eb43b987ed001e27fc1d687450e8e183c30286db0da2241c1f2460b8ff210d430585e90b521ff421a87ad0ee6168c56f8559100a23dc3fa8325065a0af40074adf80e2014456ec1c10a25182e12b87f90fca10443f6823d146e02ac36b860b0d162b06560822295b71b743ac87388b4712e42d149e993d21b4247bc3ad05ca0b241f288f7078d28662f484b9097613042d4880d0fd2286412c8a2f0fca2b6605587ec955f16642ca823d049a12e45574ad7811e023411e824f159f03ac3f24ac78ff21ff45678811158e10d4047808d15aa1f9407580e5047a028c2cc899d154d2b56127815d0b3211d44d6c9ad0e912b3e039806f159e17a42364acf959e16aa49cc4b905b6024c04682e50fea0ccc15f817912712b4e10881a2959f1ff421a8acf0fd92b4636d860f0dea11d2567c7f915962b3612b87e4959702ac55386d10c0a1bdc53c4ac78ffa1fe421a807300de02e42368acb102217a42d587ed158e08f43f280ab154e1b440ae86050c8a034a565c7fd01720eb41f386db0c1e1fb4564c74513fd2b1e047808d009e1dcc12b80b701d92b1619d87f4958727cc3a24ac184da1fc255bc3390fe92aae30780b90db60f9a520c07100a207042864a19812602442a585848b47202452080dd101211fc50c8515101a13b43fa89110ff2168c55b83b510012866381860f155613b450c87f4957f0b2455ec3ad078d2aae2cf85c1086a203438286050dee2aac3fc84070fea2aee1d18470955710d438486090daa0eb41e382c914cb1fd451b87ec945f20245558a2f09da28ea517ca2f0bd229944044ab98a4a1282556c091011a09545104a2f9556101c3fc8809102a16c45178aad101a2ace29485ca955b2ac44044a2f875a024c046875b0ec2183c30386cf0dbe28ba516ca2d07c92aae40487f5155a20245558a418a2a29044064aab8fea2acc1da88011012037455587f914762ade20587e50fea1a8c40485ed08fe024c04885890b0a13bc27085250fd2201401b82e509421c3c30786b5062e0afc55ac44907bd2ace4048a3b0b47168c520c8090126024403980711562167c51ec4e11481168e2d18809012602442f685a909c2201417285850a4a28f438a86090dc20f9250cc5ed0e1e2862556c4b9099e2aca555c47f15691a8e06e880908fe028c35187e515561fe45568405081a1ff43fa8ab5875a0b241e586d50c121c24488851509722ace4068ab18bde2992556c8111012037435187e515561fe423f8aad0ffa100c3fa89fb89a627ec4884aad9022202406e86a30fca2aac1f0840f061a202406e86a30fca2aac05180e10122023455684b909aa2abe25e87e914422012556c7f9075a1ea43b780830b2a1d143a3860f0c0a1b6c3ad86d1154e0f2c28d843508860b1428e8515009a203430c8a8b0bea205435685b10b960f9429e853705e12aae05180930122102c20483d110221fb43fa84d30b2a1d143a3860f0c0a1d6c3428515101a2a2c40a85b10b96149429b8583100a13943f4824d04522aa613585c6954f0eb41e4415382a611e250cc80908fe024c0488a190b0a138429289e110092a96048808d047a2882465c5911196166a550c053009e2a824acc95907992a8e0ae89d495430f4422a4a9f886a11d254ec35508652a6e14285ce953317ac2e14a95850a05741504a8b8bd61702351c0cd009e1dcc05a460d8c1a1a8a539c5370941037640480dd0c0a1c445458811153211fc0b68a9514e52a6654585a310212a5e0ae80d2952b024404681a90362060425c84ef09d220344718804892f0244046849695170374302874715152a4e4028a91897a1652547c4b90b292a3629b84a2951705b4048808d150e1fa42ca84b903622a2611e8598950f13542ca4a8585820b7418b4a83876e23820acc15908e92a0621a82bf07bd29fe3a48a7d8c0e29ee37c8a7982ba11d253bc44314eb0ec41d988da81bb0374539c7e914e305e43f64a6f89c229b62f785a88b4720242d185a514c929ae2f785c094d317a42e04a6788921702532ca3f1475292e20083fd0fea0b243fc40dd81ba20140b688090122023452581910355298e00486650bef1d542fb4a6182ba0a9a52ec15b11cb239403641cb8396071c15340dd9012037451d449784aa06c206ec6d102da202424b80dd14ba168c40885950e8a183c3ad85eb102a297e29b85b10b950d1628483590689297623f8091011a06a40d881810b3e20442ca87450c1e1c3c251853714b717ac40a40dd893a1b440b6880908fe024c048808d00e601c424b851d0a3616142c485250ada13bc27888110b86170406e81a90302128c52cc70f1493183c3a2859481bb09ac40887f50da2125c0cb87390d0a11fc11e859b0e8a183c38784a30942058c17282df0ffa037422483ff10021f942db85910f521dbc04183bd001217cc2fa86190cc201340be897d8152088a06ec7f505ca1ff416d87f914920fe406e8416892f12f425f849710221fd42038401081a1fb43fc87fd0fca02ac4be4a5782ba11e252ac26d0541294e1218a5184da0882527ca3b101129362f585889497139451d4a4985920b943fe845910020ebc21b83c6948f15442c24a4588fe166c3a287470c1e181439b86850b22088c11083b30762)) (q (ReplayFast.packedGroup 6 0x8fc3f64713960a0fcc2d684b905b620042d9807300a6173c3b0874b0e26273440282ff09560d4c5714b3381722cc607287e4965f0ed45154b2d928a165a595c2bf16492bde049808d0972130c57b83388a0f0ed43a2875d0a0d2ca616d83e48e5f1cc43974b2787460c52592c595164726741e34b1f876a2c6e1728abb16220f924a9c6d712a6088a550c7470b3528662ef8525154220141728a1913952c0e3ac81b30d22098a577c52d05ca2bae4fb85ca95bb16543a387590da223e2550c5510ab2293a53ec21112fe0a7a4e9c62900d926be4a0859488e725fc15043119002181c047808d009e014c21a8455154226bc23980e307fe1024205823d0ffa1fd440883b506222054577859b0e921d2c37c8abb101a17ac4e985de8623102c40883ff0ffa10243fa80cd086a2c7c188880d14ab136458d8aba862316cc21a83b50622173c09b85cb03e614943d48083156212e42ce87470e8a1d643ae86e90db6107c21183e506f6026c302c06d0c561c8c31f80c086231d843ad874b0eba1b7c3a486f507ca1674188847088e7181c0498091086a1f9453e8811080e0ff43fa87fd076a11cc40a85b314aa17bc30285ef0126024440282e507ca1b8c37f87650b0a2c0c40a4a55902a16cc1da807100a220341d184710dee1bf43ac86ff0dd21d9420f85cb15660cf42928add101111ce1fe87fd080e1fd42f485df0bc614944e9880d15d611cc52a880505ca2c4e1f286e10e621c544e54a558bd216a42ac85a288e708f420387f5074609fc0ae84730dfa1bfc35087f114aa1fb2575c4070fea12e426e8aeb0b51274e292809301221544305880505ca0f9437087310e2a274c2504a93812602444e94a7d952620543f283cf086a29fc58983fb14fa1ff2590c3a302ba11ea589c5930fea10545778b090b392a4e3f283cf086a2a4c1fd87f514f21bf437f87650b6629ec3a58749086a172c2928b1315ea203253dc43514f52a4e2c987e50ffa105453ec3b514fa024c04686df0e920f9416d8a8f066926be05c89af102a2a4c58fc5b3086a0ffc204840b0ffa1fd440883b507ce1b6c371875d0dfe1bd43a28765157611d42e785cb101a149455884b9052e1672549c0b9086a1f9454987fd076a0f9c36d875d0dea29e2549c7e5086a0ff456a8810935f181c21a8a9307f60ffc1fe87f50fca204458489af046a178a4d7caef0bd616744068749074605744d74b1d82ba11d458dc9ad0b392a961288aa50fd12bbe25c84c909b2201451c880c95271ff41da87fd01720f9c36d875d0dea2bbc3a286f50812102c3fa8811157620342f585df0aa22a4a58cc6ff0df92c5e19987f4962b16341f348b5916a0392589c09301222a3c2c14b1193e61bd2305c5510a96201424288088c0f181c305807300de11242334b0d8a4a161257dc75b0eba1ca2562c093011a12e42698ac495bf14b4261860993be172a303c6070c112b3628a880894a3023c04680c70c1f095c07546098c1601cc037844908d5181e57d880d0c1610d4304881115ea1fd41fd86070c1d22d61ea83328c1f023c0468ad515bd181e305843515f62034304881115ea1fd411e86070c1e22d4117891c916b0be427b47098a4e1214250460f84a62b543f2460795f6203421a860b0c122044049808d07f60ce416d82f9100a22d445e847d0e8a1d2430786070e1e1be4250857108e118262f483fd0b562bac1fe8acd100a065c2f485a70b5608f440684f90c121fb40bc8a510fe1182625c87ed0d12182438486830c1e1c3c23e8093011a05e424d8515057e20241998a4105b62ae2566c3fd101a2bcc566470381461c0a566c7f5074617a42d384b90b560844586872f0c121bec23b815d15992c3e4bf8220961b15e428a852514822022585c5250bc12c26047808d047a093c3f280c707fe03aa57dcafb15312c1e0638a0695f70144027827c955f05743f24703857e0f72305c053009e182c381845908a91c0e3fc8053009e205422a842915f620342fa8aaf0e051c160bc849a8e07024404985850a92201429287050e06183c3ad8afe960b0a143f8470389721c0c3a28595102213b427787f50fd20b2423e8a7194e2126a557c705147b15ec28547058126024455885250a92162440285ef10222bfc30cc75b0c1e1d1454845f58bea2022302c4e10b1117d640a85b1086a1ea43b78083147a172c2e7852503e614f429b88050b0e204455787470e92181430386d10e0a1be423a813100da18942fa8619156212e427187f508fe146c1648911079a0734085804c9563024c04885828b0f024c04885ef09c2161a51ec75b0c1e1d1455788110bde13fc049809100e601c451e8ab0955f02440468aae960328843f44afb902a182c029804f08aa10a421a87f915f61fd45808811099a16543a2860f0eb62acc404881500e201443f881c10b6a144c581c5250b952c062b7807300e22bcc2b58ae38a2a2b8a57fc5cb15fb16d43f84afb95761bd437b860f0c0a1d6c3688afb10122ace2d88ab295f723ec57cc5cb0a4a142a57bc2f910092bd626c8abb135a1652579c093011a0be4273840106712bc620085ac95df29e43f24aed81560892575c2550fd12ba63b08ae78e961c4a572c17904422524488496592ca0f22283c5b30dce1cdc3ad841f0b22172c19e85070a4a2b8e285880895c3031c3f24adf8fca) (ReplayFast.packedGroup 6 0x12f43fc83ad012602345488b250e8e0afc1658759066a1b441e480a310222a443a4874b0df21d1c3ac865f05d60bb4066849d011e02341f3847108ea02e404a815502b6038c0b5825309ed05ae186847d0f52020c3b7856f09e20e943f486c90d961d4c3aa85f30c4a186c31a800900da0134057818302e606d40b545a3938e0f1a12ec7f9097a0eb45488b250e8a0afc3ae87ad11d5013e51d880d04ba20142d180dd01b2112430384350fda12ec23e87f9075a023c046806f009e1dcc36b88150bd2189c38787ad09421c4438a87590e621b4437083c907d2028c0558b328e1f2894385c10108651b5e25d847d075a024c046852d11ee1fd459d82db0f5a0ce415f84f3078e1fa436b870b12711bf625d82c9062a25441e345a38b4617a406c86070bc609fc51d880d086a037422487f9075a1d6c388870f0eb21d74368869b078e0b2437e475b9476203406c85a30bd2181c2f1827f01ba11243fc875b0da21d6434e8a190dfb1fd420686fd0fc91d6e51d880d01b2168c2f4860704ba2014313843501ba11243ad87f88dfb25fc37e475b88fa12ec25082e514c91bf60ae86fd054216a412584f30fd1168e12e880501b211243fc843514762054406852d0fda2bfc3b0875b0e961d7436986f5146e168c3fa4a3f8bd2177a51dc0d908921fe42f780dd04ba201421a8a3f09da23dc3fa49598bda169a45ac181094d1eb6049808d05b60b9458b46278a4a14b42ef881484bb0364313825c8e0f1d2c36946b186a2142a2d1cabb10190976404825d09c228ea12ec25d1012037406c8093011a10d422487f90b4e0eb42f485ef102a203429485b10b961d843ad874b0eba1b7c37a83e515760b6c55b43118e961c1a12ec0dd0b46293c2f78a3e81bb0364303806f0ee61eb43fe825d102229ec18883f9046e22d406e88050966167c27086b081bb036422487f90ffa09744088a7b080a1f943d6860700de1fb40558773116a202421a848501ba10043fa8a4b097e256424d431181b2181c1884a7b81b21ff4303831107e5191e3a586468beb17d43b146b98e961ae24a0c3fb11a518a616d86288c172a4423e89408beb23fc250425d81b21ff430584490ff2097440685f501b2189e30386268c17097440686070bd62a4c52685e30bbe2014292860b0b2a1d34398871509420b6c11a83f884bb0364224825c928f16c42e6425d81b2181c12e8311948a0aec51c843284bb181c06c87f90622201445d87470eb21c6c34284c30ade01c4037807307f2031c3f286271012159c2428527046a1fc450485e70fda16e419e8815049202ac284894704ba088a313c06f0ee61eb445a43118c0e0c44063862707f129163b987ad001d28e6037804f02010c4606c87f90622164c30387a9010601bc3b987ad0ede1f9420b82f907f208dc45a87f109661fb440485b9097209241368a44916b28241a8800e8d6301c40398237046a12dc2f185688c9715642ef46299572142a313c7730f5a18a2283c2c907990c4630380d908921fe418885950e9e1bfc32583f5018e1f9405c815d049e2b64069431189b22bdc3fa40d9809e014c22a83111002024c047808d086a03644088507101a133431387fd076a2bd42ca8a7f0fea1d143f2875d0db60f941f382db017222d2313c60706221dcc3d683f30c4e2014314c2ff001d189e3038311086a200406c88110a0e2034313881507e60b6c1fa8b09099a11f4461874d0e621c542508525046a179a313c4cd0c4e201429686088c4f2bd43fa849d11a61ff41da8af50b661ea404186090b2a14d429987470e921d143ac874b0eba1ba437c87610db611d42e7813100da18a43a186b107ca107c15682f08a0f036440883110c0e1dcc02985070c4e1ff41f983f505fe0be41698ac50b2a1d243a58a7b15c119460bc82248c4f036440886070a0e293440a88010b661ea40418435076a28e425c84e50fd218242ca87470e921d143ac874b0eba1a1437486f90ec21b6c20f842308ea173c1f3837d013604cc08281f300da189c3aa87ed0ca205e452980fc949b17ac2a885de8c1316cc3044a3981b2204440083b50a0e0c44049808d156228e429288150b66172c3b0874b0dbe1d241f2859505b6134c55b450781b220441888801100a12f423e85071562149452687fd076a2cb43fa8b3d85ca2cee1f284a1167323fc3704b2d812602343d6807306720cec167830a949b141c0498091149a03644088805097a2cb440a4507900a141c5714b37928a172a283c0d9102212f440084350bd6205459687fd0a0e2a3a596c8010b662c145848b0d965a173a06cc0d915c70144027827d0b851c4e049809116191bf611e82a1053e057410887e504b21fa206cc3111002181c027877300a617a42f78815101a16cc37e87fd121a2c1438983f305b62abc4028af305fe0b4c1ee80d901692abe25d89cd15d2173a37ecae3100217a440a85ef101a0c4421a83b50dfa2cdc3b0875b0e961d7436f869b160a2aec3fa8b290126023c046833306720f5427987e904220a942d080ed155d2cde40085b316711bf62d986fc95c720042f488150b6617bc4068311086a2b8c59b87f5074611c437ec6fd0dfe1d9459ccb050b9d2cde11e8093011e0234199833907aa13cc07687e904961f92571c2db15c6201425d852d139a2cd657485ca95c708f42d684e90fd2))) (q (q (ReplayFast.packedGroup 6 0x1d5e203875589ce16b2398c23f02f20882190c4090b5a031c398891d01d20c841ee475386a20af23a5c15d04960a9a3a1c4bb1399003e3cf800e8e831e3c3a1473f8f161d0239ec7a30e7d1cee3d3873c8e6f1e6c39d47238f0e1cda37fc77f0e451bce3bb86fe8ddb1e5c37946e98ef61bb2373c7830dd11a663c986e681031dcc04041f58ee21a62016c01b0059008e3b5802283a307d40e8404580360112020c01b0081010e00d80428077021401d4039810a00e201ec085007900ee012803a8073009401c403d804a00f2040c76d010100360068080801f1f6400747438f92003a3a0c7c5001d1cfe3ee800e8e7b1f84007473b8faa003a39bc7c1001d1c8e3dc800e8dff1ec400746f38fa2003a376c7b5001d1ba63de800e8dcf1f3400746998f56003a03bc077001d01d603a800e806700cc00740318062003a016c02d001d008e011800e80f301e4007402f805e003a026c6990099002634c80088c831a6432046178d32185a2ffc6f30bfd01b6391806c8c031c8c30045fd8e4617f2340c7230d0117ee3a185fa8cc71d0c331463d8e8618f231bc7430c6d18563a186148d871d5436146358eaa18d233ac7530ce919663a58658856b1d2c15a46e38eb228da08bc759022d1aa63ac86e88d231d6434846578eba195a352c75d0dcd04e635281388d2b1a9434a464d8d4a1932315c6ff0c55188e37f862281431bfc05046a78dfe1bb232ec6ff0dc516f63ab85bc8b231d042c8465b8e7e164232cc73b0b21195e39b85908c631cf42c842b58d4e0ad2315c6a9056904e632e81388c47196c09c461f8cb204e208bc657022d028631880a080db18ac036404d8c46013230ec61d0099180630f804c8013180400445ff8bfe00222fec5fd001117ee2fd8008868716e41a14ae589ae2b920fbc47d03ed289e2da8a2693c7149c4f14ab784b22ada549c5eb1525084e044821281630054058417d802e05f2060c027018106260148188831700a40c542ef80560bba178c02b05e10b3600c82cc8077004c01d4039802600e21d2c08b074900f6009803c815f005405741d181220742528c40514a1276601989d8955b13a45564a1f8042287a185c03306150c0e0198302860f00cc183430980660c22182c03306090b5601082d4808b00b402243a981260ea21d5c093075502d600e80b4816f007405b4161811e0582020c02d0081010e0168042921700cc48540cb805e032a10cc0910431057e047815e832b00c40ca42d780420b5a169c02105a50b6601082d882ff007c0bf465f86ce197a512c021144907460e88218924b057412082a08e731d6439c892496130d3c28545818b020e1c2c449ab89a626aa57bc34f0ab6142a578c9910b311a1e3a586868e371d6438d46258c4a01b2310c04d0de6188256dc3b507c92b6630985f78bee0022562c03f01c52ae616d84ae956f00fc20680ea8b5f13cc20085ae91af0e9446b806c94ff11642f34a7b8a2a2202532c4f315e1293e27985ac8e930ed443e46db8e8a1d7436d87490e961d8458a85ca8d5b1d4c3564a4b829205344864a4989920b942ca8ac307d528ee229845100c1286623c837707c9282e02e896b80be09f2398c257018e1cc4075832707ed1cc6090815f02820fd236fc14d052507de25e8597127e129a06ec7310f72282c06e85ed12d628640fb85570bda0374505875b0dbe161251bc7390b2128b6187847094370b244374a1981ba282c1488080936700c44d94a0b88c22412398c5ed0eb61cc454c49c7803a00841ee499590b6216442f8951875e23e23adc40113291cc63ad85570aaa152c06e85ed07c22a2c3988459089a178c50d8081028a052421983f905760d52398ca8b025225442f680dd0eb615542ab854b0aa209ac4e3805f14321f443ea848514161cc250cc08108c6178c0a4890d08a91cc601780330f821cc43da49c7951604a413e497382f20b242d149518bda03743ad855509de169c20086df127317042c4812911d7076413e475b84d603742f685df0bc21184231875b0b52169c1fe84050802095447548ed83ee1602475c23d051e02043e087b50f8a1ec401b815d0156035c4da82228eb717b406e85e10bbe1184231826b0972138427684ef051e020401780330fa21f043da847d0e6308fc57289730f891c560fb85848e1f0ff41ed46df87520db61b685c081bb0f8406e8a8a8daf0a4423185e28da71f7404046d182920fe2342c47d08fe227a312c7530c49197e15c83548c4f226c203886e8c37164456d83e482d7007401083de81b3013c40880dd01b2181c049808d086a11243fc83ad02d6201430d84b9099a134c40687f5149a2ac440a85250a9220242d885cb0ec21d2c36986df145a0f1a30dc04f1022036406e84490ff20eb41f08093011a10d42ca8b250c361d1415f82c908261d743fa83330db62ca230dc0dd01b211243fc83ad009e204421a8595164a1d1c3a48745057e0b2c16482c50eb21d2c3ae86d10d0a1be436d83c901461fd406688050f52024c047808d01061dbc1f283e708e211d416d80b9012a0ddc085833501c60bc4275823d0d5e1fa43aa861b0c6a013405785f382ea103e13b822082d7037406c84490ff20eb4027881102d62a4412ec8ed0e8905ae0278811097a05ac0daca490db505ae06e82db01b2112402783e1086a204412e840f0826) (ReplayFast.packedGroup 6 0x2ac057881a8f5728fc400885f10ba216c1d78179086e1b7437b83e50f56095c2d585a9081a12e442c8a2d0b45200623e847f10c21564431437b86f616ec2dc8839109a225c0bc88011136091c136896c900328fc102855f05221b16400800d0d310dee1bd86c5106a21f443d8849110a0ed412385990e8e1b8c50d85de8d8b1b1444888370f1a1fec3e388891096091c0bc83af12951b161d686c5105e215442684d50b2a1d1c3a2894f13e60f9459983e68d8b0eb436287910f961ffc41c889b167f05e4123894b8b322d3c3a346c5875a252c42086c50cae2b22362c94b0d8a177a4a5c437075a252c59f437b86f620d443e887b10920ed451f8b61143711f423f887f0ab222021bdc37b1112212c51f83af086e286c367865708fa11fc5a14a1b87920f1c05582c9104202bc436437b875a0dec41c884d147e2d8423e847f112a156444b437b875a0dec51f8b410dc610dc1d686dd0dee0f9c23a8a1b16ab257432d4b4188fa11fc427855910a1286e1e483c7019e0b2440c8847081a1d742d5437b886e0eb42c98b3f147e1b1432d895d06f51b1623e847f1076156441e437b875a0f241e380ab0592205c41980af881a25ea036c06d16a60dec5a085cf0ec21d7c38389f513221b1450d83b507ca0f9c5998835015e2212599c6a9123e10dc1e4841f16660f1a50dc891015e20da362c839113602be057859880db216c4348781108a217c42e8437146e173c03683af0ec2253c35489f5132a2af4553841f061a0b140538b6a86f72d4c1bd88870f121f0c43e887b0b9e0ed43b0875f13ea19643548481090611fc2e084350846107c07d85fb0d8a0d641f2437b96a60dec44988371112212c2e78179075e10dc5aa875e86f72d4c1d6837b113a1e443e587ff107221342e781790ec21d7c5a78707047a091441185c10b5610d42068a1b078d0dee1d6837b10ae1df42e784370ec21d7c38389f50d520f1c55383e507ce107c599c2c9058a02545ad437b8b260dec2e78b3f10850dee1d687610ebe1c1c4fa86590d52247c1f28437083e0dec5ac48ef9666178c477885b10d21e043dd87ef108a217c42e8437146e0ebc036894f0d5226541e38aa70846107c18682c5015a029c5b5865d13e61d9437a85cf0b9611d4098837d03e62db631a80fc96d72d6c1f24b698bf6194a036c85b10be0ebc51b84370fde1eec36e86f70ebe0f941f3847108ea173c2e58377025e07cc301806d0d661b3432a8b6b08461bac3838995078e2da418682cb0a5a0e925b5c12f0136041407e4b6990b6217c1d78437132a0f1c18682c505e12d9e12b85a891df2d4c477885710921df43db87eb109a212c21b83af16ca253c35483c70846107c16482c501f203ec5ad83e50cba1d942e785cb05160df446686e3090617da5adc6e316af11f42418b5a96a716d42dd889c91df23bc443898b10690d661bd8359068d23be5a983af16ae210c3f387790f6610dc5b2894f0dc60f1c23e82c9092620ec4198b4f09ce23ba5b2c75f15352d8e371875e96af164c5ab8b3f875e10dc5ae86dd0dee0f942388295047e022c1bb802b02f20ebc5b1848109062d6436786d90d4a1a34211841f044203d407d8357167d2d66241848108fa00ac1e38aa70592029c5ac4b63875e2d862c88b5f8d1a1cc25aec99f0e612d6e015837b16b30bc400486b296af262c4494b558f8e1fec3c6894f0dc62d3c1e3847d047a0b24445886d09ce16a25a9c89d131620e25a8c9db078d2d3e4a7899f0dc608941108481090602b4053827311c2290c5a6c44116970b2c1e34b49868e2d1e2fd86c49297091c26a81790b32252c59287470e8a1d3c16582c5129e267c37189f316322a9c110848307ca11c405680a704e600ac04588da968b11f44454b338bc62cca5a1c88d0ab2222a599cb41146e2ccc420886713162152599cb41146e2d0c42d87bb0fde20c4422885f10ba135421b83af0b2a18243a387450e9e253c35489f312862c645538423083e0f9c2e78471015a029c5994b43968228dc4f64b4191621e943ef8813108621a444987d1110e227442b8179076a16542dd8437048e1d1c592894f133e1aa437182cb058a0f2411084230906025c0838b3f84e6236a4c5c28513161cc2599c13301fa0dd40f98635931a2332246c4370f661de43f385cf0b960a3414585250c6a165425c84cd107e2ccc37c87070cb212341e34b3388e20e542bf4635886e1d1c3a7894f0d521b8c58c83c90846107c240848308e2025c1ba88ce815f091c424884d09aa10dc1d785950c121d1c3a2874f129e1aa44f989431632108c2e780f9051621243db87eb109a212c21b83af07ca0f2423a842307ce0dfc0858097019e233431a80ae965323343618346962f0ed41f349ed93da2c561268a8d848620ba4f6c59913da1d12398c26d0e6128de2da85b310bd27360df850e8fc30f7415b83f68fbb1184231800c8fb30e141c783388fab0e841cd88e486530ca419685828fa3135442147cd8716142a3e4c07500f2119a3e2c033005e0fda3e0c38f06151ef62428a8c8f73051c08047b5874600dc18c44ab88ca0e4c235807b029615ac25583f68f630e4c2b5846980f611b2232c46900fa1192022c08d00891eae53c881a8f470f7409383d68f2700bc018823a8ee70174080476d806600c425b475d84ae20623acc4bb1075)) (q (ReplayFast.packedGroup 6 0xdfc1588b8c80d71d9c306875f0d221d84343826d050a1ecc3bc87e708320884340863500d52e56142806b0b9d086e2e5876113ea1d7c348821b051a2e545dec23d04da09041328817026616ac202883717770eb41f34b9584360a342e587670c1a1a0613681550541086e3bd87e90436070c47485c08c6b09cc0e2828504c501ae3b0868717721d9c306875f0d220a141368635053e0994111806b012e03fc32a86810c02147c109421b8b961d9458c821b1697110c5ca4a1b875a196210dcb4b0b96106410d823d0eca2c643af86910ec21a1c3bc87e7050a09b41208265044e205c04b80ff0b5619542068601073a20ca10dcb4b047a172c3af86910ec227d438387790fce087410d82850482099440b85ab080a20dc1d68aa707ce2edc04d8a1a9697172c3b0868717722d2c5874bb984ea2e8e056822296971d7c34887610d0e1ecc3bc87e708320a14136863504460994131806b014e059407f86550cf2180428d81bc8c6b1d9c306875f0d221d84343828504da09941318223053e025c07f81e10c69041603681050b6a11ca5a4c00d00612d0e01b831a967f14fc5a149578a2a22b248dc17909aa246c110410580da0414239ca67110d0416533883508320a14136823f020a173a1bac38b0cbd01b65a9847300da215c424884d0f6e1df454d8437075e1d843af87650e0e19643548b19078e1204241847f0846107c23882cb01f60dd45a44695887a2d2a073c6950ecd01b6239806d16a6039c3d287df1026210c443889d075e255c59f88b092af221c21b83af108605e44ab870d1059039e239806d16a62e8c0734bb7888611042fc4bb5844a2ece2c783c309352ec60b7817514e92ebe35d8648971b233404d85f6832b0fdc1fa82ff05f611ac03d819492af091447cc0ab12ae28ca246c3b1076623821cec44107390c4e1d7843711f1039e41a8839075e10dc5c6884101ce0ebc24640e78ec21d94383899116320f241e385950b3228c4238847501460c4c11e8817029e20cc20180c701cd2e36142826d0b9e1d9c3068925102e1c36202897a88e701b45a9870d171a20bc14285cf0ece18342398855175313545d5447387fa16ac5d483fd0b5608f42394bad877a17ea5d5c285049a2c325d4c15d0eb92e363868ba317192d762cb8b5d0e8d1c86291804d0e412e36386806d16a60a1413685cf0ec21d9c4c8860d124a205c1ff8ba910822c542cb84d3097a12e45c64ba992f6205a5c6c833171a20ea5d3c28d0b9d2e961fe85a697472d4c4c54b8590061f3c4724a2d82f21c0a386c06d16a6227442b88430fbe1e945b588b107fa16ac386873104da1a24341868b133e23f447f8b190d3a2d7c10888af134e1d6c4528a2d10f12d7e3a58257105928b61fe85a7097205e424e847d09f2195c24d83610ade170c1de83bb0b8204a413e8435038628b429184a70e3a060c470470d87fa169c386887909da2d7a386c3fd0b4e1c3445284e116bf1454457470d8b4e12e42d5823d10261f7c3d28b8516be1c325c2c17908fe1c0c38886f709360afc1ee83d7014610d411286830d4a195c51684a1094e14ec2808183084a14e45c247039336267c24d870304492e861ff8b9f818e0fd25cec48b17370eec3714b99830a060c4674b9792fe088a5cac15b08e92e4e1ca858497230ffc1eb4b37966e165a5c7c439073b0e742384b8d928224b44de8393029611aa5c5c211053d2e26139817504412e1e108874a970b0ef41dd80f9119d2e0e45383a310e52e064ee83c696ff1a4c3758b7d8686098a5bdc52d137726ec55d4b79825211525bbc0ab086e0f225a3c5cf124a27b630687668c6f084411f829e820b1d843af87670d0e1a44306822304ca24941508105012e04b407f80b10c6e194a31fc63f0181119624285370dc60f3e3af85ca86b30f3c2e0406d88ca01b41ac8b5313da2d1a5a1c8cd0a3617e24f6cb5313da215c4178855109a13541da8b4316eb16545b9c6e30e8d2dc6146828b11c927b65a989ed16df22c45b5c84316cb1cc45adc90113fd27b64c589ed10810d665a98359168f224c41b898b1095033e067847486b32d4c1ac889d1072262c4264b41881625ea1acc3b516a60d6442b8b4116871fac3db87ed0efa1dfc1da848109060a142e7875f0eca1aa458c85c1086a2a7c51d841f08e2108c0ad81c306ae23be07d88da86b30ed45a98359108623bc5a0c6e316c923be3d98779077e1204241828504da173c3b0875f0ece1a1c348860d04ca249407a80fb102e238420586330b5602c411e822286b32d4c47789db076a2d841da859308fe170402783590b9e1e9c4558a3b0e621a0c2e186a503aa107c19e851086b311fc2418481076a1d843af89f50d520f94211841f00560a5407d8b4706b12cce2fb8a1b8c760302477c3b516a623bc5b049958c6e1872477cb5d11dd252e1d1831891df120c24083b50b262d4c36e86f707ca0f9c0158295026e0dec4ed847106ee1cc41408683119a1a942fb809b0845200620387ab89ce169a1bdc08b010e11e2036c8ef04fe01b41bd885b0f021eec3f78831108a217c42e843702f20ebc3d58867048e13542cc8b250e4a1d1c3a687450e9e0b2416582c5129e19bc4f98b1907920f9423880ad014e0ddc4b681cf0c3a185449385fb00760bc40c181a08f57216c42f83af086e1eac4a789950792) (ReplayFast.packedGroup 6 0x53c13f8c1f0476224c05c8c3e9883185430e4c3f97760f9c443858f076a102c24d889d057e30f622483d6987705740584c398c1a1c0261bc39b0742055414088e493cf279c18a4c35836603bc1334b6f832a2dba619c2dd17d930c60ad811308e930be28a88aa985b0fec1eb4c2b87fe0f6a613c44907b5306e27685ac9803306c41445f58a820b8c2fa89d697db0edc1f24bc3897216b25cac08b0fa9279e4f986b4832b2fb4035898b032a279c41a4b3384822f0a4f3c26d050a17bc41f87b30ef21f9c2da85cf0ebe1a4435482630366279c41c83af086e107c1a1833d0a2220f24f3c5b5050a173c3b3860d180a205c136875f0d22098c13287610f661de43f384190ef620dc5998405047a1eac06389e708b6011407480eb0242057a599c26d0b6a0a142e7875f0d22098c3b3860d0ec21a1c1108681038a2e524f3c40d018e2ef41fb883b05b62aba3bdc9f5075a0f9453e8bbb0cb20ac40998169166506564c5806b17da0a142f7883f0ef616d42e787610ebe1d943b389f51632183460288170816309c41c82571856011441983a313ce20dc5d08195018e0fdc5258c0098571fa412b8755064220ec41b847d18530ed43714c278ece18346028817081616d413682850ebe1a4413280ef089210c41eb82b90dd1309612b8a00984702e45dd4c21875a0f9234dc9830d35307e063840501d51d5620687548c1f031c202860e983b103427382570b59306e3d5888e91a7100446949e7876a0f9c23c80b913cd2e2635286f482df0efc5f6806b0bde306454d87610ebe1d9c343860d02de0a1431bc26d0c6d05be34885b511321f5c3ce828504da08fc150829f0446088413282631712056c104809702de02c4319867511c22e740de4c1998122a6a1c1c3830755305e2da85ce982b0adc18f82d297f32fe42154c1389aa165a607c443015a2a9a5f6ca9b181e2fb43b04c1185b62c1a607c841131716d44c54bfd88762ff2606c47f1151302e28a88a898131d9c603c60d180b0a14601c26d124930061c7846a97ff0e8c55d810f08f12ff607a8422953716d454d4bfb97e210c25fcc14708612fde23c835d08e92fd60c984b697e70094014817903412fc608d80b4929700ac012894b0f7d2fbe554822297cf14945f34bed93222c542cc4beb84da09924bec27512f92fa601c831897cf06cc2864be587320b8418c4be38fda003437f4be194ea0f1a5efcb4110450656063823b032a1e4a5eec87f0a5a220a04dc133013603fa5edc137026203525ecc47d0982126a4b3c96704452f5e00686e8932b2654058409d87d60f9404e80c097ab02541dc83e697a714dc4514bd1873211e25e6c81f0f5621ea5d4c0c701d12d460b788da94fb0ee404d83e69237091c48d4227815a089a478c3b311e117161bf83e480db27dc4eb406b80da01ac42b85c514ce21222e2c5b5105e2ea442a82850b8a08f412588190e1a16ac425840d075a173c423876105921c1c5a845c58b6a173c3b287671632183453e884b0e1a20640ae85c508e929f62da85cf0ec21d9c3068765163227d41d683e50e0e0c443f587b70efa29f44298bcd02ee170c2e0826b086a0a8414f8471157a05540ad820906ee0b2c4724bcd979a17025e7c47f10a12f3621a8471169e0e5442385c309da24e25e5c8530a5a213a5e4c8510a52214a5d4c5b5175220ba5e3c9870b292f161648316972f120c24085f696d72edc5198b2b87620ecc2fb446f8d1626644ae86890d7623f4055803705922d3c509846f06351eae2028b9e820b05e4529406b820a01b4035858d0b6a210c3d5882d048a02ac5cb868b12ba276c51947ab8b6a210c2c6858b165622c411f87a7102a09b406688130fbe1e945b5830d081a1eac45281790e621304344868b11fa19bc4ae85c1093610d447482cb058a070c1e480ad014e290c30e88e1177f18540c1803b03412dae5728878965716d45b541ed886a2caa035c06b108608fc0f68bbf105a2f0e136821a93470eb444941ed908607b445888130fbe1e944d18893075a2efc41680ab04da0a04141815d04461a0c345899f13e6257458c869d154e28643a58443088218941068a42977f210c0f688b104ae16ac206887902f22efa5e0c953154d2efe13682210d121a2c47e895d13b62d3a4d1c26d0e1a20b4055815d04461a2c4cf89990d3a284c3a5887904221d6c45741ed848e16643a388130fbe1e944d1406b83da01ac5df8b1510812ef60638bbc977f08fc0354bbd88060be41fb4bb5810a02240d24b4f8592135c1e3858f1221079e0f381f1033d0b0e2cc8747129e0b0a4fec625119a290c5db82cb07990b0e31289d3119a290c5db82c30cf217ea4d1c99f133605e426a8bb5169d19e61d980a712c90b0e1d882c3078d06764c8869280d707b40358419033a2a6a31ac9a308e106763b0868717122ee449787670c1a1d7c3488991050a09b4340829f04ca098c1108223041206740b280a70b2a03fc3ed86530caa17ec33c8635037901ae142806b0b9d07b60f6823f13f92e3637b8aba94a31f9452887fc95572aac07149fd83da05e42e1826b13fa088248ac0ff122a06f231ac3b10916196210dc0ab124a269411141ed8f661de43f3821b050a09b42e787610ebe1d9c4fa86910c1a0994131892503da205c035823d177a16ac2028837075a19641f283e702d2)))) (q (q (q (ReplayFast.packedGroup 6 0x7c63b878b0f3e0e0c20082c90f0d0e0e005816f0bde26ec3918383001605bc2f484f300d61b9a4ddc79f003e31dc164878a88df05e423782248f3f007c63b878b001605bc055815d0bde003c120879f0f0e0e8c4d8843513761a2c5f749bb963211e23cfc00b08020e0c27984e70dd21bb40bc8c568d570b2448882250b1e1aaa3cbc4050e1309642d5416f82de170a2eec211033d169600e801b17510c1e240848311b50806172870882df015c02a827c82d708ac2f1413d848209b4635401f8f1e0154010801d0036002c0b584350b4a007c1ee878b0dfe2b2c3bb80ed01d204f40af401f8b4a1e3c10087a7001605ac21a801f0f160eb4183800f0f3e1e5c4dd878715761be438389f507ca0b6c2ee88fb02dd26ee21a800b0eaa1bcc56586fe8f3f002c007878b067a1c8c20686f308fa1e7c2da8782867b0eb458d43078f1617bc2d484ed0bba1e1a00fc5a504021e9c3c7800b02d610d4224840708161a643c386f30b660ed400f83070dda28ac36e89f50d521d8420f833d0016172c29285370a161cda183c3b50b661dc43b5800b02de12e427084e9001e1ba41d18abb15d600dc37c86f70dea1ae44fa86a912862d0c54283e7083e173c2e58ab3058e02f40f98b2882df002c2d484af0bde14944dd800e803f002c0b5844904021e9c00d801f06060c1c1c483910dfe1e0c285879b138e317c0b786e8938f002c27087c18a2a003a2d2c78f04021e9c005816b13ca11244e384070d3216943c385b3076a285436e86e308fa11fc3cb87370f820c0c2ad822d0961285651583e50f2e0b6c3e043838042006c02c833707060cea4f2c78b075a08f421a800b04ae1bcc37f88f904aa05e4374479f875a196c4ae8a350efd17761d6800b11ee0b243cb83c709c2253c5c6800e84031e3c0b5800b0f3e17a402a8059040217841c985dd0aca020422f814b08aa271c20383030f8216a4256823a8f8308b42d284b28bbb002c2f482010bc214943c7816b0f3e015402c86ed0bba117c0a5869908aa0ed44e384070f0e28ac37088ff05ca1f042d4823b097227923e0c78705ca002c12a86e9142a2c4a2eec78f00161bb40b5879f0f8217a410085e107261e0c010801b00b2020423385570ac2080c22483ab0f361e2c2dc8485075a1b8c30d86dd05ca2eec39180b9066a0ccc2d2823a84031e3c0b5800b0f3e17740a682010dda3224645c28f010132262ee827f0f0610d43b8876b00aa002c008805908ba1f3434c84550f360ed42dd89c7080e1bfc3c3826d145627d45bf4201829a0804643c38f190b08cc25b42018016020410084b1096e139c181479f8bd228fc2f182050f3e158c14880808f3f1e0c51f843500aa002c02c86ed190a1a6422a83b50b76271c203878705ca28ac4fa86f915761e7c2a5879b090a186a642ca3f0bd2178c102805505220204080838d0865320e25380bd173132062ab8c7f851e178263ec8f102f605cc0568c7b85961dee16288da82d71e3c53487a702d61e2c3b5800b00221bfc3c185b504da0a142e78b330ec21d7c34882630ef6099263cc38b086131de1fe89c6827f04fc2f14c758282057a639c15f01c531c61f48c6f9672129a636c2eb05da233a5bbc3af16ed31ae1d680ab12a60f2a634c2b70615319e10884db0af13196241865891b305cc46c4c6389061b8a4aac22312aa0f22630c4610ac6179a62fc19104aa06b262ec0a50445238e24288e285a30b446164c5b801a00ba62cc549096127661fb838f13b1315e112894917b13156045808506361fca629c3af084528c60558a311203240411141c582ca07140de4aeb8a660b845754c5189b2165261fc3ad07ce2f0e56185989717029c2fd4b5f81f603d40584aaf84160a7a316c2410c59273e28a888c8fab142c15d838906051d7657389f504dd1aae4aa83ca833b098c0ce85968c47022c0448578864305e45da42cd8056009c1f4429b809a1b32113c275044d09c61368b8a84df0b940cdc9cf094103ce27085ac80d72d7c42b806b187e17bc079885281ef1d84573874281e720bc10882850b6a173c3af87630eca1d9c348872f1632183413780f309ba0e8c2bc85250a52214428681b301ee0a6c13140f788ee2dbc15140f3847a0a1410885b50b9e1d9c3068c4f10321d8c397875f0d221d8457383110eca1fac3db877d108e10343aa8bc3109e14b46238aaf08fa147c4e2857903360614290839b17b20aac07b884901e6055415182711486123432c40f3873606143ea8b9904e203cc13240f7908e1fac3db87ed0efa0efc19082cd10961aac31288e102aa03dc05f862284df0a142da85cf0ece18343b1872f105e08443f587b70efa0a7c152827104de05543ae84dd074631442bc475d850a16d42e787670c1a20bc10882a502aa0a7c1378271189e20643b1872f0ec219b43f587b70efa211c6298c550af20e843ea85f90c2600ec0d181850eb9315640c84c70ebb213c3ae875498a71fac3db877d18a314d429988cd0a3e17e2627c24b02ba0a92626c59918971d14624c9431535311e2448183094531161eb8c4385720d9c1694c3f96be215441784d516be215c2da8bab105d307e2168bf107bd2dbe21a8aa896bf06540358b6f108617bc4578211047e09b40bc873109a21a24341899f11fa19bc4f9869d034a067c3a582a716be0a7c01a8181105a) (ReplayFast.packedGroup 6 0x2c12d845300ea11440af807907a20eac2248435001e00bc019802d0ba21c8c0938407067213cc374821101ca1bcc0ae824b08ea1c0430682a7189e09ac3bf85c30bd21cea2e8c00b04b6112434c83b5086a0f44007803100660e8c55d86f90df627d43978a2b0dda12cc25b84b909d214942bc82110dd1096e00583d1001e00bc01985c10b8e096c34c87930bd21cec5be8ba90efe16cc1fc85d10e821d843b283b513ea2c645f0872317660f925f0c00b0e7601d4017840707b604940af86ff016a2adc0ca86e69767002c018802f006600b417283a30dda11e4259814f02ba167c2d080eb0de51e4e00580770b8e2ecc12d83d1001e01e439e879307be2f842888bef8a2a1cda5f0c36706a52ece0ea81c096b7076410c4939801600c401984b909862eca3c9cbe116b61bfa12dc00b00ea171c49c85c107a2003c017803316fa17a449e85d70bb61cf43b686ed098616543a3899f17c20f7c1ed800b0e7a003c37684c30b2a1d1c4cf826b0dfe090c110816d0ea21834018802d14161e4c5f786f3082a096c0ae832d054e081c0d54bef88120b4a5f0c26b01461bfc121822296fb002c03a80790be211b422ac3fd0f890f460058075005e00cc03c83d10b82171c54585ef04d61cec39e877f08aa24e42368a070de619861278660927310b43e4c11d0201115639d877f0d3216cc2e78761132227fc37f43d187a2002c03c845108920d4c34c8a45147610d403a802f0066008c0fa876904d6075437385110b761cdc22a873b08d60a141fc8741076a173c3af86910d522df222ac00b00f211442248353148a28ec0ea85110e6e1b9c37f85bf04d610d4017803308aa0374503891d0e7a1bcc1d48243163a12e449c445580161a642dd802303ea1da43a087c9076a269c526827f0dda2dfc242865887a3002c37f84490d3201d4018802f006601e42e18a990bde1cec235873d0b660fe412187410b320ed43a387450dc6250c23e85cb0dda149425b4127824e11541ea83d10665074e0e981c09753002c5d44bb389661bb25d4c5250a5a1db43764ba78512174a46cc2cb058a2362315c92105d60d243154ba388fa05dc0f38b99119a067c0e485f883cf06140f384a291b702f41f3417782ee05c446d4b8d82e608924cec99d0795257e4cd895f17661b8a5a8c5eb12ed2ca62ac85e0963717ac2f0495b89ca270a02ac2c912b601520abca43007a055c06b4b1384ee05ec1144aeb860a0fe209cc0f9050604e2561c20d02ee067a555c17912bd261e4c38a90928f14dc4a342c18582120424d4a85872a0cd218bc8e100720b7c18b4a1584d624924f2c287138f0a2447249a78bd6178a4c7c2430dfd26262748c5e87d30eb41f4495388561e6e1c9850a8f17157c22e85e6826304c42e747838bce15ec2f141e383de078c14f477785ca0e923b8c577054d1dae2f789a68d57084434bc3a30af1071e13b8221038e0a7a340c27902b608aa2d2c5e90b8511be6208038881f05d45a8438384f22e8a115c599131e0a8209fc2e107c9020627485ac80b302ac4a98a3480af02ac237405582f2135c35540218a7a189200fcac307d1006e30086968023249c178400b80161bfc00f873d0b4a1d1c4cf878314a605ec00d81730102003c28f89c7086a1d3c58c894f0ee21dac00884990aee008423d878b02b62f8200dc00b0dfe1e0c136813f003616943a8860d0e9a1cbc2078081001e1dc43b58011054e15e414f815b186d006e09f85a50e8e267c00586ff0f0609b411183830016007c39e85a50e8e267c3c186ff14a6015c02a827d0a4a271c21a874f16320204007876b00222b543bb801b0bce30c4238847500b205543cd817b0a562e5200dc22b0035007614186808037015400e801b1311271e02b805504fa171a4c4c291046a31ca4bfc5b5174d1e9e152810d053d0d6e1ad835d1579043e3d382a1021e042c55347a7822a0444553478f95520a7a010c021003a0f7c21a847080b3002c02c85c30b8e175c285838b08520d4a207c00b0102003c00f84cd0e7905ae0bd840e810302040b587a68eff0a1437345a58b4a04fe005801f0e7a090c3bf40818bd604fc040816b12fe1e9a0b5c00b13121bfa040c13f047a169400580810f4e14943a28943144e1b9a040c13f047a002c00f873d0aa2155c2aa854b0dda02043cd8485097a165c3a3816b0016118c22f878f0d3216dc614497f845617822d2c00b003e166439e413f80161bfc09f838393121e9a09fc3830522322c010801d001604fc39f83df086a007c39e86ff00aa006c2aa85df08c2117463a878f0d320ed44ff8ad50e8a2aac3bb438380420074005813f0e7e0f7c21a801f0e7a006c2f085e30aae155404081410296038c56a86f2827f25fc00586ff003e1cf4121813f14621bca09fc00b0dfe26243d3801f0e7a090c02a801d003616944e387410706038c63a813f02bd0e0e1f780c50706177a4e3c00b003e1cf402a801d003616643a2875113e618344e38c2301c5271e0a782a104fe31d42f145a58016007c39e801d003603a405c85a5187e1e3a4ddc74513e62eea4c4c7830b6a0a14005801f0e7a090c4c4479f8172053c071466182ba0a8434f8991120d0e0e2ab85550101007e00f877e82df1234330817c803f007c0b783830eee10142d285a1003e0e0c61287768f0f120424188e08707)) (q (ReplayFast.packedGroup 6 0x2bf42e7431d859216543a289430e8e253c18e83cb082716342e7431d859216543a28943011e0234038806f00e6028c071825317c61fa40bc86510b16173a128c97f0fe1024e25c84d513c5014604984b90fda1ff4028881109aa12f426984cd00a61fa440280d90fea203412889c30322104c2a484b30d460c741ef40518126014455687e909ae13443fa880d092e1fe4203876a892f024c25c87ed0ffa014455687e909a22034039807100de2f8c53682570fca02ac2c3876b0a9228ba028c0930972014424b47ed897201443f688111182125e40284c10fd205fc24b48c18fda20445568af30fd2135c3fa47ed8972135425e84d30fd2201446087f481272c1404947ad88fa128a049cb6b100a11f461488110fda1ff42e987610eca0c4438386470cda1a1c4fa8ae7163209bc25082db05da0bac3fa85c900e601bc23687fd100a11f4049808d0f5a1fe42038b2d066613cc15f8a710fd11eb63fa804f0f52020c038806f0ede01cc1df83ad17762d2c3d6840d17c61f94565824111b602ec2208ba312711fb6614881107c2294457f87670c1a1fc460287ec96d72dac3f48aad102230a62ca87451286174a5b5c1970b922d8e03587f08e2714b440685ef0e252cc615d830496031bd423c4ae18b9e04de09b83e695af0eb45924ab984162daa552c7a901060a1c14488cc93df137401b824b13dd291e1a8842a9453084415349e393861fa24c9cad7049e2b82481c287051200823b8c77108f122ce05c83e68f1f072414f45738ae61e3a36dca29102919462ca890309350f8e52c89e28537042c14d83a487b30eb459e437984d608a21aec9f3145502460498091148d0aa61da8b6314050946048808d0322094c0d7413f93e6250c09f853302ef16342e5405380a60d741f183b70772163c459880502ee12e42ca874512860364128874713361fd44a7874d0d7627cc15487f915fa173c2e581f3026e267c038806f00e62f8c36d83790a660c5440682bf09ca0f643f480a30ca11b6e3d480830ede23344e985f70c7a05cc04e849b04920afc5c680a307b10d76459880502ee12e42ca8745128609443a387f500a627cc57e85cf0b9607cc2928137133e1ea4041807100de1dbc039813f07ca274c16d82dd096e2f8c0c88c630fd217ec1238179012a0892154c0b905921b6c3f6417784a21fd4459880500a602e415485990e8a250c4f9874d0d7619bc3a3894f07c201cc06c84d302ee1fe457e85cb0a4a12bc4c9830282ef02e43d4808f011a020c3b783ad05920f941e383cb05b60b74051811317aa03943f280d106360d74259818103221fa40bb81a093772ae41f246db811e02341d683cb014602ac59842a9811e0234552405380a61fe412887f513762b3a029c05304a21fd4459880518520f9c1f5858f05b62c0436d84d3187e064415487e8987f149425a4b0184a21fd44598805012202342ca859909be08f45804c2984a21fd432e874f159f134c2ca405389720944459880500a603642ca86db0e8a14944f983e71776163c3fc82a90fd21394406852910120f5c46482d28553165406c874713360aa41eb4651848e1942154c2bf14e1094645988050f52024c046876f061a30a425c84eb09c616543f4880d0e8e1d144cd89f304a20fac1f386db05b6163c1dc83b70a660ccc17882bf0d5e126c0b885f684a322cc4028c29097216543a289f312861d343378747133e253c4cd84eb0fd2023c04680b9055208f41288ace855302e440282a90fca023404780e5014613ac3f4807100de01cc3288be285532014271880d09d61fa425c830d0f52024c04680830ede014c05e80bb18e60ccc15f8c6b18be1fe416b83c707ca0f2c1548113187e162c24d851f02ed30fe40287a901061dbc2e585cf0a4a14cc25b8181187d31ce17a8a4498d70b3c5224c5f8f52020c3b7858d0b1e0edc2e5849b0a6a14cc0b888ce9853024c046833906760adc5224aa5847a03ac55287e491670364548874513e61d1c4a785c907c201bc039846d0f5a0f6c038806f00e630a4362805100a622cc2164c2995221d1c23e85b318511eb6038806f00e61fe41d683e50f5a0afc51283c7086e10ac3624c5b89de315e12a85a8987f0bc435786b30bee180c0b881e5033d1c9e3018726975b172c1f2837f05e1244e48989f303360f941f585410b1e0edc1dc8c828337244c4f9819a96db0eec5d641358d5216cc20f8c530b9e0df409a809703e623345cb86e291af16cc2ca87470e8a1d3c3048b250d52250c58c82cb0592314c2e7863508e204d40f988d68213109c20f813502122db261bc6870441063e0c784b097db31e42164aa7815a2d2c4ee8aa68de71f9400686f297c3049405a4bb3908e214c42584c505ca2cec5bec52710a12a4e2dd86e294532a4c5144b6b841e2392155c2ab17d9002e0058c5a9693002c5a44077801601da03ac00b00e900be005802e80f3002c03c4031801600c23e2c00b0f8900ce00580328edb002c3b64a3b801628ea474c00b11d10186005806092731ea4041876f0c0f02ac0ae8b8d1626035c5b5861300791746218860708650f4663e8aa684b716cc2e541278016174439e83d1001e24e412d85950e9e2c6403c84510756112421a802f006600b455d84750e46053c093879302ba1bca3c9c40901c9174622a85d10e81115600584548ba3) (ReplayFast.packedGroup 6 0x8e425b42719382178c6418b1504fe0a3c1488a3914e21ba4007827109b6265a58dc5571635034e0518223136a034a528c3fb14a1320e1478291001931f61ee87a3016931e60638ba104a631de3ee8c73831a08ea636c4eb05ea22fa635c253189d317e00682fb176124a60c88928989f0a44061c0c304752f5e0648bd6987f1f0439b47038e061d1a617c2ff096d2e4e1038b93063130a661788ae97fb003439d455b8aba156c00546638cc618725ecc35103811d0617f8032835f00343a041ad835e06b40eb821897af158c2b2800a97631f741fc41198232057a5d1c3ad0c35008629f8020803f0eb400f8594973b0ebc21b896497330a7c4d28220970b095c12a804097030ff41f94b7d89e6101c5b9c2550b592dae2dc85b710bd2d8e21b82c9170211c246bc28f11ad2cd629b8b350f792d661088c4e96af053c1504b498aca17820cec28503391e3e19f88e4839f073c3c7404f8a1614440ff854d15b10036027800c8fbb013c3ee4a3b809e28ea474c04f11d1010602780408087013c021490b809e242a030c04f00c12cb61d68b730b312c9e1108225093604441b0861c963b013c406800d006612d2563c253158d230e12188c281e3187407889d2960b090462e46d3809e1b4a57fc04f08ba117c3694afd8be617e2579c04f0fba1cf2571c04f0bc2177c4e0814d051e2f5a56cc04f17ad2b3645b859495830e34558c433127a10ac556c11f14c52a961718399063103ce29680f31389111e22384308383144428581ff03812a5e2af8a73852229c6027800d0dcd29b643285bb113105de47f87630e2e19742968177145524a6275892891af15942f34609897a182421b83af0a5a235a531c1430201296e0a68a5a94bb134c164831494b705142164a5185ee0fca522c53710a12906518885294730a441478be2873f0e7c1638314946715542ef4a318a2a21420eec1b303b9085610a8584945f01ac42249e9875a0ebc425845910991a960aa8b948a8b1b8c3af85d486fb250c35285cf0b96107c0f9837d0a890da61b4835493c705e441849b390e2264e26782c9164d25fe25f84bb10e9002e027800a91bb214c5be884e87030ec40b988dc86cb0e041b283aa92af05744f48a32927302ac1208a9682c3057c0b08121007e03a246cc1fd0a1922d614788b4918311842af85de916b15842f04815875a12ec17282c90746279c5154811840a159a101c203101b013c5a44809875a2d623fec1970ff9015e1228056900b092451847fd8b9201aa02bc4d700ad1fe600b88d88feb00ac63647f1802e2ec20cac5c9032911962d884648fdb00a45cc43e389920f8a3f4c79517091f961278b1c8be708fc2f947cd8b762ff2159c2b316ad1ea62db8b9c8eef0e4c3e64771890a29ca3b7c4c504011dae2d989d68e4f156425b471383f60702387c38916611bb6027800d0dd91b6e4ab88a88d47013c006876c8c0721040c888a28ba3013c4d945878422267c34e874a8a8f193436c427b933e0882109c2e5062a066c35a409182aa2972047c9b908e102364a78abc80e700dc12581a480df102c028c2590b59013e037804f0b8201bc02885e9102901c615d850a80df014440a827b1022084c57185950e8a27cc2f5880d01221f94047808d00e201bc039854701c602e40638acd0ffa2c5c3628a4514720d442e84547902201cc038806f17c6090c10985950e8e267c0518ac084f7204410985950e8e267c3f880910fca01c4037807304a62f8c39887e88037006c13d42e985d21282109c81100a21b6a0f2c039014e2b6206cc2a1054e0794109409181b20244406805115162052048c051102a03640488a69102102461278091100a2a443a8860d0e9e2c6406c85c704d605743b840918122203402888150a2a20242ac8a40812302440288a5a81230144048881488271c9c2a3425194c606220c5cae7116903ce57485d2813b02d4387405389ae00dc125815d04220e8c23c86f90cda1ae40d28499168501462e4805300a220145568b62812719940c54083881603ca028c0530e260142029c8110126201425e85950e9e2c643a289f312861d3433780510a4a14b44068ab10a8615043d4808304a21ff402985870ed611e404e80cd082a0c341d286c90c4a0a2420988da813b09443fe88110126201425e85950e9e2c6402885410a8614b4406852515621d34337874513e6014c2c3876b08f211d44a180830ede1f9404e82890b9e16341f28a2b093e1fd41d2840909e21b2c3fc87e90d462eda04ec7a90106274c301863d0d9a1ddc04e476b897a1ea4041876f02b605740aa89d30c4a18f4521809d093e0b943fa84f10fd21a8e1268ac28b0f12f42ca874f16321d144f987a901062fdc0ae81550fca274c31e809d05ca1fd420487f9075a0c7622082cb164909464088093100a12f42ca874f16320c743f2815d049e1d4430687451286014429685430a8214dc3d4808317ee125c291871d04a2189224bc1c9039e0a9a18ec0510126201429b852d1022031c18e8993092d0c7606388110126201425e85950e9e2c64028854108fa020c3b7840307fe1fd43fc89fb063a07345528b4b073a17e224bc4bd0b2a1d1c4cf899b011e0234041807100de1dbc03980e501d6028c1298be316261fa40bc8bd904520d8413c8720812720440288525012616543a28943160a))) (q (q (ReplayFast.packedGroup 6 0x32f43a289431a6a30a2195c45d08be2d2400642159a8a351c0ff81c1086a0afc25c8c9a83ff070410a8d4503f607fc6608d47056e0dbc21a82bf09720b6419684e309e20cac6a088b086570cac3f288c510590cae15f870483ff08546a28d4703820dbc21a81fe842b351447481fb08ba117c2f5832b001a155c10a41ff857e12e416c84e3198233a466085950e8a250c67d889315ae221a0e0c1fb1a8a10a41b784b911be1e6c0ff8d43001a117c6a381c103aa28f42b582d909d610d415f8ce4947b28f42e14d47889235160fd82b91a1a171a6a1c45708b600326a0ccfb00d61d841888d089a7f277c67dccfb0b9534f642481791069199e33381889a7721444408939104d34e61d68a2a9a6f0e141c9858492032fe448081ff001934ce4f98d32948b056c06c47058d0a32943a3899b148a16c4428870510792916652874713361a146988a45093605e441d8537107934d667e85ca9a6728ac2c784a69a632c5459b4d158b622cda680c87315de229a2b5c50b03fe15aa0fdc1fb1a4e34042e085c70b3e282c16b8c271a3234541c587c500ea11b2697ca290a2a32d2234c07f08d134b668c83da99b333644434d2b9a322fb432f8d2980fa32da693c1fb0bd2299c50f85c09a4b20ec398884e9a4705e4690c3ad0b45346e2188bf90201345e2968a269a1b10c45fc87c89a170a1442c4cfb8b9e33ec6814cff901a002c11d4cfb8a6e268a65ac865032a214a514c863032a21424d1c28510c1254e4d1888692030d3c4a9479b869e1e6a389c24310ad1a3e5388a9b17f9198e130868f0d6907260e4857889fb207c5c3883483d728a441d41bd84ce09940f581bc86cf20dc514888e82fb198c0be431f933a044c59241fb9a020d9c2e085f11a020c7c5fc8a2518860cb4613807d0cbe0d2c1978c1506ce047c22f81fb085a13dc09d8143118e2fc2223c9010b2d0c7e67f8d0106ce0c7c27a832d088e171c61385c1196a04942f8827d0bae3472223cd011a150c7e67f8d0106ce047c57b8cfb088e13f465a832d063e1c4c0fd846c9a170b5c512805d020210c267fccff1a020d9c64f4cff9a0233fc22e865f198610c20ffc50b03fe14424e6c561139924b62b081bf837e1432223c4eb19f6310c1698d071a16111a0fdcc8b15ee2ca422f85d70e4e14340fd86a28e272bdc1f9892d08b6002c2ad850d096e06fc3894cfb85ae289402f81c08f730e3432f43679a02343467d84f100ba0d9c68387b9086134366868d17065a34042e085c70af6346c61381251a3f09f468ec1d50a19346e512850a9a3310ac68784309a2f310c27d85490a15345603a8cb49a27340c2e74d0d9a0233fc686832d1a02344451284311a160b5a688cbed184e343e0a38cb69a1b340467f8c4305a610c4685c05d0f7133fe2158cff144934264318ccf08fe126a683cc4305a60dbc2154d058a6e289a681c28510c534062248a1e99ff10ac65a807d0cbd33f667e852d0a52227a67ec8a10a6e229a64dcc9b19322b5c36d4cfb89e20b4a67cc45907e533de56b873e99eb33b43bb814d001933ce214850b072615aa678c02d035133be21a83f319c933b61a8877299d7221c42b89571059339e4408ce7110d33a644288a91122228c1d68abd090a2d52673c94710fd1dbe3b7885299cb3374669c06b14b7216c6558b248e2b216c4438195109110be102871485ab064425b411f885e1124217836f144a0b5450f82d9065a047c2198a5b029a0a4c0a6807f08da08d41fb4a5b88ba320a3b9c433023f047c0a28100885f334c2178a5b0ee6170465a85db052532d6215842d188632dc65a477399a608144648076885f28942178ce312a628943b9843099c708142854ce195d2251a5e4cbc910ad337e430852d10c9337643388b1032a215266dc26510cd33664558879115e224c45282e5075a12142938b3a99af01ac4344cd584da2012669ca5b19a3171c3e48bec999f278c4224a45948a213a666c457199700343e24cc984aa16aa195c32b06d60ea2663c06b198b218c28a88648ee700343b982d699871f242e34cc1998216d42d88862998321a42dc88aa85ab0c7c15b82d4997f0fb41814cbd8b2a1b6a65dcca1114132e6543884291b3081446c442f829a05142174cb78236040265ac32d07b51dbe427884b10a21dbc423499d933a1652074c0e901d6048405b4cb390c2213c6018824996321944298b33105132be44183ad111d32b6440848510fd32ae42e83ad10b532a6196831f07e5329e428817910792f4e5e988a8994b2c542ce4ca391420b9443a4ca18a2a227a64fc5f10b81327623f86509937220428a88829933273c4474c978a2a209a64ac73f100a1bca649c2e5075a0c5435e865a834305e411f81a0991b12f464687ac8a77061429d84a299230b244cd894f0a360e0648888f1079a0e041e34bed97da197c218496787be028c4b34c8f957a0f1c1d78888991b24fc2cd4c8b8ab2179a644c55913792d761f983f506020314005446f82b6057423746a58d4a0a92477c0f511dd2b8e51283348bb3118c230880c84e309c423184610bb2175c351819383261d0425b45d984e2118423185d90bc22b8c1478a39048e29c458e84b916b9176613885650aa215643ee8c3e84e317642ef855104e117662ec85e7132f2f5c3a083f88bb30a3c14885d90e821a8c03c8c5f0473) (ReplayFast.packedGroup 6 0x334a0cec5b50dc5059e0b781670db605bc0b384b9033a32840b7816719fa12e40ce8a3111861d144a18a27055f1454431425188120f5a0f4c2871729067667e8853114e090c68a416782de13dc0cb819d114622b404fc57d04d614b423e87db0f42219c2da8285144e1d843af8ae70cb21a444e28743055e336c131809f02ce07a4128419d82de17c40ce85c08af7076c0ec81a8833b05bc27a84f7097223a42bd857d03b2094c310803f035206040ce876115ce26444e2859711cf090c427419d8c4206744738a2710c1239e0c08a59138906760ce862193be21922bec16f14650676292852d179614344308243036616d4136819c865b16d4142826d065915ee0b785f111cd11de1d58332862f206c68b882882df05bc45883170892171c135811f10ae1c4c4b3431782de11dc2788879032e229423e88b10fbe1e9440984b9110e0b244fd85950e9a1d3c35d8b1916960e740e68a430c3a185442b8173091a267405380ab062d11de0b78cd687030264058434b8bf211da15ec31f0935079e0bc824712be2a820b7c4b903ce13c415e86850696228c43b88a90a6e05bc2248a5f0ec21d9c573860d13c22244433813d07ae0ffc4158c0510a905be15e834b115216c445181e709e221dc40787db0f421a140cb84b9110a297c59a87610ebe0c4428d891102c6147418f816f0dc50d2e15e84b9198234fa18fc173070229dc37142bd8972047c18f88a308fa2eac3b08ae7057a1cf218fc1e7138e12e466a84b909e223ec08f831f0b8e17041ef857d0af604941a58d1d00c10c7e23e84ff09e215bc25c86210b1a16d43c087ef10b2216c16489fb063e33a4592462189e212e431048fb886a112421485950e8e1d144a7894311f62be24e3c1e70972271c66ac5950e8a250c65449c7897213c467784ff0ade11f42ca87470e9e266c58c89d106f618842c685b510b2216c16489fb073a3352310c5950e8a250c2e786210b2a1d144a185cf0b96150c4eb874f163211f43a688ff0a461d1c4cd89d1153621644fd81cd138d23ee2da885911f6216a4e3c37b10b60e745a589c699f309b4121829e99df047c224842d148e0f7c03a8cb699ab0c7c66a4ce986c633560e6872099a704f41eb4ca9953621825f4ca9b10892f9e04580850ff60b9418c4bab9536219a5c5c18d10192cfe3af8a9a94eb2a6c42d49df93be2a6a1c0c2c91336253c1c04629879a0f1c0568a74857b0d4431482bc88ef1b2c23b41e783ce2104433898b10a9054e02685f90d9a23341d28152964f0e942384477919a0e940aa8476842b0d4410a41e789f6079c224811f15af171c1eb83df08122f82543c03b03490a9604380890549079e0f383788e3b16d4430437980d621820f3c37903ce1c7238fc16b0e411c76035883083cf12e438e85b510b615bc2ca874f16320dec0f3429b886a23a41e4847508e2070c14d41e78b2a1d3447f847d0a461d1c4cd89d10b6a13fc0f3471d8e3a2eac42d471d88fa2a1c3a3874d0e9e266c47f8b1913a2148c1bd847d09fe15bc5d581e783ce2112310c28510b506160c285430f59148e0158029094d0dc614385cc86970d2c1b843798d0a15bc25c8ad7100e1f4c3cc889f10a220f40bc82470b2e047c3a3899f06f222040f3c179048e165c3a3899b09360d843a688ff0cde079c3a8860d133e2c9c2a0871d0512073c291871f0706188238ec2470c4a1c740b58522964f05e412385970e8e266c24d82c50e9a23fc4cf8c470be62c9c5c5822495af12e456b883b109e05e4123851d0b2e047c3a3899f06f221fc427883b048e05e459f437988920f7c2e380a306f12cfe2cb874512861d1c4cf87950f9e200c2d88d150a7a173c1448b3f15d702b413c822895af14dc2d884b91a6128f65138844946717c42e148e78b86076c4744705890e12822d1c3f9064a0fd2197c61517d10cb6349876104c62f9c2e642d788ba28ca10ac2f3057907ee38783f8838300340058aea823f35141b7813d023e11242d1411f827a07046a2836f086a047c15f84b903f6322c3c1844905b232a464d41fb827a3514224836f05b213ac19681fb056e070415f84b919dd04f60e0811f027a239c09e81c11a8e35141b782d909e608545128433089e040403e8704827b351c5128d4506de0704219844f05b20cbc1968c15086a0afc25c82d719f2298c080813b016e039451e888510aa2244415813d10cd28f652d8a3d15ae1f9440f4a3d90f6212c66a882085af351c5128d4506de0704219844f05b20cb460a8435057e12e41f9810100fa0b5c2b58c9a85af351c5128d4506de0b5c0e08c1505b20cb41f988e9086a334c46f81d51479334e16c84f1057e12e46608cd319d133de2b385e699e70e8c4354ce58da633dc0d74cbd88fa27822d1c4e705b1085627682d883ff075428841c18382351421481ff042a116422b85a309e6139c382c56b198d168e6a38d4506570dbc16c421583fe07046a2836f086a047c15f84b90b4623a422485e90b86075469388df06560b642798c990d0a1c1453d8abd075a1b3c36a88fd1a120854653c5b90cad1c1641f88831a46214a2d1c1ff038235141b7844908d20b6427984e719e6331a10acca70b4507fe0e08d4506de13b422482d88383070410a845903f6350c0ff82b709721b6c66087050b2a1d144a18c290f37172c2928bf48e0b)) (q (ReplayFast.packedGroup 6 0x13b443288af10a620fc65785b516c311f45b04ca5813e13e42f785c1086a01ac42e885b11ee21623cfcbbb08f2028c01a879e860f029c1834a978bc6177c45a8a96993705cc09d4c3585ca05dc3a14be7996a22ba5d5c88f110601644144477806601e423b4b2599fa149c4554b0995ce27d4137887a955b0b2443c4a8f906e212c11f8ae493f30b944fc45378a6e0fd251ac11f07ad14de1f9870f020513d64408537110d085e2ef85e315822042081c42b155a10ca072c6370c1a164204fc103009e1b6c0818217013e15842af86d3064a040c10b809f0ac2157c3698a8f1146013c07284f4864b291c03a40e59122047c23e8449110a113c21a88550ac2157c3698525097201d405b83510ea610cc16d8325064e298c08c84a101ca1c44415894f14692a3e02784f50192168a10bc103009e22b410b8c0a869b02b43924217813e2a3c46a8103013e0d3410b4a8f91d2040c04f8b09125a0d343694217842e179a52dca1b1121263e4508caf1756229a48aca5310a1237e42d88451272206a3bdc38d06a91c2e0ae882684032184432885910c6080442e42158892271a081c04f020608545f3870b198610b2385c04f09ea040c25c843508921c2c64d85950e8e267c4a787450d0a33143bd8515195e329a3bdc019100e1f4c4288881164a2232385c4490972168c06380b90b2a1d3c4cc8d3b0a2a1a064418853127220a22dfc88b0a4e223a10ac09f042a10b41a68cc2842b027c10a84f7851e179a10ac44f089a040c04f821513be0d3614885e6842b113c03c81dd80fa0d343854103809e13dc081842d148e171c03a87c882af0e6c238413b853e0a840f0812d1229040e0818157013e047c22484350ac2157c02784f50972077410a813b046a16543a38691133e09b452980170ef601d41a888df186a10ca10ac215005e168a0eec8450dce090c10a81dc82af112404f810309fe172425c84190b1616fc2ca8747194a04ee22484b90b2a1d3c4cc874d11fe1d1c4cf894f013e047c22784350ac2157c292804f09ea065c05b868114a604ec00b877a8277047c18684b900ea0d443a9843305b60c9419381430276128407281568ef716543a3894f001a33940d781f50046334a340c84f0dfe128416d87528b7f040c04f85610abe013c27a85a30192002a11ac47d109d0776430885b0ef62172081c09f009e13d454787510c1a1d1c348810319de12e42ef85e704fe0a3c148823503ba10b446a80ef14722fac53841dd84fe1a444cf843511d216fc67681c30d02263c0ee884f1092212c3bdc47d16590776529826d19f205b4131820703b91a064a787810f761fbc42d884514b632ac5a688f118c6090c340877a8207027c677804f09ea12e42f382350bce0a44147827f0ea218343a289f30e8e267c2c684ff0b9210646528cd5085a291c46a8a390dda04040d7800f03ea008c3b4873f14a6090c67c8103124205cc0bd801d19c7082c1614cd58bce0a441478747133e253c21a8ced00f228e40d78a5319ca07d4011876919a70f4439f4cb784da214a11ac2350b4532964cf894f0b1a1e043f7885b108a16f41218b4d02d60e0c3004be780fa01ec2b343e390c2219442c885d07c6218a5d5c485194d2b061c88ac0966b157c5844a7786961782480c5eb14cd046609d81188f0710b41ef8145196d013e027809f12021e0c58d8afe9203013c04f85eb069523ee2f5890086970a4414782d70da5085e14786d283cf200c5f387f2820b10d4545404f813e23ec0278217061a13c453b845d08be116425c8a8b0b2a1d1c4cf8a670d0a15bc21a88e903860d2c59a8b15020a16e40f34b3597c618ae1478b1a83cf079c596862a83cf21ec0f38836820b2144082883c869716543a78b1906f61d144f9874d11fe1a143c087bb10c2218c42e8a5b10b632ac4188b4b0596248429d834a8c571cc441a44fb90a21cc441e4217813e23ec25c85950e9a23fc27d862b14ee117422f8aa1042d2c961e88a5295f3218442e8859195628aa550c5250aae1bb400681af197a1c8a53bc09f11f6013c53b4a9d90fe21ec65e886a94ef2a2c16b85df0f06155c52cc44f089a0a444efc101001a2a72315c4590c560b5c3c18557038211640a4814513be10ca519c26d0486259a4efc5a303f5271e2168cb707bd013e02784f1013e152c47d82d7042f2a2c474844d042e0ea42c249018a96177a47dc5eb013d230e1a88900809f12e46528747133e027c2a585eb05ae177c2f0845f009e10a4545404f99c62f8c5388731009d18ae22c85de82df147c0b78a4288e718ac470416f971a089424684990795027e04f816f116213d427b85f10e2604f42394725814e1fe2239c8af114a215c461874f13321d1c4cf894f0fbe1e94409830d032e1c94416860708e51c96392888708920942392c5c1115e229442b88c30e8e267c4a787df0f4a204c21a88e90cf2070c4348bb914a61fe40b986218a3e18a20b3cd1907bd027e0b78167115a228c27b8197013d09261d683ce82cf12e40b784f7032e13d418681670c42213c41282490b2e1d1c4a7899f0e9e266464f8157904a09243ca87cf100610d422488e910fe070c0558725171a0f34595848d0596184c0ab462182de327c224843502ce05bc25c86210a5a16543a28943062e2a6c2e58be910b616344ab43cf8b6a06741e7457d8892) (ReplayFast.packedGroup 6 0x57405582c9136210d450e42498382027c16b81e503de14dc2028c0105ae027c0f281ef0a6e10140e0858107c214b4554857b050a14b41d185b50b9a09243b288191632295a124c52d08fa147c29082c9097616d42e6894d0ec21d7c18886b9122231544a5831e83f7211c602881c8383070404f82d7049207940f78537080a22bc15e8bcc83df10041fa85ad02060d9451281fa83cb0b5c0e0831703de027c19a80cd065a204410988610f2a1f3c43f884f134621c42da83ad0ffa173c1d182c9099e1d8438386b913ea31941e5831b18660792109c97f04250cd62c084110b5a0954507879e83df0c340e082d7013e07bc6698be706f212ec31e41ef862e070416b809f0b0207bc43087950f9e200c43f888b109e083c41241ef8b0211f425d852d14021e043f7885b0f762174655881b108a0574055824112ae2cec21a844305b60bb42158365144a0cd401a80d70c8a1924321894f133e23fc4a18b13138a2e9c2e981ef13f92806296847d0b6a28623b9c5b50ee51606517886489eb205443c431783820b5c04f824919ae0c5c6698581057b10d415e424985ae070404f824909ea280412c8cc689eb092416b81c1013e095c2d6840d150a32ec6608b31139e330459884f5075a14546804b3190ca32bc4478875050a27e2073c285144e039c5f54a85914a22bc43c84c519b1298e34286e294370b6c54242498492286c50ec42d08560cec02d8a6302020fd41fc807d08022cc250dc1c10d0a330416b831719fa1eac50cc773152d1eae4308cab14310cee2e3811d04f90c5e44389e510d1092621a81c119820b5c04f868506761eac12b85ad081a160467e832d09ea092440883ad062d20464458a1d042516064438581115d0cee16b81c1198e070447481c3086a0b5c04f82550b5a0cec1f084011022331467e8a2f0d0a2aa4518826d050a289c3b0875f0ece1a1c306862d19661f8c3ba87af104e207425d8c9086770cec6608a9713ca33f43428773850a289c50d8772945f0a1460349e591261e943ef8813105a215c10788ae90232f344574581912622944a98b5b10f113d643f888709ea25fc4f2438790a620a443a8057107d0b5e0e0809f0bde170421a82d70eb6316c5b38a2e8677216c655884512ae206a16bc44d11d2170c0ec81dd8b1216041d441c18bd2027c5b3833b0bd2178c51f82911216027c2d48b8516ce169c16b81c1102210441c3833514d2113c0ee47738ee6212a16bca3f0bd2178c102809f01ba23ec16b85a9047a2d9c51c8c83052206bc3798a710dda1cfc1d680ab0e6e09b42428223194e1a0a10bc64f01fd07062ef82170bc623042b081c095070ee45414b098a5a13145844a1988ca218a107c26d075a05740558241166618b45e0828305021a0c345899f13e62c6434e8a19054e23341078bb699ab09642d44cd3881a014254bc8871092207c142869b8d36301219dca970bbd07ee2008b850675070620081c1028a05240fd843299630a440d74a1b94361d82652ca9b14b306743af4a35880a0142517c06b145e217442d8acb1035167e23e831785922d5204fc09f062e299c224859f14691dce42e887b1666208218bc3170ee62962649c60d18052d6e17283a30df91dce04f85e90b82027c12a85e90bc60a442778a3f16b620441c6877296b723a4102855f19da170c4068b5b03b633c2604c1791731296618b809f147e17a452c84f90bc602bc54b8811071a1dcc5344bab907e21944298cb7047e2eaa603ccb111052a5e2f18291040a09fc54b855f1472320c3798b330e7d07760ee8a1e94b3027c18b8a3f0bd2178c10288fb120a29645454ba38c1a13f23cfc37919ae14b4035885d1062216417283a30422066c39485788b47215c43c884300ae20b2196c865115e228444185b508fa2e8a18bc09f0b460954279832d0f3e0f843d585370b3e170421a88e9179a0c5c4308c0190fe213c41289a316652f3642b8879110e20b41648a3d874602ac0ae89b0862f14b45548043062e21642bdc8471a162ccc40e43178a5a15bc16485c30af606044e2871111fe253c3b183cd147a02ac18b4aa990b621245e68c09144d1e7e04f85a309e6095419684b91552218443f88a5109e222c43883ad05920e8c4d18a9b16661d843b288250e0e1ae44fa8b1907961e7c18d4aa9897211f4109889310f2254c44382e505920e8c37e8c93086a330415eca470e75084e23e852d13ca2aa412485210a3e0b241d1821310ba1e343fd87c70b6a289c3b0875f06220af2554c84b102a211a124c859049221b24f2c86b10f605dc54e45a3865a15bc04f84b909f20c3436c85a30802040c1f982bb00651b661bc863d88fa1c54517806b19ae1e043f7885d19561eec4188ccf0a5a084459d82ed0c7a2aa4108823f13ca110c22086d893cb084411f847d1a422a9c16586d9973214844f2463d847e10d44748d2115962a9c0e182cb0c3a185431e803b034a19ac334894f128627cc4788ba701822eea196c09f065a13cc277888310a6228423e8865115e16d443a809f17460f8429b8c010b3e02ac2e084350a0e301c36c4ba3911e328c5d1432d813e329443088a110fe229441d884f09da21c4692826d047e1a1c572832d0d09329604f8ca519a613b45f34cd3813e1eac6694b5596aa0f1a669c06b145e216c418885900ae206a652c09f194a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x227a14dc28f0401084e006873e840317b42ab85e081cb02dc14d80e506ce0804434886510b6217410988150976161436c420188ba117c2f48a71015e2d9c45a8af909722ce4100436790b632ac40d8957086a0d9c3d8886908d213d4538838b0a161eaa27acbf900ea0d443d5436790b632ac40d895705b310d453440e5816e0a6c16c80e500d60d9c2c284f5111e204444944f5875a329427a88ae8b0b103401f84f30fb211b40a58141156d0d9e4f28a2f0a5a1dca072c0b705360b6422e845f01ca0d9c44785e9035e22d44e7436784ae17a40578b6709f20d9c2c289db067916161d6844d051e22d40c68873047616e405c86e30dba2eea226c00d0e450d9e2c2887481cb02dc22f845d05360b642f485c304d60394410815d048218b44cf879f0d3a0d9a072c5e90f3e1134072824109fb276c02c40e5875a1ebc3ba86f3102e13f423281df098e08442dc8527194e03943948683050615e42f98b9489fb1bcc45a8826889b276c5d542d991060b6444385b5050a2a6c54b87610ece2c24306886b0c6e103412b8a4f10690b6627e85e908ba02bc18485151102170422682d90ea61cfa27ec5e904da207c0ae879f09fa18f435047fd8a4e22023cfc2550a7210442d5467d906a13f44d287308a7313cc62b429b8536217442d85ef0a72206c05788590b0b276c47b453990b621742f7872485370a6c32243a98bde316a14dc0b70a720a6c3248661075221b41368a8e875314e422e845f0bda28342e08435089a23a447b83a910662a6439881d90d12161447f8aa08537117c22e85ed04da1e7c33e841112b213bc14a871f05361a0c4f98d388f3f06bc4108b1b04fe086a33ec5ed052a0c3433e829a8e4b276c565429b875a15bc38f86830d1627cc4ae8b1907ca0dec17685c1169a0a6a38fc26d0c5a1cc440b467d8bda316a29cc5390c8b17bc62d806a8a73117c22e85ef0f1221ec3fb86450c9221ac17284bf0cc220d4398823f0d121a0c4cf88ff03361a742e08a991542272400e842911d2075429c850f110114e62dc831f0c360ee429c87ec8cc317bc2778cd48c9313b420689588c8b17bc40f815d18b620d4398868b0c7b170458c8a9e863f0edc175861a857b0a0c5f540b78382228c23e80b6856b02b422183c8843b2d3429085f9176e044e05683c8816f0704451889110ce02dc43b82e5083222141d687db101e1e8415e88ad063e131427f82c913260cf435b899b129e24441e580a70226087415a42bd8832070443382bd05ad04d61d78134855316cc1544537889214da303c45b199911be043846e8b9b12fc65e434b8ade0d2a2bdc559165227042ef846311b21a8a0b7c52102dd150e1208606826b005409a415386f6054a1bec5b306f90f462db8b7e803300641e8453b875a2d8a10dc241043511de016847680db0bb403640e78b6a039a29bcd11187911be009846e88e715940c9446588862a9a0c3c489030d0616260818487ab0f54695444f890a14ea1cfc4cf073d0f0e21b847087831164558434b893a2c92174cced148d08ae1c78cbe83cb17e452188cd030e238208cc28302aa08aa081c8bb0e8e267c52982430ea2183400e874d11fe130c1368447015a029c3e387fb0f1a0cd4261816b02e6147c1618a430a5e0ba447040b783ca07043d087db101e228c442889110aa22b4136820f10560c7c05b810308fa0d2a081c0ad08862f0205bc855047a08fc420873d148e0d442278433020602dc08c8ac486f3055423a41878a62061c251434b89fe1064456826d110a22441d688a3101e1f6c3d088b7056a029c11186890d061a2c4cf88ff13e6257434e8921003a148419a89fc856b09b41d682b50d121a0c345899f11fe27cc4ae869d12422d3400e85211486189419ac53103c6128a15ac26d075a088c110817b02e61c9428f826d148617e436088e105d60ad434f801d066a1c5c25384a103c60d2629788cc866b19741f242b585d627d415a892106910c7e0e086da83df029c1d68b4d02d605cc392804d14861b1c23941e5838215bc0f7831f10ce216c655884513fe090c3a3874f129e267c58c8b4b0fde1e0427f81e4865b0a1c2a185d2863f07040f788fb0ade106416b831f065a213c42b861915350cb627f82430b321d1c3a2894f133e250c4978bb91536204c4a981e4863f21244438c4b13fd0b5e3d087db11462214448885511620eb413685b5050a2a6c3b0875f0eca27d432c869116322eec243848919b62d2c04d8a7d16d107be0e081ef10c2219c431884513fe1d144a18a5f10d217ac48285df134e155c53941ef83de0b5c427885110960eb418b846510ad0c5e4828a39134d0b5e16b826d048616643a3899f14a6088c1c185990e8e267c497894f062e222c3fd87c7111a16e424286e307820f0c0b581730a3618a218bc5990e8e267c497894f0ade0eb418b85b9100e079218bc68516590b5e0e088a3112222a41d685b9090a1b8c3af82bd1a0a22c215ec1c1049317ac1a589a683df07044428849110232b44ff85b90e8e1d14371894303de221c1428ce683df21ec4ff8747133e09b412182230f861e242b781ef019a0ee44ff8747133e294c3a8860d04da090c48d816b02e62a0c319867d148a02c20f7c81f0cc209fc4d341e5969a1c7a0e0c09f05ae07940f78537080a07042c0824910b6206c42288590746) (ReplayFast.packedGroup 6 0x1e4a20ac5991522239a1b4c36908650f8e2ab84f6835700fc0d543218fd60c843f3433b8ac213da128c4d5107d0406530881a80bf017c0808215859e049a080c10108922ad468c8351024d04061288215089210b4215865f067601f402d810084a31124128436987120aec1b44251842a017c1288c1e864b2f842e342158892085218fc4cd10a5085622f8cd115ae017a08dc11b10b1050e523842d060a050c49e411b8b9a217202fc05f023611241928449042a291c6834309890e0c7a02fc901136a116402f845d0612046c1f187db101e21dc57f88a3112222b40ef82e5098a0e8c2568315057e1052256c3a3098a0b9435a86bb13e6066c37d8a2b07d614bc23c83b9025e057430244158ea601da1f1c4490b82046c2eb850b06a2310c22483e282cf130c264887482371124480805f02ce10ac387842d02360fe40a18c430429046e4da81670856017c621811a82cf24040b343e38dce28cc37f421d851e08720b3c44908be334422c805f136a046e45b86db0b2a0f8c3a688ff14661dba02fc44900be1164216842b1886271c0a1874112e1017e02f85590d61017e224811b02ce10ac621842d136a293455a82150676028c03e805f06aa0aec45f8a0f1482171c13586db04572c54223411b889226d40b3842b188610b461e8ab50f061054070811b0676179c02f84ac82cf24042248a250aca14dc5fa822b056e0aec0b34a2f88ba117c35142fd85fa0032512c15f187d287626984d51065286620384e7141b17a42d34a018e6220da4fec15b0541279615d84ae93bf0a3c5a449c1832206b24dcc5e9168112b646b8563095a313c4ef49b58bd2299a4d8c26d17312696634833892ff08fc40b415f88ba117c0064123801a00b2090c15f0242048c1ed4959962211e2384c40b0e11242e69288608e7b101c39e463d898e18f22aec4e11215063e2ae818e929b216443284dd1061248630382bb0405242e2a88b1c91cb00cc3938bee91c70e3c1c984ae91b322bc26788788e0b1c14441476d90ea14a443946b18d621db2173c2e711c1234664b8828902b145443a45d18406174448584b08f8b08142b44031806200cc25942fd85fa23421d5c00d07551c162948880840712cc10184ae89eb13a427a4607871a0e2425744f5860600c425941c18e0a05bc22c81c080af11341098ad90de6015c5f144298f321f4c40388e4875700cc01783f886d72fac64d826285270a4c67f416f86d605bc38285ef07521d6c3868cd7198233ec035876110b6211440d88591062092c27a436b838205bc2f785c10b8623a421481fe833312ec28f847d07461a5c164891103920c6c23c819908dd0ce619c833706d60eaa2d1c4f314690806136869f0df2007414f839d16962ae20b7c16f0402331a2b5c2891729144e42c86ab10610806382820107df10040fe420182de1c141f7840504010fbe12a816f19821c142d68685185212e467e8cbb1a6a1d8457384a105b60fdc06382019852330469a87651632160428a87b482df1c140b784010382115c2b583510f8907f612a8a4e82df1c140b784f9184a07f42d1888683fb160403588591062014c40d416f8e0a070422d845704aa05bc1f78b8b04760a4c0fe8205040201da0b7c2550e0a070430385ad0a2605bc4348887115e20b443c885704da05741d1862d08f2204658c868a82df16040b7887f10b616d4408416f897220540b78810902b268c412884f16662182408c4b90a5a11f42e5876115ce04f425082db0ea61f120b7c5b50f021eec3f7886110b2211440d852d04820574055816e8a27031c10e83f703fa0814387851286d310cc1b4842c8f6b1c2c5c184788f63229c439882700a620f23d5cafb0d551dc667087708f3f11e44dc8a5e8eeb26d449c477388021cf627985a682df0b241d189b108860b5c383868702dd1c162c980b68d2f131434b46df84ee2e52197c6bb065e274a36cc3a3157215e2322c2eb0e0905d63088a43007605d40d2463d85ca1ed22c2ca79103107a614481e8817f02fc2fd42d78ec21cb437c82d708f113d60bc83110e0e30dc5b78b4e88d3055423c43678a422e5216bc5d3053215e2158c2e513250a6e38386470d0e150a028c40d09e60142100c3510a25032e2068c1a816f032c05b8854819702dc427847d016e213c05b80cb108903962f485e0819702dc072884b019601ac10080cb0382214c23486df04aa215c1428be90ec227d45dd80b90476060407940cb8402070442583ad08ba117c2f4877d0fd6214c5f188b511ba21445d980cb015e20bc40c84c704222cec17682eb0b8609ac3a5869f13ea2b9c5dd88e3017a02ec3f640cb89e614e412a85ad0bb633fc206818d019608ea100c6450382117c22e8be314720802072c849016f0394451847d016d08761298c72816f03944428867016e106416b829b115a2bfc0ef821d0b7222a42b086b10e790876433826d11220eb445187db101e1e8452d865b0c361a4c4ae865d05da2eec10e88cd050604cc66d429b95fe155c2f58a7682d318b441640e5816e1064072858b0b1e11f43e7887f0f2a222c430826d053622944d18a9b08ca1d843af89f50d222eec1f2826504c60ac453e809b02d22da214dc45d08be17a437688b50d09039605b80e5111621fc1d6886105363294452429b88be1174376829b114217a43768515116a)) (q (ReplayFast.packedGroup 6 0x215c434826d00be221c224807d184e2ad42038c431a1901f642b886904da017c317888680bf20b43ba8168809f2ab44434023801a003a00cc023003217a42f1829100be00640e08023147e15642f489bf149a013c0f7401980fa219c02f88850032008c08788fb115a040c3c5855f069e25e413f83c101de215416d82f70a1e09b443b81b30cc6264a081c10f00fa006402780230da609cc064893d0206032449e82db1146017c44288fb115a219c43b81430e1e0e8c4c984350866144437e86b710aa03bc0d9858d0d220742087c07d041d02de3488bea80fb02dc00c8023120a013c02f807d0abe0d3c4bc88d50f160f04077843511d209fc16d82f70602070c28788b7036616543a3874d0e9e1a4435d8b19021e048c0a2845d10a50516136826082471a042b2886b0ede11ec18c839f032e11ba03ec05f016e0064011890500fa048c45b8ac114fe09fc5048389127a02e406385950e9e301c4cc85151a75048e05b801918c20c042b18239127902de0118019009e0eac14880190046013c1d580c9127a02dc081c2f300e902de011804f003202dc0918a7f0a4a23ec45b83ab019224f416d805f0b2a1d3447f814502921aec3a386910e1e10cc28880ef036606ac081858b046a07461368266835726cc45041498c1621820a2c9cb10fd048e011804f04e602da087c45910c9040e25e89ae816f008c00c804f075602dc0a4814506d224f205bc023009e006453f89a70ace2f5c3a0893c813f03244b8401980be043c00c80b715ee043c011805f003202dc0278272803f028c5624019821e2cd400c810f0046013c139888b10ba11f402f887b11f6223c081884a8033043c01188fb009e09cc45b85950e8e253c0d5801f0e9a1aec4cf83170a4a027c00c81d1061601d4027802300be048c00782b11412117c39141d18b2a1d3447f83ad03da0b6c4e540198046013c13988610dda01d44018a47086a2af4427801914a506ae02f810f004623ec0278273116e16543a688ff062e149404f821310fe1eb454e818100ea017c47d8a4706a210d428881d303a21dbc0d58ad5103d0c5e011804f04e6027c47d805f0bce0ba41f4829106161bb445d874d0d762824109812308be0ac422642739916156414886a283db291c0f68752849311fc2668b74836f23842fd8a430ca606dc13980ff04cd043e087820f8046092436d410f809e008c1078317021e223c4d3890519610c5e45389a7120a320c39b410f821e083c02f8023062e24144328853131e2b2218bc62b090a017c011804f0d020eb43528317134e0a4453886ff13fd1a961f48cf68d03220c4d389050522084a315c02300be21fc44f88a1075a0c5c31589fe841f083c4e744c38f4e1a9218fc4411485083e0878ca1041e1454431880711761d1c4a789810986007c18f8850841f017c53d410f8046293402f810f1106223c4568865041e229a1f4cc83001d083e2dc8853048611fc596410f9816043c1218a30821f017c02785990e8e1d144cf89f3021e18ec1578a7b054a14544468851100e1e64398820f107a209c0c88c6a854b00ac01383e90f8d043e02f8023149a158c2f3827f198a29ec2cc87510c1a0a941b98747133e253c28a87990fa622344288915021e05cc00e81c719c633e231dc00d17dd007e0158027003e1f1a316c15d10391816237831a84a3181412888ac8c0b1344266884089ef145443943e3867622b41adc4d310e90cee26684cf10ed0aee164887683df003461f404f86b607bc4338023009e224402f888500f6282403b82bb127a02e4063882b10aa09b43ba862c83df008c19d802307c607ba22ec993108d116642d899310b107be01181ef08b211744538acd114212143a789990e9a23fc45084f70a4a017c45b84a105b624f405c80c70d01117601181ef08b22b343a6874f0a2a23fc4cc889f0986227c27b852500be1a1425082db127a02e40638d3a83df3264027c459004607bc2ab804f08b907be011833b08b2017c1f080b708320f840f745e58a2e1b6222ec5eb11da117222fc36515c511762ab85eb0bc9116601188d683bf16e423f861a82bf0844543402388be11740ef815f0066008c02f81c103eb203439387370aba1f02011c1df08ba117c47286ed15fe057c0fa8769004611640d7805f042629c45f1831f88ca27fc121826d0e8e1d143a78751023220144a7899f13e62c6430682231776308405382ed0c0a0304140863b038e0c7a472c1df02be23940078551145d23960af845f08ba2034472492d804e1812480c4e9031d077e0ef892d17b201da3c9c831199e1772315c74710c216e453141df8c56077a3c1c859199e11fc4fd476f910a216c4248b651069077e0ef835b80be07042f489de863f2edc2fc835b08e107be45b85950e8a07bc4c7886483df28c42ca874f16320dec3a289f30e8e267c4a786850a2a22043cc87d3111a227c4318915181e090c13681ef088d077e36d805f08b2077c18f84cd195e229c43289ff08fe1bfe653874483bf16543a281df195e1ac645388650baf11fc65341df8b2a1d3c58c837b0e8e29ec0ef8851108a27a42dc82e788fe1b8a0efc5950ea218343a289f30e8e267c4a781df0a2a1e643e9888d10c624541d68c0f1842090c136817302f62d3452185f9003a111c46680a705cd159667988828a6f0e9c2bf44ad807e) (ReplayFast.packedGroup 6 0x254443a44778a5a096a236c84b12ae2082233c84d12ae208a231c89d075e33aa22fc4630015117659088ae88b3211c69c884a88ab121c5cd433185ea0b3c198436f87ee0dbc1f9444d905a14a4413441791c6080a03cc0790b290fd61fc83f505f2105a219ca370b950d6e2668898867705343684339876a0ce203bc07500ed01e619d835a80ef01e403b800a87e306442728c5887d31334441436d89c6281219cc9f714050cce0b98003171a0884088899482c300fc5cf80c7158e05040b042938b9607cc2e7429184aa20f20fac291001506be13682210e3e34f20bbc731107105463fe8882805b174c01685ce806727741e4403193061bd2016c5b30a5a2262011c82511422a8c438400f874614ea006c3fd05f2139c4a087d90671002e0a88bfd001a008c007803300161154376402382a22ff4006803300161bb440681f5005a2b6401886d31262113426f859b0e8e267c5f185eb02f22c3a005c00d00162ff43bf800d00162ff422c80310da600b456c824d0996002c5868bfc8017002c00c86c500621b4c0168ad9099600340fa859b0e8e05dc1da81af075e1cfc019891d140e1bcc226805315aa041401141f5805a2b64018824d0da505de006847d00321b1437185bb0dcd038e2db8738805b0034219815117fa0064362843702a22ff400c86c5075e00c43698177001a00b400586e717c6090c136880512ca166437980a30ea2094c3068b5701c505de018827f0da6002c006880d0dce08ec5f1825304da049c64a415182a21d844c885c9052600c454486d282a3172434740b7886e0ebc47c40a58b7603e40a88283017a02dc30f40a1876a03ec05d80a518ba02843454057876a16cc57740318062015c0fa86ec80af05dc2268057001a00cc016833306da0ce2199c33306db00c400c86c5001a05dc22684070e7e10dc20686f307d206bc1da83f0866700340bb844d08fa13cc56c84b900620fa40a28057001e17a42f185ab04fe08f419985c1143e170c1358211053e2f8c516869c866700cc016847706da0cca1f8c95717c500c60bb844d001a015c0078bfd00621bb4296800d02ee113401883f10dd900c6273803087e32ff40bb844d093a11741f883e9035e015c0068033005a0eb41da873f0d32101c2be833888bb003422cc5b50dcd0fc62e583178ebe11f4371417787d206bc0068057001e0fc437684c508b22ff4296817713c2162c18b4459801a015c00783f10dda0e8c1f481af00321b1459789f50df20b6423843f1801a0c341f483f109ea1ba20fac00d006607d222ac80d0e4e18ea1f8c00d07e210ce093873e87e3003402b800f099e0e8c1f481af0a761a6400c8bfd0dce2ea42da87ab0b950fa6005880d17c6332c20286f3001a115439f83e9047609fc59986e687d3332c20286f3001a115439f8be30156015c0078401089a0e8c12a8ad902ba284c32386f908f1015e00681270bde003439f83f1052609545f183e90de602ac1208433035e015c0e0875b001a1cfc36283af15b22f8c02a844c80af203448b805688670fa43798be3001a1c9439f43f197c60fa43798241001a17b4373826d01ba13f40d743e9801a095c14980190aba17b432486c50dda2d04386844d0e7e06bc1e0c43711ed0eae1a3842087130edc24586e286df0fc40a5820283db0ebc0f641358b6604d42e542b9875e0b244f883c683ff04a41b782b903fe01821b4c7ff0032204a1aac2130c790c7e10884c5074600dc0ae847b0df21bec33686b90e5e2b4c18c849f0d2d0c5e2c78aee811b023436e42b18c9a035210cc5cf125630820d3c9530032050e0d3814310f5069e0a187488193151c06b409d87fa016c5b9405d90ca1d0c430405b860e17a41fe84f30b4213a402d80c717422c1c17b838f0f4630f463a846b0c1e292c0d3823a80b70ff463e805b1702305402e84510139016e1fe84f318860c2c27482f701920c1c2d085e9056212ac235807f00b60f6c21a845105a623246608c2911a233ec3b287671632183410c81fb180a2aec429421990b22aec432405b808602d402d821902fe08dc0d4430b984e11245fd42f787fa0bda183c3fd19910bde4ec890c856313bc2f78ba48437086c4d588b084e71e1c133c51f11e9086e186804f110e1c1c10d826702f205cc0bd884304e6221c40987df0f4a254c1d7848d113a01f4202882d0156141c221831e84cf1c1c443830d009e086c13386870622244450b84bf108622941398953075e227403e8405105a2bb411e8a6e84e70f2c05586611059099e2c783c7086a29aa10dc30d009e22bc46c8311110e1ae438388130fbe1e941d1821b0636229413389110a3e14842c782b5060e0f2a133c03502da05e44c488428437221c383831110261f7c3d2849d08fa14840e089110a3e22740b984370c51084e35a89f3165d083e16f82e3119d056621d815883df176c63b41ed886e255a0e9c4e90b5107462e789030b9506ce30383548357052c0a24149897a2a4449f89c8828b119c00c846c82870ebc1d6888882471d1c3a2874f129e27cc58c8abd15b611c415f8a1a821f0cf44494103875e2272069c6d5129e1aec37b831b08de11ea03ec2550102070202fc05f0172215c434826d105a07044438169133e1a74537824102ba22bc10d82a704fe084411d81911085017e42b886904da20b4120815d01a6))) (q (q (ReplayFast.packedGroup 6 0x226216ec3b5194a219209ac0c705ed040e20585ac80db01b444785a305ba02ba036c0af041a214c30b81c111320f846578883114217a445785b300da119421b840d061a083445080cd10161f5c3ce825703fa16b441f84b902f211f469082cb02060e941e186f70dea143c4a181348c2f10345a081fd05bb17a45f3420d841a0b7436789430c1722bc1e5ca9b10c90b76429820d115e0b74441832519690b7616e82c9183a21d216ec5f3111e0eb410688af019a1f5c3ce83cb014e219465a85b5196e0a1454d805104321d843af887505ba27d46328691177617f413281330c7d08362f485c300322d0410645f3880a1d0446245d1829a17420ebc4e703ad17be0ad84788b030c94270c3d5080e0dbe02181b389d206ca192c40b04b202020ebc36f137905fe274825514ca010c0bf41b384aa05fe4c48a2103ae05fa047c08f036610d419284e10b02018400c84ed110e20b402f887910ae013c51e4581811e0064030832509da0abc047801900c20c9427682850a2a209c4408b3310a113b62c088ae89c300640308cc6811f06cc270843500c20c9400c816f09da30a42f78b83011e344a2f7cc290a2a21946578a9b08fe29622b4c3a30b4113b612b81c1080a0bd406380e9808a03a2270c325183a07021eac25501010e360c884b4836706cc1c685c7023a10c21c6cd1b0367018419281c10032171c1c68a0b03650e3600c8061064a07042748cc683670e344f281b2871b0e342b4877b00f62482192c3d5187a102c55a84490649076e09281db04f90f561ea8c27080e11245f68c4317f2330a0b7c16f00323302231c75d05ad074e12c81d286bb145444b4341858225fc40c42c18482092c417422f980618dc40b420988c6221a0eec9dd1641060e1a0878e81bb2ca4325814d0eee0512049ca67112a20940528061104a090413688a1099e1f3c4018795061a0e8c01186f90df61c0434386b90e5e1834110897d180609fc2f085250a3e126436c807385c20c52030c5ef00e61c342f980dd0c56018427684e109de024c1fe822e8127198442d40738be60374315806109c213bc25c85ef0306024c3f787811062217c430885b10ba11f45a0881b006e092c4228ccf00e6194c30b85c303ba09ac1b9815d165e182c36e86e51336267c32682c1160a1a02039c03705ca1e043dd87ef167a244c29286690d6a2e4c03940938be60374315806109c213bc330818301ba18ac03084e109de024c44a884d111205dc1ae8682812716ec0c185ef1682037403084e109de12e4324863d0f2a1f3c41d88251a4a213c01b8179048a1a24346826d0cde164405081a100e6120c5cb8209012518f603084ef09c203742dd81830c9228ac30fc65d08fa196a30bc2e5064614942a586851675182e1728c6f145517ce1df862b0bde0b1e2e1820d9416157a0c1c06109c213b4315886f01ba13bc42c85bb0c79040e11f86cb0d9a17e430b820d00760694335899f15f9037631581830c1618ac0c185ef02861c341db806109da1a2c277861f0b1e12e4122817901ba24444a48aec81bb0184277862b0306187c2f781430e1a0edc270868f09da1a2c06e81030b1e12e43fb878902f2091401b856f02ba170421a84750df21bd418886470d0e250c24d80d70be6297c16380a90e411a3e44a83af10fd1a2e43783af10d5187e41c83af10690ede40f83af1045060e0c183fd0bde018427084ed168208be63e85ab045e0bda0c1c5ef1682163c315806109da138427784b9076e1e3444487fb0f8e21b441b888b10ba2084425823f006e05e4398815d0d121a2c47e866f1332126c0d0807301ae0b1c0c1820d0152187a1dbc3b5076e0ee443788390f22213441187ff10be225411f8731006e0574344868b0cde1aec4cc868e8d031a0406a468f81aa06845528681817a1fb2331c893076a2272330c87d0b7618ea329c85710d2210c4528b5316c1192642e884b106e2d84445463d908e21644198b6110e118ee42d883510fe2d84424462b80c213842f78a670381187e5b6861c8c1721341d788488c0f2f3c23f819510c51626142885e864717840a685de83bb002c0a28557121105be5b588630b76225a081c103110d01862f785c10b8604a42d485a70c0e01840ec858903ba101c191855f003205bc11684b28c0f04a44b5436f8802139c17c88d307260dba2f6c4e9117d06be34381ae8bc731444d689d48913122437145db90ca216402988308b43023c54d457d918222d436b800a8acf006442b455f8b822de42e1455d89ba1aaa2a7c39302890bd62748a34856f1cec272819109660bfc17a8879056e0fc442b83a91162134c2a740c384a6030a2a7c893115611fc121859b0e8e1d144cf8869194e09b40d383b5044622740518ab48a9b15342a7800a8a8f130430e8bbf18f5143e11f8aaa827b0844268819e821f22bc02f8879114a04f444381c1021e118e21b889c827b224c02f8879114a22bc26283a304b2102c2d68463114a0b9415f83150d6a27cc09e8adb1139118e4498c3d07ae227421a8b1e80bf118c12a83bf14ca069c02f446396fa221a02fc3bf00be0704028846289fb103401f80e888c7227421b83bf08c5017e1df875519d610dc02f889c89eb11f41d785b30cb1137e20c8a3712a22dec36784cb98922192255c7070625127e28f80d28917228415c8870890f) (ReplayFast.packedGroup 6 0x8a61da88ca843f27cc56d41e989ca0e320d6c45b08ae002a0c2c06b003503161fb83f3018a105a093c4e30a6d04064a28a02812311c423a835f012103b604c8c3a81070b24269858f0ca205e40bd8173091a1844521836306be0f3418d80ab007101762a0893a803701740768c1d1036020c42d801b03ae2174565884481db017407685f302fe018402e80ed0be6176c40d40ed90b20184432808310b6006c42e8abb0df21c1c55f40dd8af60372041c0ed01062df402180ed03660172076c083024e217c076870100c2023c432807702020d4418540ed999e03b44184127999e20c40c280ed00ba06046678831108a020c40d82410e0201844328101027a19ac4cf8127045a08dc11287570b56028c3f081ac830b03b4380876700c22194041881b00360174590885909ce200425885e90a4a096c43441018106206c00d8407030903b630686730106206c422824100ba0184432821113de216440085e9020221a413c80ec810701741928257168217cc0418757035b211442c894d10ca20c400d805d047e17a443483a31a5e11c437c86fb0cda1cbc3c98513030214943ea84b6803718ac16c8869035a0d8c00d41ad886a10ec42f856b011d04fe03b8a4706a2238c5fc8144803706b442d801b10b204fc0768b7d106103b640d815d0ade101c02e84e70f021eec0cb82110082003442e884503d2087c1ca836508f203b418586f90a4a217c4fa83b51375087e02e840709ce0cc409341e98422057439987351632183423c874b16b209dc0f4413f80ba06b442d82570ead03b62688578803706b442d83a3027e03b400d84690f021fbc3dd80e8803701740d6885b00360c940768831042204fc21a87810fde1eec380860d01d2171c144815504d60a8a00dc0ed035a216c09f83a3061a15bc02e881b0086057400d84e908f21bd412a894313822acc480886280370e8c3c087ef0f7620c400d870108d203a200dc24b006e08440ae864d0ce6183406b89ef0e96125c10f801a81db0e8c39687330d0e2c640768a57103503b618681ad10b60174192840b1062011412b8479029e03b44228ccf014608fc112413f861a15bc2998229129a144c39487331632017409f8bd110ba05742f9881a84530e8c02e8325013a206c42e815d027e2c020d6c43700c2191c43240e9899e1b6429a855a81a3101407440cb96222cba02ec8610196017406885e916fa216425f82550032217c23e87090b56206c1fe885d076a2cbc59e86e50a4a18342f0827f0b8609ac4928844830b2c8442c40d180c2034208dcad1165d034606580d110362d042f4805c81a301742f4883104960334432821110c2130402e801910be0abc2be8845199e21741da85c304d6040434f866d0d0e27d40d2822901a20f9a05fc2bf18f9017603088690196219402e885f011e112405f885d07fa34b41a88076817f21840658c3510b2101c10a8c3c80bb21a42d9886110ca14b42e5876115ce032c02e881b086602745be811a80bb219443088690b6614b42e5876115ce1d8c397876516320d9c21d805d05b612ec28f89f501961e043f787bb035a20c41088185188e2c1c290857910ba2e5430e8b170c8a02fa1b3c86110d21e043dd847508e205740ad8155103606b44188521030a2e52065c85b0382217c1ec8869146e032c40d843702ba11d437a894300c20b720edc47709ea1d82065c0cb07b2101403081ad01d2151c42240cb87b221a443081c110b628dc42f87810f7621740ed8859081a095c0fe85ad019620c425c886505ba14b410887610ec61d94573872f163206142bc837916960d9a1ecc1c10c95077616483af03ba0f1a19bc4370679076e23e84bf07b214b431541b1829e183a0d6c86110d206c442f80610c7a1d8457388650a5a01744e282db030206b42d1809d10b212ac42d41ad84b2218408d803f081a13cc19b89a500fe06b20d8c1c10167102c05982590c5e112461e8c271a5a076c13e811f03b206c401f8c428a8f070432588690c7a151c3b0464b8bd20b1a31eca3705b9151e42d80cd061a218443284bb08fa1e043f787bb062219b4343852100a220c44f1823f0a3e18f424d8aeb0a8d18de0b9863718c50c762c6831c8c93112464f464790be10d4157856b918601da219c8650a5a20c426882110f021eec20c84330ec21d8c3b2876715ce1cbc58c860d030a15e40ac8b590a4215aa31fc2890b9d0dc629a8370826304c423a416184a6100c0b0463d814e089231bc58d0b1e257a315c06110c9156e31282668297052c2ad430f861e0f1a064c0c9079106de2dc81b683cb148c0f2410f80c2043a30bc981101101e62c980788bbb1564285450f98da01da26fc24b0bb90c7e125831e889720a440b863710350de621b8378878300fc463426f898a09ba16ec5cb1536337a12ec05b105108363ee83f2826b0eb412e8598822b0eb45918598821b1ab4178406d821a045423a405b841a2284036887500b6220c0e08899026a10141e0888e826b083402d81c11132220c0368875114204d4457843709bd04d62f4897a81d3031c12b80e8816702cc22583da80b704d420582dd111e1e8c5cf82570b5a01b463a860f00b6011216ec9b900da083409a840b115e228443a8c3d11320ed42d989f9050a219209ac20d00da04d4447840b04ae16b45a088a108fa17a445782dd023e)) (q (ReplayFast.packedGroup 6 0x157c487850a811304fc40981a30a4a039413f85e90112101c2e185ab0fd609ac11e8c08834704fc40985e900c601940248067008e012c06187e900c2202c26381970c461cb433680af0fc60b04190413f80c601940248067008e012c06187e900c2202c29684c70c461cb433681970fd608fc19040bf817e3152061c06700ca018c02580470092030c214810f027e203a087c10f0fd5063e16783d682972bc437c410f848e05e426a810e827f018428a880a821f165c49b8bb48187030c11f87ea8187043c40584d10185043e030880f09aa09340878089010a165c3a6866f0346060462c410f8fd608fc25c80c3832e0c840c7867081030bfc25b83f302960fda03ec1b5099a22ba02fc4c90b29013e0c2810f07aa01f4452804f00c222bc0878185032e11f425d805f10f202040618c3d188634b2040c89305ca22bc1d187df10262274331813f165e2cec0aa815d0dc214c4297832e80fb013c04e8184809f0184457810f030a065c443807d113a082404088a50976017c43c804f04370e8c4a88521093d02060c2821b04b2043c040421b905a061414884e90696086a148c10f16e6061210dc85700c20614279887904361be41b3410f830a0ea40c28255052206146148901021e101c20584e900862702148c185021e102c416885707520efc508840710f22294434847d04da22bc262824102ba0b943d2881305221be438086870d7227d4573875d0c1a14844be8c5d073e30cc297801d03c904fe44e8b2f16220a42087c18500be215c195840506621be443c8887030a018408788af185213a41d183c3113a030c09f432b90f21044195821b0df10cae4168879030a05fc0e0820900c2117217ec0170c02187424886550bf61b8c1dd80fe85a7238c2e842758e9e063e58c837a816b0b3c05a83dc818700640c280c309d211240e040c3811e112400c8185038201f40c781910a1e01dc259832b05fe0bf467a80c3082109ce13a81bc83ff120c32b402f90d217c445888af10ae335c38983d9110e30a42e182d30c9222c42cc87450e8e1d3c58c899f04da088c5a9889d099a028c40987a50fbe30c4139889307f60f6c1ee843503fe11d43f2814f105a00bc256427393e60ed45ea82730cad0b4e43c85f110ae22c438983d9110e21a445785990e8e267c61485c3141609b411180a305a60d641ef843515e90b4e1ed83dd03fe0b4a1ecc86904da22c42cc8747133e088c0538869116216643a3899f1772294c45788130f4a1f7c29081730ff2276c4a7862082bf05e426d82470a42187430a815e879b20e4426898b10bd0e3613685870e610d2e0e082088663086c43c429193aa22ba0fcc15d049603520a8c2d9144207e44e04037806e1cca046c08d1841046e4368aa31041024e292809302360544118ca3f01ca17a4147814d0b52002c118838f096900de125803709ba05741d189990d7a2c6406b8b431642028c540415187b230a208dc3cd07b214941a585e9147e046c63f822c82370f341c68527111a0f341c685270236209c1ec834b0032225c04985e90b4e0a442038151086e2b2c46e4291879a0f641a5838d0a4e046c00c8897104e024c2f485a906620d54148411b871a0f641e6834b012617a42d38019080a102c206811b06610e361ec83cd0696024c2f48b6711ba0f641e6834b0a4a024c2f488250b4e039413f801b19662ccc350887f1632101c1c643cd87b222bc29280930bd2169c072827f147e16a419180191132097402d8853082e223c0a2838f0462095400d84b51142113420383cd10e9113644184371755105e072827f0bd2016c5d28c0687b30f6412e85c91792306443243d999fa149416c8529011e0f6467e85c908be11343858417100e1e643e985330a6a12740b7883d008208441258477001a22345e484d1090e1a7c37c87610e9611e40ac863f0dbd121e0bc83b50cda27d4632819f055e24ca23bc5290f61117e04983d90867095c08143d9811e105c2948cfd0e0a10cc22f888d183a0f643b6445f99fa17cc219c08f082e1c141d785c9089a10dc4ab8bc88127024c219852919fa13a465a4433812633f42748a28882f2264294889687b32e0c29d415182a221fa1cbc437090d0e3601185270f690cc61c6887483bf14543d8413989ee21d2049c525185217a451f808f18fe08b404980af00b62d041ae89cf09ee0e8c29d8a7a8237149c0a88897066e2232049c5e9066214e42748092817b02f409c40938a4a28fc2f48c7f045a0e5c00d808f0b82237421a8093114e22644478ca3076a077a049c525003628fc2f48c7f045a023c1c6811b0126222a08dc527112e2234385811a879b2cbc64986e486631494072801b147e17a463f822d04fe023c0b783cd09ce23741a08331114e20f40bc821113610cc62df851511320ed419843cd947e17a463f80e5003608b413f808f0b8210d43d888150f620f3428a8a410fae1e744058899111e32dc39883b50d0e0f421e6c83f102e20bc5908c39045d0e5e2f4808f058d0d2e1a588a4871b21c4293887286cf117443c411f823e01dc17f8752836b1f4425e83f11149059e0b381b514550d9627589c2819f033c58b435f88720e5c23843498a620d22198c83f06172d844504059903a211c136824100b10b6627489c2855f0ed446d412382462a420f8c4a703e21282116c46108bd) (ReplayFast.packedGroup 6 0x20bc029884687a3006c1428c0508950ea61d484d10eb10ea641f84c1114107d614781f4873f210c54d883086fb2fa442b437b82aa0bda10ec0c7043a2bca1b4c7cd03050d9e213842504ea10ec043421782b6055410b806486b31d84383861686ab063c32a434d84f227f21a5c84b076a21321a4c47d10fd0d0e06b806482fb24440e6817c85fb030c032403388fa0aa2012c02500660bf20afc03302bd020e012803301050246012803301210746012803303a10cde01280330691060e0198025030503a6012803301d1099e0198266866700cc199433180660094207420f804a00cc107432f8066009420941b7806600940db417d806605f2195c02509850c8601280330bc90806012803304010c7e019892c860b009401986d883cb00cc0f242f980661c820bac03302e90a6e012803305350bde012803315710b3e019802506990b3601280330a85054e0128152858700cc01286288583009401988ee856300943c34021804a00cc01040f18066009407842a5804a00cc1be4291806600943044109804a00cc0844275804a2db2126c02500661fe2122c0330fe9084e0128b2a8413009424641f980662eda0f7c02500660b0a0f3c02500661fc20dac033004a2dc20d1c0251729068601285fe80130094004418f804a17f20a8c0250bed0526019802507a1043e01285fa81af009447040d5804a00cc46640c5804a00cc4e940c380660094312408980661802026c0330099021e019861c80cf00cc2fc40658066290a023c0330fd900a601280330685009e57485cc804b009c3ed8087004a1f1c03287df00321f2c1da80270fb62f0c166402580ca1f7c01387db00ce00a43e7802507fe11cc0234065804e1f6c04480650f65022601387db01121efc26987b70486165c3a2894301ad0226014850f0f9d009601387db004a019e3d7824f01a9009604480670f661f0c01487cf0e9a1d1435d89f3054a00ac3df8027004a1f6a044c0270fb6166401387db010f090c3db4067804e1f6c032c4d5004e1f6c12680270fb6165c3a6866f17e61eda015c4eb05f2100c0624025804a00ac2698bc4804f009c4f9806500ce1f1a013c7b701121f0c32180870f7e00a43e78027127230743d740898c8600a43e780870f7e139c012802716fa10cc3d981f90f5d021e01580650f8e009c1f586e10d76030c18684cf1295019601487cf0be601843eb80290f9e075c3df84cf004a009c3d7894b0d7e19340fc817f0f6500a6044810f010e1f1c01484bf09821efc3b987b2805311f401480250a461c6433987b700ca148c38b86bd0112043c04387c704aa16bc3df80870f8e02240878025005625d45e287c2827f320411640d5804a009c0ae80d4821f022404387c70052009401585e90fbe1edc03087d70976271438b87190d7a19cc0d087b3013a09543e18a6513261efa06bca9b0f75032e1c781ef0609021e06580870976030a065c087097a1f6a061c0610fad021e04387cb076a00a4013802b08fa31c2043c08701131f6c014802b0291021e00c87df00ce27d43b080859536006a033c02700560faa032c1a10f65018e21b887a80af119c43e404b8b16128a024c89900c2226a023c22d16b900f60198013188200f2019c10f101e015c019836900c2202c03180650092019c023804b010a1fa404487e706f61bec0618b7d098a1fca02bc033010e1fec03180650092019c023804b010a1fa4087880f01121f9c02b88130bd21cf43f980cb06f5015e019810f101e018440580870ff6018c032804900ce011c02580850fd202243f3805716fa1fca019c0330fd5022e2f485388067043c407808503821ffc3fb80611016018c032804900ce011c02587e9010e1fec04487e7011600cc05587e304b20f0c19b86f90fe627d461184fc8067043c407808503821ffc04381430fee022c21b80330785021e087880f01121f9c12a810f101e02243f3809d010a043c40787f703821ffc06b80870fe5035e087880f011229943f340878592018c032804900ce011c02580850fd212fc044808b086e034c4a840858fd6043c4078061031e02243f380d70fee202c09f80870116021412087e300a21fcc23c86fb099e030a06bc0890fce043c40784e9064a1d5c0218150810b02243f3810f101e063c2748087011602143fd83ad08f21be44fa83e505b622fa042c0890fce043c4078061101602140438a6505ea1fcc3f182c9099e02ac62a8baf01ad063e04487e7021e0954407413f81121f9c087880f09d2204c2f48c56821f09d4087859881ab268406a410f84861faa061c72f0d76188c29280890fce0214045852d1006064425b89c305b613ac18c87f280e301c403b40bf831e01da044c089021e203a044c06300ca012403380470096030c3f4819700c2202c04487f3017e1fdc0e087ff086e0cdc18f87fb01a21f8a05fc0bf027e0da205fc7eb03461f8c12280be8243102c5d0860f028204820d1c0890fe6018c032804900ce011c02580c30fd2018440584c703461fec10981e6834702243f9806300ca012403380470096030c3f480611016131c042808b0346304418c41a3810e022c35d86fb08f102fe04487f300c601940248067008e012c06187e900c2202c2638085010e1f8c1aa87fb07fa31f405f82f70d7e02e41584089827e204c2f4801900c2068c29280930112)))) (q (q (q (ReplayFast.packedGroup 6 0x18c15c886c853b0ebc5bd884712ae20720bec76b02f90a6620280f6850712ec4e84261897216a42d38255080e283a12cc01b10cd02c602788b0802f16643a28943002e15bc0bd817302f20e7c1308745128602c432b847d114a268c50140b18ea218343a289430e8e267c1d7827507760ef433f8151031e18e412c886904da0364111815d02b602c212cca030b9609644d142618e8a250c0c884e5056e25bc2e540bf947602fa122c24302d5082e13c8c31044508160bc805704420444133419b88e217bc0cd41d988e20f941bb8090812f025c12241cd874a11c42f7844483370d8c03241778b1e124c4ce4153969e11d401d829d034904b62e3826b12cd009642f80251099042e28e851b00c902660bc813c812f0ee4371402d840a05341c9800a804b04b404b8281050600b444d824304da0cf43a3899f0446294c3a78b190d22054c3c8817302f605dc08582670a3e124433a86e30a2a06f404c802482ef1e4409d412d812e0cf43a38281050600b444d899f14a6090c13682230ea218343a78b1902a615bc3c8819b025a072c09dcc3103b104b604b8299005a226c121826d067a1d1c4cf822302160a041418a530e9e2c643a686bb0e5e054c096886f02ee0cf43a3815d1046053c2c6802d1136090c136899f0446028c3a289f304a6058456288b3111104b6016889b0f220e8c0e6857915760d8c032808901861bc41bf8a5d0889025e016889b067a1d1c4cf8a53048609b411187510c1a1a440a982a1053e04ec10585b9021609b43c8835b038a0984096809701fe193c133435b8f2219d4133413b84da00b444d8243067a1d4430682a10e8e267c111810b02a6071c529869104c62fac0b280970a2a04ea0a9c15311310cf601689ff1135066e016835b1135054e016889b0486166442f874512862a6c44e885f0bd615bc016889b0f22320418f822d11120cf44bb85e1112a152c2aa854f112e05bc0d58141090a2134121826d13fe2cb43a3874f0ea2066c43e899f1632183417282ed14a6088c43780a31862054c41184ad02ed054e0ae8c0303962fdc1408152867b21340fa827f005a226c2f5885f048609b44ff87510c1a0a7c103833c863f269c48281f483371d1c4cf802d1136090c13682230ea2183400e874513e61a4444485eb17aa0fac0cd85e104fe07d4492826306e606e418f419b805a226c2928551112a12f40cd436f914a006444a435d875616f21a1c52b01a90cfe23e89c903e2103a0ecc1a308f1060e28f82c08293219c00c889b04d610d451d81c303b20cfc4bb88a311e622a4242833d1902269c0058af3025622441da85bb0f42196c32c86a702921f340c1841e867f28ec0ec81f5067b34dc482432d949a15444bb81e9071e07d218dc91904e9004e009801703490c1e412816110e102be00c889510fe10dc24585e9015d0c062b0822c85eb0cfc21e841e82631d3c58c8745128604c216fc47304590a6e4cb85e703ea08e6180823907f105fe2f9817e84b315040be410789ae25ca07ec097020e03f20eec43703b9091e40e881f076e10dc2cf41d38a4a12ba0bec63f0526035207bc8c505b603dc2e5416381ae099a075c2f7054d029e05380ad0685034e1d1887080af091c02b40cd850a0aa2045c7030b2d015e26a817912c100e63ec81ab028a0504075402d80c222641ae8061113200b401c85e900ae213400d841317bd015e01c85e90abe243c2ee85c1086a0184016808b0afa050c02b408b815e13e45b340858a660352024c0c304cd00e602783cd005b00e4437850f005900e6042843514d20c3401684e9007228d41b74039809e222401684e9019a21f445f8589146e0b6c10c402d912a00e4437808b0b26012402780cd10fa21bc0288823010a01840cb8791109a14b4220844309760a6c290876105ae01941cd802d065a0a2406140398b260124066887d010a11042218039112a12ec23e8435032e1e441d180d30bd2013c61a852d111228d413388230b8e0b5c13583110d0e1ae45738911132627140b182df02f900e62c98049112a12ec23e80cd10fa021421a81970f2213cc43782c90746110c22080d30bd2013c296852104ce171c16b808704d60c4434386b915ce18544888993063627140b182df007205f60be8b0501ad0336066882300de13bc44c8325112a09640e982f5009e30d404e888885eb033441180e58bd21c22066c0cd01a7276c04240cd819a034c270889481a7027444480611132034c2f4804e81a730d45be886e810b034c43e80850e12208c39e886f067a13a444a82f5113221341838889186a013c44c8b210e02183437c8ae70b9a149407285c304fe285219ec08518ad0bd662d808580c2034c43e8899013a17a4444804f010a208c12c832503a630d444a408582ba11d437a89430109074e2c9886f0c4e293a069c3ef1046065c2c9804900a221bc16481d30bd2013c069889505ea27c464740d38a420e8c26782c90a3e034c1e3858d16f5074e1f7882300a221bc2c9804903a61e5c44a833d11110fbe42680ab0b260fbc4378507129e1bdc590804887df03341df83ef0286119a137cae713ea09ba209c26d1072161c0bb407f92b228aa03dc07f00f60512207c667018910363e68b8902b1102e49380c487bb149429680e5009d060e14081828643056c0aa832087b3118452840539032) (ReplayFast.packedGroup 6 0xff403b82ff010208dc1fb40338046018445088830b0200cc65a804e8067003c16f8997147d008e011803300a302740074033806617a40198019058d00de12a80c7080a23145cf80cb0b5500ce011800f00c2006c027809d0b6a220c424852d18320a6440f4023803601ac011830d093a0dcc00740238066008a01ac00f086604841938b068067003c04e83fd093a01840c28a0d09f2003c1fe85e91682170422980b500ed008e0078061110621ac20081fd0e2a17a42be8a7a801f006c011800f038200940a185bb006600d443d803710d6014431d403790fe006c0e080250b760b941a4861a806b008c00781c1004a10dc030803300b6006c01a80af009e01ac2d0805101a500d6011800f03820094030803300b6164c0ed864b016100ce011801b001e070401285bb028600cc01a804f15360c5c05d40358046003c0e08143004a00cc00d8035104221ec031824100dd00d600d803304da008c00781c1004a16ec0a18061006a220c3c4887f103e0d240ae8241014a1644318865909761a3430688ff0df2088c19a8521027500d60118033001e00d400d81c1004a16ec0a1843712ae17a44128539048d00d600d81c1004a16ec0a18035086e255c1988816806b07040128061089a0d0443d881f057220d2007c023001e018444180350bd2145406e8880806b008c007887b006e21ac3c4806111061594019801b009e065454d87610ec61d9435c872f163206cc5ff8469006a133c28f8be501d1003e011803700c2003c12b8059009e0614274819107aa0b640d980db0bda08ec16d8391060609fc16987c505d2009419c829e80b3018402d8019004a17a406e839f1931003e01b802308220f54030801b030a006401285e901ba10dc2268c99001e016201bc037004a00642878184806f006c01980230b26307401b8435086e207c136804314d202c201bc023183a00cc030801b006e220c40f826d02ba11d4380850f174500de60e80230832050c00d85bb09ce00cc03080370bd2013c276846d050a074c2e783390552055c1ac4037983a008c20c81430036139c0198539068200dc037c821015601761368954806f018422684190286006c2c98341052a01844ab8465035e1a7c37c83d1045e00741e180b1050208c40d18519104d00ce011837f1096008c424801b009e16d41428a9b00d608643b0876505b627d458c85ed109e070422c802500a210dc2c2402380c200dc5be8581004600cc4258853108e13141d1805d009e2f2c231405d80c2214c1d1884b00320d2c03f815d0bd21c2440c4033804600dc2c08b7d04aa065c030801b0b2600cc12e8cb710ea223c651815d008602c400c802514da02941da8b2f0bd201fc36e86e10b520e6447f84b909120cfa021c5b5050a2d1a019c01b004600dc2c08b7d008601bc25c8073009e02cc0128a9b0ec21d8c18889f515ce1cbc141805d165e342c019405d8a5a21b45a280e700ba147c07c80f501d101ce01b80e50087006c01180370b022df412a804300e6006401285e90b5212e404988210f1a046c4368b45048209b40ae86f90e021a1c573860d160a0884601801d054e05b40b9827f0502081c0d483dd041e060425240938b760ed4049881d0f0a0904052840d04da0c2423e851f0a42099c05086e30c36019c06b871105da061c06a4093876a16ec30f8b2e80e7008c01b858116fa006c02785b500c209bc60c881c804700dc2c080611142213c00d803716fa01842c980930b021e544458871104a008c05d826d074609040ae86f90df61c04058836f017a1a1c35c872f0c1a17a41da840d1966098413f8b0b0442147c24c8073060902ee00d85b5104a268c34d409380361c241928795111621c41d185e9009e0a1454d85a101661d8c3b280250e5e2c6419c8439087611a417080e8806f00dc5a085e9030900de0c2809301d620640ae806110a620bc01b884f098e1df41a0801b003200941a5840d046a06c434f86a10cda27d45738b1912460abc56d83e717ee0bac05d81e5008e2b0a0d8c21103621d2a075c093068200dc030801b04da0cf400c8025061616ec1da87791076205c41f815d014a11f432d86590c36103458c869f05da2fdc075433d80c2006c0278a9b13da0f42185c093068200dc030801b003200942dd83b506620ae4185433196c2209215cc3b5003609b40ae8b87014a26dc206869f0d4219b434389f51632242c4918adb05722fdc17583e701760cc402384de8127018400d884b104220dc1c6888e806f061450c89b9006e17a406e40378bd2170421a8061012600dc00d806103be097441f815d0e62204423a4037905e211c40c8853006e0cf2018c09d00610b7600c802480630704012801b009e0b742dd8437103e220c142815d00620e4a16ec1c1004a013c00d85bb074a0b743b087650e0e2c641ad8396874b220c67985a084df14b416e87610eca09bc58c811a86f7056c1bd436786ce10e4212439f801e13da1c9c47908ea10dc679429b85be0a6a081c061047a0d0406884f902050dce1bf85e906e50dfe00c864a86e7018427c8ba4836309ac2d2404580c201144508363109e20ec00d826d047e2e1c0f581b110490d8e34f868712150d6e2388475074618b219ec8470aba20ba15cc061075108c62ac823083a716cc37c86f513ea250c56d85cb05b6074a14fc88f10f6)) (q (ReplayFast.packedGroup 6 0xb740a58851179e16dc37183b5109624a4138414b80920414423805900320b742ac8c8902ce12bc425874505b6087a060c377076a0bc435786b30d8619040608a7d084610842db8357068d041602c80190296066c429810508e20e54024819b10a6154416e819510a216dc02c8019149a17ac4bb857f179e10bc25c8229045a212a0cdc195146105f621c817c832f146428b815b0642019c1a141958066016400c885309b216743a78b190092156427f849d0efa0b7452a89d5086a10dc0ae88491032063442583ff07ae232403b418d89b216743a78b1913aa055452a8435074617bc16e8b8f0ea218343a289f30e9a1cbc2e48adb05c20c1419781f30ae505fe275827080930b7402481758b762112071c5310a5e030c290857103350126071803310a601640bf88bd0e9e2c643a3823505ba1b8c1d783b51092212c02482db02ea063442383fb07e60c040c2418d876a212c4ea815d018e2062024c2dd076a212c1d7884901c600cc429805902fe22f43a78b190e9a23fc42784bd046a1df44e581f10a5e012442380e30066214c4278059097a05fc45e874d11fe272c2928184809327540aa815b009106161ec83fb03ea02fc2f381bf045905d648e8a07108e2a8c40c40e385ba290407183b502e9038e02c884f097a05fc2cb874710a2038c16e417f803201620bac84b027f17ac09f831e81ef0ed407b416d874615e40ba82e302d905f621d82f682eb0e8c0e48c6706320c541b0846f13a905b61d18479171e0dea0b3c59900b105260b78d12828717ac19640a78b6e029a094c41908d5049e20c8352804b10c40124123885a0092090c4490049047e22d802482370d3c012410388ae0092080c3510049004e00981748003000419940ff8b62074207bc30d02cd03ae0b78cfa809f013c12c40e98b6605f2053c3af05e9005600a80a681cb16cc31f40dd997202c206dc553024d00e6129803881a71144168407d80fa02c2068c3e900b5017e38980b080971f44058403f951a01ca01cc0c701a500b621580248033090c58a824f1032012c42380190e26143c473803910a62b7c2da88448033012c4238b150032143c4274019805a00641a5824f1032012c423849d007200fc429404b805a212c02580d0805b093c40c8b15047a031c0b0884701a6239c264802d0302063406e852500be01dc47f884509520b6c06d8bb1050a1c4a06ecb15005a0634119807701ba215c3ee85e681bb2c541278819108e08f406380d311ce00b402f88ff108a060426482850f7a036c022885080bf1d3402f40db962a063411e80c701a6239c1fc85d9035a017c3898101004900b611e8b15049e206406380d311ce211c11d8077005a036c19d805f0e8a250c1be828f18bd036e13f8077108e08f458a824f1032031c06988e709920b6c17d870f03ea1c4c3b8850b10a100b613f823d162a093c40c80c701a6239c2648525005a0fe416d839100be26bc0fa87450b1625a438940d3832208ec03b82ff185e00b41fc40d1847a034442780d30e8a2b3a069c3e1047a250c4f980d307ca0f9c16d80b9047601dc642837d0ac6320a069c34b00320df2068c3e100be29243a280b9128627cc11d8a2b04fe16341a585cf0acd012e58a81810322239c025884709920b942ca874d0e8a23fc699404b962a06444738181049e206401c8853117222ec068874d0e2623fc5e5804b15bd03461f0801906962c540c8824f103200e442988e7007f22ec3a38019004a21142dd82350dc500e611e8b1511ce034c06884f1007e058401c831e81a72c5401f84f108061024425884901a6215c00c8025086e048a069c5c901a318641be40cb80c6014c34b8060801b00345e940bd801a052205dc00d04a102d6006821c816700341fa40af801a3032052c00d07c5028600682ba813f003452d409d801a336a049c00d19b9023e0068c9e81030034301407f801a288a039c00d108101be00685f080d300344544063801a22b2030c00d10ed0176006889080b700344424059801a215202ac00d1055014e00688a280a3003445b404f83ee2182022c70f0a15010631f8293018500de1da8a7d0cb61a9c211403585e601da019ca990bd617042a581291a3d00c62698adc805f16640584023801a00ba00dc06901fd003e2908604801b006c0078023080207f4035800d077e0dfa011c00d077e00cc0e08025086e006c2dd800f0b2600c402280d100460a741b980b0804700341df800f006200cc08181c1004a10dc1d780610046006a018c00f001a0efc01981c1004a10dc00d85bb00c200c4202805b006e013c245852d01ed00c6006800f077e00cc0e080610c9600c2019c00f001a075c0bf85f300c20e1c029801b00c2003400785f302fe075c1c383410b260a540198817103a09b4572858f0902120c28f8521014e0152019c01b001e00342f9817f068202ac0198035004a0ebc21b805c806b047c0474033801e00cc012808f00ee2bdc17f809f040500ce0f6800c804709744298cb701562552006c00f0036008c019800d109221fc13685f302fe19f2006c00f001a0a6c00680330046006c427826d006a20940ae824100a20d8c0f54035801e01842198035006e13e2006c0330046003c030804f001a268c0208433006a027427c404199661a7c343809d1215003600780610be61604020800d03be) (ReplayFast.packedGroup 6 0x1d144a18121005a023c08f80af1536024440d40af824230ac5c88c43025502460ae85e310ca1534042c08500ed023e00c807b024205bc08183ed0b321d144a1879b01d501fe0bd82f880db05642d9815d17a2010424b8064808711d45fb80b4805b043c091802d07fe2fc462183de804f01b4013804310ae02c402f886913fe09b42dd8747002e09ea021c02700da16cc021808f00b2017412c826d050a2a6c154875f160601fa047c06d004e16cc00c81330b321d1c3a2874f133e250c58c892f0b96280c68581f3171e005c110822504d604442e38435147618d409881c305f9010e01385b3015e006409985990e8e1d143a7899f12862c6449785cb14060524149853d1a161474021843501e1010e01380af003216643a28943029216cc09987471336280c685847f0b961494066806d0086134c1ef82bf093605e44ad81248087009c05780190b321d144a18a031a16134c06685b30266172c292806d0146171c4ad826b0455009e021816f004e215c05887a500be21a44558879112627fc136847f09a604643a3874f16ea111c4cf869107122c641dc8a5302e6146c61881b6808704842e3811d04fa075408b83df0256040403b402780da023c030805d0086009a047c12100da00642cc87470e8a266c4a1808f07be0afc621810d005a051c0a2854f01d60e3c0f4806b0c0e333c50e849a811f0064090810307a604b41be406f8a7a019421d809080db008c037808f086a048451d806d0b8607540a585b3003224d42e585250a1901b6036801901cd052e03080630ad20962099c847108a134c1428bc6819b16643a2894301d502be058805d04b202bc0664125845220da08ec125023a0f7c621802481cf24d4073411798861442087cc450059040e08183da821b00941ba8122820704ac08b83d681e32e3c05e847481cf280c54d8d0315662192070c5b5130d036e23e852f127502d622280890de101fe03f850c810b040428540698a6a021200fc3b5086e2eec1e480b9003d011e23e8052806b0ed42d9825b05262b845d685c5081500a601a8b06803702d45d0400d84b201a40238029001a006c02c407b823e040c005401b816216c428e851b08fe0a54070801b0a7a14fc03d805d075a196432d869312ba197415a8bbb00ce06d406a813304d101ee14280df0d06250c60b401b81c202c42d8851d0a3611fc14a828500f6039c1d983b101b617540b987610ebe1a1c348871b044e09a402680890d8e195400d834481cf02c42d8847f0a8901ee23f829500f5038605882850376140c05885b10a3a146c23f80da81bf2ccc3988055007201ca06dc2950a8a1754104876100ca1c1c3438443044e1264161400d80d211fc28e80470052146c02c829500d202c4006807b0b6203ac03583cf050a09b407387610ebe1d941d983b11666085c04f8691163201540b0826300c206e40dd8bd1021e03c203dc5b1075e10dc32c85450dd60a2c1468369083d00a602d804700da00a409085c70086036c0588259050a01a402989470ece18343af869104d604ac08b83d701be048c1c5807b07fe0154602805880f702c4142806900a6251c3b3860d00ba01ec013856d00c2102402a815d152a0a8c3cf824b040e0e5403984f10b05037e12c826b0b6203bc13240438242171c086812b022e0f5c09280b104b2010c06f80e111d601ac2728a20808709ac02a804300b104ae0168d0f0049045e1ba865f1a52048a086c1210b8e036e1ef83db01b600b401281470f91036e1ba8c430f72048c194811d11d5009e0348053001a009c52f40bd82b6055417e402984b2011c0588b3f008e02c414280690b62147428d847f052a1a4405e80290a0a036c2a24029808e02c4142829500d2146c28e80bd0e361aa42d8847f0a1206ec1b3825f005102f635486910b6214f429f8503017a10ec03380d501f209a206dc41d04d102f62d8853d0a7e140421280f901ea0bf2014c0b104b20a142d8851d0a3611fc14a8059005202f4348826317d6140c20d8544817b02c459f825880530a142d880290dee1d7c2e9853d0a7e0242014c6910d52098c5f5802903760eec160404780da17ac023805b0b8602f4545404780d201b406d80470219036e06d810d827e017206dc2dd086e0ebc2f5847f07c2177c191807b00160e142bf84b900b2036c02988f700c213c4039810d022d011e16e843700d216dc036847f052a14942ab85510aaa014c005812b02ce1b74388814b15b600dc491807305d6130402384a282cf0b741da810d00d1052e03682dd086e0ed403485b708fe052c24a8b548297154402982dd076a1c442ab85550016149421b847f094601640c08c6b12ae015208bc2dd086e1c4428e844f0dee1b7416e83b5052a076206dc2dd086e17ac5268b510aa201ec0a6800b01b60e14030857f020e1394039410d8b6e1b8a046c2eb058a0232082c1f50ac60b7c11c406d80d2145403140498092127402c877d05ba00640828847029612e427184eb0b2e214c41787470e9a1d143a7872f0cde27cc58c816710960ed456d82db02fe21443938181158604f40b8806d090205d4371406d95b60ed403685ef18ce099c2e2810c80db2b6c58b839b07420bc4357815100ce025453e815b087601b408b417f8b6e09220b3c049020a211c0a5817f00b1052e02c801912c60124082884700b2))) (q (q (ReplayFast.packedGroup 6 0xbac0c1400b88fa0ed43718711005100260008063000e014400b804904b209b416e8009004e00b434e86f7003a002c0208ba1160e0c04022404180aa057414a806117a20574590817d054d00b600b800905ba01240008259000e13fc0168052805f16ec07c82bc805b267c136822102e6018c290869108fa16ec14a84550dc6147c001402780a611f413685bb052a01741da86e30cb61a7438886a7003a009c3e685210053147c133806701860cdc17689ca801300040064007802e01240008007047e01cc004800c800f005c0008007004b00cc00640078002005c02480250cd6018c006855900520024039813d0302001a004c191001100a624e817901020022013c281155d009624e80170092000412c899f0e62020400680098ab2001e0388726800b09b42dd899f0d2211543718a5304462fac13183bd01ea106c0b28ad5031e18e41c0400384ea0b0433b8273010d00060128019002e012416e806f09fe00cc02885970e8e1d144cd899f0d2227cc4f580010b7609b402182450446120c23e88a11216010407d8b05012a2fac4128b1704fe2d1463c80768003005c16e80490032009403784ff006601442cb8747133627ac3a8860d0e9e2c644cc874513e61d3447f86bb0e5e1aa44cf85c9077e2184432847d0a4200242c6805f10b2002c42e8005004e248c0178003000e061c28f8c47007a00d400081e517b615dc195400b87f6002c0c282f30ac20832002c58d10ba00a40138923000a29f45ea8267088e147c360826b0b8e022421a835c8013165c3a3899b0a42218423e89eb0e9e2c643a688ff0dc60ed442e800902e6061c04583fb00d90026430847d0b2e1d1c37183bd08aa266c4cf89eb0ea218343a78b190e9a23fc004815101ae1acc3328205009e00b40c4404f876a21840278c8d0a5e0cdc177815513a9017e0b6853100bd00a642e8adb004e00a2037c04902de1a142cc8747133e24bc0378043809209b448d82dd077e267c371824514a6088c1de83bb02e609d40c786390086166433f826d0e9e1d4458c860d003a03641508281027501be342816f05ba218425e85970e8e1b8c1da885d027e3312036c05f10b1002e16e80d307f60f6409380bf139a01d4005405f8746147c06d80348087056c0764025802e009400c829b0b321d1c4cf855900920b7402183b500e2217416a8a0080870a6c2ac84ff00920b742cc87470e9a1d144cf86910cde27cc49780430a42017c2dd826d03fe1cc437182230082025458b883700e20b52020c4810b76068433d804080bf156416e885d15b60b6c39382d50302333c09e8830808700cc16e8865111e1cc456d883f05b606443934041830606f2012c0170536005c01285eb063e25dc2a88c8703e9009600c85990e8a005c16e8c99076a009426686b0804b006400b80490b321d144f982dd15b60b6c1da86b10e8e267c497802509ee14544318731107a13ac45f4035817a11e2017c5990e8a27cc3a8860d0e9e2c64071813702aa15d2016c33504f2099a014c2eb02c5009616e85970e9e2c643a289f3162e2b6c3a6872f01ee0092013c15b087611d2012c9d5031a0b840978196802f009c012805f10ae21a4136802f0e8e267c11180a301620914529874f1632008c00b87a5077e04841ed8409105a05744be8042804b009c014805904b216d414280250b9e1d843b386870c1a1cc4602807302c20152012c02900b2096413682850b6a009c02e806b15362d1c3af80550d2202740778025055211f42878052804b10240908103004a048c08d8145035605041e04029804e00b4020806d0b6600641df80290ec21d7c3b3868713221a44306892f0b2e241c01a828504da294c5f58cf90446098c0b280fb03c22d7c319867501ae1ea40e240359036304c25e883100562182014c027005a2a6c01a843515aa00a440d406d803224d41be4041804e00b40908035842a30b2016c019004e0c342cc87470e8a267c4a189f3008216cc1be8a030b9624bc0f985b30d522a6c072885d15b60ed42e28c6300da00b401a4041803216643a78b190e8a27cc4a18747133e009c1df812106fa24bc020858d0b6a21742e383e70416091413580b9008625b4111814f02ba278c05184ad1035010600c85990e8a250c013874f163201042e5852501090106090830d077e05bc08181490812172c559853d1536010440d86c90dde05745fb81cc80db00141568108805b11f404b4027804e00b442b80b100be21a4011887904da00bc26987470e9e111c4cf8b1914a6091403680178b76005a036c7a510ae0efc057882d02ba02a4021402d804e00b4036806100b20964037823d047e0904039805500720ffc46280c7173e014c16d838f02522a6c25f847d029a1d840c5823a80df018412c828500b216cc1df898b18322a6c03580550ec21d943b383ff118a00e43438ae71632183416d8053038e2e3c00e84bf08fa17d4000833e80db00640368c4d10b101b6013802d003216cc2cc87450e9e250c58c8a9b0b962e3c3c0852500de218c036881b07fe01c4462406d8b321d144a18a9b0f021d3c58c8b8f0ea21834036406f8b660a4c2e580ff0a3a01ba016c027077e02bc0168055052a016412c824102ba09b4602869f0d421a1c58c897d044205ec021402d804e02bc00c85990ea2183401681fb10b100b600c80270b32) (ReplayFast.packedGroup 6 0x284052821a803f1c1c4fa801e80471d3c58c874513e61d1c354894f11160de4010c437078e0f2456d8b170786033c155830f0181006e000801b004200ac011805b075e02c42d9825900d62a6c1f8875f008e1b8a011c02b003600840008023003216643a3894f110e215c01687a5133e13fc2b7800b00dd008e000802b0036008400c85990e8a250c54d856f09fe216c21b83af0b661d14098894300460a92015c02109fe006c2b7800100560a54058805b04b216d414280591666015401c823f00e60fc40298c1708fa1d843b2809f06222c640b0806101420e7425f8b4b008100e612c826d01620a142da84ff0072014c60b847d0ec21d7c3b386870cb21a443068383038e08841d9836a8073010c12c402b8036008427f856f000200ac3d2888710d201f42ca87470e9a253c4cf86bb0032335c42b8245070609b40b482f9169a069c041816110f100ae00d802109fe15bc0008039050a0a1c144878110b60064422859900961d1c430899f097a0e0c015831d00dd00e600d802109fe15bc022805700322a443a28943182e2a443a8860d0e8a250c4228781097a073c1a680390b9d015e00d8021003216643a289431952012e2a48084808b006c010800110b6010c070887e80870fc40354039863a0be2015c47d097a16643a289430e8e275c31b8b7504260352011c4370b66280c07480e5131a008c37b874708ea0a5c2cc4023875e253c0114021801a006c010802b01ba2a4415b88a480571d3c58c87470002008444388ab0f4a2d2c00c88570056229425e816f006b042c23f8637007100ae010885700320004443874f13321d1c4cf894f11561e9400d80430096011401a84d309aa00aa01ac8870e8e1e944cf803480971d3c58c8b4b13321d3435d8747133e253c3d2808310f22ef4416815d15da0b345fb81e6808b0b9c45540438042215c00c80011156006c02188870e8e069c3d2899f05ce00d61228035056e210a021c2b7009500e610486e2806b1d1c4a7858d169a1d3c58c874d0cde267c4cd838300ae05e404380ab193a25b430a83c502a500ae43c82cd177a20b2010c0210069008e35483c901fa314a010c74512860084072801b0ade00040118881075e10dc14882a4804716cc3a289430b961d1c354801b0ade03fc29e86c90056029c3a78b190e8e253c21b8313164d008601084150e8a250c0758021806a00e43a2874f1286266454d802110c600042d885cb0a4a008c0c9807a80431d3c58c8b4b0e8e267c4a7801b0ade01dc010888d075a2d34037885080431d1c4a780770e9e2c645a58745128616c42e5863f0042042a01cc02b006b00642cc402b80021d144a18a748047008c01c8bbd0051008e05980b911bd006e02180350056014c00d800100b6018c011805904b2024c1428a27166603cc3b087630eca015418886b90e5e2c640b0819900c1010e01a802b00a611f400d800100b6008c02e83ad079e0962015c035004601a402287610d0e1c1c01a80590002016c02f843706262ddc021806100aa00ac038c0730e62096202fc0450ec21a1c01a800100b6017c02c802304b20a1406f405f808a1d9458c876113ea1d7c01a800100b6008c02e8b4b075a2eec632805f075a1a4402c829504b22fac0ce8a7d013612041aa404380b60ebc3af86a9083e314c3b08707062627d414a805d15b629f41598658803700d4000805b00c6008c292852d0a66006c022876100be008c01a805300d20164000805b00c601c401a804300b101c6336805300ba086416d84b703020264040401b80b2014c031801b047e09040368061014201cc0408055074612dc01c82db00ba279c6104045804600d402280698b6a0962022c0350046011402fc28504b101162e780228087000401a805b00c60a5412c8b3301be01543438bbd0402018201ac0010046011427f803500320144021805f00d2165c3a3899b13d61d3c58c87451286264403c40698032165c3a2894300e9017e02885970e8e266c4f5874f1632267c4418853166e2d2c18e816b05f1010e0008023006a006402885970e8e266c4f5874512862f745e5805f0a5a1c74021405f804600d400c80510b2e132c3a2403580be01a401a8071004613342ca87470e9e26444cf8b19003226a403cc5d305ae2d2c14482870a42068a034c03500e2008c292806d003216543a78b190e8e267c29a85330a42147c2b8846900d226a405e81f908f501de4c0878c806b01c4011800101a200d403ac7890b2a2e9c3a3874f1322174c4cf8b1905ae0a1c28f839b0032212406a85210416019a01ac00101a201c401185350a661e242ca874f1632148428f8571006901c602f860a80df091417c406d8972270c05d4045801a011402885950e8a250c011804519fa289c037806d10c501be3a28943114e297c450406d8a52289c6624045808a017e3b089910b2a01e4027c50f01750116011814915660f2a021c4cd0a42253c1b8863f130a18dc06a81ef04260ad2020c07f093500b61d7843f022500a63c18862803b0ddc09a401b847e143c0394017906a34f409e400b875e1a52004c9fb0271001e5a881f5074e0db2000c01700020094000800700a611f400b804904b209b416e85bb052a01440318009047e09040398055003601741da86e30cb6196438886a70d261f34017852100160a040f88187013a)) (q (ReplayFast.packedGroup 5 0x1b7437b8711001a058403083a3000e11ea006c43702ae0de4029851f08fa0ebc14a805d14560234232847500c2053c006801f09fe1bac290804d01120794363803714fa16ec1ae400b8006006c00082dd000a014c23e805b075e1b8c2dd82588013000400d82dd0092000c002806300a2016c21b83af001619ac34e86f70e56003c004806305ba10dc0ab837900a6147c14a82f70a420044043806700aa185419b8305019600ec0b0807302f20692008c437075e057405580b703ba03240e581790079003e16e802704b1002e00d800105ba0124001805b086e0ebc4a7899f005a23c41e3824d044209b412c400580360004001805b0092001411f803f0a1e00ac00640058036000c0008049000a006c0018024800b0b7402d843700c60014335869d0dee0a6c02e84651576002c02780608017018c21b815706f20a5402e8abb15960f0c23a806107420dec287807302f20694009819f0076030c0f1861304ee019a004c0ad04f22552003c2c9020e0e8c007400585ba253c4cf831300c2143c03840038006006400385990e8e006c02482dd000a006c16e83af00661a140b786e2800b16643a3894f001600b448f83af0e9e2c643a688ff0cde267c028843716ee0de41898679078e0b140028245002a162c17c815702be079441d8307004500164a7802d123e16dc01a40038002006400385990e9e2c643a38691003601241a4887f0012000c16e802f10b5000e000801b05ba1e2402485c9034e04fc4418515133e09141dd858d0d22216c5298005050205cc18d800306be0312004c0010036006400385990e8e00e416e4007802e000400d801d093a006402482dd001217ac019813f028600440038a1d0b361d1c4a7891f005a28742cd8747133e00a401a84fa8013007400c80490012156403684ff00920b7400c85990e8e253c016800b123e1d3c58c874513e61aa42e480210a420194044864f0d8200542dd8437173a0de41e3815701fa0b141ae4015802a2dd2010c49d05ba0e5c1bc8365004209c44474009803a0b742cc8747129e00b4005891f0e9e2c643a289f30d521274358852100ca10dc5bb8b9d06f219e41e382cf00420ac428a8009111a2ef441340178002006c00b801d8b920a6c0d34017800200642cc87450036005c44180331102175c42d40178b321d144f9874d0cde0b7453d80170e4e0b6c56d887b020a0b7c64540178302064400b40158b321d1c4cf894f001609146318481002a08942478176802316dc21b8799111a00c44b281150cf2166405682cb058a09343a7813512da2c6413b83c3010e0074008403986922a4c42d402b8066018c16e843700c2) (ReplayFast.packedGroup 1 0x300360094001800500a611f400d82dd0002016c21b83af0092172403180510a3e002411e823f048200fc02a800b0d6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2108816 : (runProg 6 (evenMask 217) (s2108816,get4 s2108816 0) p2108816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h47 h48 h50 h54 h58 h59 h64 h89 h91 h114 h122 h123 h125 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u91 (R u89 Z1246 89) 91) 121)
  have u93 := (R u121 (R u91 (R u89 Z1255 89) 91) 121)
  have u81 := (R u121 (R u91 (R u89 Z1257 89) 91) 121)
  have u73 := (R u121 (R u91 (R u89 Z1258 89) 91) 121)
  have good : Claims4 f s2108816 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3998,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1153 71),Z2257,Z3327⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4118,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u32 Z1536 32),(R u57 (R u50 Z2496 50) 57),Z3548⟩,⟨(R (R (R Z627 u69 69) u73 73) u93 93),Z1789,(R u54 Z2703 54),Z3764⟩,⟨Z898,(R u71 Z1988 71),(R Z2907 u118 118),(R Z3911 u93 93)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4022,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1291 u25 25) u58 58),(R Z2298 u47 47),Z3378⟩,⟨⟨(R Z391 u25 25),Z4154,(R Z391 u25 25),(R Z391 u25 25)⟩,(R (R u32 Z1610 32) u64 64),(R Z2615 u59 59),Z3618⟩,⟨(R u70 Z670 70),Z1829,(R u54 (R u50 Z2766 50) 54),Z3817⟩,⟨Z975,(R u48 Z2025 48),Z3096,Z3933⟩⟩,⟨⟨⟨Z188,Z4045,Z188,Z188⟩,(R u32 Z1387 32),(R u48 Z2340 48),Z3430⟩,⟨(R Z495 u27 27),(R u50 Z1696 50),(R u50 Z2651 50),Z3661⟩,⟨(R u71 Z721 71),Z1866,Z2823,Z3841⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),Z2124,(R u126 (R (R (R Z3205 u118 118) u122 122) u125 125) 126),Z3956⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4084 u93 93),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1449 u25 25),Z2425,Z3488⟩,⟨Z569,Z1751,Z2678,Z3721⟩,⟨(R (R Z790 u96 96) u112 112),(R u54 (R u6 Z1924 6) 54),Z2847,Z3883⟩,⟨(R u7 Z1113 7),Z2170,(R (R Z3259 u123 123) u125 125),Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u32 Z1168 32),Z2264,Z3335⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4123,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1544 32),(R u57 Z2503 57),Z3568⟩,⟨(R u6 Z642 6),Z1797,Z2726,Z3780⟩,⟨(R Z919 u27 27),(R u71 Z1997 71),(R Z2911 u118 118),Z3917⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4028,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1295 u58 58),Z2304,Z3385⟩,⟨⟨Z433,Z4159,Z433,Z433⟩,Z1640,(R Z2619 u59 59),Z3629⟩,⟨(R u70 Z679 70),Z1836,Z2808,Z3826⟩,⟨Z998,(R Z2059 u112 112),(R (R Z3100 u122 122) u123 123),Z3940⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4052 u90 90),(R u6 Z256 6),(R u6 Z256 6)⟩,Z1391,(R u126 Z2361 126),Z3436⟩,⟨(R u91 Z519 91),(R u50 Z1707 50),Z2655,Z3689⟩,⟨(R u71 Z729 71),(R Z1876 u5 5),Z2833,Z3860⟩,⟨(R u54 (R u6 Z1073 6) 54),(R (R Z2140 u44 44) u58 58),Z3211,Z3960⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4089 u93 93),(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1454 u25 25),(R Z2431 u112 112),Z3508⟩,⟨Z577,Z1758,Z2682,Z3735⟩,⟨(R u1 Z811 1),(R u70 Z1940 70),Z2856,Z3896⟩,⟨(R u7 Z1122 7),(R (R Z2194 u44 44) u59 59),(R u126 Z3291 126),Z3982⟩⟩⟩,⟨⟨⟨⟨Z35,Z4010,Z35,Z35⟩,(R u32 Z1181 32),(R Z2271 u112 112),Z3351⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4129,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u91 Z1579 91),(R u54 (R u50 Z2548 50) 54),Z3591⟩,⟨(R u6 Z650 6),Z1805,(R (R (R Z2751 u113 113) u118 118) u125 125),Z3786⟩,⟨(R u91 Z933 91),(R u71 Z2003 71),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),Z3921⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4034 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u91 Z1353 91),(R (R Z2327 u105 105) u125 125),Z3408⟩,⟨⟨Z443,Z4166,Z443,Z443⟩,(R u1 Z1656 1),(R (R Z2642 u113 113) u123 123),Z3645⟩,⟨(R u7 Z694 7),Z1846,Z2813,Z3830⟩,⟨Z1003,(R u57 Z2072 57),(R u57 Z3116 57),Z3944⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4058 u90 90),(R u70 Z272 70),(R u70 Z272 70)⟩,Z1395,(R u126 Z2372 126),Z3443⟩,⟨Z529,Z1730,(R u50 Z2660 50),Z3708⟩,⟨(R u32 Z745 32),Z1895,Z2837,Z3864⟩,⟨(R u70 Z1086 70),Z2156,(R (R Z3235 u47 47) u64 64),Z3968⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4107,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1484 32),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3514⟩,⟨Z583,Z1769,Z2692,Z3746⟩,⟨(R u50 Z849 50),(R Z1952 u118 118),(R u54 Z2862 54),Z3901⟩,⟨(R u7 Z1129 7),Z2214,(R (R Z3315 u96 96) u112 112),(R Z3988 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4016 u90 90),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1213 u96 96),Z2276,Z3372⟩,⟨⟨(R u1 Z377 1),Z4136,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u32 Z1595 32),(R u54 (R u50 Z2560 50) 54),Z3613⟩,⟨(R u70 Z661 70),(R Z1824 u44 44),(R u54 Z2757 54),Z3792⟩,⟨Z952,(R u48 Z2016 48),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3929⟩⟩,⟨⟨⟨Z162,Z4039,Z162,Z162⟩,(R u91 Z1365 91),(R u48 Z2331 48),Z3417⟩,⟨Z474,(R u65 Z1673 65),Z2647,Z3654⟩,⟨(R Z709 u47 47),Z1850,Z2818,Z3835⟩,⟨Z1019,(R u57 Z2080 57),(R u57 Z3123 57),(R Z3948 u90 90)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4078 u93 93),(R u70 Z276 70),(R u70 Z276 70)⟩,Z1421,Z2420,Z3462⟩,⟨Z556,(R Z1745 u114 114),Z2664,Z3715⟩,⟨(R u48 Z752 48),(R u54 (R u6 Z1915 6) 54),Z2843,Z3875⟩,⟨(R u70 Z1097 70),(R Z2165 u105 105),Z3246,Z3972⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4112,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 Z1493 32),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3522⟩,⟨Z596,Z1780,(R Z2696 u114 114),Z3760⟩,⟨(R u50 Z860 50),(R u7 Z1968 7),(R Z2884 u64 64),Z3905⟩,⟨(R u71 Z1146 71),(R (R Z2222 u105 105) u123 123),Z3320,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4003,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1155 71),Z2258,Z3328⟩,⟨⟨Z315,Z4119,Z315,Z315⟩,(R u32 Z1537 32),(R u57 (R u50 Z2497 50) 57),Z3563⟩,⟨Z633,Z1794,(R u54 Z2704 54),Z3775⟩,⟨Z902,(R u71 Z1991 71),(R Z2908 u118 118),(R Z3912 u93 93)⟩⟩,⟨⟨⟨Z88,Z4023,Z88,Z88⟩,(R (R Z1292 u25 25) u58 58),(R Z2299 u47 47),Z3380⟩,⟨⟨Z421,Z4155,Z421,Z421⟩,(R (R u32 Z1611 32) u64 64),(R Z2616 u59 59),Z3619⟩,⟨(R u70 Z674 70),Z1830,(R (R u54 Z2777 54) u62 62),Z3823⟩,⟨Z976,(R u48 Z2028 48),Z3097,Z3934⟩⟩,⟨⟨⟨Z189,Z4047,Z189,Z189⟩,(R u32 Z1388 32),(R u48 Z2342 48),Z3432⟩,⟨(R u91 Z506 91),Z1698,Z2652,Z3663⟩,⟨(R u71 Z723 71),Z1869,Z2824,Z3854⟩,⟨Z1057,Z2126,(R u126 (R (R (R Z3206 u118 118) u122 122) u125 125) 126),Z3957⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4085 u93 93),(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1450 u25 25),Z2427,Z3491⟩,⟨Z574,Z1752,Z2679,Z3722⟩,⟨(R u1 Z795 1),(R u54 (R u6 Z1925 6) 54),Z2849,Z3884⟩,⟨(R u7 Z1116 7),Z2185,(R (R Z3260 u123 123) u125 125),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1172 32),Z2265,Z3337⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4126,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1549,(R u57 Z2505 57),Z3569⟩,⟨(R u6 Z644 6),Z1798,(R (R (R Z2747 u113 113) u118 118) u125 125),Z3782⟩,⟨(R Z924 u27 27),(R u71 Z1999 71),(R u57 Z2923 57),Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4029,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u91 (R u89 Z1349 89) 91),(R (R Z2323 u105 105) u125 125),Z3386⟩,⟨⟨Z437,Z4161,Z437,Z437⟩,(R u1 Z1644 1),Z2626,Z3632⟩,⟨Z686,Z1837,Z2810,Z3827⟩,⟨Z1000,(R Z2061 u112 112),(R (R Z3101 u122 122) u123 123),Z3941⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4053 u90 90),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1392 32),Z2362,Z3437⟩,⟨(R Z522 u73 73),(R u50 Z1710 50),Z2656,Z3690⟩,⟨(R u71 Z730 71),Z1886,Z2834,Z3861⟩,⟨(R u6 Z1074 6),(R (R Z2141 u44 44) u58 58),(R (R (R Z3232 u47 47) u59 59) u64 64),Z3961⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4102,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1481,(R Z2432 u112 112),Z3509⟩,⟨Z578,Z1760,Z2683,Z3737⟩,⟨(R Z814 u25 25),(R u70 Z1944 70),Z2857,Z3897⟩,⟨(R u7 Z1124 7),(R (R (R Z2195 u44 44) u47 47) u59 59),(R u126 Z3292 126),(R Z3983 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4013,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1186,(R Z2272 u112 112),Z3352⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4131,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1584 u93 93) u96 96),(R u50 Z2551 50),Z3593⟩,⟨(R u6 Z651 6),Z1811,(R (R Z2752 u113 113) u125 125),Z3787⟩,⟨(R u91 Z942 91),(R u71 Z2004 71),Z3052,Z3922⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4036,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u91 (R u89 Z1359 89) 91),(R (R Z2328 u105 105) u125 125),Z3412⟩,⟨Z460,(R u1 Z1659 1),(R (R Z2644 u113 113) u123 123),Z3651⟩,⟨(R u7 Z697 7),Z1847,Z2814,Z3831⟩,⟨Z1004,(R u57 Z2074 57),(R u57 Z3117 57),Z3945⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4059 u90 90),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u91 Z1409 91),(R u126 Z2374 126),Z3445⟩,⟨(R Z550 u44 44),(R Z1742 u114 114),(R u50 Z2661 50),Z3710⟩,⟨(R u48 Z746 48),(R Z1900 u69 69),Z2838,Z3866⟩,⟨(R u70 Z1089 70),Z2158,(R (R (R Z3236 u47 47) u59 59) u64 64),Z3969⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4108,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1486,(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3515⟩,⟨Z586,Z1774,Z2693,Z3756⟩,⟨(R u50 Z854 50),Z1958,(R u54 Z2863 54),Z3902⟩,⟨(R u7 Z1130 7),(R (R Z2217 u105 105) u123 123),Z3317,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4018 u93 93),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1280,Z2283,Z3373⟩,⟨⟨(R u1 Z379 1),Z4137,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1599 32),(R (R u50 Z2565 50) u58 58),Z3614⟩,⟨(R u70 Z664 70),(R Z1825 u44 44),(R u54 (R u50 Z2759 50) 54),Z3803⟩,⟨Z953,(R u48 Z2019 48),(R (R (R Z3076 u44 44) u58 58) u59 59),Z3930⟩⟩,⟨⟨⟨Z163,Z4042,Z163,Z163⟩,(R (R u91 Z1373 91) u123 123),(R u48 Z2333 48),Z3424⟩,⟨Z478,(R u65 Z1679 65),(R u50 Z2648 50),Z3656⟩,⟨(R u71 Z714 71),Z1851,Z2819,Z3837⟩,⟨Z1022,(R u57 Z2081 57),(R u57 Z3124 57),(R Z3951 u93 93)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4079 u93 93),(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1427 u90 90) u96 96),Z2421,Z3465⟩,⟨Z562,Z1746,Z2665,Z3716⟩,⟨(R u48 (R u32 Z755 32) 48),(R u6 Z1918 6),Z2844,Z3880⟩,⟨(R u70 Z1100 70),(R (R Z2166 u105 105) u122 122),Z3247,Z3973⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4113,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1506 u62 62),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3524⟩,⟨Z599,Z1783,(R Z2697 u114 114),Z3761⟩,⟨(R u50 Z863 50),(R u7 Z1971 7),Z2890,Z3906⟩,⟨(R u71 Z1148 71),Z2251,Z3321,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4004,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1156 71),Z2259,Z3331⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4120,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1538 32),(R u57 Z2499 57),Z3564⟩,⟨(R u6 Z635 6),Z1795,(R u54 Z2710 54),Z3776⟩,⟨Z905,(R u71 Z1993 71),(R Z2909 u118 118),Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4026,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1293 u25 25) u58 58),(R Z2300 u47 47),Z3382⟩,⟨⟨Z424,Z4157,Z424,Z424⟩,(R (R u32 Z1612 32) u64 64),Z2617,Z3620⟩,⟨(R u70 Z676 70),Z1833,Z2806,Z3824⟩,⟨Z977,Z2034,Z3098,Z3937⟩⟩,⟨⟨⟨Z190,(R (R Z4049 u90 90) u93 93),Z190,Z190⟩,Z1389,(R Z2354 u62 62),Z3433⟩,⟨Z507,(R u50 Z1701 50),Z2653,Z3665⟩,⟨(R u71 Z726 71),(R Z1874 u5 5),Z2829,Z3858⟩,⟨(R u6 Z1063 6),Z2135,(R u126 (R (R Z3207 u122 122) u125 125) 126),Z3958⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4086 u93 93),(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1451 u25 25),(R Z2429 u112 112),Z3500⟩,⟨Z575,Z1754,Z2680,Z3724⟩,⟨(R u1 Z798 1),(R u70 Z1935 70),Z2850,Z3885⟩,⟨(R u7 Z1118 7),(R (R (R Z2191 u44 44) u47 47) u59 59),(R Z3262 u123 123),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4008,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1174 32),Z2269,Z3339⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4127,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1550,(R u50 Z2544 50),Z3570⟩,⟨(R u6 Z647 6),Z1799,(R (R (R Z2748 u113 113) u118 118) u125 125),Z3783⟩,⟨(R u91 Z929 91),(R u71 Z2000 71),(R u57 Z2924 57),Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4031,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u91 (R u89 Z1350 89) 91),(R (R Z2325 u105 105) u125 125),Z3388⟩,⟨⟨Z440,Z4162,Z440,Z440⟩,(R u1 Z1653 1),Z2627,Z3642⟩,⟨(R u7 Z688 7),Z1839,Z2811,Z3828⟩,⟨Z1001,(R u57 Z2067 57),(R (R Z3102 u122 122) u123 123),Z3942⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4054 u90 90),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 Z1393 32),(R u126 Z2363 126),Z3439⟩,⟨Z527,Z1715,(R u50 Z2658 50),Z3696⟩,⟨(R u71 Z732 71),Z1889,Z2835,Z3862⟩,⟨(R u54 (R u6 Z1076 6) 54),(R (R Z2143 u44 44) u58 58),(R (R Z3233 u59 59) u64 64),Z3962⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4103,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u32 Z1482 32),(R Z2433 u112 112),Z3510⟩,⟨Z579,Z1763,Z2690,Z3739⟩,⟨Z845,(R u70 Z1946 70),Z2858,Z3898⟩,⟨(R u7 Z1126 7),Z2201,Z3295,(R Z3984 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4014,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1193,(R Z2274 u112 112),Z3353⟩,⟨⟨(R u1 Z370 1),Z4134,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1592 32),(R u54 (R u50 Z2553 50) 54),Z3596⟩,⟨(R u6 Z653 6),(R Z1820 u44 44),(R u54 (R u50 Z2754 50) 54),Z3789⟩,⟨(R Z947 u81 81),Z2011,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3927⟩⟩,⟨⟨⟨Z141,Z4037,Z141,Z141⟩,(R u91 (R u89 Z1360 89) 91),Z2329,Z3413⟩,⟨(R (R Z468 u73 73) u90 90),Z1661,(R Z2645 u123 123),Z3652⟩,⟨(R u7 Z700 7),Z1848,Z2815,Z3832⟩,⟨Z1005,(R u57 Z2076 57),(R u57 Z3118 57),Z3946⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4060 u90 90),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u91 Z1410 91),(R Z2377 u112 112),Z3446⟩,⟨(R Z552 u44 44),(R Z1743 u114 114),(R u50 Z2662 50),Z3712⟩,⟨(R u48 (R u32 Z749 32) 48),(R Z1901 u69 69),Z2840,Z3868⟩,⟨(R u70 Z1091 70),Z2161,(R (R Z3237 u47 47) u59 59),Z3970⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4109,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1487,(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3517⟩,⟨Z590,Z1775,(R Z2694 u114 114),Z3758⟩,⟨Z856,(R u7 Z1962 7),Z2869,Z3903⟩,⟨(R u71 Z1139 71),(R (R Z2219 u105 105) u123 123),Z3318,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4020,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1283,Z2294,Z3375⟩,⟨⟨(R u1 Z383 1),Z4139,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u32 Z1601 32),Z2594,Z3615⟩,⟨(R u70 Z667 70),Z1827,(R u54 (R u50 Z2760 50) 54),Z3810⟩,⟨Z964,(R u48 Z2022 48),(R (R (R Z3077 u44 44) u59 59) u64 64),Z3931⟩⟩,⟨⟨⟨Z164,Z4043,Z164,Z164⟩,Z1375,Z2334,Z3425⟩,⟨Z481,(R (R Z1687 u105 105) u113 113),(R u50 Z2649 50),Z3658⟩,⟨(R u71 Z717 71),Z1852,Z2820,Z3839⟩,⟨(R Z1027 u5 5),(R u57 Z2083 57),(R Z3129 u62 62),(R Z3952 u93 93)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4080 u93 93),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1430,Z2422,Z3467⟩,⟨Z563,Z1748,Z2666,Z3718⟩,⟨(R u48 (R u32 Z758 32) 48),(R u6 Z1920 6),Z2845,Z3881⟩,⟨(R Z1105 u118 118),(R (R Z2167 u105 105) u122 122),Z3257,Z3974⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4114,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R (R Z1528 u90 90) u93 93) u96 96),(R u57 (R u50 Z2490 50) 57),Z3545⟩,⟨(R Z601 u5 5),Z1784,(R Z2699 u114 114),Z3762⟩,⟨Z866,(R u7 Z1974 7),Z2902,(R Z3907 u90 90)⟩,⟨(R u71 Z1150 71),Z2252,Z3323,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4005,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1163,Z2263,Z3333⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4122,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1543 32),(R u57 Z2502 57),Z3566⟩,⟨(R u6 Z638 6),Z1796,Z2712,Z3778⟩,⟨Z911,(R u71 Z1994 71),Z2910,Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4027,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1294 u25 25) u58 58),(R Z2302 u47 47),Z3384⟩,⟨⟨Z431,Z4158,Z431,Z431⟩,(R (R u32 Z1613 32) u64 64),(R Z2618 u59 59),Z3625⟩,⟨(R u70 Z677 70),Z1835,Z2807,Z3825⟩,⟨Z987,Z2043,(R (R Z3099 u122 122) u123 123),Z3938⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4051 u90 90),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1390,Z2360,Z3434⟩,⟨(R u91 Z510 91),(R u50 Z1705 50),Z2654,Z3670⟩,⟨(R u71 Z727 71),(R Z1875 u5 5),Z2832,Z3859⟩,⟨(R u6 Z1069 6),(R (R Z2138 u44 44) u58 58),(R u126 (R (R (R Z3209 u118 118) u122 122) u125 125) 126),Z3959⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4087 u93 93),(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1453 u25 25),(R Z2430 u112 112),Z3501⟩,⟨Z576,Z1757,Z2681,Z3733⟩,⟨(R u1 Z804 1),(R u70 Z1938 70),Z2855,Z3886⟩,⟨(R u7 Z1120 7),(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R Z3263 u123 123) u125 125),Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z4009,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,(R u32 Z1178 32),(R Z2270 u112 112),Z3341⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4128,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u91 Z1578 91),(R u50 Z2545 50),Z3589⟩,⟨(R u6 Z648 6),Z1800,(R (R Z2750 u118 118) u125 125),Z3784⟩,⟨Z931,(R u71 Z2002 71),(R u57 Z2926 57),Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4032 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u91 (R u89 Z1351 89) 91),(R Z2326 u125 125),Z3390⟩,⟨⟨Z442,Z4164,Z442,Z442⟩,(R u1 Z1655 1),(R (R Z2641 u113 113) u123 123),Z3644⟩,⟨(R u7 Z691 7),Z1841,Z2812,Z3829⟩,⟨Z1002,(R u57 Z2070 57),(R Z3103 u123 123),Z3943⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4057 u90 90),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u32 Z1394 32),(R u126 Z2365 126),Z3441⟩,⟨Z528,Z1721,(R u50 Z2659 50),Z3707⟩,⟨Z739,Z1892,Z2836,Z3863⟩,⟨(R u54 (R u6 Z1077 6) 54),Z2154,(R (R (R Z3234 u47 47) u59 59) u64 64),Z3967⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4104,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u32 Z1483 32),(R u48 Z2450 48),Z3512⟩,⟨Z580,Z1768,Z2691,Z3742⟩,⟨Z847,(R u70 Z1949 70),Z2859,Z3900⟩,⟨(R u7 Z1127 7),Z2203,(R u126 Z3301 126),(R Z3987 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4015,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1202,(R Z2275 u112 112),Z3359⟩,⟨⟨(R u1 Z373 1),Z4135,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1593 32),(R u50 Z2557 50),Z3602⟩,⟨Z656,(R Z1823 u44 44),(R u54 Z2756 54),Z3791⟩,⟨Z951,(R u48 Z2013 48),(R (R (R Z3074 u58 58) u59 59) u64 64),Z3928⟩⟩,⟨⟨⟨Z161,Z4038,Z161,Z161⟩,(R u91 (R u89 Z1362 89) 91),(R u48 Z2330 48),Z3415⟩,⟨(R (R Z472 u73 73) u90 90),(R u65 Z1670 65),(R (R Z2646 u113 113) u123 123),Z3653⟩,⟨(R u7 Z703 7),Z1849,Z2817,Z3833⟩,⟨Z1013,(R u57 Z2078 57),(R u57 Z3122 57),(R Z3947 u90 90)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4062 u90 90),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u91 Z1411 91),Z2419,Z3452⟩,⟨(R Z553 u44 44),(R Z1744 u114 114),(R u50 Z2663 50),Z3713⟩,⟨(R u32 Z751 32),(R u6 Z1909 6),Z2841,Z3870⟩,⟨(R u70 Z1095 70),(R (R Z2164 u105 105) u122 122),Z3245,Z3971⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4110,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1492 32),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3521⟩,⟨Z592,Z1777,(R Z2695 u114 114),Z3759⟩,⟨(R u50 Z858 50),(R u7 Z1965 7),(R u54 Z2875 54),Z3904⟩,⟨(R u71 Z1144 71),(R (R Z2220 u105 105) u123 123),Z3319,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4021,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1286,(R Z2297 u47 47),Z3376⟩,⟨⟨(R u1 Z386 1),Z4153,(R u1 Z386 1),(R u1 Z386 1)⟩,(R (R u32 Z1609 32) u64 64),Z2613,Z3616⟩,⟨(R u70 Z668 70),Z1828,(R u54 (R u50 Z2765 50) 54),Z3816⟩,⟨Z973,Z2023,Z3095,Z3932⟩⟩,⟨⟨⟨Z187,Z4044,Z187,Z187⟩,(R u32 Z1386 32),Z2336,Z3427⟩,⟨Z487,Z1693,(R u50 Z2650 50),Z3660⟩,⟨(R u71 Z720 71),Z1860,Z2821,Z3840⟩,⟨Z1034,Z2117,(R u126 Z3200 126),Z3955⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4081 u93 93),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1436,Z2424,Z3479⟩,⟨Z568,Z1749,Z2667,Z3719⟩,⟨(R (R Z789 u96 96) u112 112),(R u54 (R u6 Z1921 6) 54),Z2846,Z3882⟩,⟨Z1110,(R (R Z2168 u105 105) u122 122),(R (R Z3258 u123 123) u125 125),Z3977⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4117,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1534,(R u57 (R u50 Z2493 50) 57),Z3547⟩,⟨(R Z602 u5 5),Z1786,Z2700,Z3763⟩,⟨(R (R (R Z896 u81 81) u90 90) u114 114),(R u7 Z1977 7),(R Z2906 u118 118),(R Z3908 u90 90)⟩,⟨(R u71 Z1152 71),Z2253,Z3325,Z3997⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2108816 ok2108816)
