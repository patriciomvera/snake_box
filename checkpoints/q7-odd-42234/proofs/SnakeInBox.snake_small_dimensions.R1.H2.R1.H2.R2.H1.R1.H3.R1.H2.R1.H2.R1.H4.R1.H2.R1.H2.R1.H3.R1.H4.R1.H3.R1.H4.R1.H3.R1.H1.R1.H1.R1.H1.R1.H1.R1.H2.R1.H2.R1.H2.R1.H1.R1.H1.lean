import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304358756543) (lf 286739) (lf 286739)) (node (lf 6789194545579406164104) (lf 125356808634426) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644359235) (lf 140202699612319)) (node (node (lf 117108525670547) (lf 3277089) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 128106595147973) (lf 136905372803241)) (node (node (lf 837756402579759250) (lf 3293521) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228325415) (lf 7449731147) (lf 139104396091597)) (node (node (lf 15235063971) (lf 3424633) (lf 15235063971) (lf 15235063971)) (lf 8389107771) (lf 122610110881943) (lf 8892402629997261095088))) (node (node (node (lf 368669) (lf 141304291852528) (lf 368669) (lf 368669)) (node (lf 102815948431523) (lf 117661971955796) (lf 102815948431523) (lf 102815948431523)) (lf 46734412161093) (lf 7181459523)) (node (node (lf 5838659603) (lf 3260715) (lf 5838659603) (lf 5838659603)) (lf 11216124826914795126824) (lf 8560262138234951729288) (lf 13355938164155175485482)) (node (node (lf 10805813397) (lf 3391835) (lf 10805813397) (lf 10805813397)) (lf 991289) (lf 62127843434569) (lf 69826572574767)) (node (node (lf 10773348923201055662114) (lf 3408255) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139100906021045) (lf 119311307448473) (lf 2039929))) (node (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 139652339056726) (lf 7315234859) (lf 7315234859)) (lf 954875284611965122) (lf 1603340847750348836)) (node (node (lf 84122774184073) (lf 3522871) (lf 84122774184073) (lf 84122774184073)) (lf 417811) (lf 129206509461699) (lf 1941613)) (node (node (lf 10805829783) (lf 3539301) (lf 10805829783) (lf 10805829783)) (lf 136901614280857) (lf 5839151171) (lf 1144046262788374734)) (node (node (lf 1026919682631073957) (lf 138548666662936) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 516127) (lf 12765570287955625000986) (lf 1153058410315186392))) (node (node (node (lf 801725406134829203) (lf 3391763) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 15906218149) (lf 136354743648356) (lf 15906218149) (lf 15906218149)) (lf 118210990497987) (lf 7449894983)) (node (node (lf 1269787) (lf 3342661) (lf 1269787) (lf 1269787)) (lf 11363446580124630417428) (lf 7315497029) (lf 68726792429613)) (node (node (lf 10805821592) (lf 3285391) (lf 10805821592) (lf 10805821592)) (lf 103916399648939) (lf 118761551593620) (lf 141303419363565)) (node (node (lf 26940786647049) (lf 109963242962996) (lf 26940786647049) (lf 26940786647049)) (lf 1144019321196232862) (lf 12839352759550854397980) (lf 17181941948)))) (node (node (node (node (lf 1335443) (lf 140203773386943) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123400) (lf 138550948364346) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 1004422578034032798)) (node (node (lf 117110136316053) (lf 3178789) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 128107668906183) (lf 1117024664621449384)) (node (node (lf 2214830107) (lf 3391829) (lf 2214830107) (lf 2214830107)) (lf 1396149973103820838) (lf 14027448523) (lf 9298240007368016167116)) (node (node (lf 12013887651) (lf 3539321) (lf 12013887651) (lf 12013887651)) (lf 68723570860077) (lf 1108007568621101254) (lf 811091))) (node (node (node (lf 1417373) (lf 3195139) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 128657088397396) (lf 129204361715875) (lf 129204361715875)) (lf 11953868503918762827842) (lf 15369789603)) (node (node (lf 118208171548823) (lf 3309873) (lf 118208171548823) (lf 118208171548823)) (lf 132503030833321) (lf 58829979623499) (lf 130307900334283)) (node (node (lf 1302559) (lf 3342685) (lf 1302559) (lf 1302559)) (lf 3825639465) (lf 132505178595533) (lf 69826438324303)) (node (node (lf 125905424130211) (lf 92369177608216) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 977398781112287384) (lf 25233924152))) (node (node (node (lf 1812127763) (lf 3178765) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 131956025983066) (lf 4094009381) (lf 4094009381)) (lf 1026937276964864197) (lf 130307497681093)) (node (node (lf 119307280507017) (lf 3522875) (lf 119307280507017) (lf 119307280507017)) (lf 12148170915) (lf 1053955576194228418) (lf 62129722712109)) (node (node (lf 12819095707) (lf 3457383) (lf 12819095707) (lf 12819095707)) (lf 136351858458776) (lf 102157552558725185994768402) (lf 1144045712696787118)) (node (node (lf 3154452519) (lf 109962437656616) (lf 3154452519) (lf 3154452519)) (lf 4228341807) (lf 14899962058) (lf 9445854497302006923448))) (node (node (node (lf 46732801122323) (lf 3375385) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719403) (lf 136355146301546) (lf 3288719403) (lf 3288719403)) (lf 117661167575234) (lf 196819964149830)) (node (node (lf 50031738707987) (lf 3375433) (lf 50031738707987) (lf 50031738707987)) (lf 101716973740181) (lf 15906480331) (lf 132507057873125)) (node (node (lf 2885984291) (lf 3441009) (lf 2885984291) (lf 2885984291)) (lf 105015911276699) (lf 118761551593620) (lf 141303419363537)) (node (node (lf 128104447402149) (lf 1474612) (lf 128104447402149) (lf 128104447402149)) (lf 1441185969646010416) (lf 69825364451415) (lf 69826438225983)))) (node (node (node (node (lf 1122313) (lf 1153061708313116862) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 119860189937736) (lf 58827831894059) (lf 58827831894059)) (lf 15235375299) (lf 1859683)) (node (node (lf 954862087250813074) (lf 3375401) (lf 954862087250813074) (lf 954862087250813074)) (lf 8781505959783715651750) (lf 114912455598217) (lf 1925227)) (node (node (lf 4093911069) (lf 3539285) (lf 4093911069) (lf 4093911069)) (lf 1396149972701069334) (lf 13893198023) (lf 9298240007367613317292)) (node (node (lf 29139809902627) (lf 3391869) (lf 29139809902627) (lf 29139809902627)) (lf 8389107765) (lf 1108007568553853078) (lf 2023651))) (node (node (node (lf 385055) (lf 3293443) (lf 385055) (lf 385055)) (node (lf 1053937981860438178) (lf 139652204838996) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907571876035) (lf 1876069)) (node (node (lf 117658348617879) (lf 3473717) (lf 117658348617879) (lf 117658348617879)) (lf 131953275011240) (lf 12175328513094859710530) (lf 131407411962027)) (node (node (lf 6375612447) (lf 3318163) (lf 6375612447) (lf 6375612447)) (lf 66524279119913) (lf 131955422773452) (lf 110621361578709332567638062)) (node (node (lf 99517413531813) (lf 116558433779736) (lf 99517413531813) (lf 99517413531813)) (lf 1135011022429847708) (lf 1794139) (lf 141303956299961))) (node (node (node (lf 5570256915) (lf 3293453) (lf 5570256915) (lf 5570256915)) (node (lf 11879686315) (lf 1867876) (lf 11879686315) (lf 11879686315)) (lf 47834058006599) (lf 130307766132901)) (node (node (lf 119309428007061) (lf 3408193) (lf 119309428007061) (lf 119309428007061)) (lf 837768498751226002) (lf 5436448843) (lf 68726792478797)) (node (node (lf 14966841503) (lf 3441003) (lf 14966841503) (lf 14966841503)) (lf 11584834534455804051498) (lf 46734814781461) (lf 62129722499121)) (node (node (lf 319523) (lf 1376296) (lf 319523) (lf 319523)) (lf 69823216705567) (lf 122060489179290) (lf 208915598770268))) (node (node (node (lf 46732801187861) (lf 3522841) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 138554572243056) (lf 3154468903) (lf 3154468903)) (lf 44535120453701) (lf 1612349146315407398)) (node (node (lf 120407194837147) (lf 3490121) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447589) (lf 1062963875027697860) (lf 139104127639781)) (node (node (lf 3422871587) (lf 3391859) (lf 3422871587) (lf 3422871587)) (lf 855787295844221082) (lf 52232641372183) (lf 141303419347153)) (node (node (lf 128105521160359) (lf 136351522422836) (lf 128105521160359) (lf 128105521160359)) (lf 1441184869865881632) (lf 69825364418639) (lf 1720444884026638398)))) (node (node (node (node (lf 110512261243017) (lf 141304358969585) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994736881380318609451) (lf 131954818023496) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55530236715075) (lf 6778806307)) (node (node (lf 1677910035) (lf 3522857) (lf 1677910035) (lf 1677910035)) (lf 3288703017) (lf 128107668906121) (lf 13355938164705535475786)) (node (node (lf 6241624093) (lf 3473751) (lf 6241624093) (lf 6241624093)) (lf 3825639449) (lf 16040714439) (lf 8523751535)) (node (node (lf 55528357437477) (lf 3506557) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810909) (lf 136903762043081) (lf 17114800375))) (node (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 128657222615126) (lf 1417261) (lf 1417261)) (lf 117111747322053) (lf 1603340847750594628)) (node (node (lf 10330428900450345598996) (lf 3408183) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3557187619) (lf 120410282221763) (lf 1071986469458690218)) (node (node (lf 4228112407) (lf 3391845) (lf 4228112407) (lf 4228112407)) (lf 8120639513) (lf 6107603027) (lf 140203907735759)) (node (node (lf 810742502202319010) (lf 125354526933016) (lf 810742502202319010) (lf 810742502202319010)) (lf 4228341807) (lf 51133398278219) (lf 141303956185305))) (node (node (node (lf 12013707411) (lf 3244303) (lf 12013707411) (lf 12013707411)) (node (lf 11879686309) (lf 2064508) (lf 11879686309) (lf 11879686309)) (lf 5839052867) (lf 1062977070778040484)) (node (node (lf 7969822190145161576596) (lf 3490115) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 29140480991253) (lf 5436448837) (lf 62129722662957)) (node (node (lf 2214830105) (lf 3309933) (lf 2214830105) (lf 2214830105)) (lf 11584834533905444192282) (lf 1531270608053633044) (lf 13577312605488510795824)) (node (node (lf 11678318759) (lf 136350717116456) (lf 11678318759) (lf 11678318759)) (lf 140200551866527) (lf 68725718605901) (lf 1711436585126035516))) (node (node (node (lf 86321931657363) (lf 3277083) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 139654889193596) (lf 7449468967) (lf 7449468967)) (lf 1477220814650114056) (lf 136904835899593)) (node (node (lf 102815008776339) (lf 3342667) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571348) (lf 6376005711) (lf 139104127639725)) (node (node (lf 87650737709102135901454371) (lf 3539315) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1548349) (lf 1540282755446259734) (lf 132506789224625)) (node (node (lf 128104447385737) (lf 116560715481146) (lf 128104447385737) (lf 128104447385737)) (lf 5570601027) (lf 122610245099727) (lf 141304358953183))))) (node (node (node (node (node (lf 548883) (lf 140204310388959) (lf 548883) (lf 548883)) (node (lf 8560118009301034123428) (lf 128655343566906) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644392003) (lf 140202699579599)) (node (node (lf 117110136283283) (lf 3359011) (lf 117110136283283) (lf 117110136283283)) (lf 16040468655) (lf 110514274869385) (lf 132506789159081)) (node (node (lf 981871590655615122) (lf 3342673) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228276263) (lf 6375989319) (lf 139104396091565)) (node (node (lf 11476983971) (lf 3449251) (lf 11476983971) (lf 11476983971)) (lf 33539064504365) (lf 119311441649815) (lf 9445818464107209818288))) (node (node (node (lf 630813) (lf 141304157634800) (lf 630813) (lf 630813)) (node (lf 129204227498147) (lf 119860995244116) (lf 129204227498147) (lf 129204227498147)) (lf 55530505183301) (lf 7181459491)) (node (node (lf 5838725143) (lf 3309867) (lf 5838725143) (lf 5838725143)) (lf 97318524526761) (lf 8560262142083443769480) (lf 131407546245347)) (node (node (lf 12684894365) (lf 3440987) (lf 12684894365) (lf 12684894365)) (lf 3825541145) (lf 62127843418185) (lf 8523735147)) (node (node (lf 10773348927599370608674) (lf 3441023) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 139100906021037) (lf 136903762026649) (lf 3080313))) (node (node (node (lf 1812111379) (lf 3178761) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 1785946) (lf 3288703013) (lf 3288703013)) (lf 1026932878649893058) (lf 130307766132963)) (node (node (lf 101715094462613) (lf 3359035) (lf 101715094462613) (lf 101715094462613)) (lf 3959840803) (lf 129207314800843) (lf 62129722712165)) (node (node (lf 12819112095) (lf 3359079) (lf 12819112095) (lf 12819112095)) (lf 136901614182553) (lf 5839151123) (lf 1144046262788374702)) (node (node (lf 1368103) (lf 139648178307096) (lf 1368103) (lf 1368103)) (lf 1040447) (lf 12765570287955624935450) (lf 1153058410315186360))) (node (node (node (lf 1220629) (lf 3178773) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 138553766936676) (lf 15906349229) (lf 15906349229)) (lf 118211393167559) (lf 7449894951)) (node (node (lf 32437673631771) (lf 3162439) (lf 32437673631771) (lf 32437673631771)) (lf 11363464594523139899412) (lf 7315628109) (lf 110016382146554406048989228)) (node (node (lf 10805805208) (lf 3309935) (lf 10805805208) (lf 10805805208)) (lf 103916399648923) (lf 14497259668) (lf 132507192107185)) (node (node (lf 10920724719606218145828) (lf 116560312827956) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 139650795946142) (lf 12839492372788972978204) (lf 16980476092)))) (node (node (node (node (lf 1597587) (lf 1153061708850118878) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034107016) (lf 139650460008506) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235326147) (lf 1144036915530088606)) (node (node (lf 117110136348821) (lf 3227941) (lf 117110136348821) (lf 117110136348821)) (lf 12819226791) (lf 119310502125705) (lf 1080992018976014504)) (node (node (lf 1946378261) (lf 3424597) (lf 1946378261) (lf 1946378261)) (lf 1396149973103820822) (lf 14027448519) (lf 9298240007368016167084)) (node (node (lf 15235113123) (lf 3187075) (lf 15235113123) (lf 15235113123)) (lf 68723570860061) (lf 999917878962077846) (lf 811059))) (node (node (node (lf 1679517) (lf 3219847) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 131955623329876) (lf 129205167055019) (lf 129205167055019)) (lf 11953940561512800755778) (lf 15772442819)) (node (node (lf 118208171532435) (lf 3375413) (lf 118208171532435) (lf 118208171532435)) (lf 97318457409704) (lf 58829979639883) (lf 130307900334251)) (node (node (lf 2214846491) (lf 3162463) (lf 2214846491) (lf 2214846491)) (lf 3825639449) (lf 132505178595529) (lf 69826438324271)) (node (node (lf 99517413499043) (lf 98966247473176) (lf 99517413499043) (lf 99517413499043)) (lf 851282596235411612) (lf 1117012018962530456) (lf 25233924152))) (node (node (node (lf 3422740499) (lf 3195149) (lf 3422740499) (lf 3422740499)) (node (lf 7315234853) (lf 136354072559706) (lf 7315234853) (lf 7315234853)) (lf 1630279) (lf 130307497681061)) (node (node (lf 119309428007063) (lf 3277117) (lf 119309428007063) (lf 119309428007063)) (lf 12148170899) (lf 1053962173398221003) (lf 68726792478821)) (node (node (lf 14966579355) (lf 3539303) (lf 14966579355) (lf 14966579355)) (lf 136351858360472) (lf 1744981) (lf 1974385)) (node (node (lf 3154452519) (lf 116559507521576) (lf 3154452519) (lf 3154452519)) (lf 4228341791) (lf 14899962010) (lf 1153058409375531192))) (node (node (node (lf 29139004497941) (lf 3408153) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719399) (lf 138554169589866) (lf 3288719399) (lf 3288719399)) (lf 117661570236615) (lf 196819964149798)) (node (node (lf 10404224882845128286226) (lf 3408201) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996995749) (lf 14027432133) (lf 139104396091627)) (node (node (lf 3422855203) (lf 3457393) (lf 3422855203) (lf 3422855203)) (lf 105015911211163) (lf 1761367) (lf 141303419347177)) (node (node (lf 101716705222823) (lf 125356405981236) (lf 101716705222823) (lf 101716705222823)) (lf 1441185969646010400) (lf 52232909938719) (lf 210015244632158)))) (node (node (node (node (lf 40134926082057) (lf 1148553160883421374) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831861283) (lf 1638472) (lf 58827831861283) (lf 58827831861283)) (lf 1017924579749298371) (lf 827491)) (node (node (lf 954862087519248530) (lf 3408169) (lf 954862087519248530) (lf 954862087519248530)) (lf 1450033) (lf 128107668906181) (lf 61030211084331)) (node (node (lf 6241394717) (lf 3359063) (lf 6241394717) (lf 6241394717)) (lf 1515577) (lf 14966972619) (lf 1957999)) (node (node (lf 55528088969251) (lf 3416479) (lf 55528088969251) (lf 55528088969251)) (lf 8389107757) (lf 119311441764553) (lf 2023603))) (node (node (node (lf 647199) (lf 3326211) (lf 647199) (lf 647199)) (node (lf 1053944579064430763) (lf 119861129461846) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111747289283) (lf 59930162520133)) (node (node (lf 117658348609682) (lf 3506485) (lf 117658348609682) (lf 117658348609682)) (lf 1466419) (lf 12175328519692063703115) (lf 131407411765419)) (node (node (lf 2080595991) (lf 3342687) (lf 2080595991) (lf 2080595991)) (lf 66524279119897) (lf 131955422773448) (lf 140203907735787)) (node (node (lf 125905692598437) (lf 117657945423896) (lf 125905692598437) (lf 125905692598437)) (lf 1135011022027194524) (lf 52233044189267) (lf 136905775456473))) (node (node (node (lf 82814444134824463330082835) (lf 3326221) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11611234469) (lf 1917034) (lf 11611234469) (lf 11611234469)) (lf 5302198343) (lf 128108474179749)) (node (node (lf 119307817394313) (lf 3440961) (lf 119307817394313) (lf 119307817394313)) (lf 1482805) (lf 5167996997) (lf 68726792478765)) (node (node (lf 8191210140627843104918) (lf 3457387) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834534455804051482) (lf 51132995510293) (lf 1657386792662171728)) (node (node (lf 385063) (lf 125355600674856) (lf 385063) (lf 385063)) (lf 8523341871) (lf 51133398294605) (lf 208915598770236))) (node (node (node (lf 10182836931263069331474) (lf 3162395) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4228243499) (lf 139654083887216) (lf 4228243499) (lf 4228243499)) (lf 40136939708425) (lf 136905372803301)) (node (node (lf 102814874558611) (lf 3162443) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447573) (lf 1695823) (lf 130307900350669)) (node (node (lf 6644097059) (lf 3424627) (lf 6644097059) (lf 6644097059)) (lf 855787295844155546) (lf 1540282755446358086) (lf 141303419347121)) (node (node (lf 128104447402121) (lf 138550545711156) (lf 128104447402121) (lf 128104447402121)) (lf 1597507) (lf 69825364418591) (lf 1720444884026638398)))) (node (node (node (node (lf 11275534473) (lf 141304224751857) (lf 11275534473) (lf 11275534473)) (node (lf 96218878664867) (lf 136352864600136) (lf 96218878664867) (lf 96218878664867)) (lf 46734412128323) (lf 876643)) (node (node (lf 2080579607) (lf 3162411) (lf 2080579607) (lf 2080579607)) (lf 62125695672361) (lf 8560262142083443769540) (lf 13355938164705535475754)) (node (node (lf 10805813403) (lf 3490135) (lf 10805813403) (lf 10805813403)) (lf 8120639541) (lf 16040845519) (lf 7584211023)) (node (node (lf 55528894308389) (lf 3539325) (lf 55528894308389) (lf 55528894308389)) (lf 95509714816837451367415836) (lf 119311441666201) (lf 16712130775))) (node (node (node (lf 1695919) (lf 3482023) (lf 1695919) (lf 1695919)) (node (lf 3288703019) (lf 131955757547606) (lf 3288703019) (lf 3288703019)) (lf 125907840344261) (lf 1603340847750594596)) (node (node (lf 10330428896601853558792) (lf 3424567) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3557187603) (lf 129206375243971) (lf 1071986469458493610)) (node (node (lf 6375596055) (lf 3424613) (lf 6375596055) (lf 6375596055)) (lf 66524279021593) (lf 5704933443) (lf 140203907735727)) (node (node (lf 1026915284316102818) (lf 128653061865496) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 4228341791) (lf 51133398278171) (lf 141303956185273))) (node (node (node (lf 10403111059) (lf 3260687) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 2080894) (lf 12685025453) (lf 12685025453)) (lf 5839118407) (lf 1044961022799544484)) (node (node (lf 7969822186296669536392) (lf 3178821) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661720085) (lf 6241787981) (lf 68727060930637)) (node (node (lf 1297054836638056472) (lf 3342701) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 105016045559987) (lf 12544200348022960848916) (lf 1657386792661942320)) (node (node (lf 11678310562) (lf 138549740404776) (lf 11678310562) (lf 11678310562)) (lf 105015844126878) (lf 68725718605853) (lf 141304224653501))) (node (node (node (lf 99516071190675) (lf 3178785) (lf 99516071190675) (lf 99516071190675)) (lf 7449600047) (lf 1477224663142154248) (lf 136904835899561)) (node (node (lf 120407194820755) (lf 3178833) (lf 120407194820755) (lf 120407194820755)) (lf 828761849185206420) (lf 7449747535) (lf 139104396091621)) (node (node (lf 11208532131) (lf 3252619) (lf 11208532131) (lf 11208532131)) (lf 4094124085) (lf 12617996332616565440534) (lf 141303419117745)) (node (node (lf 128105521225897) (lf 117660227125306) (lf 128105521225897) (lf 128105521225897)) (lf 6644342851) (lf 140202699612375) (lf 141304358953151))))) (node (node (node (node (node (lf 548899) (lf 140204310388927) (lf 548899) (lf 548899)) (node (lf 8560081976655523119240) (lf 131953878499386) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97322144410151951708749891) (lf 140202699579551)) (node (node (lf 99516339658901) (lf 3457315) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 119311039013063) (lf 136904835670185)) (node (node (lf 981886983952621714) (lf 3342675) (lf 981886983952621714) (lf 981886983952621714)) (lf 3422871575) (lf 7449731143) (lf 139104127590605)) (node (node (lf 12013854883) (lf 3473785) (lf 12013854883) (lf 12013854883)) (lf 33539064504349) (lf 122609976533143) (lf 9445818464106941382832))) (node (node (node (lf 630829) (lf 3162371) (lf 630829) (lf 630829)) (node (lf 129205167038635) (lf 1736788) (lf 129205167038635) (lf 129205167038635)) (lf 55531042054213) (lf 15772459235)) (node (node (lf 87421443301523) (lf 3326251) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849709) (lf 8560262142083443753096) (lf 131407546245323)) (node (node (lf 12684861589) (lf 3490139) (lf 12684861589) (lf 12684861589)) (lf 8120639529) (lf 1513254010252525640) (lf 7449960527)) (node (node (lf 95119098552483) (lf 3473791) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 136903761928345) (lf 25233924152))) (node (node (node (lf 3422724115) (lf 3211529) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 125358956118106) (lf 4094042157) (lf 4094042157)) (lf 1026937276696404162) (lf 128108474425541)) (node (node (lf 119307280507029) (lf 3391803) (lf 119307280507029) (lf 119307280507029)) (lf 3959840787) (lf 129207314768067) (lf 68727060930667)) (node (node (lf 14966595743) (lf 3408231) (lf 14966595743) (lf 14966595743)) (lf 101716906541208) (lf 6107586627) (lf 1080995317913600174)) (node (node (lf 2751782947) (lf 98967321215016) (lf 2751782947) (lf 2751782947)) (lf 8523341871) (lf 12765561280206010400794) (lf 1153058410315055288))) (node (node (node (lf 29138736029715) (lf 3227925) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 139653278580836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393151171) (lf 6644359207)) (node (node (lf 50031738724379) (lf 3211591) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608667668) (lf 14027432139) (lf 110016824881924623630434348)) (node (node (lf 1335331) (lf 3375473) (lf 1335331) (lf 1335331)) (lf 103916399583387) (lf 118761551593620) (lf 141303419363561)) (node (node (lf 10920724715757726105608) (lf 117659824472116) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 4228358193) (lf 1826911) (lf 140754468831420)))) (node (node (node (node (lf 1597603) (lf 1153061708850118846) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 116561655005256) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 1144036915530023070)) (node (node (lf 810733705035423890) (lf 3309861) (lf 810733705035423890) (lf 810733705035423890)) (lf 16040452263) (lf 119311039013061) (lf 1117020815994978472)) (node (node (lf 6241361947) (lf 3473749) (lf 6241361947) (lf 6241361947)) (lf 1396146674166186006) (lf 14966989007) (lf 8855504637150434525356)) (node (node (lf 8338730055520019054755) (lf 3219847) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4094074925) (lf 1108007568621101206) (lf 679987))) (node (node (node (lf 1679533) (lf 3227907) (lf 1679533) (lf 1679533)) (node (lf 129205167022243) (lf 136353669906516) (lf 129205167022243) (lf 129205167022243)) (lf 112713432342723) (lf 15772442787)) (node (node (lf 86871620378770) (lf 3391797) (lf 86871620378770) (lf 86871620378770)) (lf 131953275027628) (lf 58829979607107) (lf 130307900137643)) (node (node (lf 2214846487) (lf 3211615) (lf 2214846487) (lf 2214846487)) (lf 8120639541) (lf 132505178579145) (lf 8523735119)) (node (node (lf 125905692565667) (lf 102264782405656) (lf 125905692565667) (lf 125905692565667)) (lf 1135011022429913260) (lf 1117012018962432152) (lf 141303956300009))) (node (node (node (lf 5570224147) (lf 3244301) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 138553095848026) (lf 7315365933) (lf 7315365933)) (lf 47833655337027) (lf 125909316706469)) (node (node (lf 101715094446217) (lf 3350935) (lf 101715094446217) (lf 101715094446217)) (lf 12550824099) (lf 1053962173263995074) (lf 59930565189709)) (node (node (lf 12819095703) (lf 3359083) (lf 12819095703) (lf 12819095703)) (lf 1531963) (lf 51132995625029) (lf 62129856946257)) (node (node (lf 335911) (lf 117659019165736) (lf 335911) (lf 335911)) (lf 8523341883) (lf 122060489179290) (lf 2072701))) (node (node (node (lf 46731190542357) (lf 3424537) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228259887) (lf 139653681234026) (lf 4228259887) (lf 4228259887)) (lf 117661570228418) (lf 196819158614054)) (node (node (lf 10404368998033204142098) (lf 3424585) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996995733) (lf 15906513101) (lf 132507057873101)) (node (node (lf 6644080675) (lf 3482023) (lf 6644080675) (lf 6644080675)) (lf 102816351084699) (lf 52232641470535) (lf 132507057856721)) (node (node (lf 128104984289447) (lf 128654940913716) (lf 128104984289447) (lf 128104984289447)) (lf 1441185969645944864) (lf 69825364451407) (lf 210015244632126)))) (node (node (node (node (lf 145140366901257) (lf 141304359002361) (lf 145140366901257) (lf 145140366901257)) (node (lf 10994520702001000833058) (lf 125357748158536) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1613893) (lf 7181475939)) (node (node (lf 954862087519273109) (lf 3424553) (lf 954862087519273109) (lf 954862087519273109)) (lf 3288719401) (lf 119310502109321) (lf 59930565173323)) (node (node (lf 4093878293) (lf 3408215) (lf 4093878293) (lf 4093878293)) (lf 466997) (lf 16040714443) (lf 7584211051)) (node (node (lf 55528894275619) (lf 3441021) (lf 55528894275619) (lf 55528894275619)) (lf 8389107741) (lf 136903762043093) (lf 1859763))) (node (node (node (lf 148439304618014) (lf 3350935) (lf 148439304618014) (lf 148439304618014)) (node (lf 1053944578930204834) (lf 1753174) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125907840311491) (lf 59930162520101)) (node (node (lf 1253401) (lf 3522869) (lf 1253401) (lf 1253401)) (lf 434227) (lf 120410416455883) (lf 129207851638955)) (node (node (lf 4228112411) (lf 3514795) (lf 4228112411) (lf 4228112411)) (lf 3825541145) (lf 131955422757064) (lf 132507192090831)) (node (node (lf 125906229469349) (lf 119856968712216) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 52233044189259) (lf 136905775456441))) (node (node (node (lf 10134659219) (lf 3162383) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 1966192) (lf 12684992683) (lf 12684992683)) (lf 5839069255) (lf 130307497435301)) (node (node (lf 6789122479188201341064) (lf 3522881) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661834789) (lf 6241755211) (lf 68727060930661)) (node (node (lf 1318945) (lf 3178861) (lf 1318945) (lf 1318945)) (lf 11584834534455803985946) (lf 1531274456545771588) (lf 1657386792662171696)) (node (node (lf 96218610196643) (lf 128654135607336) (lf 96218610196643) (lf 96218610196643)) (lf 8523341855) (lf 68725718605909) (lf 208915598639164))) (node (node (node (lf 10182981046451145187346) (lf 3195163) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7449468971) (lf 138555109113976) (lf 7449468971) (lf 7449468971)) (lf 44535120437257) (lf 132506789388489)) (node (node (lf 120407060603027) (lf 3195211) (lf 120407060603027) (lf 120407060603027)) (lf 103915996881045) (lf 5436465227) (lf 130307900350637)) (node (node (lf 3422904355) (lf 3473779) (lf 3422904355) (lf 3422904355)) (lf 846779546229620890) (lf 1540282755446358038) (lf 141303419314385)) (node (node (lf 101716705222821) (lf 139650057355316) (lf 101716705222821) (lf 101716705222821)) (lf 4765294659) (lf 12913148743045081579550) (lf 1720444884026638398)))) (node (node (node (node (lf 13423018121) (lf 141304291885304) (lf 13423018121) (lf 13423018121)) (node (lf 102816082665643) (lf 138551887888456) (lf 102816082665643) (lf 102816082665643)) (lf 55530505150531) (lf 811075)) (node (node (lf 47830836387863) (lf 3195179) (lf 47830836387863) (lf 47830836387863)) (lf 7583703085) (lf 7969930299079227113608) (lf 13355938164705535279146)) (node (node (lf 10537361557) (lf 3539287) (lf 10537361557) (lf 10537361557)) (lf 466985) (lf 8781650092566125297862) (lf 7584210991)) (node (node (lf 55528894341157) (lf 3359103) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665325) (lf 136903762043033) (lf 17114783959))) (node (node (node (lf 13825851550) (lf 3514795) (lf 13825851550) (lf 13825851550)) (node (lf 3020251173) (lf 136353804124246) (lf 3020251173) (lf 3020251173)) (lf 125908377215173) (lf 1603336999258325028)) (node (node (lf 10330428900450345598984) (lf 3473719) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 483379) (lf 129207314784459) (lf 1062978719843958954)) (node (node (lf 6375858207) (lf 3457381) (lf 6375858207) (lf 6375858207)) (lf 101716973658265) (lf 5704933395) (lf 140203773485263)) (node (node (lf 1026919682362613922) (lf 131951596797976) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 8523341883) (lf 52232909905947) (lf 141303956054201))) (node (node (node (lf 12013723795) (lf 3293455) (lf 12013723795) (lf 12013723795)) (node (lf 15906250925) (lf 128658162139236) (lf 15906250925) (lf 15906250925)) (lf 12027664488512367419458) (lf 1062975421309026468)) (node (node (lf 7969822190145161576584) (lf 3195205) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464596172608782372) (lf 7315529805) (lf 68727060930605)) (node (node (lf 88521357631641) (lf 3162479) (lf 88521357631641) (lf 88521357631641)) (lf 105016045559979) (lf 119311307415701) (lf 1657386792527724592)) (node (node (lf 1384489) (lf 139649252048936) (lf 1384489) (lf 1384489)) (lf 139650796044462) (lf 68725718556749) (lf 17181941996))) (node (node (node (lf 117108257235091) (lf 3211553) (lf 117108257235091) (lf 117108257235091)) (lf 11879702699) (lf 1477224663142137864) (lf 128108474212521)) (node (node (lf 120409073901723) (lf 3211601) (lf 120409073901723) (lf 120409073901723)) (lf 846776247694688404) (lf 5302214727) (lf 132507057823949)) (node (node (lf 11476967587) (lf 3375481) (lf 11476967587) (lf 11476967587)) (lf 4094124077) (lf 122610110881991) (lf 9445818464107210014928)) (node (node (lf 128104984289417) (lf 119859250413626) (lf 128104984289417) (lf 128104984289417)) (lf 5033746499) (lf 122610245099679) (lf 141304358887647))))) (node (node (node (node (node (lf 141841429446674) (lf 140204310257855) (lf 141841429446674) (lf 141841429446674)) (node (lf 8560118005452542083208) (lf 136351925076026) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 1144036915530088654)) (node (node (lf 117108525703317) (lf 3522851) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 114912455614601) (lf 1117024664621449416)) (node (node (lf 1286173) (lf 3375445) (lf 1286173) (lf 1286173)) (lf 4228177943) (lf 7449862223) (lf 139104127590573)) (node (node (lf 15235080355) (lf 3506553) (lf 15235080355) (lf 15235080355)) (lf 68723570860085) (lf 135804653068439) (lf 9445818463007429755056))) (node (node (node (lf 147339658756124) (lf 3187075) (lf 147339658756124) (lf 147339658756124)) (node (lf 102816082649251) (lf 125358553464916) (lf 102816082649251) (lf 102816082649251)) (lf 55531042086981) (lf 15369789635)) (node (node (lf 118207768879251) (lf 3457325) (lf 118207768879251) (lf 118207768879251)) (lf 132503030849705) (lf 1663051) (lf 131407546245291)) (node (node (lf 846764701413228692) (lf 3277149) (lf 846764701413228692) (lf 846764701413228692)) (lf 8120639513) (lf 1513271052884099148) (lf 7449960495)) (node (node (lf 99517145063587) (lf 3539327) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 1117012018962530504) (lf 25233924152))) (node (node (node (lf 5570207763) (lf 3293449) (lf 5570207763) (lf 5570207763)) (node (lf 7315267629) (lf 128657491050586) (lf 7315267629) (lf 7315267629)) (lf 1026937276964839618) (lf 128108474425509)) (node (node (lf 101715094462601) (lf 3440955) (lf 101715094462601) (lf 101715094462601)) (lf 12550840499) (lf 981897982156300482) (lf 62129722712141)) (node (node (lf 10671579287) (lf 3424615) (lf 10671579287) (lf 10671579287)) (lf 136351858458792) (lf 6107586579) (lf 1144046262788145326)) (node (node (lf 2751782947) (lf 102265856147496) (lf 2751782947) (lf 2751782947)) (lf 8523341855) (lf 122610245001371) (lf 1121531562716496056))) (node (node (node (lf 46730922074131) (lf 3277077) (lf 46730922074131) (lf 46730922074131)) (node (lf 1433647) (lf 131957099724906) (lf 1433647) (lf 1433647)) (lf 113263121064130) (lf 7449665575)) (node (node (lf 50031738740763) (lf 3227975) (lf 50031738740763) (lf 50031738740763)) (lf 103916265447603) (lf 13758980293) (lf 110016824868412175078228012)) (node (node (lf 2617548835) (lf 3408241) (lf 2617548835) (lf 2617548835)) (lf 105015911276715) (lf 14295793812) (lf 132507192074417)) (node (node (lf 10920724719606218145800) (lf 119858847760436) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 4228259873) (lf 52232909938767) (lf 2089087)))) (node (node (node (node (lf 13020446866) (lf 1153061708849987774) (lf 13020446866) (lf 13020446866)) (node (lf 58827831877675) (lf 117661166649416) (lf 58827831877675) (lf 58827831877675)) (lf 15235342531) (lf 1144036915261587614)) (node (node (lf 954848893111279762) (lf 3326245) (lf 954848893111279762) (lf 954848893111279762)) (lf 16040583343) (lf 128107132035269) (lf 1117024664621220008)) (node (node (lf 2214830101) (lf 3490133) (lf 2214830101) (lf 2214830101)) (lf 1396149973103722518) (lf 16040730831) (lf 9298240007368015970476)) (node (node (lf 1351717) (lf 3375485) (lf 1351717) (lf 1351717)) (lf 4094074909) (lf 1108004270018969750) (lf 203416228479026))) (node (node (node (lf 13691617436) (lf 3260675) (lf 13691617436) (lf 13691617436)) (node (lf 837765199746654370) (lf 138552693194836) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111478853827) (lf 1053967672365564066)) (node (node (lf 117657945956498) (lf 3424565) (lf 117657945956498) (lf 117657945956498)) (lf 131953275027624) (lf 12175256455500821782594) (lf 131407411962059)) (node (node (lf 4228128799) (lf 3277151) (lf 4228128799) (lf 4228128799)) (lf 31339638497305) (lf 114912791199944) (lf 8523735087)) (node (node (lf 125906229436579) (lf 109961363914776) (lf 125906229436579) (lf 125906229436579)) (lf 1135011022429913244) (lf 1117012018828214424) (lf 141303956299993))) (node (node (node (lf 3422773267) (lf 3260685) (lf 3422773267) (lf 3422773267)) (node (lf 90673421238059478307651620) (lf 139652607492186) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 4899528771) (lf 130307766132933)) (node (node (lf 119307280490633) (lf 3375425) (lf 119307280490633) (lf 119307280490633)) (lf 12550824083) (lf 1679437) (lf 59930565189677)) (node (node (lf 14966579351) (lf 3391851) (lf 14966579351) (lf 14966579351)) (lf 94902964506261946789871642) (lf 51132995624981) (lf 62129856946225)) (node (node (lf 3154436131) (lf 119858042454056) (lf 3154436131) (lf 3154436131)) (lf 69823216705583) (lf 14698496154) (lf 68726792364093))) (node (node (node (lf 46732801155093) (lf 3490073) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 136355548954736) (lf 7449485359) (lf 7449485359)) (lf 1646665) (lf 196819963920422)) (node (node (lf 102815008792731) (lf 3457353) (lf 102815008792731) (lf 102815008792731)) (lf 99517816152213) (lf 15906480325) (lf 132507057873069)) (node (node (lf 2886000675) (lf 3359091) (lf 2886000675) (lf 2886000675)) (lf 855787295844221098) (lf 47834326425623) (lf 132507057856689)) (node (node (lf 101716168335497) (lf 131953475846196) (lf 101716168335497) (lf 101716168335497)) (lf 1441185969377509408) (lf 69825364451359) (lf 210015244501054)))) (node (node (node (node (lf 145140367032329) (lf 141304359002353) (lf 145140367032329) (lf 145140367032329)) (node (lf 10994736874783114616866) (lf 128656283091016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734143692867) (lf 6778806339)) (node (node (lf 1237015) (lf 3457321) (lf 1237015) (lf 1237015)) (lf 7583703087) (lf 128106595131529) (lf 59930565173291)) (node (node (lf 6241361941) (lf 3424599) (lf 6241361941) (lf 6241361941)) (lf 3825639465) (lf 14966972615) (lf 69826572574827)) (node (node (lf 29140078370853) (lf 3473789) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810925) (lf 119311441764505) (lf 16510632114))) (node (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (node (lf 1053944579064422562) (lf 125358687682646) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377182403) (lf 55531981545509)) (node (node (lf 18143619768341) (lf 3359031) (lf 18143619768341) (lf 18143619768341)) (lf 3959857203) (lf 129206509478091) (lf 1071986469458690250)) (node (node (lf 6375596059) (lf 3375461) (lf 6375596059) (lf 6375596059)) (lf 8120639529) (lf 5839167571) (lf 132507192090799)) (node (node (lf 125906229502117) (lf 1245208) (lf 125906229502117) (lf 125906229502117)) (lf 516155) (lf 52233044189211) (lf 136905775325369))) (node (node (node (lf 10403094675) (lf 3211535) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 2031736) (lf 15906218155) (lf 15906218155)) (lf 5302181955) (lf 1062977070778040516)) (node (node (lf 7969714099905612644488) (lf 3547567) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661834773) (lf 7315497035) (lf 62129722662989)) (node (node (lf 2214846489) (lf 3195245) (lf 2214846489) (lf 2214846489)) (lf 11584825526706189451290) (lf 1531274456545771540) (lf 13577312605488510795824)) (node (node (lf 11275657378) (lf 131952670539816) (lf 11275657378) (lf 11275657378)) (lf 140200551866543) (lf 51133398294557) (lf 1711436585126035516))) (node (node (node (lf 10182981059645553156114) (lf 3244315) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4228243495) (lf 139654620758136) (lf 4228243495) (lf 4228243495)) (lf 1477224663142154308) (lf 132506789388457)) (node (node (lf 120409073885339) (lf 3244363) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571364) (lf 5436465223) (lf 139104127639757)) (node (node (lf 6644129827) (lf 3506547) (lf 6644129827) (lf 6644129827)) (lf 855786745484361882) (lf 1540278906820018198) (lf 141303419314353)) (node (node (lf 128105521160357) (lf 109963645616186) (lf 128105521160357) (lf 128105521160357)) (lf 5033730115) (lf 12913288357382577569822) (lf 141304358953199)))) (node (node (node (node (lf 13423149193) (lf 141304291885296) (lf 13423149193) (lf 13423149193)) (node (lf 129204361732267) (lf 139651399532616) (lf 129204361732267) (lf 129204361732267)) (lf 55531042021443) (lf 811043)) (node (node (lf 5838675991) (lf 3244331) (lf 5838675991) (lf 5838675991)) (lf 7583703081) (lf 8560226109437932765320) (lf 13355929156955920744490)) (node (node (lf 12684861595) (lf 3359067) (lf 12684861595) (lf 12684861595)) (lf 466969) (lf 1712209) (lf 69826572574799)) (node (node (lf 10773132750418941878306) (lf 3383707) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 103916399665309) (lf 136903762026697) (lf 139654621749462))) (node (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 138552827412566) (lf 4094009387) (lf 4094009387)) (lf 125908377247941) (lf 13134568224772871192612)) (node (node (lf 10330428900450345582600) (lf 3506487) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 417827) (lf 120410416439491) (lf 1071985919098699946)) (node (node (lf 10805829787) (lf 3506533) (lf 10805829787) (lf 10805829787)) (lf 136901614280873) (lf 6107619411) (lf 140203773485231)) (node (node (lf 1026919682631049378) (lf 136349643374616) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 516143) (lf 12765570287955625001034) (lf 136904835801273))) (node (node (node (lf 12013756563) (lf 3326223) (lf 12013756563) (lf 12013756563)) (node (lf 12684992677) (lf 131956697071716) (lf 12684992677) (lf 12684992677)) (lf 113812943986883) (lf 1062977070777794724)) (node (node (lf 7969822190145161560200) (lf 3227973) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464596172608782356) (lf 6241755205) (lf 68726792429645)) (node (node (lf 10805821596) (lf 3211631) (lf 10805821596) (lf 10805821596)) (lf 105016045559963) (lf 14497259716) (lf 132507192107241)) (node (node (lf 26940786663461) (lf 102266661453876) (lf 26940786663461) (lf 26940786663461)) (lf 139650796044446) (lf 68725718556701) (lf 140754468831420))) (node (node (node (lf 99516339626131) (lf 3244321) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 119310502125765) (lf 136905372803273)) (node (node (lf 120409073868947) (lf 3244369) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163456660) (lf 6375989323) (lf 132507057823917)) (node (node (lf 12013838499) (lf 3408249) (lf 12013838499) (lf 12013838499)) (lf 4094124061) (lf 135804653084887) (lf 9445818464107210014896)) (node (node (lf 128105521160329) (lf 1523770) (lf 128105521160329) (lf 128105521160329)) (lf 5570617411) (lf 140202699612367) (lf 141304358887615))))))
set_option maxRecDepth 524288 in
private def p2441063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x185436684270c71328645b899f10d1327e22a8576993b1b2c3e94c9b8f321e5a64cc81b0fb9325e15e878e992b1854649c6c30c7120a64c6882895772aec01a4c91813e15da647c24904860fc2646c09f0619322e15a830a99131a8434d84d7095d321e3918c3c974f01bc5d34aa5954a250a642c37b07d5320e19682b706f60b72424c849004d320600684c898ff0e441968b9a98fb311c3ea4c7b97321e9a543ca87130131e629b806f0aad31de212863898eb0ccc3d34ab78576209e4138ab698e711542b94c718d961f42637c7a300de31b64c38b730aad31ae1c887d498d301bc16f4c678c723196543893a98c71b143e88c47988e2642630c4250c722db42aa4c5f895a12a45584c5d96c618ea3f8c3bd0fe123ce4c588f2875f10242738446875b0ebc01483ac98b7263c420899d1531316602e80ac98af13b4275865698ab284c629c599146931462c684850b21313e2cb858e989b0cb43d34c4b988e24e2624c1d5040d24262ac8909188f20dc622c97f0f45310e5e587a291df25b44774c418d82195a61fcb6912fd30f61e187ec98770d043e24c3986821f0a61bc3130f8930d63e88c3396b2263a618c59d0f8d30be38c8b82985b1ccc5884c2b96c60b92614c99f126d309e1e187ee984b2cfc2b949179306245a611cac90ae530864cf8912983f2cb449b4c1d836a19dc32c4c0f87520e9c6074c1b8c36306622a8668982f18943cb4c15810603fc0304b75856a2dd2609c1b50cee1894374865898230e041a94c0f8e0200ba495c98b12552f261e18bc890bf24cc41ac035106a217a606c38706a5302e3ca86b898131e342ac4c07880e119a602c0ff06ed300e37e802e913320fc44c489593062252600cb59126d2ffe39687ea97fb2fdc3ea4bfb96de2caa448c8b7108222440f24bf9887a195a5edc70117b52fde54288ae97eb2a144854bf38e322fc6309866897df184c3364bed8c261c643354beb97ba224a5f4c7ed17cf2a944ce4b7f901a2dfc4074be5851600f25f1c8ad11a12f8641e89870f4d22b64c988ac97bf2ddc3f54bdd932624e25edc703005d2f66554889097af261c437c93510dd2f563cd8b2497a72cf43f64bd18cfe1f025e7c4390abd2f3645b899f119d2f2e41c898090e7262c4394bc98e321fb25e3c83913021e925e2c68516cd2f0e0a883e297830b1c1b84bbf806a03b442b8875931a21d25dec6d516512eee5d888aa977313142e74bb78e321faa5dac7a716b61fba5d9c5730a0a1faa5d8c841133a1fba5d7c3a106e12eb617a865c9757267442089650ea92ea621f802e974f14dc2ac489787021f5241dc83b112d2e963c78ba39156267c4b74ba18bf22e7e26185d0973b1c1c0174b9b8f521f545ccc97f172f264c4c84b95906e26443ea4b938b2a1f1a5c8c5990f812e3e55488aa971b20dc4a24b8b8bca16325a3cb4703c92e262fe8590970f2d2445b4b8596660b725c1c841170326743f648b5907e22d25bfc60516fb1cec01e4b7b921220dc5bcc97f0f4d2dde5ad87a696eb1ea44bf8993115a0b825b9c83d121d2dc6225858e96df15645b6c93d12da24325b5c90f126a22ca5b4c99312112d9e19f87c696cb18f45b1cadd11612d8639687ec96bf1c645aec7ab0fda2d6e4be8b59933e26725abc66916ab2cb44be4b539302260c4b44b518bf616425a7c4530cd12d36309863c96970d44461c84111852d26420897d0f512d1e44b883b130a1ea2478c83d11e12d1637887de9687167c3e04b4188b615cc2838668967f245c59ec9831345239e42c897b11cd2cee30d878e967314fc2f3845b0ae52cde2258668966b164c2c74b338f522bde57b88ac914321e44b088a096630adc1c382dc965f0ad418b81cd05c219b44558b2d933e250a595c4250c792ca6309863a964f14e43c74b258b2a1632591c2b5133a268c42088391156233c45d82df07d602dc1854b2184d2085258fc65b0cb213bc37f802e963b196c32c84ef08812c6e28c8b1296331854361869a962f18543658698962b263c4a6c99f12992c4e147803c96231e6440c880a961f13a412b802e961b13a42e74b0b933e2242584c09f136d2c1e27487dc960b0d8c2e54b03843a0dca580c3d915ff0f5c01e4afd8c521e5a57dc739102e202a57cc93915ef264c4bf4af5814602845464af3936e01bc4f44af1917a2bbe4b6894895db018c2ab4aeb85ba2ba60c7865c95cf1e741ec860510252b961b88ae382a2172a570c0ff0b952b7e31c8add907624f256dc09f06152b660e6830895af26dc2d28a1295932b244894ad58fbe1fdc3cb4ad386e22b463c9880c959f1804566c5ff00792b2e41b89090aad2b264208906958f197432b867b03712abe003819d155d2b161d28a9e95870e94560c3a3005d2afe35c86bf04c62af6274802e9577215c415c0271056212a55cc7150cd52ade4128006956b18ac26286bc956701c4558c007155f009c412898b10912ab63d48aab861225f4554c99f116d2a9e4898aa590822a8e4be87a2954323cc4c588fa953f1be437b802e953b130c54dc5ff0b912a661e687ec952f1b5454ac3910fa52a4e3d28a569523117c547c4bf08252a360e881d31517001c01a8829131a215a544c85700692a1e3e88a8590722652541c78f0f4a25bc4cf897c9503102c20486b694ff02242b24a7d86421e9a53dc1b50cb5) (q (ReplayFast.packedGroup 6 0x98c37d87010ebe1f0c3e083130b3a24f42fd85cb1747047c017493d8f421f3467c873306f224f452289b914ba01bc30d8b2717460b7a6f2c25b075533fe40c879b10ae2034301860519fe1f042cc83db050237663bf87850e0214ba67fc8190f36203442b86050bf619cc33f86811bba0ed41bc83db05021e0c36086eb1ba2377c15a8dd914ba289c52289d3039a186c593831519fd37666ec8de38c2627244e78adf1395377e2ca856295bf109456f8b269bbb1db43ee4dd9862a3722688c03d16021814407493d902e33243af87c306261f043b186c10c260de462a84251a2218e449b893d133e25b445882df05ba01bc0c789a9003a08140e188b69b93066c6ec8d3499f333e46ef8dc91bba33246e887010e761ce42b1856717b60e946f28de3007937961698a3d0b3e110c005800d0816362a6f1c5930c0a301c4078de1829a16426efc7990f3a28f26eec2d30e761ce45108a2d0f3a00f466486050ebe2f6c40787c1074a05342cc8d8d9b1a16426ebc00b001a362a67cc73314a2184c39d87390e2633e4514803d199204a43608bdb020e0e9408f89f9056e3774511853f1bad377656785ca99f3184c67c4dd3823e173a67cccc91ba2374c2b34c97992e33e466f4beb97d607926edc4550f1e2e343344dd78f1e25d44b8896d1326254c48a86990d362ce4254820f1bb9374e38987330e7233246e98dd10d8210545ed83a51bae376c2b14ddd84222aea42ac98b10a9376e20a8ddb15bf2b7c4ba4ddb9bba167c6ed8a069bbb27dc6edc2b70f1d37665b182dc9ba7374438086c10a7e159c20a8bdb1baa158c08f85cf1ba6375e22a8c1e9bab10242644dd39496167c5084c1f8cd2307c31c4dd1824a2f6a6e7c78f19f215ca6e6cc0f13d5372640b881914e9371e66487e11b8e37245ed8dcb824a0ea42b1859513e1372660789e49b8f303c4f14dc59046202a4aec98b12b924e64c989389b870adc16e4b6d8aaa2db431e4dc195e20c226dfc18f165136d640a8db49b7b1e6440c87c09b771b043e84db9853e1d726dbc3db102520f644b806f107a26626dac799101536ce1638db18f5a1e5a6d7c6d5084a1f445fa85549217260c485493b930624ea436c98310d935966b289a4965f066c5974dad8d6a1742476c98311d936ae3898c3c9b53186c3918cc2970f2e1c1874da7932a22ec18548c191ae23026d2c9a30fd9368e35a83769b43017c0804d9f87220b7a6cec6130daa31da6cdc6d50fa1366638986b89b2f1e8c4c0c9811306268c61e4d9595de24625a4cb491285364e5ad87ea9b230f0c6c7c32117693636233800b001a103c6c5c2d10f2d36264d18c26967b1e3c3f58b3d12e5361e3f789a31306251c5f94bc998f6225a4cec99f133a2f226c2c3bd112e360e617898e9b031e8c4c0898313462f226bfc29f0eb535f64d2875b12d725b44b54c3f8f4630fc2aa4d7b8f3a16226bcc2cb0f2d35de33a8bf892930cdc3d5898512da252466148578f3a202a425c03510ae263414e884b004d35d622a8bf09ae71b0c6664d718e3211546b7cc250fd50c1e183866e9adb1e2c1844d6b86162bd4184485990b200d25abcb570f4535a622a8d678ae624646b2c96d129219a26b1c6fb1995358638987829abf18946aec2c70f2d356e36287d0962b2c5434d4d59898a2ad41b685d09aaf1b5431c4d558a7e337a6a9c6c10cb135461b086bc9a9f0e1c3ea4d4d90061ada41bc837132231aa585c83713221f424b7c78f03ca2c2c4b74a878f4a1b545434d4b8c2632926a4cb2d131d351e4ce8d45933e25926a1cc330fa9350654387a4927324e45944d3f8e2a186c3344b71812e2dc269ec2b505b934de0318d36916f22dc4a183090cd60ed4389880c9a77020c17e4d39868e02241a54d37882a159269ac19b165130a661488b69a670f0c3f94d318d620dda697c59d187534b65f387ea9073251c41c8d2b93461faa694c7470d6d349e360863891cf117447380349a4b16643e34d2380de0b82690c6131985347e0e6878f0cd62e365c689709a3b073468dc3c3184e34661848d17934622ee4c188ba9a2b268c689c983128d34460cd82dd16c62caa636cc6d0f51343e1908d0d8bca342e3d38d0992fa2106420899d184d341e1bd83529a0b246c49a88be9a07034406580609a03325c67fc30912e2264c45c4cfd908225bc3c74cfb8012002c3174cf9922a264c4b84ac98a6e115421285731592155267bc3790fa920f641e890f19b1308e6118cd899eb0734679c29f03cd33c6610897c99df14dc66f4ced856a0b7a675c57517c32f8448d491380de3364483809f1082244c2ba4ce399c60b7a674c29f0ea9339e1bc82dc99cb14dc2aa4ce3984222aa670c7170fd5337e04f857499bb1c4c4054cdb867e1f0a66cc5370aad335e625863a99ab1eac57c863a99a714dc5414cd18f4e25f4420899d199f1c8c3f54ccd8c2a18ea665c8170fbd2d463ce8b509993205c3ee4cc796660b925b7cc77084a2dba662c009001623563178796907f20fc46a4cc3839a19aa660c7230cd132fe420896f192d32f615e8ad899772a1464e4cb9857a0c2a65bc1df0ea92a16542893a996b11543364cb38e4619aa658c30903be0fa2657c4230c7132b62a08826995717942e44ca9813e329e1db830a994b07343364ca38a7614f45584b8190821c8c1e18b808d9b) (ReplayFast.packedGroup 6 0x186c6594eab9d563ace53686cb14c93ac65368a731d5f1c5434c4ead82960402755ca6d1d4e2992754c6130d9618e2753c6150c713a367468a670d96297a752c3cd0fdd352e5328d4b13b93a8e01b87469d43146c3a38e9f806e183a74ec62d0c170b243cb46078c1600e43034e9b8eca1dac35b4e998c561e5a74bc42f09393a5638a8a529d270b243cb818105ed3a4617c82ff059206ea747c31d063e26a2746c6c50daa2972745c1010b9d3a260068189098e1afa743c62b1d0b18b40074e8393fe1f4c1c389e89d03094435c499f881210cc4cf498380120b2c4c14e7f870e1b544c58e7797ee1f4a73ac02b0201363630981cd179b2364336856f0619267e35b89350e21264e35c898d8cba24c60be89309317066c5984983810625ee17d82f904be06ea4bcc4c5097a110c2af4977856e0ca40cd82dc92eb0edc18e83e892e7189421b896d898a104a4b0c59f12af19e43e349358d6e095c35f493184a606e2492c2bd076e0c740e6830912432f341f4491f83322ca248dc2b51ced233613e8e74804f23340134007919a001a452c8cd1149223e466888e806b24c401a4831926220c2480c9311201211e4988846909f2584427483392c220ca417c961105d20b64bd882c911725ec445486592f62192482c98d12ad23d64c688f4913b263444e489b9316226a430c98310c123664c98d8c80a7264c02948d793262482462c9931189214e4cf88529193267c48f485b91ae216a453c8d7119121c646b8870880b24d42024887926a2492442c9351235093e4b6824e82f325b40bc478f92f21e3a441c9770f1d21864b9878e90bb25d43c74549920a1522202c8d90809093e453824e82f322140bc485b910e05e2429c88302f1014e4308052806b217401a484f90b600d2013c853004d213642680269067213c01340079066001a418c831000d20be4178006905b20b40034adf8c2a2b7a591c3191645307e3098c1e998b017c6624ddd8c263772731c6251cc539f638a8c1a9c830d0c72047c986861f2271ac3431c692ebe1638bae9c7319e470f4b2184a638e21efc79b07bd08ee11d8b209bab139c6ea4e7b8cf61f1a73cc1a7036208c2412c6130c3a187c00381a1104a262c4444e778f160afc0cf863a9ceb09441564e73805a0eca6a3c4c30b912cee6a387ec92e3264c4b88b3a9ce3130c35b450f8efe143c3c34e6f88e21d4a736c4c30a3939ae18c8ada92a725b44a94e619cc21e9a734c6ad0b9d22be4c188ae9ccf17a4511494f9326253a732c7991019398e37986b709ce195a730c99112fd397e0a583709cbb14fc5104e5b8dda1bbc0174e59844a0dba42ac8550069395e12b82309cab11547034e5387321f52728c27b04f20c22727c06b07320b7a726c11705bd2146013893110a1392e2f4853f0ae5392636287d29c8f0ad404f8319061a34142bc48299052001a605cc0b06dd237e4bd88de9c8b08ac1b74e4386f20dba46ec98d11b939063428e3f8b4a1f2a71ec6850f851f2634285a50f9138ee02b811d012538e60be81be9c6f06140c1836e9c6b00642d280dc9c67027c4d84e31967e337a717cc330fa526464c989910fa538b62d287c69c57074430f866a9c5313a43874e27845a0dba712c5e51a59388e230858e9c430b1c1b74e1f8f36349270ec79b0f8d386e3628a289c3311842c44e178bf6204a70ac29303860802708c79b1c21381e70386689c2719ec3e14d458daa38124a1cd45128538463428d249c1f1a143e34e0d8982104a705c61b1451382629f8a229c0f1e242bb4e058eaa1f4c701cb9712cd380621d865698070ddc1b7811f157d1c2e37f8c028e131c24016870a91c7262c4714dff857a0f341a94dfd805600a43864dfb8fc237e62e585c904c62c9608f8b07005d0f7e0a6815116490f761ef803707b937de22a87a319e215e26fac3d50be61fba5e9c78b1aca1fb24a3cbd3128d37ce4e88a5514b627fc14f83bd07d137c614482309bcf13dc2b94de3805600b41d54ddd8f4a2d543364dd985f60bdc092808e9b9b0e045014dcb89da14ba630c61318c1371e18e8b7f857a24f61db8308916f1a0466d42e78f36379c40c8b7f0f36379c40c8bd105ce1cec1408dd90d0220645e8879b1bce24f458082e70e760a046ec8ddd0f0622dc4ef8b8d97b62c9e1d487e0916f20645e8879b1bce24f46f882e70e760a046ec8b8d1bba1e0c3d082bd116e2c9a6c6c9710f1d2c9e3608de317b6372c3f048b7863a073417382810e7620643cd8de717a237646ee87830c261b041da8df1127a1e842b58309116e22e44cf8993126e25c46e38b270c7210945084b8d8ce637743c18dcd0fc10b9e3cd8de705ce00f2175c1a90cb10b9e40c879b0c0a202c389814d164a30b46f38b01076a37c45e88d8d0b1a16442ce844b180e119c2078797056637dc66582eb05ce33e43e18681171a26e44e983351be92e363098df3139e272c3348b8d164d37ce18e8df29bef1c4c36086fb0ebe1f0c189833f1bea184c6f98de29beb29744e9861b1be707346e086689be31e6c6f388190bf6203c405873b1bdf00f46f6c1490b95243e29c8555121e2c9c49a8976927b1e6c6f38819127a37ae6888de98e760f5c4064de78c062bea67fc2a70e761e1249ec81917a224f43f04bd18f3616645e84cf98ce6197a49ec79b103233fc15a856b1992))) (q (q (ReplayFast.packedGroup 6 0x196a7cac6250cb13e4e0c1822e971722e44d0830b0fde025c5c54f878b4a3e1a7c8c53714813c0629b8f009f1f03842e54f8d84de09e40f1441b8a76106c2aa4f8b9796231a7c4c2b706f63722450c0ed1142085a7c3c6790f812e463cd8b909f0b16642524f7d865626a27bdc62d04461ae27bac5370ae93d0629b88609e530adc1c28eff80e20b7a6fdc01303cd37e631286f50cb9374e0cd8b331b8532c60cd8640978f17947524bbb8e3229c25a2c7e11bf21f72108c7e10fba098c6fd82110de21c14017811f024a173c2b38b3d8a263752108c7e10fba098c6fd8211024a00bc58385cf00ae3ab2108c2630ac6159c2cf84ef088600bc2048dd282f327a45dd8a5913a2084452b8331166628944e88a43167a29441988a5b056e32c42f685ef178e0b7c1bc8b4502f12f1e5218a2513a22cf452883310a720adc0348bc713461e944bf88d91dfe3d2c5294f278c3e2a2a77fc5ef0bda3d7c31188291dfe2a22658ca251486274459e8a51066214e452d82b71e82289452189d119623dd41988a5b00e214e43d3897f12fa2da446b8b590aaa17042df87ef0fd6039c26985011e5132c64e88f750662296c1a685d30bae20ac793897d131232c45ac883f0bda17bc7be8a8914a63bfe1e78efb8e561fb2658ca5b069a25f44c48b59107e1fbc3f58f7d07a20f3c529872915112cf619885391df508465dd8a25148614e44e88a5914b60adc59e834d1ef632c477f8a511e2626dc0378211115622b467e88d11efa3e0e30d8a52842314e415b82df06f22d1452982110aae241c7c0c61b19f9084615b82df070a17bc2f685d30b6e0842789c79b0b3a1f043398f1314a9084615b82e105be065c1bc882b168a2a2452983cf04221cac1ac87ed1eff229c4d34f7d8fc21f741bc86eb1be53dee3cd8313065e1f142ce89b6996332c44e84f798ce63dde38c8a549e830b7c1bc8b451e813dd61988383856e0e0a2a8c2e10f12154431e4f718e322a62792cb8f12ed3c6629d853d104d2eee59e8f1914b227445218a5113d22eec7928a5697770adc4e88a5b069a16543cd87c506263dc452983bd12ee0dec5dd88ab115a230c5ac88d106a60d443f68df30b7a083438986eb19fa184435c4f718626165415b89d1033618547aa89a11ee13dce2f2809717a93dc67b08a5a9edf1c8c3f64f6d8a8e20b25dac3bd066e2ed27b5c6e5004e256a7b4c5950f361f027b3c19b1ea93d9638a8ce89eab2f74456863d1a6e0b8278ccf191eaa296c52c89d11486295c4f48f4b066217b42f7817982f2294a7b1c97d16b23d863918a9882f31e944bf817913093d7e3108f5d8a8a23620bccaef056e186c46c85470a8a3d6c335872710b220b4109819102f13d6e0e581c715153d567aa8a5a9eb30dec16f4f57831e320a7aacf1914b2274452b89e91e960cc47a9ccd114a53d4632d865704c206e262bcc570a5d3d3e14f83e887070e0c7a6c19705b93c6659e8a590b2a1e6c3e086731e3217942c4844b14b629547a5871914a6186c3348f3395de269454c4f1993d2296c2ca879b0f8219cc3e28ea5134e20fc189834d06f637ca59ecf191e66296452d8a3513d23d2c7718f4d056e288c523853716793d3615b8f4b1dc614fc59e8cb113a93d2e37887dc9e8b35c45094f339e323b8c7998f4513e6276c6588a789e9320fc4d34f4594b63d144f44f478c3635a27a2cee3069a0adc4e88a43146a14fc1de837b06521fbc4d189a7115e218441f8dc30c2237cc0c78f438df619cc32c4f41967a294a79fc29f06520fa279ec0ed00ea219443b4f3b879a0c2a79bc31505bd2cf630d872316793cce78c8ee31e6e29344f98a75147e276c53c853f056e0cc43d3897f12fa23645ac8f329e6f27a477182b71e6e29dc4ee8a41149e0cc429f87a712fe25f445688d9184218442b98c83031e186c53686f108aa197421e8a1e9e731c8c51c4f379dc63cdc4ec8be71d493cde7718ea513462f2c7938a569e6b10dc2094f3386621fac3c487a712fa308433085729e6323646224f199dc63c644e989eb14ca32c615b8ea51346269c45788bb107e0ef4194837b1962370a797c61b14b93cb63918a5c9dd73bac7934f2b87a23ca61e78aba9e4f0cc43d24f2592ee2bdc6264f199dc63c62791c6c10c753c86416889f042d3c7e4d18f1d857a218278dc0e915613c6652d89d1177627a278bc2b511b13bfe15b8eff13a13c5667e897d18993c4e1bd8f11853e2492787c42b000e2382786c2b71dff184c77f4f0b856e2362784cf0113453c1e3cc880e9e0b20b443b4f0391b22682780c61310c13bfe3c788b512ed3bf621385549a431e9c4c28aef1a413bee15b8ef891ef20b447b4ef99de61e9a77bc7a31de73bcc4bf4ef58c262942779c61311b12eee1de8bbb12ed3bc643a8a889ddf14fc2ba4eed8f4e3bae4be8ee996b23a92773c7a51dcb0c9418d89c492ef0dec4bb4ee394b6290c2f48a349dc30af41844edf843e1aea76ec6030c0a00f276dc50d0a2e128a76cc00f081e163a76bc3b707020fa276ac22d18053b4e5018ed1876e0d4a767c48d09261e02766c09f0af13b2e193832513513b260a581029d8f1c2c017843f0cb93b16144828d03193b0e1168e5b0d713b0672d86b69d7f00ec2898ebd8d7e24d41174ebb8a2e144c2094eb9829e02c275bc50d0a653ad628b846c9967) (ReplayFast.packedGroup 6 0x30be19483bd205a30bc467504b84c60eaa824c481080e110a42fc8b115ba35ca2fac85f0be9411e78187eca08b344c48b90289ae7066c6b94b6b96d61562821c4551419410647d8524a07f32546008ce0a07b018c2ac503b95ba217281cc7210fd92e763828b9ca06f109464a50358e2e1fb2819c843002940c62928027120524be4278a89125e17d429c882b084240be2e985549ee32d647b8502d86f63d3a815c97714893eee7dd89e8a0531154813c6690f1215ca812c6db0fa1408e1c490218dba1f4a65bcbed0daa32dc5945019882a339280ac61f038e19aa7f9c55f1fb310247eac4e708853f4e2e58ff10acd3f2620a8b4c9f77042452d4faf88aa11da794c53718e53c4e29c85549be7113480a4bbf887a0e0e2c9855e83c3165c2b141798b26158a084c2b702f23f644e88df314b20e1c7dd83bd0652078451283830fde2d843f6872f1f5e04244ca898f133622bc461883f1e520d4c1f5813716973fcc0ad4109877a0e0c3f68329070e353c3e985d50d8204244bb8b3114a2063c3398fd287070ca41c382b7134626844d388af172e231441f8f291a9e0d4c1f585d50bba04ac78941e186520ef41c382b70a960e0c2f28bbf0b623b8c3cd85950b123f242258d4f132a266c45788ed107e25dc16f8b3107d2294403181e10aca105421e847914250e0e2a58329077a0e1c15b87ef134626844578b9705be2cc41c18b4b00c606442d88fd49f7705e47ec8df3103d3ebe1c382b7065e406445588b51186266c1a98d4f026e17547d7417782ee3eea7e4c2b70b6e377c1a980631f91407e45782de9fd316944ab4df393a20adc1a6881b14aa0ef41bd83291be6234c46888cf115e23145ac83831b860d4c1a887ef16c21fb40c8813704ea2a2438b8fe8a03b2e5c45c501b8cb2197433c8440a0330cbc6344bf797ee0b7a6b2c72d08a635945ff5017887a159280ac5410ae5404e14d86dd0ea9404629f88d8a01f167470e500d8a6e15ca79fc37b1e7d402e75685cea013167c7db50079fe2172a7facff50b9140163748656a00724c435e50019136085a7ecc9d11fb2295a7ffc5230d8e1d4a7fec62d0f2d3fee3918a6a9ff3004c23c4ff79fe2173a7fac14b0b9d3fce42788809fe3047402b808c9fdf04742b34fed918a23421c2c2b70709393637887e2870b0e147264feb89c620aa7f4c89d042d3f9e206851108cd3f661988fd89fcb1e944be8aa919793f8e0c882e09fc31bc432e4fdf841a1ae20bcc17913d13f761c487d304820d4279dc2bd1e753f6e04081269fb30af47ebc3cd155b07345564fb1863a2712774c4e50a5d31ee0cc86e1165105e652d817913a12a4e5cb8d4e93173ba44c741798652274454982b702f20e1c52183bd131622ac45a88c316b2266c1a987ef0b6e353a4c5c3bd18f63ec451282b7070e370c1c182df131606440318a511faa263c5ac87ed0fde3de47b48ee29fab290c15b8387069a3a0c6a784e30bb621346ef8ee3146a1fbc29f89a313422184462835301d218744164fb194860adc1c385d51a9e26544c788af16b20b7c4c587ef00de29447d88ee298f7290c52b8c7b070e0adc6a787a512fe25f44628b5906a616dc3f74fd39f4219627e8cc330fdd2a4e5498a5a9f9f20cc43c830b1f9b04cc02480ec9f9709dc13681e695272a4c2d8817913a20ef41948bbf856e0e1c5a58995131e22bc4618b5905be0d4c3f687ef16c2042c021872f026e2efa5a5c2b7070e353c3e984e316963f1c086811706a63f2616f88af118d3f1e2f08833124d2cce59982de96970adc5a54fc58082150c2ba4fc38c4a19727e0c72314d13efe2ca85a313653ef630d88609f771a5c10b4fb9897a14ba7dbc43d0abd3ed60c88ab09f67150c02485749f5b10dc2af4f13856e0e0c16f8833008621e40764a9394b605e41de89d115263eb419482b7070e3ecc3f789a3134222bc48b8b97118a0b7c4c58d4f06a601bc2a78a51026626dc2ba8f1314693ece15b8387026e17cc1a98a35118e22bc16f898b00de29447d8cf13136d3eb64e885b11f620ca415b83870e5e3eb43f64fb193a216c419482b7070e3ebc5b08fad934626844578b97118a3ca41c18d4f06a617747d6887310913ebe15b8387109e215443c8faf1a9e1f4c2ee85df10922d2e1c18241169622aa7d7c2b7132a263c45788c31f5a0d4a549c9d1056e0e1c52b83311ba62944549897f12fa2e5c4628b590fa60d443f686c10d2608343898fa10d72294a7d6c2b71e520b7c03480ec9f5714f403485569f532bbc42e4fa78f8a19e42d44bb38be22eca7d2c5050ae530962f88c2517fd106e42a841b151105e60bc89e89f3b01b405f4f438e3227ba20dc849083620a2775c6190c2e20a20bcc179069a296c52c89d11e8628941088b4514ae17947754f4394b6274415b85b1069a0ef41bd83291f3a04244bb82df1b862944037818f136e3c4c51a85371f4a1fb44d189a710c220fc3088f431be53e967bc8fa10cb21bc437d8fa39d2a29527d0c6251f3f1c8c529410986520dec1de82b7115622cc45688c316b22dcc468835306a21fb43f783eb07d204dc13a850702120a6442a8a89106a21ec42488751266056c07685f500de150c66c84df0ab13e764e88a5706520dec6e98a51069a2a4c3ee89890df620fc6f94f9b94aa1c5c5294f998a7614f44144f97882a)) (q (ReplayFast.packedGroup 6 0x46a64bf91a797ba454a8d2c5a101ad468e27384c6a343096c156519f865a0b7a8cec11f0201466e129822e95a32b4417e519986360ad45c24b5d87862d728cbc32116bd2abe17c82fd067e06ea3ecc3910fb112ce213841f155d10165a08459096610128c9c613231e46347c69192a32b15dc2818574a31b2ca448f918ca3273d6c54481e3048e20aa7c6c1cb1f1a19aa8c8c09d0aea04c405c518f833246360c98ab0a317065415c82e0a31317a4670517f802645fa8c3c5ef0fdd4616399880ca30314fc8c04b6b83362dac3c58b2aa307106430b863ca30317a42ba517f889e11e28bec6130cd545ee1e38abaa2f317a43f751778a6e23628bac61d22e7187c41651718b9245be28d86b6a2db1cf42ff8812a2d704bc09887eea2d30a04156516790261d9440751658e2a458e14f83911c0945861f487d322bf2e5c468515d857623628adcc4312d1455e13b9156a2b305c40b382dca2af09ac1f44fe18c4a3f828aac2c10a7a23628a9c6130c7111f623e847909ee149a8a8c0411561453e20b8ab0a29b268c04f88bb061d452e1d082fca29317543ea51478f3a1e5a8a2c5390baa155a7a6c38d1e99450e1eb836ea2830e3416e885b84860fa210cc85b071a086289fc733104544f62cb8564a277222c0d051398a0619a241bc83711a144de11586be9b4b22ec6d25135851e0f8a899c22b07ae0dda898c39107860ad418a89a3134e44be45788bb107e0b7418481df225544b62ea85e91fa231aa895c39107d144a61df912783a60c22892c2b5062a0f04051830a9f6b065c7da4eff871e3bfa642c315076e3212891c1410165448620f882ca23f1fbc5b085f4a23b0f0c5af511b8d020d1288cc2df115e26546354ca1817632841864e47839a115472347298e52215288bc3d5061604ec3f7511589be1f42810c04301d50e5e1cb9020a2270f5404d830aa2231e9c678ccf10aed232e41988caa21f22fc4428cdea21b184c6e7510b8bba1f42280c50122130fdc257510791820c32882c6c10fb1440e30085c8a20333f44be50ff8e2a186c68f50fd866631d2088c3ef02220fa287dc4d909b6339287cc119022a33622f8c59b0b1911462f88450a1ef0e043e950f5870e3982879cc470fa543c611586b8a1df0f0c18450ed8a7e2a0a319cb970fa22da446c86330aa943ae198819b0c2a33525c0c7a5170225f2874c19b19a9439e0a8814b06e543961da830aa1c73c64444819e9ac3184c0e68ee1117222f45ee883b11de2bbc31c81e708fa19ac36082930a3e3582870c6170c32209a5b5c19b16d5437e14f81cd20fa19aa5b5c42516560b843c48b6aa1bb167486dc3430f89436614f81e2a1af07340f150d598b200e42334e779cee0b7a869c4551106221464850d1918a172c0708dfe99c714dc0378ce319bd433e06f80db0282057a866c03b07b5432e336809d1eb54326213841f1561431e67e898ea18b057c09f90c10b95430e28985cea18305140af4ccd833a333285fc6f50de600ba85ec1cd0c3a0c34050882ca1770d04438c08905f10f9e0e6809f08aa004c6488919123a20ec43888c103ce02f41f3830ea173116422d8a8aa16f0e9c1d4802ea16b251433650b3842242c63f090af8fba0e8c1d290ad89de00ba855c8d9122942a603c800ea14f03dc2e750a5880e11b2851c8d9117142861db8a0aa13f1e4c1b8837704aa0eca84ec37104aa0dda84dc2b50722372284cc3811e212d4e3a98b530f49425e138816f042942565e08375050e395a849c1b50cb1419630890650c7142466748bdd12cd40ee30a903b1ae5423e1ca815907e14236185907707822152845c7d30fa20e541c984db2061422649d88af210f18ec842c78b05b9420681d8638a0ff06d4737c6f50de60bdc17d8125005d2abe0ca8aae996f0e5c472c6e10fa5237630c82b911b10c0e36a86130e3232dc3f683030cd225146898b9712d21f4c1f2875486071c6465b87ed0fd6184c36a8e6f0a0641fc4b489671276344c5cb8b290c722fb43e883f511ba239422e856d0605237626f816711ba20a4214853d06070c0c430507f8e3232dc3f585031cde1fb483f813d0c261b543a9885511f6420431c8add132e1f4426d8524a103140c26c8524996f1c6430986d5134626844d2893b1a262e5c4b58b290c722fb465b87d10fa609240b384df023221444468a95033d39be38c86130daa42043f589a3134a24ec4b58e6f0c71420684087190c261b544b4896712ca24ec5cb8b59165218e43e887d30fda0924211811920fe420e4159078a1031c6430986d50ea61d5429184710c7224dc56e8b59132e1fb43e887d320fe41e408c8245105541fe38c86d504ee09b45f6907d92861d5283dc147015941e6281813d151141de1858277061911362a0844d0aed41d603282bb05bd41ce00c84a0a0e329b455cc61b157141be328865309e13af63ca8ebca0db10e41c1506b8bda2ffa834c69706ad374e1988dd2a0cf163c28b8c06a0cb10542af50638bda1faa830c5e9146d417e4b88b78a0bb14e42e0505b80aa023282cc0631665415e38f835098eb01bc63a8d6f95ee0b7a38fc169047a085a228c71f08a235ba82ac16d034133ae29b8cea97072e0c4c74d53831e354a829c0691059413e46389a3209d414636a8752a09f0d4434987eca09b229c4cd502d96e6220a634c32b18d1) (ReplayFast.packedGroup 6 0x1304118533d859e4cee166800ea5e3051c97853398d8a27b299bc1511bd94cd607b8374a667118c2c45331a66227ba967c683259d4cc64f5830313e54cbe1c09148a4570734915532d8c361a62995d09711362122800c989107e25f4554897f118a2e5c1c082bd112e43dc8118ee106a60d44271810d0d8a21248ab816f200140862e285bf026e4082994c73910154c9e0e1917ca20314dc15e9100a64b1b0428f877ca64714247745321813e26aa98fc0a5001d4c767dd89dea6371f4498ccc33184d4c5e12882aa809f013c07553158a6e14e44f285fb13cd4c4e54c8c3321ed4c4612f836ea61f212444d8214a61b4c244fa530b88aa307e3918c1ea6131c8c4f65307931643da982cb9721ed4c0e3919270a603115460f52ff857a277a653c315194d4bf686387d0a5f728145009293138d4be6500819b138d4bde4ef8381237d4bd650286d514014bce03792b6a5e3016c0804b1b901e2c6c40552ef8c26319a976ca250baa290a975c483090e13c2974c22706dd4b9e2e492e58a12139429852e3875e1722970c0a90b194b7e7d48d3ea5bb057c0b081210032036a96dc1250765086618a82b50a6e184c886878f10ba236496c845b08b222d45778915076e0efc1e08f7510b200d40508af5105a228c8be81950e2a086416e52d98a6e373c3c7845b08b223046b552d78c061cf440552d5851e1d123e4c9db143a1f244e052d38942128c27584469637053458d52d1882a1282967c01904114b36146803ca5971b2c36a8a390e6628ea964c1dd259104261698108a46f0c7c91b4ce3856a338a666c6cf19993b663c88ed88e87047401747418e8200ec3a152c98fce3eea1f3c31d07cd04263f38108a1d30cc48744ce38632338a4cfc40b133d3a263ca8e88a3e318548f84f8986523e227a6c3291e993afe28d8ebe9983186c66051ef8c5a47ba963c79914b505de12081769e6b189c79a4f93850a3e4a900c6492401466e0be919aa0f7016c83d4e7f865239fa962c43d0acd4b0e15e8970a58300240d78dd8a57f0e4469ec3151a7924164828a88a57b0b343cb52bb96d233928add15b0ea54ae661c85a8a56f0e1c73b52b5856a0c6c959c7a712fe22b46cf52b181124abe19e82faa55b0e1c3e952ab9bbe01545ea52a98786470a883d10712954a9e5cb8a94a54b0e4473b52a38a6e36ba950c5a50d154a7e0be81ba91970e843f1439b91960e6a94ec5a10ac54a6e11686b8a5330de4879529781120bf294ac09716a132e61db8cb8a5271b548dc426d87d60fc413682a0a5230e04492528f856a0c32946c3930fa54a2e30c81670c754a2630a86c319ad239639787ed04ee45f21c4c38911c94a1e20a8638a50b063c49cc7a3127225fa8d4d1a90f452246448830c9cd70ad4735528380160232940cd150fe549fe29b8cfca4fb350c3f64245848a0a8293dc3c70fdd49e63658615193a18ec93bc379031e0bda93ac6d9109149c61e1927096771c5c59d8ce8a4e71ecc2af52718fda268c3099206a4df1e6c3cb526d932a2a52935c6eb0fb949a63608ae8a4cf044c1f55265872233b24cfc437133d498e3f781390ae92c2e5858914a4c30e5492fc5df0fa949762ee84210aa9496e8988c26a4b303845e0525786420c3a425c2971095495636e829d0ea9494e29b8c3ea4a32a3433650cb866e1ea2215c633085523a622a90cb11d1493e3d88796a49b14943ae524b8e4249261e987eca48f473c1f55245906a24cc2fb524387261b74730524180de0b927d2c5071f492ece6108b59176548fe1e2872f0fd948f620a8c4097eb31ac5fa9144a4770e4c1f4523989f2141c3a9523787862b6a91ac4c50b9148ce3098c76a4631d1c35c4c758c361a6a604c33318ea01bc604522f881e119a916c40f08d948ae0b3819ea453091c1f452278d821d3c3f1837907d1489638a86c3183d488e3d18af90c7948860ab83eaa43f03fc1ba521d8d9618ea90dc38705bd48662ec87d0a42f14fc78b521580fa16b2633c6d518cd484e2ea87d09ad314dc6b4521195ba265c54b520f8c1a1632906c40b088d482e07f85cea413076c10252079a26330a902c967172e356a901c40b0885480620591b4a3ff236445c8adaa3fb14fc7819178a3f701743cb4fe385723f8a8fcc0df01ba015405951f78112158a8fac4a3214a129262ec19b18ba25da8f9c3a11c4147c636186989fab2a047ea4fed941636a45014975876e0af44ba8fed06a147be11686bca3cf0bec17b812523cd47b616382f723d70e741cf802ea3d30b2431482fb05ee196432d812509de479e131802ea3cb08ac1b7828f0d71478e1369038a3c31f443ea86db07162122865cb2d1842409c2b985790e5a1e242a085432195409e5968c21204d477e19f83410035477607b8126a3b716a48ecc01b093d475e314865c9edb16542af45458a8a3db2438c2c710e147563f087dd074a2f6a593cb27153d474e2b3865505f9421649d88af210a18f28e8c6df195d473e3f68b6122d609bc54451cd927a28228e5c02712b61b8a8e4c6352109471e3d28af919294716041808b0205430e86185caa21b0ad488651c3856a0c5418451c1824a02328dfc9c513de3c444ef51bd997a27ea8ddc7bf040146e618b909aa36f2a9473e51b589de110a8d9cc4b192946c604385aca35f17a43f551ad89d213228d5c5a10119)))) (q (q (q (ReplayFast.packedGroup 6 0x18f475489ed03362752a20d44121860d7c3f193c7076a1054a38947b0bca144c8f7947fa8ea363ca3e547ba78e5104861835f28e203dc00685c9096a130c28a850908861a0c01784150fc60ed440e878304b251d4a3e947b28fa3b94773897f12fa2f2c5ee8b5928fe3dbc535547f8fda3cb4754824713d951ee8f6831328f61eaaa3eca6914c229d47b78c011d5151ee4be947996b251de7b78a52a8eb29dc53c87a31fd72be47554fc19e5e3fac79692231f8151c686180f7007200342ff8a9b096a14442218493092e1a0c6bd802f02be158c69c91f91fe206ac8f65441a8e25104a265473907229a2a35d46b13e951c61d7946f953651327f5c7ed134624ec5e5863d1fd5519ea338a78a8db488c532546b94ee2774532819b244551a6155881d0f05519e53b89dd14ca3acc87489f4a8cb19eca295463839a20e29dcc33f2771518651b8e7d1429517e19f82f6983f3a345398a6714be28eca2a8c1ea8bb298c4ed89f307cb0ad41f2545b86062942a2cc9a31a2632cc3378a1708aa28e2a2bca731072299aa2ac45514313cbe3098f2ea8a707640c65451976e296aa27c18d0cfa07629e3d3c7289b00ec01c83e2a897300431c544990421f72a23c79f0f2d511617b82fd067a023aa1aca371476325451c53c7859a17fca2294350f322bf42ff9445286a1e64166800921860dac1af80f70b921e5c25a85150302480c4058685278d5116a2184b52749510e2e6835f0fc550d616694350c52194ca2190c3087a10fc1b5835f01ee1a3c0c6802f03da0992a21d4352883194c31485ff059a00eca20867d03b206341b585caa883003422084e70b9150fe5388a75147e28748db8a6aa87b1fec3cb543b865a50e615a8aaca86f0ad487f5435a86a0d7c86154358bfe208c344868725c617fc16690c308720dac07b85c9005e14540d2880b04ca1e440f6818ca8673a349535431917225fc3d189bf1cd628f2a16d42d13e150be5388a6b14c60cb48e3542d93de27b48d989eaa85703dc0928374a85317f401e542781fa00f2a12c02f097a3b02a11c2c70d721bb472d9335a3d64cd2a10c14700b602caa0fc615210123c622a853708ee23c4441541d83360ca40f24b49969245f21e5c3c907962a22a0dc6c50e2a186c334869b2833253c4a254178b1e163428b922ea82b072ca09c7270cd54b7e30d92dea2970b1c8a55411a18637542e7540fa7a60bf282cd0590acd50363f087dd0de22e7408f81252817430c2e78dd50acd50263c1877d04fa094433b82aaa80f00dc01c8744a80b19dc9b954038f2a0beaa00c0ab0b214ffe0d48b1ca47b25ac4778753247a11da9fec59723ed3c6e0728f1a9e9f0cdc7a753fb902e4eda9fcc0a700c142466b986c321214fde1c392ad209b41341a953f5870e3922999c59326654fce0ca88269caf062c72b53f180de39da9f7c2810f054fb628d815116253e760ac8f9ca7d71e143be825d05554fa6445884ca7cf13149a853e5853e38129f1c823101d4f867c78352a7bf0824103825905592f5e19d80130f562f5c05d4b478676004c5a353dd836e479c32e53db9dba16429ecc73727af0a9c3c053d5830a05fc10253d385964f46164800ea79f14dc6e753cd8d761adc0c5822e8e531cac3944f478e463d1a678c53719e21e8a9e5c08505f14f262ea85c4a78f00ec01c802f0206130c9e282af0e1209929e2c7770ed60992856cddf1eda049485653c38b96172407b9151897a00ba7f5ca7d14c1198e1e186630c3a4542123c39111a626544d1912b07d62a546358247239e044c7f553c19176218430e8d6aa54330e49508c3a97c70fa45f182dca77f1e6c2ca85889cb30e8c72c53bd8b3e19fc6de515187220c5415a87ed134626844d388af11762e5c41f8309061631ac54a914105be456408b84e322a14eee0d4865a90731c8c41c8cb2a773069c17b53b78fc2303c3ee51bda37a27329dac66311b14ece51d936b876e4daa9d8c6c121e54ebe114803ca75b182440953ab86ea052408153a980760f8a7c0c9e5056a3e029d3c74510254e9656187e2a7471f843ee83a517394e8638b8c3ca73f12a455d539d902e47529cdc2f7273334e417e53978e2a28ea58ac615193a1b2c58a539588aa373a914c24d2451216e124885a838b0c7415f81c521dd4e4e110836ea7232d6c54c538f901a203c144938d8a3600f29c5c31305f63b929c4c735270f1cdc01e538580fa4a7229ec53b0a7a2a329c1c19d1652093416e53818dd61aea78ac2b71e29487630a921ca6ff097c0df537d865641d29bdc629001d4de613082fca6ef180401e537589de159a9b9c1b52126196c27791e6a6e30f0c53945858b0a3ae29b7cb2d155232943c5830ca6db0f0c185536b864240043d253698f2a1e4457e93678c4e003a9b2ca7d076e40029b1ca9f0d714d862c485910b3602b29afc02f097217229aec5150b914d6e2c6935980aa02b272fc3d706de0a244094beb82a2397a44ccbeb16990f9618b81cd0c26066c31e893712822aa444c88b50612078c1f282dca6af184c91153558fe64d4e68a917ca5031c649408beca6a31af435b8289045d4d1e35b93470d754d3e3c888050d6d4d361db934b864235aa9a4c7331d821aec40693478c5a4d16143822e964f2c9c3ee534384c200ba6cac4551cfa36542bc53418a221034263533f801a) (ReplayFast.packedGroup 6 0x53c490e550b998a003aa3fca031402281c8e38a04a8870cf417c5441891e13ac2974def87c250440a495010b92139c2048dee9ceb1ddc34181bd075a09921f0c3e1075e5104a2187dd100239d4a6083e2a8d72994536861528d5510673a83b5082a542ca20947f25c551061f08e7528820ebca6094df0cfe1a042228449007a102c01685cf0b92146c1b48db105561e0aa20d50b076a1054a2092e2aa1b1e8c57ccaf91d51542e1d794c129f154260e68ab89ceb0f841d78d8f076a0a3c1eb82810b9e172407f835f06d2003c3f18e74aa0f1e944be8b590fde296a73ac40b29be105473a947f8bca53d273ac5e50f0636c4a3f43e19cea0ebca6083e1075e53e654d803ca79f11549e74e75875e172473a94f907b954168ce87e2a9f320043ee4e75875e363c2e494f91ce9540602b94ba9ceb0ebc2e785c907ba00dc73a84930bca0ed440085fb100e53ec3429500aa07229c3c75501aa0228245358a2f14e2276c51f82bd21ff14dc87f55019e5e10547468cc52a02102c00755018f2e1f14159831329fe28dc96c8a26a9ff18e48408add292253f64cb90f6a9f71054a45cf2f14ae1e8c4bf8bdd291553e6140828f29be1e0ca7bc80107b953d67978a5b0fde268c49d948b99263a34a454c9394c629ac6498a70a9e73a343e94eb38b1e183a755ca791d663aaca78ca8521ed53ae1818a6ea9cf2f9ca6a4eab9d5629e273ac4450892002c73a54df891e13ac224548989d61e0a9e3c02b005a0ec2745c481080e11126c7d3c7266e00f4745948929be363aa44c6290ca653326c7ce8b278e363c99b803d07ae50441af87e31baa17242f280f7059a0a04143828f076a1054a4494e724233cbca7586812422298c53c8a6b14e21fbc361944aa4233a3490887ef1346268449d8b970c7253be3e994ed872227aa908ca6513ea29cc9088eaaa9d75174a7487ef29b6268c49d9480a9d329944fa89dd1d6646e2a73c00d295253749dc868b087200bc0d58264a9bb19fc3c184eb088552a63dd87ad1d255226745941106be1f8c9e38dd50b92179499b803d07ae0ed420a947ea87f0e447304e8ba78e363c99b803d050e0a3c5f283b529ba18a4329843d087e1ae40c694891baa0acc16494110b923a2c070811f0bca1f8ca1f86730cf6168c2ca94a929cb28745358a3f14e236544e054a9a5ee391ca5494e3940627546e68f10a9531c5436293f722c6271a723c9d7143226f47238a3aa87f2f9401e82870c52063414782c905661ae4a1f83dc9b2b027c6ca543f85020a3c1da88010bf614bc3c1943f2952281453789ef0f463e2c60654bf903e1f12a44c009297e5042a36cf2f28da1fbca4489a2a3673a348d98a62a9c31f4c500838713d55376a6e94df8c5a5342a6ec0371b1e00340049411020252ec0158defa962110a6c7d3c7001a37bc6c786290ca62c04a66803d01fa05442e68dd5097a08b422086b90cea1d1aa66c2cd0516532e113818c9f830f6401e4d8f9bde4f1c00683b5082a0ebc22291ef0b92054401e83d71b1e1a1433f8fc10bca3cbca6594db0fde268c49d86391d1a46ce53586c314e1363e0a8803d07ae3f046c7500ba01629da7e0c7e306be173a6c7d1ef0bca0ed4a628fc10d06363c805ca6514da46cc5394fc1876a47bca6285e5059a3f040c785cf06be3fac3f789a317963b9c3d2831305ed3fae53c8feb201552d679794db0c7a533449b94b514d5536e4e98a5d29b33dbca6bcd151b51533631e893716b20c0c7b78a66a997277453c8a6d14e63aac0e68937165a2ae2a61ca29144e28ac4e5871724e1402e86589dc9bdf00340048def0c8a111c1d7802b201617226f7d3c72986125c24984152996194c33e86790cea53346ea94d1007a0544a688deea9ab3ddc3f654d3940e27e487e89aca9a30a3c14386b8a99b0ed474585c90bca05449f6803d17ca1adc143818d05660b242e780e1023e046c3f194cd299e1fbc4d18bcb1dce27649648a06a99f277453b89f5066227745568a76a99b05441da85fb068e47e4a4c92f7293650c4a4888c51819532e0068447075e00ac74554c987023922a63c9dd14f229945058a6d14e60a7c38a83811a895316a3e8a769f833cbc2f28fc10c7a24dc56e8b59130a1fbc4ee90cb14ed3f067e08a64a9870034220802b09ce3a2e74594c182a205242e64e8b80123a2aa5fd4bb0ac552f6a5b8fbb141628041818a04a977047408054b99f7627faa5bcfbb141152d65ac8f6ea967069c0c64cb5948232d450f54b18926158aa56ca63295a29c2a57c2b7181952b664a8a6aa95352a4a55c7a314ad52a64bf8985118a2bbca538c0d13ee27ec73e8a02a94f27944f68e7d13c14f1e9e394a5807600e41ed54a381b603740908092a943186c335549f8a6e28d2a4eca2b0a6e28eaa4dca570f4625fc5b488d91c162bcc2ac549994ea29c453589db0e2a525e30d8948a92b07344e85493945627bc5d389bca92327ec29b89f8a91f124c2408588a91b08cca29548b8c722942a37c5ff0b9951062f2947ea78f00ec16693c721860daca2086290ca619dca295441a78e0034a20867f0886139ca375485a176521ca428f2f291324ec689863d28f5521e50f89dd14da29e45328a411386115475481cd013e0c8c9b78936a90b268c3f754839276344ca3d94819e5e51c2a3dca5d146e285422a8cc0a8e3)) (q (ReplayFast.packedGroup 6 0x3324ad886832b861054ada55c3941229d44ed8325076e3f92ae0c5c9200256fe01c8dd4ab7b18bc0c5803d030e1cec40695bb8eee0a42adcca0114c227ac15b83810f4656de7c58356ab6b294c52895b38d963aa456e898529fa1e8c50355b19fb2110c346802b09d6173c54d91030b92040401e873b054e1e0cad7c7f9198956b65318a1d14ea28fc22a83211bb95586ab087d518e23732ad5c8bb17963b9c7708a06ab53565c9df55a79e5e26544cb893b12a6569631c8a5d1d5e297aac8c2c72b21568e339867f08855686143828104c9524ea498a3aa71b102c20486bd29a22a041b585d102a24e32acfc3d71599567611286bcab37147401e4d5794ca29cc6ab8a78ab3319dc3418442ab2f17e401e55959dca3b9c4be8b590fda4c247b79439a8722752a67c9f5056a533aac9d07b0b15564616681bcab1f1e5431695629a93352473e558d947e27cc73589c09cdb17fc39e8e6cab170dd4ac4c0ff001d561e39986b8ab0b17ec6bd5551858e5542ac1d4d1044a1ae435e84c30e8d55feabf8a74ab0320843f0553f94ee29a44ec953f14dd55fe53489d914de27c48b2c6c522c955f63cf9564aaf74bdc4f9557981ae07fc06c5577864a2ab2abaca2f0a6e28faa53d4a713dd55ce5358a1d147e39f45385571851e202a7d7cfaf142555be0c6800ea9370d4c70dc8c528612dee5bd8ce4816700240c680b305660b2406b949b293a527c70d556da5f2488a9abcfbb1402281c97c9356aad71cf401e55699af2003aab3ca0913e6557e1bd955eaacb35e474e800eaac701840074fe5941229d47f289daaac3225c5004cbd91762f2c3d28a07197a27629f7c28f27dd557e5048a711e22276aaa7c7a312fe2e5caa4c7d514b13f5615e8cd29b1f28bc51f925314e90f866c783e11faa552432294d12a9e10dc99b955daab2555eaa0800eaa9f0f84aa4864529a23f546c7955702a25504aa78431001d553eaab81511faa0f84aa4864529a254acaa7555b86ce305aaa8d1eb05f95526aa893371faa555caa4954107c2363caad842f001d556e7ec93ed2a995526aab9551266e3f541f08d8f00760a3c1eb94d12a9255343c88fd9092612049c2856326b22cd4307555995c2003aaabcd8f07c23f54aaacae12aa748d400755519faa0f846c783af2982482c2e495492a9f4e34aa6c6bb06d6173aaa4c28f1502003a7eac3e11faa1914a688d8f2a923afcaa5c151007955261f08fd50c8a5344aa3cded2a8b351c01e520daa5655142204fd5a66e3f541ed50018b92172c7ec950129613f566c783e1241a4cdc20a828f29a2550c5408fd50c221e4425e800f0926120424785632a0201542e58b3520020f726b7c7a5056e35baa75ca6114ee53ac53a5523864e26e2800c083270a0a04143828f076a20043ee87832a46063c0de8685200229844f8863d17ba50c2800c32124461e8c5008a632002297a906c3af2982550c01e85c91d7e146c906802d268d55160169350aa870a3c76f9346aa7f542483ecd151edd304614f87150d8a41f21f0cd8f07c2194c60895432a7e52141f1554380760a1c1408dd52416173c007835f01ee10d4a905541807a144c905553fa90a0f5c566953d95c253dc2e453f5940e29a453a8a6f27ea27c2a9dca772a261e92a9cca6d143e29cc8db8a409a770b2c69d4ff9942e275451c8ff9137554de4d18d132a4d54d65358da913b54fde15b93f6aa6716442c4859d20f53d1e29b8f46aa630bfca8085ceaa5f03241004fed9fda271aa96c5350a3954ae2738409088154a64bf897d172e2d643f68a0b14da29cc9fa89f4aa4f2954529950913a1304660883dcaa4b281c4f882b706a5548e0418081075a5486132802e9ff311547fc551f94ee29a450d8a3d1ede115468a8cc09bdf29b43628a7298230f843228d8f182210dca088def100e1e5c02f800e982352141f086530c8a363c1da8def0bca20042ff85fb100e1f746ea8c110ce619ec33c87970b9e0acc02f80e12a023ab408f82d105fe0c4c1a094e52a3652444fd89f7138e0f9c4d6551d9452288450689b11b2a28aaa8dc38106a6231c45d951795b22742608cdef100e0f843228809290a17fc2fd94411baa20043ee85e51b1e1e5c2e7805f01c25404756811f05a219143cb82b30ca60ed41ed8281001e1e0c21882ff14ae1a3c189833d0f5653944bf897d118a308460894f9a92227ec66f89aca90b00e46ea94c09a0f0adc683546d8c363c0c7b752118c36334a866cfbb141537be2e585c9029243346ea43e187c237bc6c7941101fe53dc2e485e506be1f8c1b480f706d64cdc1da841529f20f8c89a803b0502003c2178433081600bc132951728da521434581b1242152160c78681290a06f2a8cc7230fe951b60c785e528da5312a8bd44124de545640e87830d0d53e61eb94f8a9ef10240074def87c24cdc6f794110fba54042b184931fb253dc2e452f9a5f2277a985ca3d0d964c2aa89c31b13e937be6f783dcaa23020c007550b9baa1722a78d4410f061ee440e4def87c2363ca0881491bde17942ff8809100217ec4039441007a0524a80841505021e0ca85800b085e102c080811f0d0e158c3cb85a30f7e0b44a7282ff1d1b063ca788e8d2a1f285452e8a371b2a26e2746ce8d1e5e18e449b8add165a265ca7990f71b9a27ec73e89f6a9e33a345338a0514be) (ReplayFast.packedGroup 6 0x74cb12c0a12171586e316957ca643586c0f683cb07c21a1c2498497090258943f184390ac61f748008379216e018ca80812510420eac86185fb0ffa096c12a94f125fe4c8450389f1001e0c549c283b705be22b4a185321801e4e1401e832105221eac0e1897f12fa22b4554832105be0c3499089e4ac4b111c1d7802b0b92173cadd92f10bca583c07085ff0bf600f439f86bb0fc608341bc815f01ae295c3d1897d184225fc46294f9069f0af41db834eac470d2c4bd561b83da57541e586870926577c22383af0056173ca24961b0201588667189beac3f289c8e38a28ac3756bc3ee561782024ebc28d85ccabeb289cafa8a2e9d67355c25e94f10d72087caf94d578d6e0a2435e41ed879610540f685e51d6653ac3d1897f12fa585c5ee8b591aae586638c8ea51409585e4bf897d17ba2d643f58d5794ca184c6ab560f888e0ebc015802d0b9e3fd49788ead00124d443c8858f1d42183cafec6bb007608ba8cfd60700793ace20a83cb2bfa3acc343849303da12042478e6d07c2583cb0b84390c02467ab0bc601140e29845678a7514de1cfc30986d529e218e42b1800f15ba020c4cb92ad13e1584639f8edea33f58442b180632c2e00bc62283e117ba22b401e873f0546087cb03829103d2099497f83792c325874b0d919f13e558768cf89eaac371b548325619a33e27bab0bc0812c2b00f439f9613a9e2003ab08c5630106022c017803d0e7e57aab07c601088e0ebc015802d0b9e3ab401e80090e7e4d4435d879110464e3ab06ca3f145e27cc5d389c083db0f2cafe81ed0d0e4b8c21c84931d45582e0d2818ca34b057c8d25609806e1d1c9ab4ea38b92130c2b190011d4657b2b03c73f043e1ae2a7ec03d25eb03ec00741edabfa172c2e48eb307961a1c24992e308720f842b195ed0e86015c38986b30d5e003c0d293e30f2606340e181ed04ca0de497a8a0714c229d4537917d0daa2bbca7e52f586424bd45a48a62a5eb398497a8b4926d6297ab02c6392c072a14956560194064ab44f654e1a3661e8c4bf8bdd172e52b431c94e0abff204cadb85c8abfb0f2ca7d55fb83620bdaafcc315285957de17c81f705f957d61818a2aabcf0c0c52a55c1abbe5702adbc5151ba93ace1e586889a975704a0885630c0254021e5cd4b0796332475995990d06139cae485cf1fea1f8c2f280e106f24e2435d820d2b6e27fc1de8ea51efe0d52adbca0b14ee1e8c15e95b69d67352c346848109260f2c664926b0fc61d947598439279b42dca5c4eb3888e0ebc015802d0b92173c7fa86b7279a3ab402d879100763acaaf1c38706ad573e2c7957d80aa003aa78c62d275e1ae273ac62d04461af21e5ce751a960f2cacc8683005600b427384452b92173cadd8ff51d5a00249c486bb045e158c01d82a729e14d5e07880fb2bdd0f2e73a8d4b0d1a120424b849307964d5c3898ff5075e1abc2b18d392b9e17942fe957d2bed573e2e5811d00ae4bc409f858b01ba1e7cab2808ca6af0f2c6a5868d091e124c73a95cf08724d5c2b155cf806e111c01694688797352c9c48d4b0d1a39d4240849307c20f2c21c85632b76130cafa862d0d6a578c01e81d7005e0a9414843cbab86105422383af005617242e786b71d5a17940708da125e218443c8862d007e163caf383cb25fe309c4d189a110c2573ca4855f79f76281c50595f19dca2f7a9abc4152be24d5aafac6b9275e57cc10f803cabe7578401755f18116020caf7d5eb005d56ee2e495dd0b9d4c5e97c8b4c9ceb56ec341848f0926352c3998e750f221adc35c84bd075e158caf687f90f0609f498b55ed8b961d0c02b95eb9ef6003a73ad5bb09260f846a58733101a39d43ca8e9b0d720ebc0c495b98ac655b602c800e9ceb0f846a591670c021ccc40695bb0d06124cae184812b0a125c3cb86110c5a578c86095eb068e47e4ab684390ac600bca808e750d6a173aab6c415075e1aec2e7820d01c2295c74787a712fe231497f95b92b6255b2af5d5e72bd354442b155e7888e0ebc01693c70b9e06ecaf2d50105f9578e01584470ac65786040800eab77352c3998fd908861114ae4868d0d6e1aec2e791030bf61e5410680e12a02158c2d693c72886295c3d1897f118a56eaae5ca3f18e62872addd2ff13fe56c61db8358a5ff0ad497f54c5a98a309c4d18bcb0f4607344ec54c594ae1e8c4c28aef1966294a6a5d4c52baa572c24995df088e00b41d785cf00563ab4004823519f6017cad8868307c2075ca23814b0bf200f43ee87652b750f2e5328a0b14ee277451882bd039a0c943d4897f130a25f45ee88d915de2aa431e853b1a9645f41848193105214141e555dfa822158caeec14b2a01572eaea95b11fb2110c22285cf00563ab402b8563198a15fc3cf4feb9fd629daa62d5cb2b625312aedc60f0076146ca3454c58bca1054a629474abaf1e8c4be8b592b8b1fbc3f587232b895316a6287a312fe25f45ee8b591ec2575c3f755d99d52294aaebc3cd2bad448e06f89832246036a7b0ca091ec229aaaebca011d52280aaeac5c92b820ebaae9c1d7046a0a42ae8ca0114064be430a863cab9f23141c08dfeab9b0ef450055cbab621054ae4868328ea51dca6255c99fb21722a3bca7d130a25f45778b591fda0ef4a3b55c7877a2822ae2c3bd1405531650383cd298956d60cd89f2ab63))) (q (q (ReplayFast.packedGroup 6 0x596e7248a54acb31b143aa50299d4a40a45015657941629cc9b58a78acab281408489eeaca7280c08489ecaca3016c0075339a67227baabccb551fd954e650189f72af22812a90d53914ed3e467c88a30a9cf58643f553878f4648364c28aef2a4d40a66708a048ecf1d9c0f6864522e202cc9c394e68ecf07b4322920d22e210fc05994e70ca6510433b803703b23fd433a881d2c8a1c4c3b386b32a42172c2f285fd2051548607d9521001e0eb4164818ca70f51049c3881d2c89593e07a85caac8b502435c5029ac8a59344d189171a262f2c3d18a1b205228f2b22ca7713ba1e8c19b964512f9593654c89fea41b07b4a7386750c8a54ac90686b70d7a1cd47fa93aeaa434d5c07886b32a41539e05994e6ac97021c2b154e7a9ce295a8b8c4c322e13f5e15e83251fad59269d78ed0ac8f4ebc0c6516f898645baa73ca5b1a06539ab04d6092a0159165ef8a41143e11548135643870a3f1ab0bd52b0882483435b86bd1aae00ac004961700721d1ab1fc11f1b4155be505936b14e5526e5ef8a5a9da31ae4966956e9c375354681c3bd13fd02ce0f6864501661f743f18cc91c36340ca69811f1b421e5c3ce87f90b92139c85b92ff01c20de4a4d8a570f4625fc4628ed31da227dc4fd91b7140955e673e89faa937124c24b843d0cfa526aa69c5cb0b9e17fc6ea549b86f246fc97f80e1023e5404a10815f2935386e0f680b30fc60de43ee8cc90ca619142d88a9d29a618042fd87f90ffa1e5ca7886b70d720acc273820d119a095485b802f1f26003c0838125024600fc02e8e1b08821a3c2a59579016a295c19087ab2c7e01d459989e8ac7f25fc462886310e627fc1ab962d86a2585609a80ec9c37124c24b843d0cfa035c8df962d076e386c1a854d3953a1a440f680b30fc60de43ee8cc90c8a18c42e585c901c2047c27392f1005e42dc11c960704aa00f49b1813f01f61fdc007879702ca0acca69868f03ba295c19087ab13fe25fc45688c5064227a416e81a11112226c10b55ab9832284aabcc01d06920802a69c0e10926125c21e867d291e38ec8df949b81ae534c1db949aaa5f3c444ec550b940e27647888a6e869f25fc462834f13fd467e5128a3513d22e9c4db421786ae0d4c1398216a20703c401740b3816608dc52b9069ac662962759c9e9070e27fa681c6010072542a11bc6010072440c2e584e71baa1ccc9ab40d5807a03d4b03802e816707b4059843d0ca619141f0823701aa41a43c9879d1a9a1a3c54e88232c2a00f439f96071d661ae44088f930ac623342e385ad1a0654bc030506981aa08dc1f0882302ab203c406873f159d03560598237153a51040f686530c8a1ccc35c80d502aa172c3fc940882ab1ccca789639233e3b1a06ac23703da191439986b9041a02cc54e94f1087a19dc00f83e10f2e385c159800f00b20b2c02e8563068e16b4ae180d502aa41a450389d913e20c740e683b7190a56ac46950699dce25fc46289ff07020edc1a8423783da02cc21e865307c25044a808563046e55e43c9879d0d1e16b495783ad05fa41a2abcc6450f2e57fc02f85fb001e0b24834ca570f46261457794a72ae60c549b2423783da02cc21e8677003e5044a8085630ca619141f082370bf617fc2d6944120d21e4c3fc880328421e0cabc963eac8326145778ca4ac7f3b1c152803caaf3047c08d82fd27a30d1c06a50698cee007ca8087971b42017c08d942101aa4f441a34237887a19dc00f94112a02158c07086530c8a1724aff8dd52c6a1e4c3ce803b284207642d695791d8e04040af800901aa08dc18993c506f258f43d5906912fe282446282bd1da158f65038a691436276451e82bd0c3611541db8ca506a6229c4a550698f4639844bf898512fa23145778aa920d21e243c691bd1da227dc4e3963b88aa32928dec9fb076e46f2834c9ff118a0af4769906911b158de5108c73141958c6a508a6aa5232ae452940b383da19140598a9d252258c433e9636ac7303d40075637ab8658cc50389d9213229bab19c32126cb29549b289fe9a9b35342e45631aa5658be6ab803ca523191433a873329e24832059c3e103da4a4405955799baa00ec01480f504660634a7b40b3882a58bc52b87a312fe2e5c3298645104658d42e485cf2b7617fcabc87931b42017c406802b02364b343a28441001e0a2424984970cfa0b24a4c957b01662a52abcd62f14ae1e8c4c28aef0ca658c4abc8493092e19f4b199498ac6b3754adb85ff102158ce2e485cf2b761794070942105fa0d1c06d8c0caaf3295c3d1898515de54ac22085a72ae61a3c2e485cf2b7600ac2f290c101c24bc417e9579181958c69e384410cfa549a948d62f03da194c32286750cee54ac22085a7003e17242e795bb005613ac2f285ff01c200f46d092f10e761e5c3fc878305264f1c0af82fd01ae570c6068a0725222762606d2ff0f4625fc4be88c5184253e44f483b7181958be2fd879d0b92523ca95562da9a6277ab15c8bb118d58a69f4819eabdb242408b8c3ea6430a7c4e943cb857a23620f6c1ed07961f7441081ed26423fd41d78fd90926158c03187dd0072375425e87e306f2125c85b904902521804ac285cb2bda04fc0a380fb1fe21c4c35787f7001e27a406e879702ca0c4c1598b33140e298451e861305be22c44558aef155219ac3348ca72c4f) (ReplayFast.packedGroup 6 0x89c0ea82a706de0bcc100422f81660b1c1f0822f0882124c22286450ece169c3d987968ecf1d9c2e4566385fa034417b548b94ea29e451f8a6b143a1e8c30d96629fd700ec0ec444181660f84117920b119610542208447088a00ac7f5867f0d0a003c8f7948b06f2537e79791b314a218e456e8bdd132e259ca7989db14e23d94535548b858e0dbc0be966ca8d32e5ca794feb888202cc46594df088a0f84117920b058e1054a458683001e47bcb5994690b923fd42f285f9007a089c1b783791fd6576c5299673197732ec754567394ea276c3919672abb729844e98f2d2ce551a69058447001e00b48f788cb28d2576c2e44ec5807a5114762827f0f0551a601c80370e9251a2b59c44107c202cc11784152416522c00791ef1e5e537c54d82370b925ad40c796b30f2256f2b5aca512446295ab59c03d0e760b1ca22827f0f065ac63fc8796a917110405988cb07c208bc9058415001e47bca4556af91ca2aeab56c9cd260628e2b55c9cb260628a2a3ec3c328f9110605983e1045e482c16386450ca6110433d86792036007c01587970b923fd43cd87b5218247e46ec56a9858e326ab53ca7914e627745368def29971c549f25445a99600f2220c0b307c208bc163944508825a8452d8a572d4b1e8c4be96a396b2321c52956a1a416585aa8fc3c32a3d59ce19b8bde888308dc33a844109d6194c32280b324161e5c2e488030bfe1fe40078783281200f413f818caca71ccca1254bd8d6e355c3a3544581660f84117920b119652f43478653058e1104015944506f2585c52b87a312fe2e5c529965b14b1585e8f7800eac1339244ca8d13157152f632982c7087647acaa8836f17821d0c5b2c221001d08be16384e7075e47ac329836f1782554407f8743044253da059c41501662d94b04822f0fba1f8c40d8379297a378c2218685237e3eecb07ca0107ca271aa5ec0b3045e1f743dc87e3216e139ca5a822f2c1202cc3f183790fba206c2228685297957f6ae694daa97b29544ff8ea39e222742615cfbb2ca6595450089c713be1c5c848422f816630acb048b651d4619fcad18fd9005600b4a5a85950f6617242e78ff51d5a183c0048cc500761cd41174e9f80763a7a681cd032ccd3a8e0598c2b2c122d947518fd9088600ac01694bc983f296c52c945b183d52f6a5a85950f6617242e78ff51d423ab430780092bfa3312117c22f0d7552d6add85629d4702cc3428b652c123a8ca5e4fed94c629c44ed8f618e3249c2751c4931856158c75196909a073d844d1893b1a263fb45298ea91a053a8e61584390166124c2b1808b005e020c240960916ca3a8ca5a879b1d3a573aa5ac00f1d423dea745d67714f130aeb048b650166111433f8685297a02ccb0484450d0a19fc249844700563a2c1d78b6518561e442e485cf2c1e33147564c2b882a0ebc6154d03879a536a615c02d00564f1c615818f037605f435e94c71a0652d2b04cb6501661914339867b0cf2007cb399617281a1f8c21f8db10f721eec1bc90b70566158cb48812500b245c401790c5001e0234b0480dd1ef6172c04b91bf2d361c4c2f296a1138e073469983c31a2e470ab50ca9913465a7e45d8ca6ac2f59cc05986790cf619cc3228b652c2e1f8c1bc969b13fe3e6ca9b8a98ad3b515451d569b941629cc78889dcad3304244f789c51356073438c8323079a346454c5697a26230f2b4accc313895a4e7b08a78ad2356eca088dd52d1f00e4a80568d863a346ab45cdc713895a1678889d4acf7355c8b88d28acef282c539909913b930aeb3595bb05f92d965b280b3102a1f725b2c3e1016659dcb398b651855581697d89de98571e647ec84432b9200ac2e786010bfe56ec756803d0ac6331439f87b910192d96b3983e1016659dcb459685082a1a145b2967b14112d9605983e12cee59cc34284932d165a1420a856300c62d9450089c725f228144ef8bbd07220ca46154b65ac0a297c4eb8b6513dd5816abd96870c261b54b02568b8f3220648b39689901a18042ff8b7cad0b5a147ec84430d1600ac9e3833f2cd656ec17c5687a132274ab42c4930f3257042b196839d3a54426caca13146a26dc6ca8a52acff27dcb3f8a049c8f391c4f756818e7e00f2b3fc9fb135a3654501567d915659e65548dc6acef02ccb398447088a0ebc33f868513fe59dcb3c8a54acf7298c4ed89f316cb184c0cd8b6512ed59e652c8a5113a239fc4f45677a78e00acb35802d193656ec17e8181155d59d60f68a58ace727fc05986730cf62954b38ca592cdf42644e8566d85fa0bdc1a0808eacd7173c7fa8da0acd3371c4e5498b9316225a62dcc5b112d371e0e68dc6a79b1e74ac28e170a32119a0f6ceb30fa902ce52b80b303da59a23b3c57f0f2d07b60f680b30ece1f749e68677104159763898a98a79b1f743f1965d0c8a1a3c74d84e72799597633a88208ecf02cc0f687672cba19dc52d8fd79fae3cca7b0d5351a2a3d82abccfbb2af23b9a7ebd47714b53d8e773898515de3fb47eb8f630f45590619284552c813cce5038a6913b21c8c7998da89faf280c7eb89d4ac8359043d4566994b61e8c4be8b592ccf294cb32c7232c99598e3918b5518313d1eb3087a314d2286c5168f47147959864be8b592cbf3e7c3f5565d8ece02ccb2b8981a9563e6c4c05657acae29da814cbe72051)) (q (ReplayFast.packedGroup 6 0x3b462e3961706e13a16a5e85c706e208bc3c996b2996b302427385c7045e30242e3961706ee32d4112814f001e00bc695c12500c132d660485c706ee08acaab4c098b9e0d9435e422f859a08ba5d8c14f00c1241630082cf01fe44ccaa04767846e02cc1f085c90b964f0c26182250ece089407e8ae1160a097c7428ed08ecf4cf41b7423798121d2c11b96bb0ece3cbc05981fb07c210547f585e5167a173c7fa930b0f9a34ac3419599099e1f8c85783650eca1ddcacb803d09e617e465a951f1e5e1e8c4bf898512fa2f745778b59176251ec911863904961fac13d87230dca0f1c4824cb594ee544c65a559783aa0a4265ac7a512fa30844c28aef143e17943078a41196a13cc6fb948b9be62bd2695d30b1fd608dc3b381fb0fc6179420a837928d6522c4f88a6913b234ac530548b9dce25fc5ee8f2f2be2576c984863d033650be39189d4a61702cc7f58b3d1fea302411b96bb059a1d9c1f08415285e1a0cacb836f044e00f42fc94752916569c5348a1b26162982ad3c7a312fe26145ee8aef2bb251eaacbcc09285e566401681fb01663fac59e96bf0b9d524e3658a52a8e71c4c696546794ca29b465d8a78a85f08dc3b381fb1fd6179479794672cc252aa7f5cc09046e02ccb5d82cd0ece3cbc0fd83e1082a57249e6868304420dbc1bc83a31fd6519a988cee712fe2f7479795db28e2512c31e4feba9b6517465d94dc9b273e6c6c94c098ece08dca2494fa891f3e6c3f54237ad761d9c05983e129a603f460482370d063f6454d803d0e76089c0ea82a7052108de60480b32d761d9c0fd83e10d1a123c11b8cc929a603dc1668acf0e76089c1b783b3054a0a443c181872d6108de05982cd07c257fc9e6879104424c4411b4c098166534c07b80fd2d760b34004876703f60f8420a86890d0e124c24b84812b0a3fac2f285ff007a089c1b7837929f60e8c017815f0872024ca10942d2bf2035c6048a2d2c4228f2604c7a512fe2da4a49961f181226ec8e389b8a0e329a453a8cbb14c13fae16684150b9257fc9e684a70f2208840d2908506de070c1bc83a3236650b4b04942f1d8b569ca794767816607ec20a86450ca65aec00482cd20e219dc33a801f046e3b143f1837907460e9476393cd218254ac04985cf1fea0d940c681c31fd61794166860f068e1d9c06f957f28e63b9c4bf898516d22bbc65989ed145230244dd557fab2e29da762c6450ca65aec8388677046e02cc16687972afe2cf47fa879f059a17e4a20881d1d893d1e2f285f91e8e296ab5fc0f70765565e4fa8a3113860ad487e423781660b343cb82372afe17fc3fc94411d8955fe16685c9279a3754110803b28a541c605996bb03f60f84b5f94490c8a0b343cb86532afe19f483893cd0bca2cf42e78ff501ee00bc21f9597288a17e47a39520ab2f0754acb879ea79b17242e584e701ee00ba838c2cd044242141b781c306f2582419093cd0f4a515c4c2897d15de2d645db9070a79b0c843d2897f130a25f45e58b9715de2d649e696c19f3630f29e6c9f514da29e49e694a0aaff191416686530d1e10ecb6085e5167a173c07b802f04420dbc1bc96a71f3657c4abf56c1859a17242e58dd501ee00ec01781d921095afe05986452d760b343cb865303f60f8420a94d30f3a03f407b96bf0b9217fca22803d03aa1a3c2498497087a38ec52b87a312fe057c1a38b6901be467ab5fd4d301ee191416687970f3a0594329863109ce3754017803b09e608e4110908528a60dbc0e181dd0cfa0de41d1960906421e944c2897d15de2aa4a53928f056a466418481a102722224b5ec3bf10a958265348a6f2c1229d2b5dc0b32a7a5ae659e96b7a416003ab59c7972c2f0b3c00755bd805e56d61d187e2a9bb29a452e89ed13aa066c8cc4bab99c21c5c5d55085844206321f2ca6513ba0f944fa4d2b83360ca439190851a55518e0f48290a89756d44ed4f179e2e25fa9e6d3cd11d229ca9e6c7e9048d3fe64a7869a91d30e44724444194ae294c51a8a55236e284a117c22d06ed07ee11780b3058e07ec22088e9092615743df87b31fb20bec3cb920b0302003a474c22f0ac6020c8fb80b303f611041f096171fb257242e78ff911d2003a7fcc79b0bf2119c83d858e91d307ec20a80b3045e232c22091f707c2158cb0b95c90bca3f649e691ef28961a04221802d1fea0b1c307803b0a36521ca6e818b06de0de4a6d96ad11d232eca3189da91d3285c4dd89d511d23fe2a6dc3c329b5537634082c71b620aaca6e544b9e5e1a2c52d91b3067e3e6c40f87c50f361faca25950ea79b17947fa8563010647dc1638799279a17fc3cb800f0f32232c16391ef031656f41b794e523660de4a87906515ba265ca79550faa1e297ab0bc08301160b1cb5c4441858e1914329843f0f2e1ed48f641fb8166232c11784150882124c2ae96b31fb2110cae4920b09d60b1c346961703f6069c00741fb8d1a179417d92af062607ec2d685fb2a2a51d43898bdf28f95ace3298b65887e5542220c22f0ac6020c00780b3045e10541f088cb23ee158c045808316ca5acc27385c90bca10e400e868d1fea5adc22091ef153617e4a3a8d912a3d5ace16396b296cb5adc16386450ca610fc76391eb16c95ade16396b70d0e5ae621c96b2ad6f0b1c21f96b3a3d600bc5b2cb6506dd110616381a7007a) (ReplayFast.packedGroup 6 0x19cc006860f007608c42c38db31b113236059823708123fd47a385cf01ee102c0fd86810cfe19cc1f08415086600bc75585a30b2a3234a434eab816610242e780f7086600bc20582371fea3d1c0fd86810cfe19cc20383e1082a3aac6468ed09e8f17fc649803c9da329e4a4391f729d13aae3cd95a90f2e0a9410e83632b220992646c7e70d0219fc33985e50c1e323416391eb1b620dbc1288bb69b130ecc1b78d8929d251726c4cf2f05665174a6d94712d565ab493f8936991b5174a418d88846f02cc20482370b9111068ce95e4846f02cc204800b046e11042e78ff52a09307e5ac8c212b8a287c5208f9118e5110611b80b3081610240fd844114ae1e8c52a897f172e294c4ff94c914b12c1664689b0888311042ff80b308123fd401e85fb001a102c0fd82370016173c7568029046a046c8ce95bb0bca0f8420a8b0514a22964ad98a52981b0edc5004b058e7600343298431086e19dc582880d0eee307a582c01f0b4e03843c982fd2842570c1a380dd181a281cb1e838713e1110605982370812102c0fd84408fcb3aac50544418bca296caeb8a56846f02cc20485cf01ee08dc2208ff507c22c142ff803d273a1a1c344842d005e0e8c15187e50ffa1912762c9e30336272a6c9cd930f452b063f1843315812c1652b85e514b60c841e1950695f32c1450b4441886a56f211bc0b30812102c0fd85cf01ee3fd411b85ff0bf600f4a20844129f602cc20485cf01ee102c0fd82370bf63fd42ff803d28820f8457c4d2d813e4a3a57cc4410bca102c20a8f2f1d8a5ad40c78d2d085a2be453a8a3f145e1e8c29b897d1842572a57cca5114ae1e8c57c8aa69a5b1cec017821d054a1e0c69682649d8b110439d840b085e10cc346802f05461e0c3228d2d8ff20d8c3cb4441886210d40178441043a194c39d82a50f0609943fc836325d1326e8f5836e846f08dc0598409081607ec2f28415193653ac62189a3091e402a64dc0b30812102c0fd82370e82173c07b8ff50bca0f842188437086a1a3c7a3802f007a0a8c322821d05220de40e1960906423d4c52d4237903a08da60fc1d705212a9e50b8aa7160b28a47948a388c8b0874a3182648b0f00f41558bb6846f02cc20485cf1fea102c0fd823701ee0f842c382c70c8a10b401791eb06de08741288bb70079191616385e507c210543468645007a0a9c582836f06f247ac838946709d6307a2c3c0b30812173c7fa840b03f608dc20a85870d0651ac2f2931128f9161e05984090b9e3fd420581fb046e03dc2f284150d1a51d42c3837920e2191401e9441054e307ea3987828c8b3d1c5db8433055200ba2c3c415046e51d434680f70bca0f84322802f09d610cc7a3803d054e161c3c146458bca0aa45db803d043a19141324bb78a1a146c3c14b05843a0a24a44802e8c8b07a414885878e2634b4a3e423781ee17940058653086210dc33b8435003e00bc7a3803d043a0a94132837923d60d8c04992e92882183c52990c10f0615fc2c380d70e2655fcaf887eb2ce627c489889d883f73fd48b8962e816708dc05981fb082a3b4460f8379176e17242e5953d279a2c1425384e71baa0d941d1825f2b4600ec32295c923661a14762945c8c8b1914a324bb7983e0de47688237016607ec1f085e5167a482c2e78ff501ee0d8c1b28bb70fba20543d6881b1b624ba4308800f030e1d0464d85f9007a0a441498a5b14a63e6c3f589a7107e4e4c5d586c314a14e4e4f79371244b0c541f44c9b874600bc20a8c9b088a1a141f28f9b29b6530cb5685370fd6268c48b8d1310c23dd4182917c9937105421c8a531936287c5208a6514e611549124c9b9f361fac4d1893b1a2651ec6608ea70d865a725dbc0b3183e3b4459e85cf06ca0d8c07b8ff5046e07ec1f096b9176e1e642ff803d25d2326c0c38c93272639cc22353939e5e46cc1bc841527261a1421c802f04b60a44a2e871329e6265449d8d130c72516666189d2a72739cc22152e98c8a1e5a649c799103237a25dbc0b3046e307c7688b3d0b9e0d8c1bc96b906ca179420a92e9176e3cbca338f9b0fd6268c4d0893b172e53cc6494bb78bca0de432286530cf619e43cb818d0f36070c5db530b9472338c4dd4bb7a8ae5a9c7cd9459176d4ba676880b303f608dc60f8b3d0b9e03dc73995a2983f3b4411b80b303f60f843f18c1f2a7a4f341669392983f2cf49058ff5183e17fc00782cd25d200f260fcb3d1fea179420a930b2d720b341b78227007a17e4a8f8c1f1e5e1a1452c8a5114aa51c449b8b5928a1547e33d8a5b2a273e6ca9b87eaa61717943408a5314b6525441c4ed181663b449858ae10b92172c9e18b0501fa097c261800f0c5a5922985ced101660f84a8f9513074a0e8c985802eaa273b441f080b32a3e5adca8983e10166547c0fd85c71b460ebc7ec84930ac6585c092909f0f2d544e1f080b32a3e08dc0fd86450cf23024a9596170b8e305c3d9909f024a158a768c0b307c2389c7689558a30b0db435e4ed187c202cc7138ed12d6d32d635e836d0f2d1d9e40c9184846f08dc05983e10ece547caab95131969555e1f080b3046e1d9ca8f96b7046e0f8405987671da2547e8f785c7045d544eb5b8da38f2a171c6d1530b89ce5ada713c2cd1c4d2ec660485c7045e585c1bb8225045600bc092800f176255027f5d33d06e1))))) (q (q (q (ReplayFast.packedGroup 6 0xdbc3c99166838f02cc4c081c70c4a197446587dd243e3ac4a3a8e4d074a00bc25e96a0a8eb097c726521f8c4a19dc3b289310d71071e0e394491301071e4c086770cea487c30887950c4e18a4a4188cb13ba29dc19b8a1f0f562614577897d001e03fca3a89f513ba29b4a0a800f007e0ddc10681c7299e073465283c1294214142278a8aa907260433b94df1196520aa6fd21f0c8e1e544c0867729be0e848a582f70c52189c007807b0695537e90f86772b4e1794668cee519a2537a90fca5b1302232c33b921f290729a44ec89f1288f0ca40e68da9056a2bc4877521f8cee02cc4c0865d119624c490f81ad02f61f743f187750eca1ddc1d2802f09e212d4a419439859a0ddc1489426a43f19dc4c080b30cba232c0dc825f0fc53f0e167921e9d0b50e44f64bb1a3d60dc24c0c9810c4a511c7e1916f17625344aa54bb1a2de52f426284bd17623a127e1c0b3288e26047e1862515c256f40d693c2ab7b02cc0078eb1898a104c35b851929792606a23898114ee29e4ade86270c52003c6228a6d0c3637bc4a78eb1094e482aadec34d14ee56cc4fa80b30cba06d44ee87a314da29cc38a861b1bde25fc4c28b97129e25ac5778d5b1c923ac434d90130cd6046426a932aab6729b45398c45172e23a2ad4ca6d0c3637bc4a795311d6130d661a87ecab4f2b849b44497892e2952ad1c6c514a5566e23084129303511c4c0559995c2565600795918b96172407b84b9005d55fe2258d3eaaaf29ac69f8a70aa63129c2e4551f9f36365aa8dc0f728cd46ae2b391ab0abd2a46548800eaa0f02cc32e5475876a533aa32c93128ca06e2a23d50728ea189433b80b32a360b1ca8f85fd288d547e31290f12a3b531401e551b8c4a43c4a62898d156a1af42e3803d02a208bcb0b8376aa0f51d431290f1298a00f4a82c0fd0b9553fe29b8c9ea1e31cdc87854fb9fce1642a62c4c30e6a1adaa3aca5b0cee51d42f294c4a9eb1b4c55854e98abe159c04485aca9bf27b41e19438a993165c2af48538e46359a0e3c1910572071c42954c3897e003aa44c4bf0079521e4e88da914a5520e1da95949be337c4a0454758cee02cc57085c90b9603dca3a948326d21972a41c1b7035e00bca3ec4b9001d51d652d947513b229d453489f10e465a5aa3ac3c31dca3b9c4be8bcb16b24c22a39cbc106ea0a1c1185471905a227a984c7ed26123dbc1238a6aa8d751aca1dc9db14ea50ec4f9546ba99e51ac4ec8a6913e244c47b7546bab2a533aa33c25f0765519612f8372a8b700f407e85d0a8af57f453254418f36523aa19c39113e150a63cd8590a83f0ef485053d19406321c5055393803e4f42988d0b72cc54ba64e68a39039a528287fca2513a243fc529527f898a003a805ca7514f236066c08a709e8f07344e54ed188d2566a64dd551058e094c64d4eab876e2822746c7331501362630d866c9a970754b054c8d93ba29b4505950915e2371a615c9d7039a515a322ca530a6e1912581cc2b219924fe4fb8dc7139121066c98a728ca71e8cb3c897c8b0f0e8c58144979ab6294a224c7a312fe2e5c63589e8846f25fc5cb967481af0b341108376816702cc0058409081608dc0fb80d70b910f860809501233a00a455743638b4647da0fbc7e30fba173c7fa8db106c6467206bc5870166102420581fb046e003400583e1082a07dc64694d30bfe18042fd95bb1d5a467401e8029023608d432984490926125c217868503760ac479791b314a218e45ee89672842075c06b82910e2624fc17e82b3108253fc681cce913b524fe79791b314a218e449f8b732af6340cb064449a9a63ab401585fb0c0217fc3cc85e5082a11246a585a30f721efc00e880d259a0a0c3458a591d1a0802329c60129a6002c8ce80e1081217ec3cc85e5001a194c218867b25d2362452c4db3acb6294a6c4c2b305a254c418983412cfe0edca8d4cb18bf250a20fbc0b30812173c07b8ff50b0e179420581fb046e0f8420a90c1191a1e642ff85fb007a07dc6588d890d0a36cc6ae89e89b670ad452c9433128a3cbc8d98841152a265449d863928c2294a6c4ccb123661054345842d005e3cbc52894df043a18e41bc836f17ba56444b382650526295474a87549a072a544ca890b233d32c63cc8653086219ec21a92e9003e00bc15982c706c60db452c826513d20a0c73287b90f7647e4a8e8a5314aa28d43628537152a191630d90c683ef1e642f2840b082a10dc217843323661e5c01782c706c60db434582a30c8a099479787fd031e07dc3e285a314b2543c31c893712822cb445a92bf294d323605984090b0e179420581fb046e1054a8f8a5b29ea4dc4a2d8a589083299ca4e941f14bd1f963f28ea713d91f967538cb113a9161e11b8c990166102420581fb0b0e08dc33f86810ce61794006800b082a1f94224802b005a4f1cb358ead0376534c52d966d2b8a3eec4d1893b2ba11f961f080b3081208dc20581fb0b0e1a04339841510821ee43d996891a061f92420c2370166102420581fb0b0e19ccae04587846e326411b86810ce61794059840b081210547fa81fb1e8e161c3d98797058e210452d4587846e19cc33f8c8d089200b405984091fea3d1c2e780f7081607ec34085e5080e0f8420a8a5b0b0e1e6c2c7907b10820b1c6d88c3a9083536c797945d28e2210449b45878d02) (q (ReplayFast.packedGroup 6 0x344c62694a6838f071c52b53d1857a341c653813300922a320e3c891038e4f427ebc3131fae3b2aa3bca9914094f463d1897d16b23ccead983bd27a1343e67489d4838f0f540e38b9d074a2244ac04cd192a62692448c3d50c9e1bec0e3889119a2189432e81b7035e4d4472684bd216d334666883d50df6071c33b8f3299a30f5437d81c70cee51da448c3d50df6071c33b864f11221bec312865d243e1f72448d5791a1d0f5644883d519a2595aa4bcc4312a14e462ef85dd10914c161c093e487ab0f5452b52698b4229fa7b1ca710e32571c3f648e78d8243da1eaccd111220f54237867d11ce3d8c3d14e6f8ca239ba7ebc08505fd3d8e4be8b59272258643f482bd0e3255dc4eb4dc18c3a19a2473ca05138e370438c89490f4a1e2c4c2897d15de2d6455488e6977748e428189691a2633024c9c9c7292e280a1eac99319a2224432785b10d1e06d4a8f86250cba1b041ea8bbb14e2571c8cb4bbb836a189432e87a30d824c144bf43d593ee281438c87a3130a25f44b58aef16b230843a987ed0fd6492c29083d5060e17d22a4c0070a9112262c884890b19239e4e387191292073492591170fd61874186866f0ae2140c4734b5d915a2e5c95692691661264e448899319a22d7497f86250f460ef44be8b590fda3d0c5dd8cbd92fe2e5c5e58387255a2e163608d98860f11541838e5496bb33444488a050e32277c18d8b5c932733444488f630cfa16c44c987a31f364e424c9cf9b141227dc5028a0313be46dc362831b0f4a2d4c5ef95290a420f541e985f49123334432786770cea3f5c31286e91326282c4ee8a1f170a19740c781b7035e4d4425e84c5005e4f4c00780f500fe1e5c030809714ee1e7c15e81cd064a029c448801313852e1653c8a0b0cee1ba4312864f13ea0adc1c3865d14ee27744fa8331031e2e124c9cfd70dd2189433a867719a2193c4c9865d031e06dc0d79351097a13140178cbd13b2286c503800f059603d403f879700c2025c3cf82bd039a029c4df80130646224265ec64f13263f5c37486250cba06dc66881af0cea19dc9a884c5197a1e7cab44cbd831e4d4426284bd005e32f400782bd079a0b2c07a807f0f4601844be8097014e2aa4765830aaa7f022c2b34cbd93ee271c0078dc1059603d403f81cd0f4a1e5c03089850f3e20ec05381e5002626b24c9ccd11fae1ba433b8993197a29d223dc835120611ea65ec9f1140e0adc1c38625077a36644ec83171979366646389a306a21fb41068d98932733447eb86e90cee193c4c945278276149a85ec387056e0d42574c61f2179264e773897d16b22ba4312899315312ba697f8ee51dce25fc456897d155226145778625138e277c0e68aad061a0f4c57489938e26264a574cbdf0cd6405433790790c3a20a40208ae905c1149e09880bc88f711e423d84d90a4d3f5e66886771fae54fc50555a982b22aeaa9fc9dd0ca629da7ebccd10cee3f5a6e0c325138d193e32780b29a1f4bfc53489d913e2281c18b8da9039a0f346e04cd1838e343c37990bf19a203dc16391eb1cd20dd2668c1c71a1e1bd466886c12a7e29bc53b8a7513e21c6453b954117062a52a9fc6c106421e944bf8b972a7e29e454a89f4aa7f0c843d2897d16b24dc42f293c2a6e31fbc3f5871926e1402e4bf8b970fa22962687ccd11a1e19f49c395412a7d343e8058cd1038e194432786430d1e56a438784e914ae296c68785c8ab530b1c016802927ba0e7412b955106260cf47e1836f011e0ed43cb879f2b7a56a452b55bd8afe157aad4c7ab12fe25f45ac95b32b5229e2ad9cf9b0fd9552e12b836eaa77253c34c5309aae62a54a53500b838e3344360953b2016179498483210f4a25f45ac8c2714f256cc4fa530994de29d453494331c91402ea9d900b0fa650cc19087a512fe25f45e595a916b20f0c984553b932a263c5e58b592a763e6c3f68a7d2a8151ae54a89e899a3071c32886e90cee1bf438594cf19a255448f692a7810a0d2a668c5e50d8251acaa08ee50f4a33444bf8a79254e27d2aa0c3c314ed533e07b85caa8eb50fc4fa546f8f22459c33a946f0c2219dc2fd85e529d2295c3d1898512fa28d45778c2114261154639866d0a6e3d1aa37c6290c4e51bc58085ff2ab151be3c891670bfe189c3ca936901fe42741b883b3005613249054aa78f462a9c4be8c211e8e4846908943da01a28d2553c7a3154e2614577861b0cda484651a906f88aa284a4c0c2b524211de60e380b30cba26040d7877907ae0f645db8df1aa822b825dbca9b00791de6059865d130206bc0db82c70cea071c5db91eb1be21dd427887790f2e1fe42e54779a3d612d40d780ff01fa0d943bc4df1838e41bc1bb8df109ca173a837c0ff01fa0d9454d87798cee075c01e873b001e0a4425c877920dd2ede163947301fe03dc54d802f001e1e5c25c84130f3a11aa4c0c0b30cba19dc0e38931130206e41668bb728de519c07b943d06ed51be0dc893128ea0f5c1af8b01055651bc39c85090f0551d6166951b06ed2ede16694cf28e9260633b8931038e096412f81ad1f86075c54d8b0128ca26045db814b0ffa530e148803c9537530c54d4bb7926251941b7898102961e4c5db94df9bd200f2994c5ff2651533ea1e836ea9071cec39c803ca8eb0b341ba836f01ee0f5c580802f05561ce429487829303) (ReplayFast.packedGroup 6 0x5b56393930ead5b1bb4b5656a5837606040be96a4ada7107c2a688d9058a0b0c41356d18fc21dac3f156cf91961dac8ea5085859a4212098c13114b55b3672d96b8ad970b341ba56c9856a184c0cd83171b5215444a256c7850e0dc2b62c2b719f95b0e05984f0ad7708741b7540b8fc249ac3ee8bdb1ba2047ca0556b583360cc45bc855197ba22b42a888d8acbf002404746cf99f609de16787968263295c13b81c702621a0c2d887a31e5e29444be8b592cbe284c52987230d9d36460318f3684ef09dc52b48f587460894ace879506e909de13b8d9085b30b64484427794ae09dc47a8130ad2f0dec19683e891eb1e8c4be8b59187a17942e484bd0dd659242e580e10f4623d44bf88c50fd227fcb04cd0713d154560708d0691eb1bacb5093c307460aa447a426d822609b213bc27714ad4fe657a866c84ef09dc6c84ecd88aa3b32993d1d10f12497283cc2d90ab12a166668a85196d32f603e93f89913074c8be427784ee295a55bc6ef2d2d23d61128fc32d6909de0e381310d0616c465e8f2f156e3cb450a8a5d14c61e8c4bf898512fa253c5778b59196633047b782770a0641e4227889d11ea32241e68301212e1b4c11f8e60956f32f40e38f2f02621a0c2d88ab714d628747fd87a30d9f25fc4c2897d17ba253c5778b59196633047b782770a0641e4227889d11ea32241e690970d9e08f431d4ab7997a2adc3d15151873a06c416382f6956f2adc5294cbd838e294465e8e5b0d8217940e381310d0645442e585c9023a48ce7ec8566a2a31e8c4bf8bdd142648cc5124cbdac12545405985e522a232f452c51518b96172425e87430acd32f63d193272a2a4f9c2f281310d0607744ff9151001e18b465e5279996e212265ec97f172e16c451296bb056e32dc93c8cbca2a3172c2e480f522a15ae631694c52d7200f2b5dcbdd142628940078613222a10940b28c7716561b840cf90e3111a57b442853e7801a18ac9f356b98e6e53c2b2ec31b13d1545699385e50f4625f45ac923502620aa401681c70d0659742e585c901f6130c9c49514acbb27fc007965d1ef55ad600781a504460992b59c62b098a24d2b1ec2cb2c794c9e2f293270dde4f0ab58ca63143a48cc5175327838e4c9c52856ad897a47ba993c1310bca1e8c4c28aef264e4f0ab53cfc326755a9699a84bd0d795a8631584c5298a43c4a2d55158a5e545299ac2c7266a00ba993d23515c20894007862d059a3decb058713264d2d261908b48ad3b43c401e5697873a0aa411281b104c95a2607f82cf15c22e841bb85fd2cf308ac01e4ed58c5a0b3476a517b878a45ea098c13114ad59d645c8dc6ab3731ec54296208263071c0988a50976b18ac262959a8263071c34696a50262598c5da86eb01661f8cb248567024a00bc1d194b8a963277c87489c6989754fc04594b0976b071c34696a50262598c6258bb49a1354fc0174bb593a22ed46848ee6976b1e8c4be8b590fde0ed48ae8bb513fd312e0e3868d2d4a04c462596638dda12f4296843909e1312eb5281310bca598c37785cb0e86312c3098d270acd598e4e88be70f4602ccb5281312cc60f0c19b8bcb0fda1c4cb3a8fbb296e091c4ef56758bca52ee2e592351122159c9ab94baace72e5cb35c89713fd598e1e196a50bca1fb4389923515c257ac9e1413182623642b30cfbb1401596e27b8668acaf12f429684f0ac9342dc3f146e593e6512c69a9383169a107c372563d80ae0bf2b17c27d0d7545768f582c70ae30dc41b780f72c1904c6b5296090262274419b87a50ae22892841c4d922a515c6375874b0c261f34348915d13d2420c4be8b5916c215c2841c3bd119627fa2b8c98515de587c309897d155216c42b84131ac12420c4ed89cb06421d2c2d887a512fa2d644c28aef11ca262441f897f222a2e5c930962124f221444158b6111522a24150813107dd5886370928ca1071e8cb048337210525b6315896ca10729644bf8bdd18f62614577961f0c2625f45548b590b62289493c9082ac3f072c397917c9b1f28bc2138d8f2c33138c31c560d844a00ba933c989107e25fc5cb839524ce1f5288acb9717ba1b7c88a9152a4f3184c4bf8bdd1fc625f45ac898515de23945cb8b690fd204f4334850324f217d2b04c1c714a157f625e84f0a4770a6491d55f189c21f4292fc39924bd349e20a8d270165576e129929ea2f749848bd4571866e15c293cc5f3151220ac87cc5df21f21f52841cb610ae13f8e21386df0c7115c60e6866d061e15c409d85f4956f25fc4c2897d17ba2e5c5778b59243a3aa46388c9d198223947b7824909be0464841495597ba2e5c93c46e586621b944aa895910a201c47f18ab705c145760cd83310f4a25fc5ee863d083e43a4270898515de20ec7c68989107e25f45ac88ad22ba1cb4af883c72bb557c6198885512aa1b9401093830576464aaedd2290dca25544ac885510a245ac1c783eaa2bb066c19887a512fe2f7431e841f130a2bbc41d8f8d06621e944c28aef202a19a4335897d16b225fc5ef87ed0a0604f483c8f5b1f324572aebc5670b423fc2ae8d0970d4156f608c8fc6aa63253ca988b16a89332cc53353dd805a4f72448c0830acd071e0e38a5a87ab56f472641c787aa071c3788891289156f612f86f10c4a06bc85b84bd26a155e64bf9529929e4cb4529551f9796))) (q (q (ReplayFast.packedGroup 6 0x214a2141f983f20bfa24ec2c701ee457489996f9100e4f0a223c1312df61ccc0f4876b2a4a1e8c4bf8b970dda1bbc72d876d0d821a3494f8ad1001a111cae187d306f24a9c00d85ab09394a9e164808505fa063c95354c38b96180440394c2a54f1e8c4bf8bdd16522942568d5250f4606ec568801b0b564a9c26295bb0b9e047cb7a52a7888e127624e8a9d08d92b4604292a70c56131435f85cf268a047c56855258bf6215a953c08512fe25f45cb8c21001e0b2c07a80610b96025c05385e5146a570c2ba90f729214a7e37686ef1cb60b1c1cf9335253e479c95382fca087594cb79802e8763180440841e982621cccaa683b1005600a49f381e90d061e8c4be8c212a4a2c127f2ca13084a2942582c00f00fe58e400782cb0b9601842f285fb012e28d47ba90430af107a6098873303d21ae4aa683b100524f9c94f8fe5160a0024164834b1bb12c1600782cb16093f961d8802902621cccaa693e700563f94a92d6b90c0253e69ab85ca8ca7194cae187a512fe2e5c51a897d1842261457788c5130e53e44ff8405057a3f72a7cd5c30f4a4d26b39897e9fcb0214b1c800f0b960b2c2f285fb00c2025c3d1897d1552308451a8f750ca759a44fc41e9aa9a0ec401493e702621ccc3c887950c5a2a743298683001e01fc07a85cb0b9e018430085fb0d6a00f415396db10020a440f496fd0161194e329800f160b01fcb114653805206ec3468131010a54944bd82fd001e0c4c08f87a30b9601844bf898512fa179404b8aef155230848de8f750aea289c4e5878d1b190ec6aa680b302620ec4b29802f0f2212f4afe877526910ec609896fb07621e8c4c3897d18422aa44c28aef12fe2e5caa687330b6208e4b1e87911fca2a7434181b1055248bc2d795850ca6459c2f28601007a087c148826503860c84a7c83792b5a1f5451a8405057a2c12329c2390b62194c01e95a106f228943d1898712fa30844c28aef12fe553c51a840514b158f63998f7b2e053f96346801b02621ccc7bd82392df61e8c4bf954d01661e443ca862b2c7a0ed42d8800f1d9629f41a5898512fa261c4bd8aef1552308402b85cb0bca17eca7c91bd1fca59a2b1ec13122ce203470b8eb50eea5ba2329c6011bd90ec6aa681312df6194cb1e9653005e0ec43ca84bd2b76510ab1ec7331ef606c4b7e94c50d721adcb0382552c795bf619e862b2b02500a329d54d2dfa27e432989caadfb04c439980b30d1a595c0178f7b04725534b7e9703a98a1ae435b960704aa094cb1ec4c5001e58f4b80c03d0c02172a942c807250a172ab7ec1312df61a343d1898712fa3084554898515de25fc5cb85b10f221e543159525001e01ec4bd8313237a5bf4ae14fe5972e3f94b7ed66b080b14dc528840513fd55360988733058e5bf4015802901ee457499a913307b255341168df124fd5bf609896ff156e5bf2b7fc0b30e66594c0178791097a57f4aa6877510195bf6059868d2cae00bc09887331ef608941ce8cab156a003ab7dc817164d5be69948fc0adef029c00756f586960bfab79c791097a4d22b74c5ab0939560603d800eaa4b17ec00780a709114a169ab836b07b5491e043929c9c4b2bbc4b5871d22fa09ac3aa41318262296a47bc0690965238e47b84ae908b04b40ad44f78fc21f741d090b709de13a40e3d5bb0acd04c60e38a510262295a1ffc61307fd117656287e087ff2ca4259863884e33fc42b141318262071c3438e2504e211bcb7a88451f360ffc36096e90f4625fc4c2897d248e2f744b58aef1552008c59491530eaa1d4c5f98bed032a09ac27b852507ea23ec471882710aa117415d8321078235aa422c1c702621a1c23788451c4a5bd43608a9f020e27a4942813114a94a163d192478e3225fc4c28bdd12d62bbc59491530ea62fcc0ce84d909ee40c21ffc9ef13da0ffc3d14e158b96122402d919c995708947e14183850a060c0ed43ff92fe25f44a78b5923e233842538caa84e3295c712827107fd2e062d0855e87ff27a41968b8114a509c6712884502621a4470a8a6f2b020de44108271158a1f72138c7190c2627c450383bd056e2a644d189a1115e344c43088c517da2fcc1ff952506a201440b782711062228c38f8d3c9c2b2114ac092472dea1b0456281c702621a1c34492850f461c6400c898512d62bbc3aa8bed2de63852b7ac13110421f7442256f38e320c4c3d2897d16b25932923d5811c4a211409889ef0c260cb43d2897f17ba349c41087dd153e2b140928567248d5bc625e8ac2ab0321140989580a48f27bc923837b14095bbe54f87e2a48f27bc5158a050c260cb43d183bd056e25fc4be89890aa223645ac883f032a3e6492396969c4b389452b56ed81ee39a499a4e25908a04c471256eb896a12e42364e2590422c9c7cd8e2516895ba64de8a6706722e026c0c935278532f607f82cf197921166c08a5a8a4f2124415892b108a17dc00b8526adcf2e5c3e9926111b20e4c426816b2dcb222c0cf45e3804e24a42f156e38636322ab70c22d031936060e3813129d62944af38d808247048409182f89c331e4c70c93d2adbf28ec1818a3eac2b0adc1c38b3105be065438f8047042e585485e56dd808e01d2b6dc7831dd21aeab6cc72515e95b5e1c89058ada716848fb44058c26236416182c517ba3f8c2ef884911e65b4c4138ea90809) (ReplayFast.packedGroup 6 0x2e5c6388c9d17ba487412481190d96253c1a695310b92129c34f816904ea4c3a9c1c6cb28d5363e23186cf26c135361c894dc860b19b41828cfc981f15042a18a8c95f304c46c78d4d037a2be434193830bf61e8c4be8aa912fe22b4a058f2f181e3b9497f91bd278a334c51389e312ee272a9e2d2ff140227e44e396b513bd2be60988d8f1a9a502c3d1897d18422aa44c28aef12fe23140de8f2f20864e0c2f28af9278a303ca4994b1146a37cc6fb832125fe2364669856f13c60edc9a7866d0e4a4f42a58ca271e5228daa49ca0d141e2784a31c5372d89303e6648c0f2da14f164fd89f7292231ca9c1cd8f168a35329a7ca211aea2832953c00b001a10446c5529fa9121322942c2bd06a549fe87b8a00a08717ec3ce95252652459c39d803d200317ec0a681490eee17427dcd49314a132fe29b8cbe9cdb1b2c87b4dad9b8e274a6c7c131102e35360de87a312fe312e5cb8a59176f27fc528949321ed2e7e50489f312bf0dec19682b720b11dde3ce848929f507a689987931bd106f60de8e5b03d203dc09887330dde4f0c54e85cf0c022414262803d093b0f5c76a800e83d307a40de86eb0d821e8c4bf8b9717ba27fc87b95c30d065ac20f4c1bd1cb6041c09887330ed6549437586c103d212742f287770d063b9c4bf8b9712be43dcae1495f9402184ca5847778f4625fc4be8bdd115a30843728a63141228744f995cb147e184c66b9153065a0adc9c185410a8606542118ab08dcb25fc5cb90f712fe2e5c54a89de893b172c0788405a0020ec64af85ca837b10143bb940b093a04c40f484050eee1b9430085ff0ede1ccc0598b9f0d0600f4b5c81bd075a07ec00783b11896410a1d8c3ad0e660ec4ad0880c973f1a34297878315a30a9c01e46e582621ddc3b78733101620443c894d1269e1b9435c4777880a02cc0f481310e66205c3ba849d075a2e7c3468ad10bfe180440096b903f657f401e800f0eee00bc04085668eef1ddc5db821f28c52b4624e8775080a02cc0988733246a172cafe8ad0973f04c440b81e9093a0eb420280b30d062e7c2ff86012d7206f40fd803d2cc6003c5db802f189703d40408561024e16840b04bb7843e4f125cfc4052cc6127405981310e6648d42e58ad1a6ae257ea8085668b5716ac2ff852e8edf00ac01690428b571ccc40588110f224d3ca628fb8880b04c43998405093a16ac341876f0bfe180401e82a70f065b6c297821f0056410a3b7c733101620443c8934f0d72534425e86e5898a4a12202c49d0b561a0c0f481310b62205c3d1897f130a25f44c38b9715de308450986e50ede17942fd8a3512be07b44ff8a5107021f4c37084051449257e7948a2e83f718ac26281fa8edf1ccc8b38791298a1adc25e84c50b964d5c06a96b9001d1b96098877501661ccc40095fd246a1b94a7c96b88dcb04c440081e90b561a0c24e88170eee1fec91a8775016657f43d1897f142622b45ee83ad15a2003ca6882870b96184419080f5005e09940c789ff0dca298c5958a2e8dcb2cc44f4449d82621ccc24e86e5101a20443c885ff0c025a72372c3d707b25be43c8951c893b1ccc24e86e52dfe03dc625822b159e4f0a372c3d707b22004b5c96a12ab9194e07f8dad1f8516ae0988cc903d23b9c3b7897d15523b9409887330b622edc2d59525101a0ed432945ab826207a4346876f1dce25fc2d580b32cae00bc5db93e7118a1ccc3a587770dca003cb5c862d0c021ae48b3820d076a570c97f89ff07020d42372c1071dce25f4554898515de25fc77287e7007e03d454e85cf0b9618042fd8801007a28d437286b50f2e0acc5cf46e59dca3b9c4bf8a3504ce261457788ad17ba1a442d886b9052218440e189ff0cd619b4282873108b2257c43a889d10520b0c6a68a63145e276c6c786e49a9b27fc46288ad172e29441c087d311b2334c370961513c52ede7728ee712fa2aa43ce91bd25fe2614577897f173f29443098cd31b1a272a3b7c1e90b5604c439996ff01ee2edc3b785ff173e04c43b786010bfe1ccc400967918971ae43ca8376976f1e44a6290f12e012e7e580880c8edf04c48b38b9f160116ae0988cc9026216ac3998f7b037a0eb43b783b12652202c40686012b4200f21d8c733005a1e446a694c50d72581c2629285076200f23b7c1310b560eb43998f7b037a00b49e2821f0ede2b3c568d54722cd1dbe39987910ff2531491a85cb26ae00f22d5c131093b1ccc11286b90d76130c58081f98f22368c8b341e982621ccc0f481f90ed6396c37786ed2a4a022ca9f8c4b2dda158c9008fd908861a3435f85cf001a4d1408f880d0b5616b20fcc1e9016607e4a9f8683016604c424e802d097a5bfc0e3449d8e6600bc55b94e90bf652ea223c2e91d3107e60f4868d2cc607e4625802e83f304c40f4868d0166598c3998f7b03f2159c4488ad083f33dec8ae91eb19560f5c1ec8bb683e31e4c17c41e982625bec39981e90ed654943d1897f172e2f7437686ef1cb61db43b786c1088e1a0c2d3849d14265ac43e9837903f2003416481a70c5a11a473681f1101a202c3008be52c8d07c60d382c905fa479cadd811d03e21ab4a6141f9a4fe549451a929f101a202c9a285e50c0237dc04b80db02c2049c2e380f50d7e18ac00740db867a07e406d529f8f2657dc93fc07f15a349fcadd45ab8f26)) (q (ReplayFast.packedGroup 6 0x4e5c8f848a1894e1b04274869909920fcc2a9d3970e4a4d321ffd5d7144d0b6e51096fd2e01014e0de90e51e5e1a1cb1981312baa172c070826925fe0c8470a855306f21f8c360805306f65bfa029c7a512fe22b45ee92ff1e5e28044ef89fb29220ffc66a82db0142014a2a9c3210f4a25fc4568b6917ba4bfc45089f913be51fcb7c8553166522863d2897f118a4bfc45043ff940228144fc8a0313be1b0c1ff4e158b961e7424496fb25e23854b81cdfd0fc55c066b58a20adff278c66989e4a2033cbc88056fd88b634fab7dc79d2002385ab7cca01140a27e450189df0d863eac1ffceff07fd5ad601c800b097e04042e8568b867226aaaebc71523e1545e72685cb1747097c5d150e5ac6606f487286890c4a1bc4327865d031e0f54773898510763b9486b897d155225fc4568c832d15435e50289c7053e435a872d63321ca193c37886252d6a19740da8e4d0756047c2e550e5826243940de86872c662d142e585c90fee038435784bd0d4a1e5c05987e32c920acc02f8379233a545c19087a512fe231413496fd11435bfc1a94269abae157a055c4892df202ac01e412b87d20fac134812b11415be65da800eac33137cb0c54b38c2627aa872c1312c6652cc0989633037a1a1c3d1897d155225fc46296f925fe0c8487296fd2dfe172c0708d0713d6278cb7d89e4adff0edcb7eca0113f227ecb7dc61319a5439697f90e4a967172c91a8a9d0b9212f4b248a9f0d521ab407880f5001e00f40ea94b2a1cb1e742448e17012e4392b7cc5cb080a48d42e480f1097a2a7c9ab56f5a78e1322b79c99521ed5ba650289f713f646dc5014e718e7a39c2b73c46126c15b4602d85caa7c71e749f1569d95de5a7286bd0d7138d5b3e1298ab49b7706d46dd56b5836637e2b19d63314b15ac623195849327264c502871514055a863ca864705ed5a7652a8a13146a39f45295633837a58ca0fcc62503f159cea7880d5001d59a641188569d5f186c75755ad9476299cad689d69b7736ec32e4cbf8f4632fc4be56458f3a5914407565788b611649a6565386f62ccab23c45b08b22bd2b22c28f20024d7401e534d857a4d32b20c143029a0372b0aca5f26d62802ad3c6d521ed545e2e58147091152ce16494b2a2ef0af48bb54ffa93a0f2aa6fc97f298b2e5c4a787d31b9a1a6438a90f7140932fe5048a2f197e28faa37ca7114c64a24535521f8f3a4cca8d8d4a5102542d65178a3f18f227ca582c61b0ed52ab630d876e954f073430d8971216906f60de8a568ef3205ca05476f88aa1dae6e38af1194907a63ce83db1c2d06f60de86770cea04c43b79167155a17942ff86010bf61dac55381e900791dae09885fb0c0217fc8b386750cee193c90f876b160a1de4385855f2362159a582c1310f22537a3b5c13122ce193c3b5880128de1de2556c1bd0ede04c45568b05298a569c3bc875f16022042582c131037a1dbc55694c526521e445828778a98b1dacad38778960b533c3854aad8c4a1ccc37486b9044a4f0a4c6c62529891dbe0de813122ce04c455681bd0cea17ec2f286770c9e26345828aa70b57189439986e90ede16acb224b058bf6487c5829516a43f17ec31287330dd2487c35c498d82622ab40de86750bf6179433b864f0ed61d944c6951729fe2a9aa8bca6b13b6287451f861b2c8153fe0de81310c9e19dc33a8aad160b17ec3d194e912fa2aa44bf8b971dca07b437292ff0f9e4164a7f498d8bf618042ff86250d721adca7884c5243e1e8c4be803d1842087cb298b051319487ea74898ca2cf1bec6644aad837a19d433b81312a2e459c55688110e661c4c3ce87a3130a2bbc974897d155224fc60d8a52955b04c4a8b91670f3a06f433b921f2c2a58f43d18a3513fe0af41908aacac7b0edc4ff56158262545c8b38131037a193c33a879d29d206f43d1897d155225fc456864f0f221dac32e818f0cee4bfc772856700c60b84a7fd68b13bd487e0de864f0262545c8b387910ed619743b2879d0f2619d433b86b90d6e487c129817d098a594c00796392a7e01fc03087a3012e0c844be8aa91842284c51a94ff13f20edcaf255ad8c362f32922c13b24892ab64be8aa912fe2ab4ad695e593f23d1c7704aada20227543c58aacab9707344e255ad8a6e25c2a8bc1bd0cee1e8c4be8aa9076a27fc19082bd2a2d4d269a487a2aabb1a4c60d554f8c8e57942e5554d8b96159c0a49500aa8f1894a6881f98d72466c32e41e983f21dac72d80f703d107e6115873b07ae43c40fc86ba8a032f745cb894f0a0136062618d80aa3b1bac66454fb9cb653120dec1bd14ad4e0e3ce8e169fbf0e045cb88c521ee0d443608fdea20328a451c87a32202280a5e6c97d15522614577897f064a073415e8bcca61f2e5c5ee8c9d0d9648747548af989be092408c8fc70a9a5b9a0dec13115f24e0cb6782c7037a3cbc3d1897f17ba2e5c4a794fb261e294452c85ff0b622c0428054fb837a294a9c1caf927064e74098530f82622be49ce87a3037a294c52c8af9037a3cbc9878a50a9f30ad482c530fa61e25faa6ec7a312fe530e5ee8b97129e294c52c8a510a0331c47548c9d0d96487426f8379023209241b78849041a23cc34d85010d3d52c6a588a14a70706f45298a590f4625fc5cb938314a14fe639293f8a78b002c264530f972e2f747548c7109be) (ReplayFast.packedGroup 6 0x4004029927329fa515c800864f2a7e014c33c948d024619ec52a963f2d26182c44885670b92129c00786270f2e0bbc32e96772c9a538c36089a1129e3aba305c6290c15048e32790bf02461d1aa2bd00100a6515c342949d0f325724a63c55f2a9a1ee4407549d80a6515c342900129fa531ca468f2f14a2294c52c96751f36284ca4e96deaceb29cc50f8a412c7e5272a63c0530d0a57240298685291a54fca638891001e49cc74e54c792da5ad42355457a002014ca7e868b0b3e515ca6395e78e12535e059855ea98f1e6474e94d7016610e4217871104c6098469d800ea8af4004a7e95e7298e515c7cd8fed060639bab1fcf9b0e2a29b2af3d4fd0d16014caf380b3087210bc388826304c234ec00782c91d3a1ed48f355e7a9fa014c34594d78b3e157a800ca5929fa400402994a98cf64f7652a966f13fd4b066468a729cdf299c4eb94d728ed07e616492c08247014c312867b0cf2007c32787930f6a1ecc91a93dd1cde19740d79351098612f40fc802f006e003c091807f01ea47e405880609d631c6498947478c4a197475881af2ad107e63a381f8a003296424c90012bce2942800c0530f3653f4a548685162744043dc8f071326215c80092d7162552a6029879b29fa1a2c2cc84891af638642e4846308c22c6c3cb87bb2c7e18b4b7a94a8ac7f55f44bd56338e464c4aaf3d4fd07bb29541818a5a81571a2c029879b0b32162423084631c321224a208e9d0f2e172405581d72afa1abc35a83dd05220ac412c825b05f9178e29b84251aea4c044a286d90dae178aaebca5f2bab5a1c500449994b253f44ff8a510c2628d4512853714aa1b5424c55d393ae53fcb3a554fabce29427ebcfd7147d53f6029867f0ce653f4a468a510d0219fc4ff8a351426553c4e8512381120d042d19122ab5b345c18755799eaa2512aa7c4550c261daa6b0c4251ac12fee21282f905ee018c0c78bfaaa7305ec00754fd80a619fca7e953913fe184c3408a131c2f274451a8a2508aa14dc70b553980a619fc872d0e50f3654cc2e554fd80a619cc528549d983254c44a2548da1ca4efa6b0c013079a0c8c6b045e396d2178c6725463801602b2996c3cd13f1178e2f18558a2031624872cfe70b913ce679c8a40a09b28a43918a309f5322ec6898fa89faf282450e876f13b53ea660c893e93271e7442b8993101d3c7638287dc8bc7045c2f14e17857a38567d48ca493274d7496a48f7a46a4bd42e5477780e223da328c79d294a385a323c94d12c9014e0298a56893343dc1d3cf1d13290b6e15e838121ee0edc82640db852e1c746a24053ac6604c40de90e500a6036c3899407074e2d142e585c90fee129c16d84990fc61b045ce86511fae264c3d5897f12fa253c554932d25091266a8080e12c7e264c1db864685b706f487280db280e04c402983a70d1e193c1d8871309320b6a321ca0519d2271a24cc5c90a2a172ca03849885b7264c7728ee725fe26144be8aef15524ba494286432b5a186c55496c519a615041db82da8c87186cb7f455393aa186c4e589cd28c627121d3d633037a4394029864f01b6501c1d887130cfa172c2e480e12a02129c28a8745259a0a0c1d39101036a154c3ca865d0d820c84abc87aa8aa7527419087ab130a2bbc1db9538874f19f409885c91fce172c3bb958525e216bc06580c9023e080432887e2846b145426440dbac6604c40de90e500a6193c70a8b450b96172406d868f0c8652343c887930ff6154c3ed811f074e42dc32e82b126be12d40d781d7046a0a44a7e45538fc62e743288552975b159ca9f8b9d175a1f8aa46c5c9094e172c0708813076a4cdca8086472c7e36843f186c10ca23f5c3d5897f12fa253c5548993250a3abc9c5cdc713ad4a166e389d48c8f1e5c323954f27160de43d5897f1312231441f92852ba9190e2e485cb168a193c1348ee712fe25f44c488c5107e190c3c887930ff632040158029023e03c407a82b10fc61944ae984c90076523454d55d3801a574ca444c81973a1f8c32e825f0755190e2e580e10b92204c1da9337294a190c3cb805f1b420b440158c80914300ac26446438c22190c3f183792baa22841a982b71e9e2712aeaca051e9e271a06dc1310b92129cb1985cb01c206f487280531c2a2d14327867d220206d406d88130f221e4c32e8b9d0fb6154e08e82fc81b719f432781bd01c24404a7485a7036a50841da93372a0252743ca82b305920b2cb1f865d001e036c36083f306421eac4c2897d15de2aa4a9c951f12fa2aa42a99578aa3f28e456d89baa93b0bf419083790f5625fc4c288c515de4a14a9c5101add20edc3d1951f130a5ba44638aef1a0e529a6c5c00d0c4e362a7ead697294d3856098879d1c2e5bec2e585c92a021ddc978805b294a41ec015811f26d2126426487e30f2e3f9c00686512b0a0b4406582fe87971e8c4bf8f2f079627fa1ffd2d5101d014e0de90e500a6501c34381310b9617242538515093210141ff44998f3a1262450d49d2d8a27ba24cc48925e2016c015936108c21322029c1bd0d12439434396330262014c2e48e15094e1e8c4bf898512fa253c5778aa909320ffe19089ff0f4625fc4a78f2f220253fcaeb8fd507fd12662e495d51e5e10142af8567007200dc24c8a5313fe22843f182f505e6468410081c315722952aebca371476)))) (q (q (q (ReplayFast.packedGroup 6 0x2e165d18a25136e36643c88a3514b614dc1c083bd057a3154b7a88b91176186c5cb8a53170a43da6ccc0530a922e8c7c98a251b32207c3e1833f186136664db8a3514b614dc1c083b72dea315415e86110c3622ec52986e91b313e4e5d189ff1f763e4c40f8e412a053e4e5d1854900a63eeca8185a50686006472087c70f2228947de86e9246a263432c846d0366128c3b4877b0d723e4c9674fbda5fe0e047de87d3146a294c29b8a5b076e186c430904e9f7b26544c78b592cce3e447de8a6caa072894979c9b725fe1f261c089e90f92296a8d8c3411fd12e8e4ff90d10f3215240298ba312ae4b9c8d891df2a060d0c6184f97831e3e5a8d8c4a3094a429428c91b0974715243cc90d125e616943de95030c162e8c31292352ad12e8e30580532dfe172c5d187950596368401580290e1e1724a7b8656adff501c6f68812adfb049c0a18160aa070edca81569f8f2e05fc32c5503aa064bfc9f0c38127c1540e46388bb146a527662a89b6a7e30d0c7f452f38f323c1c405828f1a49434640c8f0716221cec692cded07b532a615e83152d3d315615e831f195123c61d7849b081a144423647c9877a5be22a4ca590a9223c419f87c927b930c6b378a5491e329442a490d10f32014c3e387c9144a27fc52a86130daa43dc4ca893b1b3a284c62a85a50a6e21841598ba30b9515263e4854911e230c45288a25062627fc52a92ff13d226dc36a92f298631f242a490d10f3216741a1858d012e52722a4d50321a21e6402987c9186244042ce854914a227fc52a92ff13d226dc1c086d506564fc2618c7991a491526a81856b0f9216c44fc8a2713c628ac1c086d50c262a5c15b8c31132a26c449d88af10c20cac83a8bbd0c720fe42a455038f9223c65288a2514aa4bfc51a89e90c2614dc8638a968f93434440c8f070f324ca4588873b00a636f485a87c306260ed46168f2f2a0628245178a63147e14dc15e885d0f1e2bbc46088f115b6371c3e45503a1a22064783879926522c4439d80531b7a42d43e18313076a1c4c6169503067e3cbc5db8995131e22ec68991bd2bca14dc67e82bd1986271aa81d0d110323c1c3cc932916221cec0298dbd216a1c4c6168f2f2a062eda85ac599007a05240a690b50ba1540e97f83db2a06052425385d0aa0726544cb886112a6540c29b8a37162e28e2a81ca27162e28a27a0cf41134530c63cd805318614346a818a59144a27fc52d83bd070243444f492ff1f765be41a189b6a1a3296c19f89d11b8e434445c56fb8b3241ec2c656b590c2091aa81d6b52a055a7eb4f8246adf30cac037901fa03e091aa81c9ff14b6296452886130702289451a85370b96038415e95031bfd5bd615e88d9117248dab64c5371d4a3c2c4d04ba3ad0e0be417d93c717455ad6029879b0f8e5a4e2cc90e4a64b3c7c75248f18a6e184c42e8add084a35d447886390e264c92b43c057023a023ab02c3430f8d2bb6159878d15da0be2aebc6132bad4c0e5288e1794b627449818a52824729445128a5b13d22744b648a52815727fc50986131c2d014e0298123015608443dc85630b96157c08e80b3153e5a42055c12300a602acafec8151689575e212902c9e4b275c5028a5f13de3c949c555d3946e27944e690911471559e4f586c313d9557e67489c48157048c02980ab0cf21eb43cd91010f722d123d6c67b297219e4339867b0c9e3c743d6945714aa32347d4cf9b14a6186c7d489a32cc9515e37887469e3b1f8478e90b6815702ac029955f0f36515c34286812202167452a8a5b0e3227fc4f489b7079a2a64a46c37b16453d867dd89c71ec25232aafc12300a6515c342868114aa29443e685b114b653f638c8a252953284c2f18a34a05b40b42aa5457815652e297bc9c91f122782055c05325ee02ac3429457269f0774169934ea5ef014c97b8122a69f294452d89ff0e32184c54c89a31a264d3c3358a131276109459586390496059c15e90e310c1515e029868521c94bde24c8a549cdf57f4b2440ab80a6048c24c80ab16773c845398f9b1cdd2c4e3618b3a8157014c091849901562c4c790ca5114b63d844e84b13940a297c30995d28933206c9db4123824653f402984990cf6559ca7e805329521262490c92123851266a7e805309323c842ca9457162651042af4f2180a6048ca7e8f210d0a559ca7e80531e421a14aeb94fd0246014c79086850932167c309955f0daa4bfcb0292f721ee0e044ca893b1a4e15940319677862a39dab3acaf115b1557e50289d713de557c7c44f2194b23c84528555f8d82535a790d55f00a61264a2b854b024616c430986d525fe3c844fd89e5070e1f4c4ca893b10c20b6c5de863907f201442a4c1950a913c864ff92ff0daa184c87b8995132e263c45d8d1310c2389446185410a863c846ba86690cd6278422d93d1876e4f42790c99512762ef44c788c30f321c4c38a8813076a27a485e8195033a3c82aafd4fd14a9126609194fd00a6515c3cc849916261a1424480972af6531ca4ed49d2bad531eaaf8a08a93b55ec97f960514aa1b5487b969f13292c4e029879916255236b2a8a72a8af53f41eeca5907ba2942a14c28b03b54ba6538871914f142d67f39428a00342d44e0412380a64004a2b864f02461e64a634fa99a263ea49744b05940a28ec53389d728aa2c12091d4570c9e) (ReplayFast.packedGroup 6 0xeee1dd8d06accb17dc4968933105620d41dc8fdc80e301c42ab563f8db2067459455e3818e295aaefc3912df1478681191e0a34b00648d240d581f6035247ac6f911e9563e315958ea79314e49e455c18e9658fa96bc79d25ad38a63138e28ab5b57042af559fadda00ba490c3151241035673880d4aa675b4c4f454818c625202612c45b184951ce1639472a9ff577c2af536f839a4dba84ac2c721294b2616992c8839f187c0e74c9b805a326aa7ec79b2a6551161669444a82b186ca0a54778bf6172295bc2b7256d329e15a8ca6893b1cfc24e4905920a2b82a0fc2b72bc54f6e0a8959ea7730b249dc533f8f3a4f6a856c26321594b9e3c894169d8718b476151a3869a507a884c03b267d134e2699108a09f10248d14f959056212454481cf104d3e0e3788f94839f1c740e7866a9c671c6c5444b038e4e074ca50498d8dd22632478c043042d114686381ec875f0c8466940c780a611447198b0311e2031c67b90e50f3616643e385c923be4b941d784a4818f38cc2288b0300a623c4872879b0b3216342c487c70b92118497284bd1f060ebc7c280c7203741ec2e54f838f361894378901b0f2e01740bf82d091e338cc2288b031f0623c42d880530f9a32a452a94fd14a132a631286f10cae413c32c48f1960638cc2288053195233dc4788f831c6629544ff92b9946a1c649734ca99f0611445818e3300a632a47d4ca5513fe1c6437886250cb2063c54c89a3115e27a47b0c37b1a793c067b0966099533e0c6548e3314a24bfc4ff941f144a535451a8f0113453e0e6548a5a99ef189437883d50cb12c0e7198ca900a64ae47c1879b0b3a403c2c6858922020d0c1a0846108c633dc5814f7f877a2a647bf8d069f0738cc029845119524ae47c18a5b1f3651dca7f8fa913fe2a644d189a11176253cad64fa9a9fe014c2288ca91c664ae47c18a5b068259940da8fa8accb1724a95865b0cbe1e5438291e6ab5b0d047f487910f2617249b984a7250a3abc3608e012c9153fe0298e3319524ae47c18a5b1f3651dcad688f18b4a172497288f0a8ef281453394770c363e3ea7f89a09f0727fc7198ca914b63e6c54c89a1118a507c7c189e51f1e341a7c1cca91c66296c7cd8a9913464bfc51285371f054ae6b7d89ff146a32a4719941f2cca4ae4a6a56659482270c5368f910c365992b7dc5cb0f365bec8725701944231544d856ff9482282c4e18f912ccb0af48518c54abfb57943f1811f07555796274870cab5b4d3c7d452e795324ae64d188bb293948f615b8a991e833d0451a516993c60c54af250d1a93e289285ac81b24d5264e40d89929c67114440d8b44995357f422849938df61f722a4ce331441114691e84510f361524029899323be32a43de8589216a4b9c88085c91f0a38642318c171ba942d6029854908a21e6c91e8ca90f7a434440c858d012e264c8ef833f062642d2868d2352dfd42d6b328a0b1406271c1e181cd2b5a3dba67bccf70b9132a622880530f361f042cc90e508a1264e91e84510f3645a452c89930f7a44024c9c99308a2014c3cd87c10b3a4ae24c9c4510a921e6c654916921a2264a654d23d216a1ef465450b580a611443cd87c10b3a42d452c92b9a572289285ac79b10ae3c1c994873b216945a691e831308a21e6c2a480530b321f042c68589012e118c2309701103e172467b86250f2e0acc02e800f02fe061432d865909061b0437a86a510260ed48b482052af6531cabd8da79b4e28144e38391039a0a7c4904da79b4e43da67bd6d11baa13249b48cf6ae0311443cd859900a61f04654c81919522962b7fc58d0c4a1ba43cb865900ba05fc0074ca9a47a11443cd858d012e32a41a194b89953296c95c89f913c64cb46544e298cae38a420956f39b8e276ab32ca5b14a659944d188bb1f2e4bce6e389d0a5734bcc4ff523d88a2152471c90e4a3d331a44db50d180a6189491a8797163a05fc168805f00ba2e842338b5099ef13a432b4aed99ee2bb2656c5431959400e0d791e89b3319941884be397c636626b6c1cd063a35b46614f97836a0cfc8f4820b040e0a9c0ed4aad937626bc55689a8974f01bc48588af174e3e5c1724d998c4a1ba432b86592a56400a5e9cbd31bb52e161a187ca8c8b0c5418f89aa88a329644ff805308a219145c2881f0a92289451a8c310a6e0af419f90d10f8618943c99372970b27fc0298549170a11443228d99144a28d429b82bd21a1366631286e90cae1964a9581b7035e4d42228c6451b322e144ff92ff144a28d44f48a5b1426295429b83bd062a11449e082469b332e14322854900a63662868ca5b2cce294c6d9c971134136664ff8fbb144a3ef45f1c6250dd2195c32c952b036606a49a846458c8a27fa3a8c7991b7a206495c46458c8a28945c2854900a6434451a8a1314aa30c429b82bd08aa06d496f8a530c4a48f2322c9ff144a2e142a4805321a21914312838125fe28d44f48a1314aa14dc18a83b708aa48d458e8d99031e14845f193c10ea25bca322c38125fe28d43228db29f073e0c43056f59176218430d9284ac5706bc58e523da46a2c72827d52b1f27355c8cd86bc9b330adc1c08b1d031e2cc45f188b1115e48f44ca874f15292e8e1a187c2970b27fc029854917463e4c5c285a506821f1c3c8879326e6172c0708a5b13a20e046ff962b1b8d)) (q (ReplayFast.packedGroup 6 0x12643098a510ce6186c3088751212638f23a8c6c10dd229ac9838a6c8e93186c06385e50bfe18047e68c9710321e6445b861b0c2242643a4875114711d2640c87990ce630e43c48611007a1d2466f89baa133184c3c586111e5e298c4e98c0d0e66371c7decfdf1171325e30894b313da1d463a4803c815702ac4ff42198d86437a055c13b144a02ac64b80c70bca1d4410c89e5148228ec9b889a31176371c4e68f8f2572359c9a742198276289464b80c70bca086471eca5b13a2525415e968c843304ec0638a250156325c2f28e3d14b64ae415e8d6704313e3e19f80c71d3e1eb40da900303b6080c8d082ad05ee09743ca90929c7b29cc7c793708ea302ac64b80c70bca207c4f487511f7a0d046b385a51d161f2c33c954f1fd9325e0558799192e205451a87cd0b6227a452a8b271e3a0af474a8a510bc643fc509833f1c7941be4dc8cdf99be341462a4c97818e1e6405585e5192d2bb65b48b9715da236264bca59192e28d429b82bd20de373a64bcc9718613fa684c89cc992f28d44f48bc50b4a14dc64b89b68157031c05585e5146a14dc9928a5a9f7b28d415e82188ea326dc51a8537192d02ae06385e50f3217fc30080ab0932279498a803d1e820ed497f8c9725b226ac18e8ad7138902ae40c80c70c021e642f289e9116e02ac7de88190f3222dc3a88673146e274c3b78a149f7b031c40c8799116e179443a867f0f860c4c7de8a3f13b6270429b910f1b8d3ef62ff860110321e6445b8fbd1e8200f27ded3ed07b60a047f486c10efd02ae05588190f3219fc3e183131f7a1ccc40683b507b60a043bf86c11fd228fc15e92d89fd343dc4ca83a7117614dc8de4fbd9fd228fc15e8fbc9fd318c45db8995117646f429b82bd2de93ea68f886cd095d04ee09d8a569e532aa46109125238615cc0e890b899c729943788a6c97c703d40934b858cc643ba441c6811709086629b888311b222144d08f291d4a287a09dd5e3043227fc09d8a348f931bc47c1919b0d7104ee09d8be30c36184c67187c89e8b32a45294ce385a63eec52d8a510cf63ea452947c985a63eec3c48a250bca1f246b38a551e8a296a3e4c78b05a629643e489b697c704ec30d861317c6264c85a8f2e97c70b4c7dd868119c6359c5288be314a5338e169950314b104ee30085ff02761844309861b0f32205401e8a5114a61bc439f94d1101904ee6718a250c0217fc2f289ff146a16c409d803d14b21e6430d86130f1618445288a530e7e20f66188343076e3fa47ef8a13122a3ca209dca59146a29544db813b0bbe20f2671ca250c0217fc2f28fcd13fe20643cc861b0c261844671803d0e763d041408a510ce63e1c6e5c7851b961dfa7e6c819132649ac7974ce3807a3f346718a3e9f9b0e04985874914a1338e67189c08e931e643a48f4190321cec4064219843227fa3acc1d303a258922a9d67d12ed08662a98a2504321d626b3c5a500321a1476d860f029e051471a475994b6295438c923c8433578c2a98a250eb217943008f41043228d23b5c54f05bd08662d8821906f614dc3cc8a59102a3e1c758876b1f9a11546b387130e2a2034b4286f107b61894a684fcd9e2227223b5c9d728aa1daa10cca59102a29547e6837b1e2208644e94fcd9c82294450994a9076e0c542128f29122a24745ee883f244e18e27a0d5e3144a17947a04fbd876e4b627a0ca35136e338e1bd8ce29d630d0c7094c1f8e2a28a22a9c55313fd1f9631287498dd253422a9d5e3144a1d642f282d30aa63a7c7dd86810fca3ac440d8e41234642d460f88cf0fba1f841bd8bdb023e173c28987491b961e1414992249d6328fcb648a788fcb0adcb7f8f41184d154eaf187590aa6264c52c4553abc61d643cc8a25056e179475888751f7a2b5c2f28759056e28947de8a5110320b4c3ee926b0aa61b0449b92f7084a1f927deca3f279e2872758ca350a6e3ac22a9c2d30fba49ac3608f890aa53dc61bd82b718d225dc4d44eb186f63ac25d1c25b0f052b5e40d8681174521d633f85a51b791d664ff87590f9a17941698fbd103e28d47dd8a251ee22b5c43a83430cf61f2a7dec7590bca1e645128f7115ae28d415b853711b2295448a8f2914263fa41a1966e95af527c15b8cfd14aa29444c78a968eb327fc2f282b70eb2289451a853710c2268c7528a5a8eb31d642ff8601144a20643cc8733101a3dc456b949f056e33f44c788ab007a294454a897705021b044e886810efd3dc6a4f83811d630adc67e88ab23d12b5e7c385aa8eb30b4c3ac8fbd14491d662f287590ce636f45128a3510eb0e0415b853719fa373c455845518d22b5a3acc2b7176e26544c788af1176344c430949f118620641698a211452289c4bb85410aa65c04720949308aa35d45f7872527a119861de8a768277187c30e861b0c2614dc7b886dd053a408c4ca8997131e245c4b588c30cc215dc2b985071d6204ea283c50709f21d6209dc13b0bee24b44998875106a3f341dc8d068cc3198492a4f7186f60adcb7c85dd2dda59947b888aaadf30dec15b853718d626544c7890b122e230c7d5882d10ee227c10b8fcd01da04dc2ba566586f60adc29b96ed1066212445588af10f2226c41388c31842265410b8fcd1f664654b3256ed90922134413888b00d20b7c1718329034159961bd87d3112e138c15b9665026e) (ReplayFast.packedGroup 6 0x13b48edc341292600b49058ae10a261322276c6270f4202aca0191ed0f8e01ec2d48ae108763ad432f84ed23b5530607f8799058e0cfc7098ae10bfe1804400803d06ee09f4142820292334f9431487a101560fec5e98f8f26d206dc3cc87a101560b1c07f8ae128e6179430082f500c2025c0588f7523625a7448c53e58f4202ac1fd96a917a54536015914ca66b295474a8a5927ca27428a6c0290e1d3e3e3cc8d5e9c7f189416381af2dc12f4e3d080ab07f60b1c7c78e3f0ce62f4c8a693350c524da407f9493213a1bfc0db839d266e56846f85493858e2b8407f8eb928e60bcc0305335a952524c00681af163e00ac1cf80f7266a2f0411383e300721324a605493a952524ca4f54a9805206dc58f549fa3d600bc07b9472a29b2f4c1fd8f8f1c7e19cc3d080ab2006527ca4987910c4e1f1c2d4914d087614b40da91db1d6a5562a4fc2c723d647b417c81b72d0e51caa49c6fd29252f4e5128a5b0a6e38fc3d080ab07f64fb437e86730682400c7c794930f2246c45298fa117a5524e32b84e7292545368f68fa78dfa10ec67c4e3f9f1e1e8405583fb20ea0b1c40f8e3f1f4e45346f7ca7914e629b44ee8def2b825276a84938d928633a28a6c2c7103e38fc7d383c31d1e45327d3c33f233e1e447d387c29c7f207c1a08e3f14b628947cd853714a62f4e509861b078611545e94f8f8f4202ac1fd82c70c4a3e3c33994590dd243c432c81af293a45748f5938d07c62facaac549d897a524e21a96b69f1f0fec3d080ab058e18948cf937722ba0ed49f68f8f0626453652d9495136e4534a6a4f8fa3d60b1c8f682f9036e5a1c99a802f00fe3e3c2e753ed8682443a9bbc6250de612f4b3d519f8cf60cfc9b9510f858e47ac8f682f9036e02140174e3f8cf238fa83ac7771ef20e844658b9d0e0a1c1c07b9335175e42541138ae307c53de637888ca8a4f1974059865887f728d451285270f4202ac1fd87131dea27a46958a5b0f323de452a8c9310322c44829d32926ed3de652c8391174e1c7438d8a95132a263c45788bb1e1f14dc15a8315224a33f416f88590c3a187c8294d2b8e261c647bc87231f42295452986e9131a196487886b70d7200f412980fd1f1e5094167950517d6053c6954ef58e26264c3bb8f0f14e63e6c31286f11de93c3e3bb87130c621c5438c95c119c6189477acef50d6e1ae4a958225045a2b1a77ac6f10c4a19e4738c65708764e921fdc3fb1346265429389e90f4202ac61e8a5b0f321ddc52c8a95174e3bd2612d09d04611d5e1df829707dd0fee4f48a2507f6344c6e08a5b117614dc61287569b8311646e043fb93d21e8405585270eee296488787a10156149c5128ba707f631e68b189d0974f1b043628e7114a50fee1c887990e96344c48b88ed0a6e19ec1fd834327e2284c22a8e551cfa19bc52981c3093a4f7c00880a127da105423c43fb8722344c457890b0c6226dc8cf832b18f22e9c634907507f6177430882b918323c3a1fdc45907f619a29f6cd13122e22ec45791251a7a063c32d86110cd219ac5a084591519443e4f493ed221d51663398748a7db1e8405587991deb3bd452a523da47a00f2887c5271176289429b8a5b14aa264c52c8b85856a0c545c2910ea79f00f487fc60107b2203a84cc2b518d142060bd81daa07728bc36086c5145239c6312849d1ce2238e580926d00791dde40a93a28a4f27a45288a35144a42642938a5b0eee268c434c3c329a91dde309853721fd1d5e15a83c3062a35aa293c52714a1178e68994588a4f27a43bb87a1015620543ee845d0d8242642d88a251e5e20543cc87e70f9a28d452a8e9514a614dc2f194a90a4e274414f8d73207624dc5ee82b905762cb44a689671a7e3abc3ab845b08b213444714527946a14dc0ee86851c821f0c4db8313056a027c67e88d921024b7c49b88ab10d22454213845b2c7e3bfc2938f74a72b0a5c3aa477793d21ddc52c534f87b249b23bbc77714a14c56580926d25b300f424ec49d059e03fc899526d81fa08bc97b4777a1324b6452a86d50eee49b297bc0370c024bdcaac47778daa24ec3098639177a242c51a853710c21ddc15d84b30bbe3362985c5a5260f1a14b0252f7898a516a96cca2725b228aa24ec73f0456127431584c50d7d4b661c8861314422a5c06d899512762ef495cc195244d48f63009504a44f344c45d82b5224a21842a08543217220b4334871b10b142663d080ab2132489640d91d4a13327a484c8a58a3d30c5445d8917224a470c18596270ae5426651a8a252132296c52885370c26443e15a83c3062a5ad2716c67f1c5943fe15a8860a1331e8405590058f323bd6649881926524ddc77a4fd19fa22a527e6c2b525f93e3e262822d001d3bd640c8c931f823c1a71ed6df146d325eafa8a308277184c09d4b8daa5652f241ec67b21251eb60da900304fd0f5637883d52a0e33da13fc20b040e09fc0ed4751971a3322055c0ab14ad1d26312900482770af49ca40ab93fe02ac30d86130f161e2406385e502761d243a889e9107a29443d68cf714da57144d18f8f2de920f60638ea10bca186c3c586112346296c5298a591d4a3f7c4d047518e9227a43a88815164e3c747974751818e18042ff85e5146a3bd451287990c361e2c3088a53007a29641db873f1fbe20f445c949c8e93031c2f2874913d2))) (q (q (ReplayFast.packedGroup 6 0x252066c0910c52189c83a8653014a1e6c0078ce30bca34cc066834512ae4b9c04b951313ea277450f89c3062a0ad40e6801300de3282066c79b0c4e18a400780ff19c617e43ca80a725ce018471c8679019a482c6ea92e51f0934ce052879b0ca602443138629001e338c2fc85e50f2a41d473d83130686482c8d680ff0fc60e9404a8061012e296c24789a31a663bd615a89e89a6722ec9b64ce3ada21632048c0a50f361e5c167907519c6167404896930bfa058499e91dd2961338ea1180a50f361e5c16782cd0ca6532c2f2879b0f2e0b3c166800f056641d431894b10d822e7407b85cf081a163c04b8d3314e627746718ef5293934ce7cd8d3313de275ca238a669a6734cc1e189a3134a22ec4b5830b19d20c544e254b1a96207de0fb87e329f712e456154cb8f36003c2c494c1881a1722a11c0a50f361e5c16790750cf6508c2ce859901224cf487285fd02c252c48eecb9d074a4772a58c6570fc610d456154238cf61e6c3cb82cf059a39ec3e0800f06860244a1185fd02c202b42c784070cae2e743ed91dca84716242c6840d161b41ec2e84653814a1e6c32982c71d3a305c3cb8e9917a6003cb4480ff19562e842fe803d226a08ac7e191eb073a12f458686ba8383097c0e053e58506082286ec263076534ae3cd90dc8ca734ac32983dca6ef1664927c6850f81117622e87dc8ca7029492787950c5618b400780ff26ee3f0c3298371045617f41f15377a9822b0a927c79b0f2e448616682cf001e13140fd90a7153d34ae052879b182e0acc890881f1a56278c5158a2f14621c641c883c3062a1e843f68f4716463ac44d84d2ba242207c052879b182e0acc92789e914b634ac1e195df062a1e844db8eb129294c3e1e187a0a49f2964890d3771a331bc49d247a19a321fb22efc4c30b9d02960528a3489db06d4a2f43fb8aaa0b0415f9120814b177c3d080ab200a0fec27680a526051fce53c8ffb29250fee1fd85df20a61fcc51250538f32206445b47f387f6177c24c80a50a6e13b479787a10156294452d8a5314b20f0c39186cb0fda51b44d082c1057e2e5c4a787d10fa64984b1086990bba0de442684a724164ee441683f3001d177e2ef80a509da1e8405583fb0fe6414c52a91b321bf3cbc86f4b15962a29aa8edc9d314c6532c52e50df9d2a2fee86f89d0962b1c5486f89da8bbf0fec5128b150bbe4ee258ac53707f60cfc05284ed0f4202ac79782c70bbe517c17c81b1293e51cc01580fd28425a1c0af8e3514a22fec50945df8a6e029427687a101560fec3f9905323663cbc1a685b106f247ac2678a510bbe295474a8a5314b24bf46338b151c0a0b0415f841f28e208ea2efc53703ba0b4c52a8a530e2a29643e98e05261e177c65d8995053a251420f8861109a38ac8aec2c11059414e1d08e79902a1f823f9c4ed0fe60f72681cd0314e137c653989dd2b82437a3f9c4ed0fe60fec3d080ab07424ee481d47f389da1fcc1ee4d6785ea0dd23f9c4ed207602942768df10c5e1e8405583fb07423cbc163833f28be0be40c781b128e6232cac896870d82179474f8d671cf2296c8f98f9b076a1fcca3c89a3126e245c31d94b09be31e8405583fb074202941638df101fe3f0c3cb9473212a094c3ef87b105ed37c61fd80a509da37c481dcf2114a93966a6d8a649be31e8405583a1058e517c0d8949f28e6232c27784e901fa17248ed800e814b1e8405583fb1cb2368c0528799093a20648298c2c9b470b1c316822d27ca508c39a803d01fa0dd4b5691ea814b0fec3d080ab058e02943c8933519563a7c3d080ab07f60b1c0528791266a37c465581511b46482a611c455184532ae07f8653249e1742604c0a31ee902961fd8e5909da1e8405582c727ca30248ae80ff1be232ac05294fb20764cdc5e054fba3da530625e920a984714dc611549394c629e493889da98131e8405583fb1cb24f94163833f156e45746f8949328be47b437684bd1811524e07f82c7014a524c17a8beb2785524e07f80611d722b82052c07b014a01828aec7a101560fec72c93e522ba003a9f2c7370456508a8aec4c507f639643d080ab1fea00f41f194fb0056457299ace99001d39663d080ab1cb245be24e8a9d11c5396627687a101560fec72c862b0c5a2f4c1ee503b81fe0b1c8f582f3097a018475c85d09957576c0dd825f1f852f4e1d08bd31956003a72cc7a101560fec2768e5907ba08b400482c7074247cc9dc837501ee2a7cb3695832d4939663d080ab07f60b1c72c933520760bdc17e83412d0e0dd45e0822b266e0f8a81dd1eb073a12f481d800f01fe2c342e8916f29794cd63d080ab058e4cd40dd95db04c2097cac1836ea66b1e8405582c7036240ec00780ff161a4f0c8b7860f297a2fac927c4bd23d52c365868710a077131481d871109de48d47fa91db9d76183a81dc4c52cf5396616383a1164e396492782f69cb30b1c81d81bb04c2560c72c503b83622f4e46586f72b3d13b63d080ab07f62f4c3cc84ed192620649948d5d0c4e18a401e8f8f8c02556248cc6fd1c0113b65e987a101560fec83a8f8f27ca189c314891909da19e433d936923b64da4163940305ee01ec1bc933515c21794a728ba714a924663d080ab07f62f4c7c79075036a24645158a292076272c38a949c89db18a431387a101560fec3cc93692982) (ReplayFast.packedGroup 6 0x16043678dd90362069ca4f862f00561044207808f05f20de452c8cb50bca3c0698c8d679f721f4a65ad4fd0ba1160600e82c71d3a3a6413f8c8d0bf217f42c0800f007a03fc030822b1acd2cae61389a3127629445958a12991b0b1c74c8e9d0f2e30ee655800e971b2e34048476b856a0e441e1831517162e5c45688d90ed61f525c6c681244a02946b281e296270b347fe4b0d837e09fa329ca5b014a02443408d6513261e6c3298599178a078a3a3c79b28b2305c218933c8ca7029404886811aca264c00e8f9703c515f62c4858d1fce2c321eac79b0c4a5164374952b21e232d465885d083c7289452c89b713d20f0c15a95de8123194c81d86530122078c74590cd14e60f5464641e38ca6078c00d80a50122031c2fc85e50f36539c4d188bb297238e42be85990cf21f0440f8cf713fe0ef494284a108960332250c4a3094213ac298457d8122031c2f294e71346194c05289a512d652e4689879b0e3215f4589864f1e02190c36087472a4d15f60488653018e1794a738c3b0e32268c05289a512d652e468985f90f3615f43de8f1d0c861b04a938e9d0c4a2e3480d4643ace2190a589c79b16261f0261dc1e3014a024432980c70bca539c4d194b903f2344c3cd8c3b0c9e3c0440f87c50afa549c80dc62512da55a2780c64f0f36431261dc79b0f862c4e40f8cf72a4d078e3298091014a1e6c2ce901b1626282c8668a7313ba5a6c64683412362371c18e829f039a0de474e87c714ca22e445e861317ba20ec5778d270cda078c5da844b031e573ca074b13814a16743298091018e17943cd94e7134622ec61d8f0106821f1c5898e39a7162812589c2d329ce26844a789a31a2622ec49d871922d246b41de8dad2502184c71c92850d862c645898b292516083c87193249c733a7471c51ada65a289c7a392809c731c648b48dad17e6184c71c5169938e49c4500501b814a167432980910f36406c74590cd14e632341a087c70d160f5631283d4a037194c04880c70bca029461d868b203641d61a0900ea037539c4d188bb127e24ec80d9661084a3eec98b4c3b8122194c06385e529ce268c68980a50b3a1e6c83a8c3b0682207c70e864f218b515ca9350758122194ca5c501ba65a45a2329c091014a194c2cc879b178a38ec52d80c70bca4bfca738ed9934622bc634c9ff144a26dc4f4837b18d138ee3428d658686403a6a9cb311aa62a52329c091018e17943298ed913fe28945288a5514b626dc5098ea5077a184c18f82bd1aca268c9408e3b264939be3098b290c7a1b0420a8e6e9db3007476c8fb18cf60cfc3d64ed993fe296c4db89e91d4a0ef4a464e3b8a7a22ec88946538122031c2f280a50f3616741a18e7b03ba194c1698a5b13fe28945288a5514263a941de8613250210944d1932503a224ec31e86390db2438a71cc44b0b1e029c0078d2712d9194e52d89ff14a2295450989e91d4a0ef430992811b0e268c4d08d65089e22ec46293d0812710442e74091814a194c049859914b602446d285e52a6e4dc26d2d0e5014934ce51489cb288e278a660ca6b13e6511c4ed40918ca6024405283dd14b6207c3cd8e13067e33042f2937113422e5c671ca5514b2294c47489e899830294b49809381220f743298091103e02943cd87c10cf6296c04985e52a25024e052879b0f8219e488040918ca602943cd80910d9e024c52d80a50b3233042f2848f134624ec5288a53144a295481b8a1299835a4c0524c2b94a608ee1e180cc8127194c04880a50f36024c10c85e50bfa02b42c7844b047512ce7cd848f1346344c5f8423b94b6123c4d18d131f363cbc3344219a036163206fc4a108164b4a066d07d1981024e512865301223cbc05280931cb2037c066823b14e6277453695c1043108ee2f2879b096608ec16383a119c60bdc0dd8261119508ee27a823a89670c4c1a0823b9cb23e6c797848f134205d48aa89a512d6268c457893b18561b0caaf863b1d4e0ad477f84b282eb49c44ea40cd8f361624230800f0476338c066817499c70e8474940cd819a13d618a8fb084771e6c1898341019a05d64fa8a7313ba29b4ae0909081bf3cbc3cd868b14b61f1c7cd831306820f0c06685e5091e268c45d8d132d2a19a45b881f2819b0f0c2c68097019a07ccae5830e819b3e6c6d240938ca60244797834d014a1e6c2d8834314b63e6c04982c707423a4ca21879728be003c76c8085031e06c41f98097293e4d7c46584cf0bca1b0424780cd134626844d2893b1176253c4b58a530d360f0c06f8b2914bd037e3aa8753053a13d425788f9114a425c11d81750621024e3298091014a0d0c807868514b61e6c3a0809301be00342078ed90b12025c2f28ca1891e268c645c8bb12af0f0c64541fd8fc613c456140df8f2a296c3a0862f031644042f285f90bfa123c01e922f1346163c45d809712ae173c71d80f702be037c0fe9597076a322e0f989e892af179424789a311763cbc25385c7019a0ddc0fb83b503e507deab389ee83e70c5464540939f3602941a1900f0d0a1e6c7978797059a003c88085e51962123c4d0894f03ee1b046fe80cd14a6024c86284a70d36037c2e7820d03fa07cc1b48290819b3e6c24789a1129e1a645294091812203345124091812218a4313879520ea194c052859d001e03fc570920b0bf2160426480610056)) (q (ReplayFast.packedGroup 6 0x2654671428f8f320a3c2d18e29216742cc2af4e298b461f0486d83e11f0e579a1f0c68b0c9e157a147c289050600dc966828f0f3245a48ee83e10b3e2d0caf387c087c31e641f080370e260a3c9668283051245a440785fb08d600743cc87970566477440785fb0bca539488682ef058e0b344f4800f1c521c24a87922d0166157c20987bf0b8e08049bf8372a45b47748d98f2f003a1f0c1028313031e06fc014808d0ace105431f8941116a0e4416e4e298cf610dc58d8e2885df477400e879923b646cc384922d067e336c10080b305de159a8edc67b1f624f54168510d8bca30c416382cd221a003c79a84370b8e159c660d1c106e50f8601b8713051e4b34141828922d247743cc880f0bf6476c8d080370e260a3c9668283051245a48ee93690e121e6440785fb0f2a476c00e853301260dbc1bb85c707c2336cb6191ea87c30a0c1478cc1238202cc2b34093a6d200748d98795006e48b419f82010302003c1f08092a45b17942fd967f29ca27a418a82db256e0384031917ea3b748b400d93690e12476c2cf94d70941476e29991daa3bb13dc3f090b32382159a8edc7950bca30c4a72936906de0ddc384910d2a1e0de48f585c709e2105465d8a52a2d31e646029169235b1e5c02c805f22fd46862cf924ea2ff534c2b3516984221e6440785fb0bca33ec5a1801d22d219ec70982051f6259fca7283130c9a159c03189e914aa568c95b51698f3233ec5a18211101e17ec2f28c31acfe30c4a724b438cf22d0a89bd10708aa1e24648510d9e5e543c8d989d1198627a44a28bdd1a69441e22a81cd0646027c8838ca483e722ec0f950e5960e482a871c037001e0b3c6124d439a861faa612cc2506ed43364f590c5946e39ac4dc50b5948227d473589c2a0fb574c51d503b844a1bbc35c4e73805639ca38bc6150e2e334634c8cd10fd9406e057816302a53ff6322930e9f4f00ec01c94890b913e5e15a89ea9f0b3e6c52d4e718b9603dc5ce8e709ed7174407f836926d21e5a7a8c45522193d36166943906de0ddc12d96be995732ac4e04f1d858e47acaa5870e9e0731d45334d1594f229c44ed8a6b2d823454a84492194e627d44ee8391053e07344904f0194f227cc4ed92e909ea0ad40e687a09cbf5a9c4bd4e37856a3c0a602c2cf180916161e182b5039a1612717d3df03b606a471b91a10415388e10682909bb328dc50a963b13a5369671787ee9a67096c1ba4cf984c206fa660c03700760a24966837706de546c1024cb595c2089c10e9594957b2c6c55e86569963506434c4cab937a0c0c4dc423b88aa08ea5d0d16b07d52c6e32d82610cad031e1a18e7a814b02943cd80790bf6031c5d085992b0a1634225846308c22c6c40a8819189600f41eb849d27062b84389800f059a2e3472f91b31e5e0de40568e3b191a2fc44a28b152a62294a58acb1514e132368d991db14bd312e01c8ae707b249b4a034ba1814a01e42fd90e49657305c8b6836917411fce53986d514c91d1e99889f48b0b1c643d040918632348a03cc079018e17940488a5b184e103e4d183d59176078e97989fe82475bcc50440918122048c24c80a500f2031c2f2879b0d022d9c179833f0b3200743d68a5b184e078c62589a083c7289400e87ad1d3a09fc0c78a510c262caa091c0a500f2031c2fc85e501221e6c0f1881b02461f843ee8de317b6047c2e792a70991078e0f182f3296e43347dd931d24b6271a179c6811ac9078e0f18a5a824742d4048407981220f5433f80a50b32103c3cd92250f8e01e416391df06821e5c09180df08c6118417982190d9e1fcc31785e50bfa00f40c0858506f247ac2968f85082a3c045368cbb14c91616163966d01ee25ea179c2c70f2e2c4c00780ff195617f42c2803d00c20bcc4bd412386820b1c2cc879b0c16189c10c800f0bf217f407f803d12f647ac1788fa680f30f5404880a50b321e6c33f87c7081e0d143a38079024523b6b558a2680f3489433f85990f3623b42fc85fd00f22e34007862708623d425c6c629257901e616780ff014e00f403080790e1625eca33920b1baa33e24bdd6c706e923b62c68589014e118444cd369257a003a3a3c0a507aa16643cd80910cfe1f1c2078345244a0c4c3a58747162623b42f2897b001e0b3c07f80a70f2e163c03086110896018c44c89dd13ea2cbc53248998d22376444c497b8c5613146588737226d23b6971858d176a5bda44cca2f13e6276ca2e8a63056a073421390ef11722f744568d351dfe3d347b543d594b60f542078da50bca309c4d18d13290d21b61e1907c87ab25ec052840f171a1e6c1638091244a0f545898e99191a17942fc85fd196a296c5128a131d1e26dca4a89d114a2003c6138013084a00fc4d188991276242c43688ed264e3e748bf918e996b524c007803d0e2608ac7e191eb0dda12f435d497b814a103c5c6879b012216741a087c70ce64c0c1638b131d3256044bd4b8d94b6024491281e3171a103c699840f012248945c680a5198216743cd89e914a6186c3b54b8d81222e3405283d5081e32d46d285e51bb3274492d89e8996b28bc5318a1d084a51725c6c81b08b9103e2078a5a8ca71b2c4f6440f814a1e6c0488681081e16645b38d6517a2206c0f14581801e02b4711440f94b6024434092250ca602943cd8b8d058e2d9c19f8d650f2e) (ReplayFast.packedGroup 6 0x10444aa8219243e11841b18cbd007a003c1eb8227059a0dbc73984c90b91255614785fb0b2a1e6488044118f32127458984108fb30e443ec82b5062a2fda147c28f20121e64049828f171a264402c8819051e2b3440a895514a930562d180c6959b1e640498b8d058e0d8c3cb86271f1e4da40588c14851f0a3c0498059103220543cc8c310b3e46cc61d8363260e32347978acd19c53236a768c8c959b2b344ea929313d9338e27a8a5f13de426c4eb4c3b8b3e30ec8d9855f082a29448a98add132e338a61dd1b30b3e0b1c0aa879721be3a3c8d98f2f137a28ec52f8a6713ae027c0e68c3b11722514186830f282a19b416083c1057e42e261dcbdd20c9104601e85ff0e7a130c6c085d10c565622147c059102a024c3cc828f10321044618cb131323264424e803d17f717fc39e84c31b02174407f8e86950b057c0908562932300e497b47bf8c260ad4652819b2af110462d191b306c627a44aa841088472fdc3ec44118722297c5338315056a32ec69b8e76851f024c02c88190f3200742088423093a2c4c0ed828f14aa28d452889e9152e191430986d50722265406d8990851f0b1c19f879727be1ee4147855e8847016440a881923661efc32289e907220ad42118955946a284c5298d4919c5108e79789bd1476286452f8a67150a32ec64e8e7708462654035908910c221240ca8cac8f7f016440c841101260b1c19f8a55146a284c5288a531cfa25544a2441180b220643df841114a227a494989d08823024c3cc82c70f2e104424e8b131d323e3c01e85ff1875104602c8819102a46cc30887bf08222b3638a8bfa882326ec51c8a17082227523dfc9bd1476286452f89d70c261042049c7bf0126014c3cc85a30f8e0d0c02c8819102a0d8cabd8acd298d1efe04987990f7e165410c47bf80b2205452c8c312012016440c87be84e309c42e54c3180b2206452a8a3513fe26dc5098455063e315404f88b9117a22fc45d8b9715de221446990f71c0e1d3c76b4be58c4a35e430594a508d625cc00742d1801600341688e98968700f496693e48127016440c88150f32024c52c8acd86c6168c52a89ff13d259bc18a8343018e1f1c52886130daa2a5c95b899500c624ec69385648127016440a8a590f32016440a88190bf61ff40498acd0c4a1e5c1598a3513fe26dc62a83b71f792c569438564959b29643dfc9410f7d264695c90888f7f28d44ff89b718aa0ba61c089911171024e3cc8059102a20642f285fb012628d44ff89b719c6407462a409381260ba40aa801d1f610ba68048c308127024c0aa8d9514a905562cf8bc481274f748d98f2f1629016602c8799159a024a02cc79901260164783880b0e7e349202cc799012617fc3008b430f320554556860102c208446f483ad23420074049880907b60ba414382810c4a1e5c35c86bf23b642fc2e38059024d0ba6108879902aa468452c8093101218041ed879902aa52945f28287050200746d382e919f61efc4a0ca510daa29523dfc01d1bd24bfc0aa80930f321efc3e18201031e06fc1309607016618442b3806314a218ec4a088b513d2191417047bf803a37a40aa809306261efc10281bf04c200b455a84430ace018c7148f3da1ee27fa67dc9790d7633ec2af4e29a5fe26544578d9f9b3e27a26d3c62d29e21e5c67d93d502fe46ec2af4b43ad0220320aac79901260554566c49d21fe2b348b6803c959b127487f83e1159a202a1f0c73d16010556049879902aa1e646f48e2900a60ba4108957b298e4bfc049854b0b620ed440483e10b3e2d0c3e292fb1e4a0c4c1a280b52baa1b549fb92b71b4e042c02181331e7938a63e087c31c27168c1a243e19c26168c1f087c09c270844abd94c725fe0d143e1868b0c9e159caa380630d823a3c9524de99c26024c3cc8de902a9384e7b485fb2c8a215a6f4c0930f323a7410882e91bd2167c3e080531012157c2b1899f2a2137a6a5280930f323a742358de90c4a25ccab44de9812637a4ae4954c9bd31e6474e860110120f6c14385ab15a33f6467d86ba8b5725b41eac891001d0ba6049879926524ef43998c2d0c020ba43408ad11b950ba68028093277a16ac3cc8733101a0f54994940b05d20a1c14096db0d8233ec2af85a314a237a43098fd69bd3294430982ef21ee27ec4e389f7082226b267dcfd924021afa049c799012617fc9ae880a955b168c86d48a1867e45421ead0431ed1024e0498799279e0f52208d1070f1a0f9a1eac093007a180478394852a990ba63cc8b11101a18041ed40938f32024c9de8de90e763d041408dcb0ce60ba42d195ac85d3024ca0593bd0f3237a439d95251e820a046e586810ce63cbc7eb82e90f2e0f54360841113f60bbc87b441188222ab44d6441185660bbc87b89c7220e27da1eacdcb0f0602cc297856709ca56ea174d40b0ce633ec14782e90abe159cadd87bf0822003c26493c71d250ba667d82e885df0f544ca42e98ace56ec046841111410a3e90080b2812700dc3cc828f10162034a9283d717ca024c2d185632d22157a049c28107ae1e64049879705de167c3e087c50ac61a14174834485df1794709821105de30c2049c5e507ae0a0470982110f324da4049859f2b5a1f02049c5e5012630c2709c2110f3246b467d8b4329ca59fc618801d0cf6384c7d88205062627a40c78b31115e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2df45c68f8f1e3b159c2af85ad010e01f438593690cad15e653a8a69147a286c5308cbd100e286c51e84550c360b1ca748501082a24544a293011be615e2403ca61197a1154534861b14ea27c4a198a9520e226544c78419122e344c8138579a7f215e22c3c05f00b206f42c3880716fb200c3fc87930f22017c2ff8c570efa1c2c07b8899989645fa403c05f0bfe01640de85870ff2200c6e588070f261de42fd85e50b623c741538ace8b0f161c59e941124162df421b889896fb017c02c81bd0ef217ec2f285b116fa0b1c3cb8acf2406480439d83d709d61e041538f1d8f4626144be8c2115de25fc7978dd9160a140457e4b7d81ee105402f8059037a1de42fd86010bfe179419087a712fe26144be8bdd172e2bbc6108b7d160a3c74297802f159e0a943c086c122a653ba78ec4331ce639fe552800e8b0f017c02c81bd0bf6161c5c685670abe16b4043807d0e164d9c32b4c4b81ee04944bd8ace960b3cbc51f8a1d14d6298c22a8df7183237ccb6c8bee8b0f17ec02c94e900be06f43bc86010bfe17942d885670abe018c2d6808701a2033c2c38c4b005e312c29783210f4e2614577897f1e5e2df45828c818552082c130878098970c843d3898515de25fc797802d1ce62a945868b059602376457e85010d960acc6254afd9472285cb1d89d4954b0b3401e822716020dba2c3ca3f143a29ac53189f30f4611546fb832d12fa409c6ee8c210e4a522a02fc58700b217ec73f8aa515fa5a4432794110ac603842d6805f0f221e4c52b864916aa2c1452c94e32dd21b1416d4b55867a4dca324c3212dd21e9c4bf8985118a2bbcab994a7076e52ba02fc5fb0b0e39fc552805915fa193c21b94110c925a442b185ad087e295c30085ff1046017a324cead001e4534314969e80bf017c07a803d0f2e00bc308864d0c9232045aa95a0990300f4406938f050609945aac379075a0bec95783131fae2c1473086c529c52bf602c85fb154a401452b4aa580b2295c02c85fb0b0e39fca7f85ad1902504421f8437281a1fe4552860b2c92003c07a8b9c954b01642fd85871cfe53fc2d68c81086e50343fc87fd100218042ff8aa5001e00f457e818503120c8414882932dd21e9c1db898513122bbc41f8fd4954b01642fd85871cfe53fc2d68c81282210fca0687f90ffa200430085ff00be03d401e8797173a00bc30887e304aa096c14881c316aa2a945294b55947651544f7866d16aa3132552caa503862ae2640d4e90ace021c03e9369190139fe2c386010bfe016473f8a572016193c59e8437087e504490580f7005e003c16681ad007a089c58086290cb20dbc78e90dca017016473f85fb200b53a419087a7130a2bbcab994a7056a5b5a73fc5871d6e17ec02c940d0ff22e3473f8f8f967a10dcb5b4e7f8ace157c2d6808700fa07f400745878b0e18042fd80591cfe1054a088f8f1e821fe43ee87e109ee3ef66fe904a9f1f3cbc7c74f41998a4674b818eac9cff161c2fd805919db53a452b87a32dd22614577895f294d161e02c8f2f0bf6161c3fc8f4129d2159c0318e7f0fc20de45fbca570f460c844bf8985115a2bbc67694a68b0f01649ed85870f2a2b3c5fb8415081618bc113836f06f23ef452c90710f463f16a34897e9f7b01649ed85870f2a2b3c5fb840b0c5e089c1b78379030e480c26784150bf617fc2f2854b23e642bc3fe8a5728721e8c149897f12fa26245ee8c21107e57e4a169435056a46641f88b3300c63f1408785630b5a02d403a8867106606745284bf78b0e01649ed85fb29d2159c2af80630b5a03440678bf71cff295c3d1898515de55cc95a94a697ef295ca7487950d0e1e8c190897f130a22b457794a7056a0b7c1708379031e1f8c1b786c1031609fc5fb458780b24f6c79785fb1cfe1ff42c38f41882a42c47c7458780b24f6c2fd94e90b0e46cc52b87a312fe26145cb8aef261139fe02c8f2f0bf6203473f84151e823e3e8d98a570f4625fc4c28bdd15de50d431c8a5f142a39f452e4f41901a39fca0880f7167a482c20a80590f2e4cec560836d159e10cc360870d04ba0a440e18a571d0f3cbc3d1897f130a2f74577863914be2ae452e4e7f80b2208c2c3c5fb0bfe11ac02c87970ace157c36785ad2676021c56784130b8e12e42c3802e9c53298c4f990e913b5381e7728b32882330c42088ee714d229844ec909113e110464bf898517ba25ac2084de98b9200ec01b8dd5076137368d98b97129e369ca798dcd162e49fa6d3ca7114d647c45314d95a1ee28044e391b913bd35ce5308a7513b2281c73f89f09a9b402c3d14d498d86456a69bcd0714112646041899099f71e8c4bf8b971a6e2964a768cfb18e227b269bc7d514c627cca25919883fb2e743f194fb03f9349e90a855e99f731c46a64ce38a5e1e0265eca6914c21b2c53a4c4b98760c843d3897f115a312c62eca6329da5872625cee712fe22b462589f328960b82625d2b313d130ee53a89f109ea50cc73b4c3194de297c53389ef21d6275a5fbca5114a6185452b89e921d2274242fc85f12ed2b362e484c90b9600ac9784423884627a24c8c2c72aa20e74129837488470ad41c8842292ab2a148fc441194a61d54aaf93211ae62742147c61518b9086685284a081270ca44d4405980b2205452c809300b2206440a8799051e17ec2ca93bf1896) (q (ReplayFast.packedGroup 6 0x16c43d186e50f462614477897f115a2e5c51a89ff13d207b47d78c83065a136c1c2824b1f8d18be50e804d147d15e63d1897f0dca2f748a98a628a87017c2ff853300b21de42fd860129d24b643d1846b12da2e7c37286c12d72003c69385668a67016452b85fb00b2150ca74805f0a6615e431787910f26200c4cf86870d1e16b4a5a856312f2022c32790bf21251a3e0449443255e4f1c0da84428d0f1e8c324c97d1552078a317c5ff0c0201642fd8823007a017c39f899f101a2f941438fd9236a1aea2bcc6010bfe4b6402f45438a8614cc2fd805f089a18bc2f285788a8701642fd85430b5a157a317ca19143a161e9b589f68a87017c2fd85ff08d625b43008533089a1e8c0e384bd2d02159c5cf807d010e1b9401786c12bd514ce02f8533281a1f743f08a9f023e049491985ce8a673adc02c85fb0bca017c3fe844d0a6653a420a85871fb256eca5a85ad0f4625fc4be8bdd1552150c50a91531cde1b040c786b70f2a4abc49f45878c9e33da299c05f089a17ec2f280590b0e12f431785ad0abe158c4bc86251c9a193c09285328c5f017c2f285fb0ffa11342c384bd098a18bc20a8fd90c4a3934378864f0cb20de40c7854323322782317c56700fa021c54f95ee8b0f284cadd85670af310542a1ca35009b1e8c4be8c21130a2bbc47784551bee37cc6398477204e0134051878909f64942226c49d159d104630d87150d8a32c473e43ff88aa027c648844d1caa1e243c685430e3619b456d81fd87822a320e0c3db2bfd017e02f811b80b2295a02fc05f0b92172c7f383ff0382016408d81bd03fa017c2e585c908225a447ec95b71baa139c01c85090ac616b42bc85870f221e4ca548b55005e0aac07a87810caa11022bcc0590382104402f85c91fb23754279811b0ef206f42e580e10af2161ea5295fe8af31e4419092ff0f4e25fc4c2897d172e23145778aa90ac215e44f089df13ca27b4ad8955d21ed15e619092ff115a2e5c6a989fb13ee280c89284550c3625c4607866c8ac327cc50483b71a6e3e2c626441180b2046c3bc94e9037a0704349856700c62e7c19092ff0f4e25fc5cb88ad2ac23a0c3e785868383016408d81bd00be172c2e480f703823f64a9e93cd0e160d7e31481ad0cb1070602f85c903fa172c07e948901ee2b8402c811b037a07049bd8abc8383016408d877929d2017c2e481fd0b9603f407b8ae1069a06f4253948303820ed41b4803d096a142454d802f02ca08e41af82a9034a1e143fd85670abe1e5c7f88187019e08121afc3210f4e2614577897f129e2e5c5ee8f2f1bb250ec67d96191d0a32743658b170d3e0464b6a41c180b2017c2e485cb01fa03dc57081bd10261e443c985670abe3fc406880cf007a12d42848a9b005e0884640836f0382514a08dc05f0b923f9c2e583ff03fa017c2e480590236208c1af84112c6a52141ed441180be0d7c08d80590b960384a74864886bf046c02c882303fa017c2e484a70b962b8407b80fd2912003c166803d0a2a12d46e28811005e1e441da836b200a3f6432781ad064219640c694530d82070c1af8b550f4e25fc4be894f15520c241878a530f161a64584939686bf1e9c4c2897d15de2aa48e194a6823701640fe805f0b9617241af805308221a4cb4895b71baa158c01c8db70b5a139c3c88793284214cc01480f5023608cca7b8561035e4c422b0c32125fe4e4c0d4818d03865ba43d383b7155514ce5ce802f0fc6097c32c44119fb233b21afc05f168a01640fe85cb0b922b8407b80fd29124cec29985610ff60d7c3cb87e30c2248043608b9d29d2159c2af86870c5e3fc43d1818701a2033c4c293df15de1044618871515f915861b78ac3096a00f2299c365161e1f8a0fec05f0b923f9c2e581fd07ff1e7488085910b2e41ea0fec1fd00b206f43bc805f0b9200ec6ea80370b9653a41d8873b00760f5c07b8cb510261e4c1b790dd076639cc1528ce283fb00ec02f805903fa208c299879d07fe215a299c05903fa017c2e4803b1baa40120fec03b0a66017c2e48dd5006e172c02c85670abe0ec4031811d00ae0f5c65a91f3011a165c06880cf0ac207f45ce9369001e197432b81a90d1d15861eb803700763cbc34387a3130a2bbc2b08713168619a4208907d1bb22bf436194548ac3204c3c98e4317ed017e2bc805f0ef218042ff85fb0bca01640de8561007a29d45038381100e3c74a088437087e03842978b050d820b6a403ca3d1436201ca74841520e1158602f8059037a15e43bc85fb0ac21a4cb489411086e10fc30085ff007a17fc2978b050d821c2c32a80f5001e2df408f82c905f92df652c86e50f4e0c4c77281d5054e080a582c73b0efa1e043fc82a5005e03d49b4969f001d1a4e2b3855f2b7616b4043807d0ca74da455e45618af2017c3bc80590bf617942b08415282203843298b05146e285452e8a0108aa0e043d1897f12fa2e5c4628c21204e43dc63986930f1a0d5a582d50d1472285c50187a308aa26144be88ef1552308481384771be613ec9a646538f4626144be8aef18422c122b0ca5929d23cbc2a592ff06421e9c4bf86e5172e22b446c81ed09c61f3c2c38063022e011c2b085ad016a01d443388330dc21b4c52e45878642317416f86528af3017c3bc86010bfe17ec2f280590b62161c01e83d70af2016402f81bd0bf6) (ReplayFast.packedGroup 6 0x50343fc84df09ee13240058d8a8bef27b44af8a028a6727bc4af8a0489ef1c1449644df94aa294c026821d281a200421e83f9041a159c7db85a11fe2173c3fc84a709be0b3c3cb861114fa25fc4a787150d41137e10e804d1f6e168421e85671fe2173c253940d10020fe410691c10fc61b0426f4011802229f226fc3210f5625fc4a787150d3900464c3886f12fe22b4190867d040608240c7801105c227944d580bb813e02ea1fccc0509ed09a6b248dfd0e1a368456d421d80b2295c30085ff007a013410e88030c0217fc1fc8269085e10e459e85cf198a003c164879703021104269d1eb154909a61fc804d043a1ff413487a312fe202438985b10ace134cadd84a71b99134e16385f687f30874144804d0ffa09a4404871308de152c2d884d3180a0fe2269c21d1e5e01343fe82690e2618042ff846f0a9616c42698415085e003c1fc8aa506f231148d98bdd172e18e4a56853314ba23a452f44d3843a01343fe82690e2611bc2a585b111320fe679783f90f4653844bf898509be2bbc33483f50852236c4798afd09fa134a57ec94f172e46cc34c96011b4d226610e8289009a202427bc55f0ace16847f88cc084d313dc3ee87e104d2098c38643f9a366353210ec6010bfe00f410e804d07f22264165889101063cbc20a8439282203d40178adb23661e8c4bf8bdd295a18e4b0a4adbac9242dc9bc4899843a2b6c02c91b30bf601341fc86011132105421796912822003c8ce82c905fa3cbc17c818f034e0c4c66b87a728fe28dc5e689d295b70fe410e860109ee1fe444c8f412821226610e85672b76129c5288a53131a2262555c40d1d6926363618a5491330c843d5897f129e3abc52a43f9843a013444c938507f2105421c96912822158c07a8493092a00bc49585fb00b229f41908349285a25fc4be947f17ba2aa4a1a897922a61b043f187dd06f2096c12f82551002374c148820b038634b44d44979981a43121fcc04d007e002c2ff846f0ace56ec26484cf09d224b4797854b25fe46cc3d194e112fe2e5c46c83f90852236c741946f14c64fcc4f94933972e3652496cde30fc5226610e860111321054a088ead233a37f43f1892b9e5e538244cc04d043a159c8d595bb024a37f425387e323663cbc3d1897f298a2e7a349c68923b10f2601584392355087630085ff007a087416383c907ae16c42fb468f8e2a297a2fbc7a30b0f25fc79794c28a6727b44f78e4913e5087602c83c923660f5c0268823101a1e4c299821d1132427a10ec0ff01ee00bc10e836f04b60a440e191ab082a3a1a299c02b0872427c07f91aa87930f2402687dd11961f8c3fc8ac3074a10e436791aa87930f5c026846f0a961b043848dfd07920b4c16391f3175e13dc10e822701fe1fe4017800f0f2e133c1f9861114a6294419087ab130a2bbc4b5897f17ba3a9c66b842911c2223c52a871515721d54121922a879318042ff804d079209a42648ac3241639fa134c43909d209a42e743c9801610bc8d541ed8cb21e0413e919a80bf1b5416d404d80b2295c0f6805f00b2013439981bd09f20f2431286e9131a1d247318e8d0a4759cc2e544f9a46a17242e584bd01e2396c9ab43c9809a0f240f695c90761136ea8e8a588793017c0f6873327862fec81d87911602204a1afc1b71bf101360f6805f0a660d7c347804d079200e44b943c980be07b4029879d1d3a0f2402c803d10464b5a1e4c8f709b501361af80590d1e14cc3498979007a04a43f3804d0b0e2862026c5b1009a1054a74404d94aa27fc15e87a312fe2e5c811898511de231451a8faf009a13e429185f7125a24cc495882b106a47841c5810d07920d4a50dc0fb0ba125e602c805f03da0d7c347805314b233dcae494e892e748d42e58467028e2d424b6d22f180e195a471ca351aea2942403ccad11b11b9695686c10d6e48d42e584bd26ad1a4e54e805e86bf1a3c34981ed00be016441186e50e7a201c1af879d101e48d40a6846717110d7e50981ed0d1e017c37287a3130a2bbc4bf8b97100e1c4c02988e313fe43dc36092350b92172c25e80f101f600bc007835f2c2a35d496548e38d1e1a4c52c48078a66017cab586e58d1e1a4c02c88230a6607b469288108d2707b4029805f168a172c91a85c909b612f407888f701f600bc54f862d0fc64d5c1af837904b6097c3fb8fd90f2e159c2af82b3030a0c8404680cf20b208148df468f80be14cc347873d11c51a3e02c805f03da4f0c31788231b8a20443c88d81160118be37c95b48a67016402f873f03da00dc24e805309b6208c40588110f22534436085330a871e8c4bf8b971e7914ce02f803703da12740298a5909b70ec4ae4843f2a2e3e0a1c2c78d06a507b602c8a570bfe18043d1803d09b625f4554897f172e017c2f285fb0c02016429987790a8610540f6862f070a11344fb90f70d825ae400782cb0106158c2d6868f127d136e02c85fb0bca25f4554898511de25fc5cb805f0c0214cc3bc8543082a07b431783850e6606f422684db0d825ae400782cb0106158c2d6868f0d26273419b91bc8d27179422a8df708ee025c28f80610f02171cb1744dba1ee01344fd438580be17ec29987790bfe150c20a844d08d613140fd89730b9e1b0407087a312fe2f748a98a6305b628020f6c543082a017c29987790bf617942a5844d0c5e))) (q (q (ReplayFast.packedGroup 6 0xbc00c88471dce25fc5ee8b970dca1c4c34e806325391a76773897f115a4bfc3fb869d13d51fde773898515de25fc5ee8ee525fe184cb4a863d16664be41c3944a8dcb18b47bd86c122a627ac50086e514c51136114804d089a1fdc3ce8593015a16323fbc44d04e2016402682af087a10bc20a8017262a003c316803d275e1cfc35c86c112be24aa226c2710452005c02c844d0f3a00f439f8dc4889b01341578439248e00bc2d08059087a09c4114842f082a005c98a80530432003c00c862d007a211cb038ee71dca1b044bf8bdd22a627ac50090f514c509c602c804d055e10f41148439085e105400b8b450b9609c407e80f1001e051c029802f153e18b43f1935725fe0de412d825f0fee1e5c0c2844d1fe20d242b182030b263a3c79291bf2c1e54bc320c7a312fe25f44568aa91b8615e48de819b18aa26a2226c0530b424a74a99858d00c60c5410c8b330032542a138c2290b960abc0268439087a105400b8059089a03dc923811f04e21f8c360859312be27c45038a61076e19024afc7a312fe25f45ee8aa922a615e64bc89ea889b00bc31781008453016400b82af082a013421e842f0452113430085ff159e1cfc00794f10d8215e4495c9f1140e298453a960322a508a602c85fb009a005c15786010bfe11344958a912d02105421e895f0ac610bc1148a9f2c25257e8e08a510fc61b044af4229885e10f420a855d092a0d2411489f1140e298400794f1076e1b04320d1a7286108a601e87a312fa2aa44bf88ad17ba0c8497f8161001e08a431694f10d7e1b042e3812706f219040c78c49237e46a44bc46418c820b744f54a9180b20abc026843d082a02cc3608a5112bf46a452b492b809a005c21786010bfe491c54f87dd0ffa584a46dc18f2aa122663ce92e0908f35cc537469d9402298c1c3961c855f0abc00b804d00b22a7491a85c90b9612f4972869d2a7e22441c1802f108e509c007862d059206ac111805308da37e4a29818d093e070c0f791e729761c4c5288b4914ad211e01b849d02011a76157839c8d270c5419089f0855f0abc2fd8017009a1a74b69953f1122159cadd84c5097a4b94555802f06be005c02680590d262b3c401c00f043e18b41648d4a8e1319f49dd469d855e13de02c826889bf4bfc19089e913fe486c52c42af8c0217fc96c801684d3295c4ff895f13d108764f88a75286659da00bc05914ae0134157843d043a005c26f843904d2105479791b30b92129c3d1897f17ba253cad24269ad22172c2e495bf04d10abe02c82af002e08741d8954d09ed17de5358eaf14e10abe26f82d3002e087402c85cb076217244488de90252129c15787910f262eb479783210f5625fc4a78a5114a626342fb8cd70d3e063c106869d03ba514c9cd947d216d1a7634f827502d208f40cf872510aa22222fbc97f129e294452986150d31137e02c8a57002e17dc02684df087a105449545f7809a137c21e80172d22105410e80590b96158c2e48de9253a164c24a84931baa57f401c8029020200243d1897d2bf20d24a1681db155251fc4bc93df1c72471c94244f7a80e13da26fc21d073b07ac02642afa80e052440941eb97023f4a00bc21d002e137c026843d15c20b1c2e485cb0ace03f40f5802d073a02ec2fb929e83d71d0c2749599035e475a00bc05914ae137c10e80170d3a1c24026843923d610bc16380590b9254f49e683d50992145411081ab1b8a09948f6879103d60aba34ec4df002e105446585338d8208d619087ab12fe2f748a98a5081770f5cb5d4017802e1c2402c821d09be013493482c70b92172c44892e501fa02ec016839d07aa52240078235099208840d58dc50a2247b413287910d2607ae0f5960a87ab32d48a140bb8b9603f42e492e50ace01341c19269058e01643a184b52dd61a4cacc8b01007a07540d38cb5031a208c3c8880e802f016410e84df009a49a41638f2f05a60d3423785cb0742232c1c185670b9203f419086c12bca095c1308063094e1eac11c836f273625fc4c2898707ae07744a7886f2912294452983d519ae05940cf8889111a226c42380170a6628ec05d89bc8a671c5471282150d39137e10e804d09be10f429945f78076013421e936915222c6c0d68221059a513a26fc05909be295a299c5cb15c203dc8d544f79046204226fc21d0b9603dc2e48ae1009a01648d584152a7a4f346ea95b704420b3401d84df1b8a46cc3c884f72c16070c74344f7a3660b347978e291dce514c4bf818f17ba18fc64644df8b92013457085cb01ee46aca9e8dd5059a3cbc90f84f3279a088420a83c915860c841b787e30f4a0ed4360897f130a25f45ee8aef155218e4a1a8a5d14be3e5c9a587151b81087602c8a57009a087421e856709be54fc44884f70a6656ec9b484a7087a2af433e832114aa29643d594e30c361b14a6f4533843a137c16384f7009a10f4448953f0ace18042ff803d07ae4da429985c706e20ddc17a8b0f0cb914ce1638a5314fa25fc5cb8a5914aa0f5c7248379154a0dbc007820d1e6a112ca0d44f7809a10f444893691759137e10e804d087a159c7db85a11fe2173c25384df09ee2e7c29985f70d8a1e8c30d94de89ef087456784df00b2208c026843d0ace3edc2d08ff107ae0fe4144880d15a6049484f44df843a013421e85671f6e16847f885cf0bfe) (ReplayFast.packedGroup 6 0x54f49e691eb1e5e05940d5823905ee4e6c18981dd055203643c040d5810200442e585c900b2005c0de8779112254fc06a873b0e72509c329821c81ab0204a9f80110b92016400b81bd0ef20354aa688130f222af410e40d5810254fc44880110b92016400b81bd0ca6004404082c7069a0134a9f88912da6172425382d300b2005c0de87791e5e03542958fa7096a1444007849f005e47ac0b281ab0442006c11c95fb055209940ee831301b31b0452b87a712fe2f744a78a5914a62944a98869f0e4e085490e96e5113d03562e580fd15fe172c07e82c7009a0e0c44896d30b92005c01e83d501aa47ac00d852d2dd6127a06ac2c7196a0f54153959728fa47aa040c0d900b2013400880810b92375490f85cb01c2035421e8415002e1de411440d9809a020406a9691253903560408011002e0354adb873b0e72516a06ac011009a020421e841500b2005c3bc81bd0b92172c6ea851101fa03dc295921f284203547f880d9076a295c53e897f12fa2f7455490cd2bb2563206cd3cd2a7a08841668017009a0dbc131825b040503562d080d90946018c00c945d01aa27c465e82b51875035619087a512fe2f74456948101a903660af85a101b1035e2d0907281030e74008c04d002e00442ff8601007a020439d8b3d01ae10e4a08920b296a03d401782a50d3a3b3a138c9f1140e29847c489d881af005c2ff8601002200f402680810872504407a802f054a035c21e8b3d0e7652d424684932b5e1e12134ca7d1c5224cc4bf40818022224400882690bfe180401e8017009a19d439d800b0012035c2b380812b761c2c264865f005a14b49eb81b884d30044448826880c33ae403042698bfe0044300803d01ae016400b87790439035e00580170ef203fc90582cf07ae0dc473984c88023035c00885ff0c02013421c842f001e134cb4882c900b25044b69919d1006110206bc6010bfe00f4008953f002e013406b93690e1635da06bc01100b2005c3bc85b101ae08765288a5714fa25fc5cb8a5314b239b44ff40d787ae0b1c79794dd14ad004630085ff002200f202fc3d701ad0046008941101c20134217800f002e10f420a80590ef217ec02f821d045308a45038a75197a0b6a114d2ff0ac229f44bf897d17ba2e5c4628aa92ac215e48d48ea90f9e3b4a10ed4111fe2005c39d804d0c0217fc3bc8aa501ee43741d982a504073b3c2b1405f80225044026842f001e2cf42d094b5009a168400b873b0c0217fc2fd877900b20f5c55280f7044e43741d990c11e9a02cc15281d50f020d1c24891f8802318042ff803d0bfe005c026805f0cea4da47db8bf90cb6246458d85a10d821c2c2b38ff12382173c264800d0372159c0318059002e1de400892ff043a150c5cf4011802e0a9c7f8806300b21de42fd804d07ae312c1b9834905660a14008821c81b346941a380d883df080c590829081ab3e5c62e405f8bfe013402c855f23560f242b385a10052470408e85cf099200340df82690b9e129c2b38063009a157c2d0801700b21de41eb897b07f20acc106827d050a3cbc1a481bd0406017c65e8c3a80bf29f44bf88ad129e317452c8a530d961a7a00bc01704e2017c06a85332a89035602682af087a10e4114805f002e09c40f7864100b21cfc20280d48c831a7438841ef801223dc320405f80b20134157843d04e208a421c842f002e351c423889903de1c4c482934f001e1fdc3168e9d059200a411181ab0f3a20140c6945303864ac480d8a5501c224ac5038a6100be29d2495cb492c2a298a482c2af045209c444c9545002d07be157822904e2226400b804d085e10e44238d4700b200f49a7800f0fee59a4029862d059200a411181ab157e0bdc17e818d28a615740f782189133005c026842f0872211c6a3843d006e127439f800f29e20b2438882610882172a423c04d00b2592485b96d3153e003c04582c905fa200e17c86e5834e0d2a138c229009a0abc21c80170bf617fc30082710596020c01e873f270a3ae403085c701ea00bc76f869d84c6098469d464181060134b2490b7270a05845f18a9e84e32b3c00b804d055e10bc21c822904e218042ff843d00b21cfc00794f105921c44131826123ce200c9cc4271964e003c3fc8e9c845309c432080172a8a1904114853381f6172a202c7911b8909c602c82af082a013421e82710c82005c114916f108e10e439f8dc50f2214cc06ac0d50b9509c6320822900120134157843d082a005c02c85cb11ee24149c2840500ae158c2c9849504e119061578415009a10f400b85ff0c0200f424e864100b217ec34e88470f4625f45548a5512be15e436a8a588d3b01349c282288c83005c2ff82290c0200f424e85fb00120abc0268059270a295c97f843d082a0c8453e895f12fe1b0445687e301660de413889e9092a0b7c226c0630ac509c61a48a570642257c36087e306f24dfc13f91bf0c82583a114c0170452351c02c804d055e10f41148439085e105400b8271089a4d3c00787f70052211c34e808d0dc91a7600b804d055e10bc226800f04e24d3c11480590b42226434e484794de298453a86d512551b9621c87f700a610f420a87a312fe26145ee8b9715de1b9438989790386525442384950ac5211e0d2884692f345f452848478692081a3fbd1030b951a76029843d087210542d092470432)) (q (ReplayFast.packedGroup 6 0xa24512837d0e7629641cec53713fe0af453e8321076e25fc66989710c223f7c529437d82f60a248344347a6d627fa16dc9ff2586294a148ca6b0c3632fa144c17b00c212741eb82890e7606f44098791052200ec2e585c901ee375455e4291893a294c3d1849d1e5e25fc1eb80610e76204c3c985b105222962144c17b093a07bc3d1897f172e16c403083d70236208c40788110f260a241b7837914b229545d387d28237046c52a42c3963e06cc017417b80c20a940bd411b8f4625f4610898515de25fc4a78bdd1e5e294452990370235099e01b803b0e7e18943788e632c0e4f9c291417b82f6099c2b580110156018402989ff0f4625fc4c2897d115a2bbc55482c319ee3e0c7ab89e8858715ac00880ab14aa27fc52996571a7d099e0f7856b002205ec05582670fce16c4158c5370f4625f46108aa9130a2bbc4ff8a512cae184c2b98cf1168249120bdc17b14ad0abe16383a107a905ee157806102f60a2438981ef14aa0f5c602936923e612740308a530f4626144b58aef0a6e25f4610897f0c362d0460d861b1b8227a4ad588d904ca0ae415d89d1000e33a46bf89030d8e14920bdd3a307ae00ec40987910f262b841ea83a50fb60e8c65a93cd26be1974007817b287206a415842af83de12742d882af0e26294c79787a3130a2bbc60c87a312fa30844c28aef12fe253c5ee8f2f14aa046c52842af8a6e1e8c4be8c2112fe261457788ad093a3cbc1eb826700c2204c3c983d506f20e845a08aa91e1e27a2152c817168909a619087ab130a25f45778aa91b824d32132c67d1ce108e61be882a82f3593c9b140618c0217fc030803c82571c748be4061802217942fd8061093a02ac0bc85b10d2208e45108a2f13f20e041db832114fa0af4933897f12fa26245cb88c51552308441f8fdd06a20d4c770816f1f6604aa11cc7a312fa09945548a3508b611649a689fe82f30184a8e817904d217ec51a80110bca17ec1338061093a02ac3d1897d184208e4554965684d300442f285fb00c2127405582650f4508e6a4889fb0ae615d419080a1014642e430f82bf19a505e6030849d0bf6004405582670bca288451589f9076e0c8415e87ab12fa2aa46108ee10616074405080a32172409c2b9871b0a824d32030c011014a17ec51a85fb0022018405585e502f228943d1897f12fa09946108f7514a611645cb85370c36236402589ff14b259ac87b82c324c21774a7a41798bf6004403080ab02f2099c2f293fb144a14dc19087a712fa08e46108a0313da3dd41db80a11e5108e6008817900c24fec512853712fa186c4f496c513fd018652b85fb146a05e49ce8061037a16c413482390f460f5c163858685231404528427187262aea11cc2390c0217fc9b489192952134ca4f426994fa00442f28179273a28944bf897d184240345cb853714a627a452c8459152a25c492f86d30da20aec15c8ab084cb25f4610943c84731cec1eb80ff180a2f0413e91eb0a5a1e04274920a845328b45148a2713c628bc19686cb287d05e600880a502f1087666f89a882f3295c2fd8a3514a605e452a420396fe27fa0bcc1ef0f4625f461085e51eea40344c28aef02f107be0088a2483830a4c7114179ac8e2ae208dc537192a107c3668e9516823ea46a48aa10a49040620f918e81b31f847de87dc8103102c22240618bf600442f28a5706421e9c4be8c21009901665108a2b1cfa2832026d2111449005e5128cd9146900460088061002e1ccc27c804d153a00f2026c061002e0044399849d006e0134b318059246a172ca8080812da60ec42b180d901ea047c0078e9d059207c437282fc8103004424e803700c2172ca80804d023605e40268081002e01842e58011246a1ccc24e843d082a00dca8096630382158c53e80d912fe25f407a8bdd1552003c2bc96b901ab1b048a940818022127401b83b100c318042ff803d002212740408059009a005c0de96630e661de4b69806103de00a4045953f0ac610f4246877d0f0a33fc360829306963a44ae1837901aa281c49289d881ab3b2c730406181020134b6985fb0022005cb3187330ff23a7406a842f001e0b2c041856301b203d403040d99cb600bc1528ece81ab3a7424e85fb0ace16ac55595ba81032b3c00b804d00b206f400896630e6604040f79247002e0044399804d2cc601640de810103de1de404083ad01aa10bc21e860102c20d2406c800f2d721b045288613040633fc15381d509220822101c26904e107be72d802f054a1dfa0b2c77304fa1ae2080c05914ae180402680170022035421781c102c21de404083ad02ca200421e8059037a1ccc0f780d9001e18b408041ef809a005c00880d50ef202041d6843d082a598c72d802f043e581c1328611031e488c52841c1a70a491cb66800e82cb598c3b982a52d7200bc007924702c20362080c349075a1e8c4bf8b97115a137c03181270b8e1afc6ab82850d8207bc6ca95c281b303d47ed40d589ee020630085ff25b20046040801100b2013400b81bd0b92172cb6980d51baa00e401d80d92d22158c24a81c12d22375401c804d087210f400b80590f2604041a581f113064672080cdd5007600e408080f529ee069c2204101805e04040d882a90012482206cc0590102013400885c901aa375400b852b0ef210f4adb8439094e0b4c0de834d058e) (ReplayFast.packedGroup 6 0x3ec6c782898f3a00442d7857c81f702ac02c80fb0b365ac207dc061015601643ce8afb00221e8c4be8aa9144a03ec1da834716a2162404b80cb018a5b8c14483a1058e0be21a3c0610a22172207dc0ab00b201849ae9382815701643ce806102f200f407d80ab1bda0a42055c179007a4cdc07d806100b24e0c3ce8179015600f41a394771712131404b83af064229f497f897d1552099a1a3c0fb00c2004402c938302f202ac3ce803d068e11841ce83af074629f21d7d5651d3a1abc50d800e873b02a42f8434781f60164030817912e600f207dc05900c205e43ce803d01f62e240a385ca81f70044030805902f21e7401e8ded101e4e0c3a283f90ec2014c389844b068e0e742308acd0b96163407d859b001e29f430583a392fe4bfc4568c68873b112c4b683479e5e2d5a133d63d061502ae9e186f9044a0e8c7e18ab51f82389c00740598022099c02c80aa83df408c9c891e080b3016400881ef04ce28d45128a59068e0e743998a5486fb1c7464442b1857a3bda134c18f1ec107be51a805900c2099c008805303de18943788f831952195c21d951683df07bc13382690fce16c4158426980221e8c4c28aef0e2627e451386130cd2116c13441ef84ce01640bc806103de014c1be86250f910df62d887e704ce0ac63d1897d155227fcb1e82b1057a0c84893431ba5fe31a2148c813227e203a133c0612a0a016454e81790079099618d8264837b2134424882d06fa028483b411b81da0d5a02cca57002201642d8811b14a628d41d789f9076e099a08dca3500b2046c52a81bd03de0a4452a83210f4e25fc5b4853700c2004452983b307f22b847d38a9b26d206bc58e865b1232105481e955087f305e491e42918b62040619087a712fe294c5cb8bdd14b2294493086cb18e2327490e86150d9a3a9c54a8af922aa040208dc01100b2046c4ff936b0521046e51a801100b216c408d8a530f4625fc4c28aef12d62e5c38a8d3f236e116c52c8ba721161d4a1a3c34714b10f56129823080b3016452b42a5836a0cf417b405994a6016400882a5144228ec9fd83210c3627943d382b512fe25f44c48bdd115a2aa441f8eff273a27ec8b383b7127a5b1451b914103a21b3465143af93fe186c15e83ae854b01640f78a5527f60c841d9405994a6004402c8a250f4625fc30d82a480b3016451a43ad853a1b243aa405980b20eb419080110f5625fc4c28aef12fa30844c3886f144a14dc1d082c70e963a54a9392910c3637045a09155036a2a348a582f700c60cf48c889b680b30c8403087a7130a2bbc4be8aa9075a0ecc02c43c98eaa1d4c87d884a876726044f44265856a334a02cc74b0022278c38a8d3f1b82542455c912500b2116c4e58a8d007e4da413243ad802216c408dc74b0236289214dc6c905361d521bec855104e02848ca42a5946a45dc4ff428993c250b421289ea83fb3f945124179802202940bc417b80165b9a0bcca5705120a9439f817b146a4e0c3f287a312fe2e5c03081fd02f20a2439f82a502f628d49c1805305021e7401b803b13fe0df487b86c12d72550c3c095531dd25b44628437d92fa2aa44bf8bdd0e7e4e0c029923505020a2c1da879d0076298cae182bd0c260c84185809716a21634233848b090a08149ec818f1e450abe46293e0854b0184144873f02f207f40bd8dc50f3a28fc9d989fa85131e8c15781fd00c21cec0bd8179146a4e0c14083b513fe25fc145828912fa2aa415288c5057a4f82152c0530f3a00ecae182bd06420c2c04b8b510b1a5304233848b0b36082410281b506910a263d1801100c200ec1448f2f0b62099c3ce897f130a25f45cb8aef15522edc53582bd064223648e6830b012e2d442c6844b2982119c2cd866913821c9404d853c851328246238bb684cf28bc4fc8a29070229f415e832112fe25f49338e61118a2aa436886d31f9e0d4a0bcc3c900c200ec0fe82a5055e1cfc029826705124e0c1da828b050248d41d6879d07aa554c0bc837d2a8612f4030805306421e8c4be8aa912fe22b43ce82bd1b8e0c2c04b8b510b1a119c1d9859b13a63dc4b2489c487ab018439f9383076a1e742e58e9d01c20c843d2897f118a58221e4c1fd13fd0ece2cd848b041259241a443ad8f3a004402989f9144e0af41908a7d2aee25fc4be89cb17ba2aa4185809716a21634233859b090a122c10482050692063c737437d8d5217220bcc73f10260a1c0bc42af94aa294c3d181fd05122614577897f129e018401d8053055e34fc22585c916a2129c6ea96d126d2310475742af92fa2aa44c28aef12fe253c030837d00a61e7401b82af075a4e0c14582810e2a34fc22585c916a2162425396d1015a47c406480cb041236b21d6c06100760df4157897d15522614577897f129e014c3ce80370e2634fc22585c916a2162425396d1015a47c406480cb168636b2157c98515de25fc5ee879d006e0abc69f844b16a25b449b0437d802227e41db82bd06421eac4c2897d15de2aa469f830b08964a52157c9f7206e2802144c17b146907f60bd83d703fa1cec9c18a3483fb07f41eb817b00c24f8c51a41fd83de018415782a502f60c84030849d006e28d452a8a531d2a27a43ce87a5056a186c570897f130a25f446c915515de2aa429d92910cd2112c5a89361012e284c185845303f905ee52b801102f6)))) (q (q (q (ReplayFast.packedGroup 6 0x23de1d087e088f7004c23d48f597fe1cb4281866e860f1e343c48cc30fd255da09cc97d15520734192898515de19ac3c5830d061204e430e866f202a308441d8307013e028485c882720663f2a470cbe1193d229648d88d8913306542a288d8911f097415644d78b8a135c3e84847865a091a3ffcb390a7e31cc22a8c9f0bd61ffa420c1cd0fda1e844d1878b240d20de3f68f492255121615a8484906b0ad48554811839a0c5c15a809f226e3414947453d87860c5415a853c900b00a4112936290071f143e38681103d1dee2d180191c820d0c4aa8039006e47d43bd92cf2102082a3ffc0a115ea19bc336871d1e4d1fe68e682bd14110dfe6e5837f27d51f5e3cd8d2e8f93268c45d8d13061e2dc433847858f2a47acaa8874306ea25ec3558e568ef31e4c04591d2843b0af410e8d1d1399087615e8d1d04391a5652089c319be282a2a1c793176110ae25587250d310b5e21b856685732e5c5b4853922921f442aa824d022a13844248833004e219c470895b0d2a10ac03982d70572150c46c442b80060114215469596d214e42aa84e111ae109420b86e3057201cc022804311b21a549e442b996d215542708fab0572209a3b9c00300864f2482e84ff89fe12c23a8cd790c163eb400747458bd214fc6b8437f8a5e00b4155423986fe08e2393c9b718aa27fa38bc01110321d442b0447d920611f2372ca2503fa1552367cf910022137a354c37506de052489a4549944228c42a48a2323022cfc3f644df8d52137c51046cd87864282357ca1d084a298a354c4df1c11194e8d18ee08ca31a045b34621a13a4b6c1b841f3984e0f0c0f989a28c1318842f28bd5012e377c03186af171e1822310c595089a309c4d188af14b2182697f8d9e8bff233c5ac88d31176309c7b9936c8ae319446b285711eda10f42ff45719eda19446b2879b0b2a2d9c30485ab0d521a743cd8b3508c620545ea844b0ae218340a583df087210bc2ca856300c618845618fea8c432f542f2869d0f362cd422586528ae3179434e8439102a16542b186210bfa018c7f88b3d0ae2194e52d8623a9ce268c68986532346188c4f58d8713dd194e5028bf31401188e32994e7134622bc97f86228d5f4bfc9b64571a2422b0c2b8897b07c51aa63288d650f3616545b3869d085e16ac35493bf09061abc0148ddf25564704abe9359006e0ab49ea87e30f2e18b46fe46af8d524aac2ca808d0ac51aa62ca814f0be11a762ca85ff0abd194630485ab0cf61a1432893fd014f20543cd80a71eda377c300808700fa025c01784ef0866003c354869d14b51aa6589892c8d3b3cbc4ab8f9b117a22ec57789a3091e179459b93be814f20542ca879b0d52163c2c48097014e02a42f2869d1942296a34ec029153e535c0148a9f1d92183428988f50d391aa601690491ed91a761688e75001d19463288f6c8ca7270c4dc89bd135a468c6c346518d0a17fe2ff86008c8324ec8a9462386563d62310cff70ac518062ca879b0c0118262ca879b23422ab42af85ff0c03419c5ea45ff8b2a17c42fdc039029e301c9df45f1a6b2158a2d5c68110363da22c3c6d724e9035606a87dc8afb207c7b443ff9a26245c45d83fe88a7113c2298a8a8af32ca43aa928b0486077cb144573a8a229522b0d2ed14b1150e87086210dc50ae646e82b90dc6150631188d88a7b0e4480f453b88964b42299c3e907d60a54ad4452d829e1402291c02f173a3802287c7950825140630480110c1d13e63018d7a8263004409844f7992e53ac67884d289bf14e429b8a3289a738f452044d197ba48740ca8ccd172e18546388c9d2c320b541cc88d9109a15147e3448d897e195c01d8283091a1df225fc6570a1e1e1c246c48d18ad12d629c8a4e895f0b1c17c91ed01164d0a24fc391053e20dc1f4449d87220f0c6358247225e266a242c32b078648dc220c8bb048d102e3fe87ff02a510163c980110d7e062475e9345007600dc9d643fd9af6163c301860500ba003c01e873f1d110fe639e846687675b3c9f343af803219f43d6412d825e04b41854289842a1a7a071ca570bca004442080e3002217941448d9314f10a262f2801110424e8c14483210e2a526a071c5e5002216c41d78a6914ee29bcaa08a610e2a1b0c24780cd26aa2eac38b89a1134a074c14e84fd07fa23144a7896b16321d4c26884af11f2229441a8027212e038c1bf8dfe875f17946c983a38022296a1a3c88f12050a26536902914d108a618f89be83d31bbc740877e82f306dc32c4101853a092c3aa40fb8da21b4c42640cb8db6442a062c71516a502b68458db8815726546898d3e80b319d429740118022029402c4061a2be1f5a02cca5700c2016405581e900b201843ce80ad01f602ac0629383101e1ce441140c58f3a01847b58b8d097e05e2056c0ab153a0164030879d051216245a880ab00721b3c05680c5019603ec00885b115360b343cb818105f604041144289868e02aa0bcc0612ab103ee07d80ab00b21e7403081e9165605e20f4d35d0ca105e607d80ab00b21e74030803903d205e4570936082f30164030879d015603ec0f4858916a205e45c68afb0512032406580a726d2003c25f8a8f06423dac32787a71c5e48320f4c79d0a3214447b5938281f702ac54e80ab00b2018401c817901f64d740f440fb815600e402c879d00c2) (ReplayFast.packedGroup 6 0x1ec3408701244a277c22a8613194a273c4e2853f1ea1277e4a288ad13be14fc4f3808513f9277e577861325fe2172487c9f514ca282c78689dc8feb28dc4fd89e51e1a27323ddca1513c227dc78689c88e03206ca0580a48d2b16cc4ff85391e5e1b34a4a89828b67293c5228a11139e26d44fe8d61144516ae5228a11139e279c4da87bb14450a3e4f3853913c501ee40d807b19324edc8ea86eb0d82264c147407b9932206c3f08dd1276e475438186eb13264bfc03d87990f361b3479785ab014a137c3fa45ab8ac6167c2b387b70b4600748da800d161901ee40d8c990fc237449db91d50e02264c03d91a115f101ee2d58c99103647544ef86eb15ae4edc97f899300f201ec5e8890f0d2a16cc521490f903647549db8ad713be1b342d58079121e4bfc76c490f8fde12d22d5cc99103647543758ad7276e264c4878c99103647544ef86cd0dd61f0c1898ad7276e4bfc4c9940b0b563b8c79789ff10c21e3c4d188c1216a2b6ca8f49df90362b5c9db91d519321f846e887010dd6264c4ef93bd15f3159c8da92031bad277e3f382e70d9e264c487cf2f25fe2be23fac86113461fd452d4695932629445218a53144a07f430a890e80f7137c77189df00f61a5257cc78f116a31a257ac80d02a2202a39dc03d0a021cec5884af182a22032147ca5313d22744528828f13fd12d625a8a308feb1e643cd8ee30fe92b6e1e695188feb3e7c3fa4acfa0c229124efc9f51356279c4ef89e50bd2337a246c4bf091a196248cc675123105c630f88d902e219b2539c2c914e52b363cc88151f0d240e481858894370034314962a8e0f078c5789526875319e48d887910f261c1c50d83a90f592aae0a88500843b3a3c10e4aa18cf6336a246c48d04b20aaa54ecaf129412a6e155878080ff01fc00747078e0e05e2548c8151e0e2034a03851b8a361402547c7910f26467a545c79b1ab929ce16382cb29ee4d423d6c3412795125633d87ad1cf6196c24a801c9467189468c8f92943719e42914a199cbe25ec0c49616817f19342b340bd8f8e1f1433f881e80ef02f405f804100ed281e38d965b0ea5280e3cd85990b1927e615a8d3518522b624c8c2c706e9122e1a18205003a122c24a850e93070af468049819c6e309a250c391248111b62d280190d0a528c71a800b25ba00e423684a08af305c430985d30bae15e486489810c7915e6b1f86d90af126060b882b52c5125e650c8a1d060628524b9ce11003921a64348a5a92db0dd41b7814907c5244e4f48a35122626da4afc73f1db9255629c8a42927b1e6c9bb4091856a0242499c9dd1b8e282a496c79b0e96077468988bb03c6357ca93492b8a7245142aa925d00da019c8a74905845a5b2a47bc61d1eb91c2621e870882830504093449b885e126a450c6590cae06dc5d44871829a204a329c1511bc10ba6174865281e303c42e748538baa28c23ddc06f03360c5c15a8d2316c62daa3d8ca2d0baa292a03dc4df0fce3b8c03d82b51e12309a3c2cd2113ad1aa615e89fa8c9745e459f918087eb20a47cc83f50ab1191e464898e875f0cf41d744ed8cfa2fe210cc53f1bb508262f48852811f1d3c1f84085a056273a041cc1f145501ee51b906f1401016ea52880d0a36203a02ac3a1058e23dc40a881b010a002400584ed011e0154041805b05f22abc8ef87bb0f7a00b42b28991088603e49d4821880ab13b404788f70302021440d881500f60b1c1d082092d0e01544bd864b0f2e191c1f1803917d650042c68599245d192e3cd864689db021400483a10c963934276464b810a03cc5ce88ca89db0b1c1d0837528e6095c4654209810a002416383a1155e00b456d405b811e02143cd818111ee205416383a11a7616542b883df2bb60f8c1ba803b00b6483a0c0c085001600240528ae1241622445e98b3c811f021400482c707422ebc02b8c9b155d021647b881b102a01ec16383a111960214104818105f2023cb438dfd06ea25ec5e086ab014a0f8c5f5814d09da1ebc3cb44ed89da191e51a8ee309be15ce4db8e310ae513b63cd858c830323dc1048085014a232c40d8815058e0e8419f87b1030259b401580290f0a1e5a0c0c2c707420984aed81bb23e60dd43548905001a06040a4802b1bfa0f8c35f803b098d082610488cb0de20e8416384ed010a1b0447b881b102a01ecb438375178208341da864b14e629b44ee95c118ea191c7b2464b9f361fb44d089a5129e25ac63a8d0f1e0508261d082c7119623dc17c914b0f62192c3cb4085919623dc1d08085173a1c1404584af22961ef432a8568810b02144658871041223dc465881b050a1c34277c4ef0abd0a1654f808b0ac5082647b881b119a01ec16383a10f7a1ee42cf82f7095e00740be95db0dee08c4142820890e323dc04288cb102a0b1c1d091f306ea052443882f9095e471427484ef0b923db474f83e290e30b1c1ba87bd0967157c2b184ef0e85021646586c111ee206c40a807b058e0e8401680290df2095c38388a1095e47cc1ba890500361eec3de87b101fa41ec2af83e30f2e480c01d86110432128472c8bd5089617942598df080f70e843f082c707420d0417c808510e2029403d890505ee05f41298815125600dc1188a9f001e18ac0178039103612ec694492b858e040c4bd83e31781241616383a1275647ca481cedb0941)) (q (ReplayFast.packedGroup 6 0x592417684b90f2e003c0c382071675057eadd8ff1059e378c86193c481ff049412f82f50755029e046821100f60044b4894110ac603842d187b90f7a167c3d7801d014e10fc0af90b7023e27a41d5825f04b6082c07f415f8022504421b801d01c25a443f19201173a19543cb80f505fe003c4f48185040e03fe96089ff1f363dfa053c08d04225a442b187af0b3e504403d8fd91fea3d042e4408d94a6023403d8a54811b16cc0c0807b0022029c2ca85a30f5e057c2b38fd31fe23a7c861860f266e03fc04691c1059e00a41b98b8d046103fe00480fe859f02348e0970282bf029c2cf83a3082a504407b82cf1fb217242f2903f14a1029e1d1818100f600442af8563082a504407b80fd1fe2057c16780a70d5215c471a8fd90b92179424789a31a2640fca3046a99cb21b0c1e19153180256ca053c5630302157ca088ff10182030c04b85b3074603f407b815f059e27a403d91f9201e029ca2085e503e50b3e21f8b9d274903fe00880ff059e2b848618e9f0c1e1a5699b8c248b67029485987e10b462b0c87291dc8b0b0c542c2428b851607622d5c6731b79162e38c930e8adb27144fa8f430ad916064e289f51e8613d42b6c3c31081127615a8329093909de33d82768aa74bb45fa45239956270a266cf9d0bae2b2c4354093899a024c4d544cd86560cd44e244b58f82446c3e244ab8c061ce442b44998e7a5a02239ca51065f263452942cd94aa294c4f4943713a1089e0bf95b8812319ec6b282270c4e08f404886f11f06195c21a8409146508f6006800b0f36166423085890b1e053c2c040918ae228942b880a512aa08f403d867b1aca089c313801d1f62294c30d8a55136e3a544f4806f0ab2105432d8657031e1b0404888b115de254c34c84a72afe104a11ec07b0ae219ec6b280a5044e189c00e8fb114a6186c0ee8631120e24444a688b514aa26dc5218e950122063c32c86c1173a31d434c823d02d20684445810709522132048c09113d109de31493fe844f1e6c33d857100f6089c0e18d6505ce27a415a832f059a4e8c13b88152a72296c7c18f9b1ff90cbe4f482b50c8a31a45c78202844f15c403d80a50cf6359411382e725fe29546348a25148622ac29c899d19fa0a3c30d8f4485cf19ec6b28fb1067e25ca113c227059b15c49d188150c22015405289e9144a290c52d82cd0a722602166c67b14b615c403d80a5148627a43128f851aca26dc52a8a530bca0b3450988691406268c04b8c8a859b17b42f7853900de15ac4ce890712ca155c2ac8fff075a175c425892f0eb60f1423880cc851f24f440a8a5a844f15c403d80a50f3619ec13b800f059a06a40c690851f06196c58e8659041a2334113893d0b32148c21d86c10fb6081440a8a5b099a120c24887411f360a3c01e851d0bca123c4d0894f18ea294a147c0ef17d60dc40a6858a841312ac9cf413b9f76271a03dc28f00f619fc340801f1326082409d922505ce448c3dd899314a204ec03d8681132619fc00f820905ce448c2a985e5244a0a3c380881b127e0cbc6ba87131b6a243c2f484b4865f252c460807b0d0248940f1413b82762892173c9b50413126491292ff041204ec147807b0cfe1a043098473141a272c4d889e31d8a3d1c19782e688e701ec33f869d0412184c97f828f0d0211cc4e489cd21a626a2239c07b0cfe1a74104861325fe0a3c0e68473141e27844d7809f062e428c186447380f619fc34e82090c264bfc23989ab220e2792239c2090c264bfc147819b062e11cc78689ac88e70734173c01312dd082609d807b0cfe1a044c989eb13a6285451389b90d3a204451b413ba44a082409d847305ce0a3c03d86811326154c97f85e5162230b43898f2f1bb61fd2239c20902760b9c3cc854b051e264c40d871700b61cec57a87130e663cbc52884250aaa40b43548907165a35d21f2c3b71305082603d867f142504ee03d867f14261c0452183e500aa1c042a5813b103601ec33f868113263a3c593869482770f942398055051e1c0440d87d71dc60824520813b1415082651a861308aa08245938a5288e7264c52843e5932629444f4807b0d0210944c989d1056a13d40e6847321de0f9225aca45139e293c4f382b5039a16ca147c70100f619fc340899310361e342b684df05ce12d449989df13ee07342d587d7051e16ce18e847321dd16ae4fc853900f619fc380856d09be0b9c3408993103616ac02a85b293f315b451249f7942214e450649df948a14e45134933939e14e44e547bf907228e22b6d2250e0201ec33f8681003e264c40d89330b4626d449f91230a7e154c52289cf13ce15b418b87be936b168c40d879b0fae1f142a985e517aa030c2b14933903601ec33f89930d02489438089330d3a24fe51b8a0f139a27ec6e38473276e2792499c78d0f1214fc50889cf220e26d22a9c99314a224fc4f4807b0d020c542a982e713be489449949df856a0b9c1e18ad900f61a047dd9225138d24fe4f4881b132601ec340867f0aa60b9c49f807b0d022744239c8bd15de20ec45c8bdd0c260734652819b283a11cc5a6493f942a27844e48a1f056a066c18b81cd078643bc4fc88b90d8222b467387de8aa71c0403d867f0d02264c91292ff0aa628545078a11127e14fc30990a28aa7264c528922500f61a044ef89fb13ca154c4e649df9326) (ReplayFast.packedGroup 6 0x2f7431c84151ed9027629f85eb013a15d250dc79d1dba487c1ce803c8937118424d4a198cda09e43344a11878e2e82202c819192612ac2024a07878645e2501c5db1ca527f615a8ba5213127eeac4956293f3175415c4541857e15024fbc6e1125d277e2f992628d9728e43658a36939f2ffc3969138936b1e8c5cc925e935b0f0c42349938bde49ea16ac61317ba2e5c46c8bbd05aa1f4a4c6c3912291260e037855292e7168c941496f95b21e2c66146518b2a3872304c6272a210bce2ca879b00f60bcc32886450c1125961878f73184d25562d187c68b6719ec32c40b38b46592c1a1808d0b66157c2b194b5153e03fc1d580b304b63e0c10580191fb1254e3c58665061915460ca855111b900ce29c85c10b7e1dcc07580330961252e7978a82927f018cab1493d8f4e25fc5cb85dd2be22dea497d1152d5d067636c838d033a421a15ccb6905724512490c2bb00d20b822a8c7890f1a1542487ceaf0b6a1f42466c8151cc914ce19a85328c471f9c3114441862a1102266c06d09990ff600883fc87ff0c7c1ff48b58fce4dc2434c78b15d1206e3098a068fb301ec548473f85a6381a250c0112cf5127e194849e84ef003413b442b86561282141c61b085505961418164820703e487140f39ab24cf2007c0f3001d03e607c800e80fb01f4007405d80ba003a02bc057001d00fe01f800e8017002c081410580160412004c00902051bce4ed8b471439199e19a90d88c87273c2ea89ca8afb4ba43ce8713104620322b9c66724ad108629c85d3084230fa2b6c5eb1811108e31286c10de201e406482e7030a108c512856109be19ec52c87d1132a242c4578555082a196c0c792bf13d1108e3788a5905ce19ec6b286c10de201e40648185144a19142b0842285db4cf460b418585ce19ec03c86f30dd2189480481850f3635942ca855f086e1804176914721aa0ff20c2c2e70cf61bc4374856d182a168c1a18799030915b680480c90de21ba43608a550c8a27a452c8a13136e28d454a83ff13291256031914485cf0b9c52d86f105ce1b0437480c907863c0452a892109ea15b46c18a9487f30f0c53c42e78de201e41738799019242fc08386e90d8218943cb82b307f1106e29c8a2487f3158452c8a5513d2274451283f90fa20c5c1c887d9093e1c6c38e89950afa01a41e0890b0322065c20d442393d226dc037842288173b742c444058f3234421fcca5518f227a2173d0090f3201e4379862505ce451c2ca855f0c0210dc02e800f07fa06249a083f90d7d0b9e85f80c905ce0bbe2d1964a85cf0b9c51a40afa3f602ba173ca1313d2274440889b68597034c164c91501eb2e5ca3540d38aea31cc04f89ae819315cc16380f50f321bd485f862505920cfc7d881b5092a39ec9f88aa10cf60b9c06980c9019e0bfc60a865b023e54ac202873f0e7a102c01e42c98ae60b24165800f217e0bbc04582d685df15cc03c86f10d820b1c177460b93fe26dc66f8a348bbf28fc7f489fa8ae703d43cc8c1685df158452c82ef0fa1103e6bc933481eb1bcc07a93ed0c4a47ac54580791dc61ba416390bf182e1de426f8573146903d607a86f10dd2296c36086cd103e2a84a6a8a55134a1c644b5864281eb2a3c07a41238246345c7b140f58de21ba474586cd081e535203cd0bf002215fc43480f500f254fc04585df0caa158c3c987b705f503d636086e9217e15fc43488b514ae04c437a86f31036182c3c9892f121e1e8c4bf8b9700221f4c1bc87a3119a17942e5874301ea0bf40d7800e925f21a400886e90afe42fc36087a312fe2e5c3e983790ef2286c46685e5246a2446b1c85ca8c17004443486e90afe18946bc860b001e48d42f288cd2955243e2188bb4919b25f45ac94e714b5206e098886900221ba42bf879f14ae206c80183130f4e25f45ac8e1b14b5206e31288691af215fc00886e9001e131491a8e991d423a7c75e45df8c4a177c6bc881a916b004437886e90afe29e453a95c7116329e49748be890d31ba44348a549123571cac648698de215fc360801114b6296443489fe90d70f349fb48698e322a644d08b971d05206e305800e8bbf131421b81c68aff177c2bf80a48bbf295c42080111036179485f86c110d2177c6d28a5a8bbf03dc1bc886b02a2177c01e8bb9143121a685f80f7076a21a4435c3791cd20dca434d3b1108115fe40d90bf01ee15fa420c6f114b115fe2e790c3098a1ab499e83772856305c0a885630afe140240dd4cf217d15363c487d10a9a18e23fac7a90f8b0c944c2897d02722bbc5548c2126de329405187890f162ba47d287bb9ca221623a0c6111ab91c5e45d8b848e0f3f644cf91b50d6d1c0615a8613062e3d9a220c44123851aa601b896c8c1f17042df810b07ee2ac22d9c5a3011a158c04396ee8afb2ff416e42ed8ae215f2167c55f0ac6504421c8742817b167c05e425d9f3e296a103c3c31fa1061e008808d07b9061640f87ca83031654401415f878627d2046c08d0149029e0158dfd2c91023603d8011011a029c2af85670b4656ec253815f0fc61b040c08b9d01163f4c2f28a5b1f36123ca9489a0830301ec053855f0b3e168c00e808d04221ee40af87e30ace56ec274870d04c21ef412e820b0e0d057e053855f0b46167c00e808d0ace56ec10887af0f7a1ee403d80110fb603fc32f815f1122))) (q (q (ReplayFast.packedGroup 6 0x3b8c51a8721172e31ac46283bd295e043454a84e3217a0adc7ee88ad070e233c1898b31239221240b48806919f3a944d188bb069a255439347f1972e0e1c2a59149014a290a390c42b0e962e5c63588c5077a52bc0868a9509c60adc7ee88ad070e0c5416f885112b21b8c390854f28d91c865cb8a9508561d2c15b88c5077a3f7463584e3295e043442889590dc642f434b8027125217865cb8c6b118a0ef4a57810d152a138c15b88d90b761782215cb9718d623141de94af021a2a5427190bd056e3f7445683870856010c428884d10922234451886510e6295454b87211b860cac03a932f0a9e03b4018817711b11c860b481a118d604341de82d3069a0774b2a88e91e7e1c7c46780310e422d6407685b70fe110ae16f82e3065205a452a8851152e10aa321c6130bc716ec46c455b8c6a415229dc5db1735147e21792830ac9128ea9e8b3d0b9d0c0e31283030a4d125e7fa85010b9110ae44681a087671e541598aea853720cc4268879105a0fdc81040f1824a03c42629562844f01f42b2421f8c4a149c008829b043e207c2b180ff0fc5087e31285271f260ecc14d82270f3612f400882110856158c10f87430b9510ae4ff81b3036e296c084957a844f089c3cb429b8b2a18942938f93076627fc25e8011043e0c0c52d810913d206dc0d7829a860706a40d9829b922200ba10fc6250a4e3e4c26180111d3e466c918421dab12173cb78872a83bf1cdc35c821f2849048e0918a54832f587c39783c5128d064636f8c651fc5048e091801b14b61c6418189d307860c740e687ed0b16268c3c585e28247006c7f68a5a8127134c56785e90606293200dc1231262087424b812310721664049801b0cf211bc52d8f9b014a190c0c889db149a29c451789c114d60a7c29c806f032e0a6c68981df2aae50542eb85d30896212425182090a3e35f214dca7113b60a7c4b489a30536340a0efc90b1a26156c29d95568323024c57489d7137a59545158a4914ce077c03785390baa0e44570861b2232265415d88af032210aa321c9f3138a27bc4f189e7267227b49098e031ec9125e41c8123043a296c24b8f9b014a240c32189ef13c627944f3933913da46246199212920729345388a3f14d646244d1890b0ac24002321c64315d228ac5238a488c872ba451d4497814a048c1d4c679084618944814123814a296c091821d103e158452c83a91dc6123c4d08b97092d10ee7338a208247189417386790cb2195c0db81af12ea10ec0178431289a048c8f5800f1781048e10e862505ce029452d89ff0c86048c35c871325da316a4bac0a5209e52f2321c9ff014a296c10681230702190c71c8a2b14922bfc45c4643870225d43218d8492eb0a7c4ba4839843a19e441c8625163a0b9c05286590cae10ec21893ed0a2a3e4c59bd19b0076413a58ec21d107224c6312867905ce0294481c6590cae24c421d84310a290a6e3ad906b2496082426e9040832f0a6c1c6819712d222bc172421d843a29544e88b1d13d10ea633c8b90843b19e402a821d19ee023210ec055075219e45a18b450c221e4452d8f9b13fe006c61e89a31a2608742cc8b371205087626f8ee304392d165a3867900aa0ea400d8b450f3616642308902968f0ea49e9805524de2d1626f8ee30c152d0e3128f830de23e4c32b904f087610c401d919b0a292cee99e879696575b4c0524b1f886e0bb2560c5630abe021c54f8ac095af10547f049438b2a1e6c9df858f029e250a547c07d0ac5145635c86bd0a2a131a523c3910baa17a46a14839963e152c56b8b3b14b6295458f854b15ae3e8c52380a51071291e9f88a8f014a279c5958a46967702945264b2b87862e0c4744b1fa012289256bc53914b6295458f8b2b167617546ad898f16b2462456b879b1f012b5e52a85a5260e2b5a59dcb2b14b62c7c29c8fa313e60ad41fc8db30fd92cae52d8a5523622a3c68a85d515ad2c7e52a8fa314d617541e1927d072227b48d88a8f15ad2c762c28a5a9543207c5504b17867e39ea587d00d25762452464ca35148627a446489b6961b544417c4b09902a1f02582c8e914a52bfe5cb914895cb2f6467948c98a7e0c6415a91fe8d1f1a3c52e471594e21c54535483780fe558a395c72b12f6172c2e7851300791cae07e8ae48d4300ec0ea944483bf0ca414a83c50e5620da0c8c191032e0ca41a681df0bb2176c7da8849095a226c10a82091342269c4a7883f0d421ca41e392208413264c42a872920c5077e0cb8329069a1a446358995131e266c6898b59119220fc4c98209211e077ca244209841217142df80eb0bda3bc257ecff10c4102ae0558d5a85af0b5c17d48f180ea000447842d785ae4f4a304c6290c111de621b865c817f0b1c4658b9d0e0a022c3bc9551017e1e5a57cc79d10ae20341eb8edc8b031f9c2c04ae994a6459432186c50c3645944998fcc95c331ac3218ae10baa29248b28a4695c328ac8b28a2892874d64a3184430ac920e66f78f9b15ae190c14f89430baa382c7a38a29078620e436285b519a1250e5239659128636a256dd2051ec92b5e1e18f9b2b6630d44d186c51176344c6b689d4959704941b94a9184ae0dca527c94f0b723aba522cc111cf928ce38e8e328e9b14fc8ff4425884a11546ba84770e9a18e218bc317064626aa495c5d512550f960e683e4943f) (ReplayFast.packedGroup 6 0x1b2c3cc8f3914723cbc52d87930f7e333c0e689a116b227345cb894f2a62046c64e8c751d3e0de4759820d12d9201e68989171d9a35d44dc47f59fe21caa250c0ed0f320f72076c0a50f2201ec04680ed0f5e157c7ec84a10b9e1be42594135874a1e4c09a462f8c5e00ba3e3c5670ac6167c7ec45c7801a46d2181c793060606cc0d4852d0b8e00bcaf095628f6319cc38588a08f0b5444b4886e38f321e4c3c8896d299a388234bc45506421fd2330c78514bd08469e985a101120842325c80d10ae534476e42278c52189c1134635857e45722f1d6392ac5178651b8c911371156e1ec836f06e203bc71380f90c56153c54f8ad50d6d153e116822501f203bc25d802e88f327fc54c89a3134222ec0428890879f2c8467c86b8870f177477e4357813e0cc61e1864a8657159c21f8437216e503a171c6090acd092e007802e848310bc2af42179f061bc432b8f9309ce5922108c42f0ac905e6312817882ef05dc2ed85d910a105de3ea87d1072a1b7c428413581ee1caa08dc937131e18ec3e9818f06f2517a076c45d04210146262933c8003100452d8b97255a0e1c3ea84e300a2092c00088c5056e0ef485e94af02d2043442888331092256449380ed11b23c642f040ed849618d434b86e280cb59442c84051856e01940008b97070e1f5495684e3115a0b8c0288631022e1f1c4568c83056e23145cb8fdd080202143304065915a0adc1c382e3172e1f5408b92ad1b8623142a7804700ca09047ee8357026a16ec076887710ca046a032c0470a9e045c271883310ce046a028c8ad056e0e1c1718b970faa045c6e180510a9e011c032811b865601d2032cb97070e1f5495684e30802231415b886310ce21cc4198cb704823f74532835707a216ec0764051915a0adc1c382e3172e1f5408b92ad09c6370c04288d900a20ccc0328a6121c249e2028c2b711b22e5c9568fb90d2222b41c382e30faa045c2718001080223140288a65239609047ee83570086187c30e882f106221e443388a30236452403a4051972e0e1c3ea8117255a138c46282b7196e2374419885110f2219c45188f1042e17541e74001810a23144568b97070e0adc95687d51c920e5c27180010a9601442ed81771b860b8c419885110ce228c478833314ad05de02888c5172e0e1c2008e49072e1f5495684e30bb6214445188990b76223415b82d311b2156c0ee8fba80a300042a58b97070e1f5495684e3072e22b402881770662590a0bbc05102ee2e5c95686d5070e1f541cb8e49118a178a0f7c6250a4d01461a682d30f9a2e5c042874b255a1b0436a83870faa00042a584e3072e392446288ad056e292c9fa8a610c4a04c432c818f1b860b8c08b883310a2219c451831911e100065cb80850002100451681ef113621cc92f8a7708f20e1c3ea92ad118a22b415b92c900a20b8c2a78069079e236408d8352800311e45cb8401255a1b541cb83871c921f544628177000228c496485e380a20434a0f889902d244ec44f4051972e4ab436a83870faa138c1cb8e49118a0adc41988510b6621e444688a311b2068444c80510bc500060bb8b97255a1b541c387d509c60e5c72488c5115a0adc92f81ef10a221cc44d888d11320f3c16f8331034200042f1c1692c590f3e5cb925f070e1f5495688c5056e153c03488d901da04d42f14177972e0e1c3ea92ad09c60e5c72488c5115a0adc6e182e30666045c4198851109a219c45188f10a9e01a48ba88d882370f3c1e881770235178e85e94af0bc605da23ccb97070e021420087d5255a138c1cb8e49118a22b415b85b12292176c3d88a3110662144426886711464b2423c8dc305c60ccc4784479972e0e1c3ea85db255a138c46282b708f2201a44cc387056e0d4ca0f82730e3d201e2d988d88fe328ac36a8a268f8f25c48e547218c2628da2b4c6252b0d10060088a43002202145cb83870faa295c2b48a510f9a15841968387172e1f542ed854b255a138c46288ad056e2cc416f824b10a22134451886508f2236430885b302da2d7420a843d14261e944c288ef0e4223c410b801308023c6a390c8c51ebe1a5c39044798b7615140b4941e8803100423c4569802215a452147219e360d5a2b4c085172e0e1c95687d5196e138c52b85db109a22b41c382b7065a320c8e48898810b02141d18b97255a3ee4462842b0d8215a44a045b384964fa42ad45698f3220649de8c2d0e6620341da8151217a083435d8ad10a263db439d442b8ad22e5c3e6842a8ad30044042c08514b50e8e04283a3148615a445687cd056e2a4c2b085950b3e168c51a89b7142614fc18c88d9166218440c7861b1022294c4e884230b6515a64568b97070e1f3415b87210ad21f1c18987d505be018c2b180a50ac115a604288c5115a2e5c1c382b70ce60e8c95686c114aa392479b87d514a618943e685611f5a0d340318569087e1454106963d06a11c8604292c68c87063c95f431785a60c5c7be45e3806203b2215c5611a9d02164628b97056e0ef463594af0e421fc404280a50c26178c5114085856e2e5c6358a95118a0ef43f894af021a138c7ee80850b623f1a042c2b7172e31ac54a86c1118a0ef485e820d08561c843188fb9295e22b41c38085100e1e4435c86bd0e6a413c6c88566810b18c445682b70c860212403c42b069a0bcc21586810fce)) (q (ReplayFast.packedGroup 6 0x38ac85c8bf084431e2c4be8aa9064a04e443487ba83e325f4610898515de06e6182857680eb01d452c822100f21e6452d8a430a7e0f0c0f88247037227a20f8c7990f3601e4771807514b6309c4d088d7172e268c48b88bb0442290c29f82330f261e442b0804d26362e14b3587d50b8216fc2d286c113d20de407084a706821eb41b8897b06ea07c417b83e304a605f4ac09641005e10b49758412848f0d8c1194223844626da119c9b704421e6403c8a5b04470d5c52142218f3628d20f7c701117101d603a82bd13fe015477a407580f61e643cd80791dc6296c45a89a3122e01d426f886103de28d42ba8207013e26ac1e1861f23d1081e52d8ee3116a268c48b84df146a15d404b8861009a295452d82070036184c0d64207868611b20f7c07b00aa1e6452d80790f363b8c45a89a311761e4c3c8861314a2467c0f1407580f61e643cd80791dc6296c45a89a3117601d402a836303bf1c9c51a407580f61e6c51a879914b60f0c3cc879b00f23b8c52d88b51346077c430854b134e20fc45d88af14aa27a44ab81ef1cd60c542c280a110c645044128d3d05c20e3c03a41ef922e22ec30f861d104e02846cc857a83cb2b6441241df946a14fc521413583ba04d472341c7839a004c191890b112a344c0f281e71c56090c49541358e3204d20dcc3150e2e091a0d9c94515de2e5c4d2926113262aea0d6c9d30b0a27aa0d4c2b5062e06a44d789b9135211543098e1483530ad404f81a90c261e3c46c88c1122a0c3476681cd139106a64e988111429063651f853d13c904ee30991fc826b07343f589a31176245c689866b1c5619bc3c4878b01a6283c4d983230f42444c4a983d30132114a049c4d30bd2024c52440b3813e0c8c1874079814a1e643c9879100f240242cf818d179e02cc09a813b07ba157c2b1842f011654440178e5b044606ac0ef945282771e6c05280790b3e1a14059833f0f961e640c68bcf026a207c52d8793165640243c8855f0ac610bc0459511005e396c1118da327723decb0589ff0d9a0de438981c3057a2a643d089a3134222ec68988c506220d4c07085cb0bca0c7c4d989b90c2619c42b79324826b0a14b2440b38f36029403c859f179e0634804879914b604ec0d4807b0ac604d403192ff0d9a56ec05994d5098619147f889a30b9622ec2f2850106160c2451a862302521d620d4c0a500f240243cc83dd0f36029403c813b13d21a143bd8a590f32296c3cd8a35090a26da09dc0a500f2167c5e7818d20121e6452d81a907ba04d436694d50b0227fc3cc89a3134222ec6d68701027504d609a862e8353029403c859f0ac6063480487990f2601ec7dd89ff0f7e4e2407e93370c41063603c818d014a167c167802d0abe158ca08842f2d22015c8f5822103561b8a0c6c79b014a01e4804818d0cfe1e640d4877b260506a60528079201206a47dc8f2f0b3e1e6452d81ad132a263c49d8b59184e17945289007162906b63c987d306f23acc3fa85628353023452c418d8f320234052807920120f72076c2070e8d01e605287930f2203b403c808d031a06a436086ff04c6095c1308a59035a0bdc17e87b5163610dc3c241ad9f461e6452d879313d206b41ba89ff15320e8c4d041ad8f3227a452d80e1035a21ac4ff41ad8f3227a452d879306de0ed4a3c898f152906a60c680ed0f22149c0d68259036e06cc03c80a50f32296c0dc864f282210dc02b95890ac627fc97f87af0b4612fcb4c418d80f203b4052879914b61e440e3818d0a4e06e43279411087e10dc01787432c7203dc2b181a913fe4bfc3d785a3091a5a620c6c0ed00f2071c3cd80a5011a1b040f79411087e10dc32a84b3005e168cb1c80f7031a375424b418d8f32296c4ff83cd25fe03843c98791007608cc0c68a590c8a070c9fb930d0f4107be36080ed00f2071c3cd80a5011a1e643c985670abe018c2d18fd31fe23a7c2e790c3007a13a42648151001a30944ff8a590c8a4adc4f441c7814a071c0f785cf282213a468441ef8f3602943c884b30f661edc80181ef2a7e159c55e8057092e3aec2e441ef8f2610fc32a91e6838f02943c88527035e06e43279411086e58e445041b98f2249cc32b407981da1e6c05287930f2201e40f781c703f645c424b84bd005e06e404581af0bc658e429685ca83731e6c05280ed00f21e440e39171092e12f40fd81ef060600bc3cc81b929724f0c07b8aab045d071e076807903de1e643c981b3036e094c0d6825f156a562ca5c40ed8f36128436581c70e6a125c25086cb038e4e243c986b301da03f4571837681db1b2c0e38fd909421cd4076802d0a5e1bbc05289ff0abe1e643c987af0f661edc3c382a904b2096c17b8fba81db128436581c727121c4c076879b014a1e6452d87931fea12f47ec86b30f8e00bc3fb953f010e50ac2f289ff08f23a944f289e10b8f201c4d141c78d9612843cd80a50f221efc3be84970b921adc0e385c71d7d1df63c886cb09421e0ca1280a50f32296c3df89ff079a03b49918fd90f8e157ca9f80870f5e1ecc7e9877d0bca1b0452c83811b491e0e3c987910dde24d435c932304a21e0c6d887808f7f02943c987912076509407b85cf0e5604943e346cb8f32296c3658a130476294a365c0ed0f361e6452d8a39146e28fc79c86cb0bca54c44d08c3c8d971e6c51b80ed147e) (ReplayFast.packedGroup 6 0x2ef448d8419083a090c926421f8cd6495491540f380d22aca042c0530f9a004440f821f0d0203cc4ff8a5b014a0bfc13089e9010a22e41354261843e014c3e68011103e1a0405282ff01e627fc03a85e502aa00747d882611d3a48d42e595c925ea0ec2130c01114b6294c7dc9632843f03cc4ff82bd0022296c4e88dc7117223141de85e527c103ce0088a5b078601d402987cd103e02940798a53007217943918f6f134254c45288673171a087c1b182c71aba02c4313860913f5087e03a89e907fe44c44aa834313a103ce2f2826080a701d42f2805301e6087c5298c2d1dc60a4c4ff80a50f82167c2284293843e294c07985e5185a3b8c52d834d077a0a4c15e87132c9a0abc4d0429381e6179410f8a53185a296c77180750526274445b89e9010a22e40528aad04d50a4e079838100a624946e3829311721dfc5cb88e6843f03cc2f2821f08223b8c25c84bf13fe0af41c08a4313a20c7430d8dc7117223141a985bd07c912fe03a84be89730ed47834411843e27440088a5b0786536210fc21f0022296c0798075116e029455683c31ede0ffe4d1823b917609aa10fc0f300ea1794771821f097e27fa10fc0f300ea22dc029834d0f860d0c51a89e90e4e021445c40f3843e27fc1c080f300a601d42f28a3514aa08ec52d8011101e290c1da853f0bce3c4415e89d119b627a474183152782265211dc21f13fe03cc7bb9312843f03cc02980750bca087c11d8a5304c32c4caaa423b843e004405280750f82167c5098a350476296a10fc0750bca3b8c521880f10160f64130873d14a628d452a853f043e1f042cf85a3142626dc20883ff0b6a26546ad421f8c3601d49768d5b25fa265415a8d1313d2542466d89d081e7014c03a85e50d82295436286d514a6294431286590cae03cc3128075043e1794771880b1f261cf4827421f843e0292079c0f31dc6203c40583d90e7a0982079c07501e6305a055c07519b9014e03a85e500a602ac33f86810ce612e425fc80f10160f6439c8260897301d42f28ee3014a4c0c228c03927862c4c9c486ef044a5acc07986bb2b164c8c5d140ab946a01d43e685e514aa02ac77183dd014a402433d8a1313a229145298c17030a03ca055ca3514aa01d42f280111486203c40583d90e26098439e8a530d8a0e9c3428a1308aa10442da80aa874f29544e8938d2a4d014e2f2805313fe0e0451a8011148614fc25c83a725fe11443c785b7114e58f41a944b98bca186c3098a5314a230b433d8ea314a90e9e25c8a55146a0044521853f097e28941d3932e897f28d40088a430a7e0e0403a85e510161c4c78882bd13a2376c0aa8a12897328d433f868114261dbc4e844a383c60d0c39344a1960642e224bc8e314250146b7780f7214e01443954465a682119c28c86b6844f11947064147887a089c6bb413f90a222a206ec13f028e0372242c6d5053e4582216cf6d1bbe1804383899f2c350bfe03a834312a909de9a987ec819301d433d8277067e06d458b842d003a033c957940305fe4f4c41e865b04c610d4064870e88f3189403a867b030a195c21b8b3a88db16545828a950c4a1b042af8ddf1f5a451c21f8515031255b2216c1b50cf60cfc13f4413904e095a1e6c50f267906e63c68b2d184206e2191c32315b10e8e2f285cd1dc50dfe2fd860080a7014c771435790322c441bf850d27d50c960e6807515b243bc1da876714b50c5e03a8d5c862359d4a844303a1ce1832180c0750fb2205403d826125aa2bd2167c603243d0aa601d873915350a167478a5514262dfc4db89d100262b92139cf1b06a509ae4db8a35013e255a130c0750a0200f4ab88f0684a7022419e81b505ad08fe2c1956280f310fc03c40ff81fe19720c5c087024d04c60a78c588207040c30d871917761fac4d189a11a26253c33484fd1d5d040e5f38ce1292e040c8cb813d15121c647578c75026226546898bcb19660c043d241318fa61f4408c823f09aa20aa081c61b0e32040c4d2903523c609cc129965882071c644b58aef0eaa09ac65940e38c4e18a4ac040798dfa197a01cc03701fa01e4006813100720b1c34a4039826201e400680fd00721f340468ff50b96128c25c80e305522b0c38187e2807304c403c800d01fa00e4251855e8073541408185a31fea04c403c80391baa159c1548029250505466138a5a8207040c098c079098a3fd2081c011026203f408185e50b95040e52b81511f72040a0a8c9f307f229e43f78b5b1899040e52b869316ee309ca3a40f19f721f4203cc0fd0b9601e499e8151029e03c47fa4079a67a03f4a82815106ee040c0c5826100f21e5a130d33d2a0a054407e83770206062c3cb80110bfa1e7a098c0fd00720984098933d059e0ddc3c885cb1fea053c07884c9020613a40be852681e303f41b8909d097a08bc078802e826304c42bf81fa826310dc313800d050a098407e8037184a0b1c09882a90b9504c60988b1a8553003401b82311fea159c87384b915864b6a142c0fd006e01e45c682850b963fd40a882a90ace0b3c25c84c5005e08c409290e6859f2e341768102855310dc1769410850b01e407e8285086e4cf4176948521390a1603c8b8d01fa098484e8795058e2c6c33d94650cba098c548426181fa2b8a12cc71d2729095e36986d11091094e7fc8966848f588493088488467))))) (q (q (q (ReplayFast.packedGroup 6 0x26543ea966b06f25a8454540cb8e96083c52d85d50a72284c03a89b704c2071c6d789d114a2525406582851d2a357c4ff420f8b62152c10789e9055e0bee4c189b6855f083c4f487cd0fce1d2c2ea83dd0f9a1f9c3a5881f00ea3ac424e89d0841f1f343f3874b103e083c3eb824e841f1f343a585d50a72284c2a589b71b5e294406489d11eee083c61e42798a722da45cb88d724ba15543ea8d5b082e04544268849105a23cc3b9424f94261d1451a41c78022290c29c854b25da284c6d78a510f9a1d2c0e38a570192093a0e3ca430a72152c9768daf14a21e8c61f8c6312fe10545298c6f172e18946dd89e88197284c2a589b70022290c97680cb14ae1e8c19d897f130a35045b48aef0dba405449540cb9426152c4db8011148614e497681c7146a00848228455184635a44918969132a2c3c033861f2026032c30741c78022290c29c854b25da284c6d78a51136e09840e389951ab6294c3128a8b2cd509864db80111486152c127c98313d1083e4d189a51216344c4b59015202624aa0f7c12102c5072642583e8833312b42548213041e2ac2087c0750b3e383a06dc2b503de2b62042c0851bbe18ac316807c810b3db4383837f0931018601b83d91849008e3ce8d5c804301d42f28053010a3b8c521881901b6274452a829f004225a44ca806125da28d42ec85db0bd6179c0878a5125261b5467480ad13d21f4c389846f072621241b18e8f102621540e489b7076a02cc5ec8022821f06640428a4300c228d42f385eb0bb61764010899511a6036c4e880531dc6206452a829f13d20e441948397021d06660428a4300c228d42f385eb25da176c2ec8021132a036c4e880531dc6206452a829f06c626dc19a81990fa60e4c424885503920efc05988bd10764024011419981b627440428061146a4bb41b189b7066a290c2f385eb0bb6176401088d300a63b8c40c8a55053e1b743e7810f90925af41f44061810a28d40308a131486014c771881914aa00844ca80db13a240942f385eb0a7e234c3e887d50dba0e5441988491102215418e875707ce056a030c0851486014c771881914aa00844ca810f01b6274463589e9146a40942f385eb00ea46c403087d10faa26dc48386dd072a2aa44248855039a0efc059410f9b362942030c021132a02140298ee31032295433c87d11ab61b04529862517f2195c80c8a24804737ec509402180a60214771881914aa036c4e88a4300ea179445d8199146a17ac1278a330e26204c1da8261093e27a4010838107260e544ff882b039a133c05993ed136d008602980851dc6206452a80db13a2290c2f28075049e1c4c40983b504c2127c4f48a350bce17ac38e885510f628cc485829f004201840118b9511a214cc1f689b7021e0d8c00b406180420a7c41582790db60182010c29f00421b74030827884c3021477182610332189406d85e505ce093c38986b9041a01d440983b5148628d42f385eb00a6206452a871d10aa21ec51989d1053e16dc2ec85db10560e4c13c88d1172e23141cb835513d20c5c4ff427987d20fb419a815a849f036c4e8831d010a28d468988bb01b627444b78a430bce17ac4e88cc3077e21a442c4199946a021477185e500ea036c4e880531032295452886d5055e1f444cb896b19d21c4c40983b5053e266c41f824f03320c740884275913a2a22127c0db13a2014c0428ee31032295452886d5055e1f444cb896b1b7224ec8414199810a290c2f580531dc6206452a8a510daa036c4e882af0fa2265c4b58db9053e141c6748279144a4a8c29288fb11fa21544158275072606641274279810a3b8c2f2807501b62744029881914aa294436a82af0fa2265c4b58ce90e26204c1da929313d222ec13c42af81b627440428a4300a63b8c40c8a5514a24a4c4f488bb00ea17949768a350bb2176c17d871310260ed413cc279090a0cd41b189b684f3021452185e70bd6036c4e8837907020e4c4ff8849058e215485d8279055d0bee0428a43146a179c2f585db0bb24bb406d89d100a63b8c40c8a55252627a436a829f1a8a4c141bc839313fe21241638855217607241df82af816626da130c053010a3b8c40c8a5514a6014c0428ee310323e8c45d80db13a2290c362826125da28d42da85d90bb60abc8b189e8855f0d8c4db80db13a20cd40428a430bce17ac52986c5053e014c77188191f4633a470289670726253c424869910aa027c3c5907684c3294c06d89d10d8a2b6a06dc0851486014c771881900ea036c528867b146a14fc52a826113d20cfc0da824314a6186c149890b1a26218473e82b314260bec4b0806325da005a149c6c512a22654487426180a602147718819148628d452a85e70bd6036c5288261118e2654582898d072e31ac51285b70bb2176c23c884913fe21541dc94ae84c30e4451a8085148614fc06d8a510cf622bc15a8d3d10c2063c30d8a5304871894211865881b702140298ee31032184c1218a5513d22a5c1c8899501b624ec5de8195244e28d2121c261031e07740428a4300a63b8c40c8a350a7e17ac2f38a550daa2ef4121893715ba0e4c1ca8b2d132e0df43e888550bb22122130c33f03ba021452180531dc6206451a853f0bd6179c52a824306f20e0417b82c713fd090e36a86130fa6036c4ca899710b2215449d886112d6222c31a88fb22a6) (q (ReplayFast.packedGroup 6 0x1ae46bb86b726465022022c62d253501060228040876318243268b648753164c80b437f887e0b8a1aac7890c6e2422145c84d2192219414543478112510a1a0c7e306f2416219dc6270ef10c964138889109206841c7919884871ccc40b86eb1996090c4068ac3074a1e445838ec08647254c2bb417b82f65bda032c62d0c561ad4289851100ca264218bccad111101860a580608173055c04d80b8861318ec63b885b20610c0e213915285cf0b9c4224241a3d610fc32e82f50acd07ee12081fa85ff0904af441c1931220fc4be8aa912fe23141db81c083872b0403e41c1857a0e045bf8ed706a2070c0e042fbac1a1452125c22b044a153c01e84b72212092a177c1f10f510b9e41988808573184c4e7892e855f026c42a42a787822a2214ad28b057e0c2210fc61320a2087c26c83470a490a364be8c21130a25ac7d292391bce2d4a09ec0a3061604f4675428b8ab257b403942858f4e25f45d9893d157507ae2f281eb1dc50876314870883f7157c2b184392be5062601c81fb267a56241bb90c32cf1014622e8051267a087202ed1470f3a204c35c83670d721adcaa381891fce10dc02e8590841f1764107405180a21f6c0fd4279883218e2130cb5929cd091e34082fe828f16840a3424387b20f5c01e87390dd6091c57d851304861aea123c6eb0f221ae4121c35d0fbd08f63ce84ab1bd5088e3e887d524c2093427091ca841f248c4ca84d6825b262441f897d15520f0409683ea840b1d3c519812f87d204bc1f841e7a4aa19ac42681672275076619b81cd170d038e071940283af051486082ef02c1071e914885b127106ce30685f10b19064611e933d00ea1a143e0881f20122c4c0c29429289a0f7c01e9389054e08ac0c8868500ea4dfc85682050f02121c24895cf0ac90646ac5897b060659442c6418595fa158a091c43f086e10f40088075030a18943cb846507f9042e59f8e4a81bf113429e40c7932641ac42a404180820c2a059c3cf0d6e223c105406f93ca28dc94989cc80b7075c0ec828b051a3b52021c81900ea016c578873a8037010c08580ea802f01bc4fc40138a9601d40098017018e02cc4f480df14b6006c9f88af30a79037e05989e9018e004c2a580750022290c06f93f105f5037e05989e90026031c00b8a5513a2037c8b28a5281bf00441d440b38166005c00980c70cf201d406484230c4a05e432b8a730f2d032652a8a531f461b141d340b3819200442a592ed0026031c33c80752362005c52a8b17036a166462982432b4602ca064c0c7002601d400b854b0f9a2a8409140c794a2152c0528a4325da14e400b8a550c261b54009846f0fa2319c97e8995132e107c21382bf058218d449d8d1312d6209c47f881b111214946dc875d053a246a059c9b700422c2c6774017802619fc00b8e1f062616646de8a5b0a9601d41e180b313d2477c19f80a513a2525452192ed018e1e2c06480df14a23e843e487ec81bf152c318819724e2566c06f81910e5a112c0d98bee8193031c15e89ff002e02cc54589e8818f152c009867f002e16646de80b313d20294521853925da387c19f89d120ea26dc52d83c300ea0c8c45c8b9711b21d04b3540b3802619fc00b85991b7a296c1e1807505a614f42208af32616525200bc0c714b620642a580a525da0084009867f00ea21d43e18313136e28d42a580a514864344489809f19de337c8298915123a2744a4a8b6911ae2304059801719ca16fc2e0830d0782019c03683f7057e3c1407540c78a960294976801300ea031c716930b0682274424e89e8818f28d42a580a50445004e2a5801313d2031c57980a50191032e0fe85588193152c2a98a42818f004c0638a5513d2284c2a580750192004440c8a430a72071c51a80cb1d620c5413c89d108aa247415a8aa711820c9452940cb8a96004c4f480c714aa03240e3801125da284c0658a50838f20642ce8883080a27fc0f1842b1171032652d80c90b3a004c4f4807507861dac33184408193004c4f4854b146a029452183c32259004e0e3854b00ea029452192ed0a72032452a86730026206482985ab1872274474785a9080a27fc0f183e5070222e43088b97220a1232009c1c70a96029452180c914b62954339820f003a152c4db80a5148614e4976863114263ec4a4a831f13a2004c2668247112622e447589451342079c87781c511ea264c14a82c108a611ea123c3c30a722da45cb88d724ba45142aa87d10faa225c033824d0536472c15f946c841f152c05292ed148602d483a8279057224520e3c2d30a96029452192ed0192071c52d8a511426184c0c885390a9607f43728c6116da575c483890b0dc205ac5ac899520d6264c93082472c52065c42a41c7942629440658a550a72152c0fe881920a627443eb89b70dca004c19a8c61121a133436f86e111de009c23e40cb946a008456440c793d2031c5288a97132a24ec0e340c793d20e443a5854b00ea02945218539041e032c4c68a5b132a22bc45d891704f2167406382cd062a0b9c4e882b504c22b6213cc0210099098631289e900ea16743cb963d267a0ecca9584071aae102a0e3ca131b3a2942064c5d50a96032452881fd25dd032606583410e961f342ea8a130a9603244e881c7146a00842ea853918e6308c48a8b9715da1f5430f839304f1071e1a09075125a) (ReplayFast.packedGroup 6 0x3a6416392830b4601bc112802f0866157a037c62b0d7a10242af403980ea0144049818d0c562c4c0a48039024a021c090837303121f8c05786b300de1054217843714b21c4c076873314a228d45098a550daa4c02076ca5900421c4c52d860702a64e243f584d30b8e25e2037c07500a2024c0c68e9902920f342af851901d900e603a80510126063401c84090acd00e6014807500a2024c0c68e99058e18ac58981490d7a355c01c83611486158c2cf85a3003a062c21584990e661cf452c846b00423cd45908127028a01bc407418b80ea05240288093031a18ac2b185a316261af401c8e99058e1c4c0c1ca5b1dc60ffc3f54163932a344c24b41498126014403a8b130292058c007818c82c716542af802b085e10dc203964b128505260a480751626024c0288163005e377c0c1818b031b4cf46988b3a8317058c01784331ed9060e02b8e990c5612ec8c24163829201d4589859500a208942af8ddf036605763ca933d081256720a4c0750b2a024c02886a30d4e42b46ae8b3b06e602c454f8e5b0b2a01d42af8ddf080e3fc42c785890186257ca5f40b1805212ca049c149044a02c499e80930b2a02cc277802f0abe10bc21b84071286053e04381e081672a042af4093829202c41b68361267a0b1c3ca807500a23b5401c822b044a024c35b8a81158e12ec26083cf005e00f42af859f0b4602bc3f18a59004202cc30381530242159a059ca4314b20074569881900df1ef43dc82ad14aa082c03789e90a7e06a2049c0b1267a02cc20380930abe03b62cf846a816705241158093007a1ab436080b106da0d8499e82c70f2a01d40288ed50072089479a850f085e10cc01780b314b21c1c076815d031503b603a80af01da12d42b188190242181c0a940ed80ea157409381d71026296ca35823b132902ce058933d02921ab479a82250a1e10cc017842f082a08ac049803d0d820db4163879500ea014476a803900f6233422e83a314b6181c07680af003a054c09085630f7a1ee40598a55035a22d432089a281db168c5604093812602c499e80ed080e159a076c1490d5a02c41b68361267a0b1c3ca807500a23b5401c8f350a1e10bc21980ed0f9a1c1c0a7881915a5053e52d86c100ea181c28e946b0ee21db44ca87c11176168c13540ed94b201ec46686072a59024e0a486ad01620db499e82c70f2a01d40288ed50072290c115822500c6024c03d88cd08ba1bc454f86f7055a0e8c3038a5b079e021c076850f0a3a10bc29a40ed8896117c203801d0abe060c45a87bd1346080448b8e4b029d024e0a486ad0d8202c499e82c70f2a01d40288ed5007229640b1899f1d76204c52d8423012603b20b1ca5900c61b043ca8a4300ea3b0404381910a2e058c409818d1481064603a850f0aba12d440c87710c0e14720b1c0750896145c4098a5b0592392a0a7c9e5146e27343908b2e816301d40288ed50292089474c8797182e06441b880b12bd2157c0fd92031ce601d40288ed50f2e3a6420b8149044a02c40fd869d08d2158cabe95e1182e157c90184eb03221ad401c822b119a181c0b1851d02a600f2058c0511daa01d474c8417032205243cb86b50b2a02c403d8055119a296c1d183ff116902c603a80511daa3a640c880b106b6558a058c59500ea014476a81490072290c74c8417012e02c40a7881314b60cc451a435bad0618820c8c07500a23b543cb8e9900ae0524112800f005e377c60b8365155e2c8411580f9007a060c35a86ab0c2200e452184170ac61f8c2b3859f14b213ac010801d08d214743038e6510321ef41568a55040201bc4f4853f106a034a01cc22b044a00e49e1803d0a26430cb5b836d1d3105260288ed500ea05240c881b39d32015c1bb4191829201443ca82c7267a1afc204855f0b464a0c7f88aca829301d42b185670b3e2c7c568405180ea01441b4836b02923a6405e8057182e06442b185670b3e2b420a1d04f0acd03d652d874707ca134a05ec0751625014603a8b1300a201d40d98e990c560d9c05e83df03221afc20684c1277e2c0430640bd80ea06cc74c835b017a01441da80f508563b8c0a1842b14b61fbc4d188bb2dde062c135414382862a142d1816081eb01d40d98e9906ce18ac05e8a59083a1afc35e871303221b041ec8a5b187a03d44d0441d836602f41da840909822c042af8a5b14b2168c01083ff0fdd06ce20e80751676184417680bd00a20ed40d983d907ae00f421584411032105c46482cf0859110602881b3083a01d459d8611017a0ed457c8417119110ae40a845c8367513403a8b3b0c2202f402883b5082e23242ca83df0365107603a8b3b0c2202f402883b503220f7c0a6958f00fa232205ec075058e3a645898d5d1abe5a0cab1814d017a064420e822506ba2aba20ec9910d764dd48f54191893244d205ec6b5132247ac273856680a3004401c83e300a20a1c4c891eb097a173a028c07516260044a2685cb0b9e131420b80751626014401c80110a021a742ca8191068a02f220bc5a3151d10465298a350c3656aa205d1eb095d0ff61c889e88217042c8bc43758c561aac007837487db295452889e914a642444e843e78abe25cc2b343e5856a47f21dcc6090655070e0e18562876f0e3c16f432b8ace0cac21f86552c91090676a82c718061ba412086b704962f021d9c6e90c4a))) (q (q (ReplayFast.packedGroup 6 0x2be3188fb90c262f745cb89711d52474407889d1058210642ed918c811b014c00d8e1680c300e451a80530c62006c030818714aa02345218fa30c2600e403a853f015e296401080b1058e055408d8c2106c6034a058c53f28d626544cb893b1a264114430896b1652454c15a881b043d02be02986310036061c521853f14aa02347d18613069a015452989e9056a218446c885d25be25444b488b9128a389422d8c75075a449471582750429023652a80530c62006c8d9805503ee0ad4030818714863e8c309803900ea1b0c51c8219023a285c52d88152341018600d8fa300a6184c318803900c246cc0468055148641f40fb853f056a347c05789d680c3006c7d183a680a72944064807b14b200e40588a5b1032014c06f93bd0022290c00d85ab0b460074099853f01a624540308fb114a63bd44b840618b56168c40c80750ce61f0c6498039097e4ef400d8357068a146c40482c701ea01845f58c9b0c5206bc1cf8ec6826700e451a40c9807228d40588a5b0022290c06f8a51003601d40648c15201200747d88a550a7e284c22a89e9056a4b7c52940c98162296c09980c914b104ce40a93a314a1037e0588a5b144a2944009877714b102c601c8a350036037c52c808d14860f0c03d94d5134214fc05882b5024325c4529411d80aa27a400d808d148614fc01c83c300f653544d188bb0fce3b8c15a91c303a247a206fc3c3023a268c4d388af1176245c41f8121026604d44f482b5062a0e4489891c3257e450459181d1170a068406f83171f7d04d608e89a31176245c090813300363ee4804801b02423ee408e89a31176245c0998363003a3ec408e89a31a26006ca43413380363ee400983c30fce00e405284df08762e144f1963700364134052803900ea46c42a44121878604744d08b971346344c00980390036048409980a5144628a45108e0b0fa21f4c8fe8e2b19a2176c1c982c118bd04ce00d811d13422e5c54a89a31a2600e403a813329b627ac0aa947a8267047400d81211346344c01c9009082104863f3801b04b9047601c8021184d03e631a884c81eb022c30487b08073006c01c80f501f2101452d94db01ea006c07c840514b60484a17811d007201ec52c8fb91e5e07341e18a1f063a22e44d08964824303e403d8a59023a165400d80391f72101452d80f51e5e0f0c9388175186a1fb466889a3134213547b680df12762e5c4a784150fa6588434d863f023205a4b14411d803600e407c807b14b2004c2028a5b01ea23b207cc03900363e8c07a80f914b201541f640f981ea032600d80c881eb03e407a859500ea27a45e291f70d3903e601c801b01ea15c452c82b51f72165418a8391089a39da07aca250036294c0098a5900aa029400d80391e5e03b440a8d2b0fc20de44f48a430a7227f44db40ed8036029452185391e5e296c07682b511b2268464340ed80262964058c05513d100e607a80b101da01ec01c40ed814a290c00d803900aa03b207ac0b1012200e2077d6f725cd02f603d80bc81db106c16640bd959a20e2058c5951f5a01d45c68595016255f42b140b18b2a01d45ea858f0a2e402423340af8d86275204ac0210127355451a4051902a296c00d807b1f460ffc61e403994b2004c512401b8036296400980391449006e02887e3012600e405780ed14b602c405e805100aa01ec03a83a5003603bc59d80f5012a22d207ad6f701e902564d088d713460294521809501c2417451240f580ea167471d9416812b22ec99e80952ac6025c4ab40ef958601d431584bb1aa21e5a00dc379012600e405780ed14b602c402a807b116a02941a689a7107e295452183c309ea0fa414f89c51266006a076c81515f20f844af8f06812701d42f280ed0126296a076c0510fc600e40528a43078601544f48315056a17bc2f6807b14aa28941bc8ac3099e03b43f689a3134e22bc41f8eff039103b603d8f768163014402a807b0072029452187e308ba0de45618815099e296c1e194d50786268c4d388af117620fc51289e912ae42642eb82b5062a450417383ea815f015403d8039014a02bc22e881514b6309c4d188bb13d209ac15a820680370ad418a8c2703e6260468d89a3134205cc45788d70b8216fc0248133080620b443b801b076e03aa057c039014a01d42f28ee3012736d440a83e1101d014622e8093056600e405288150de201ec0284093817a2b1454f806f00ea1e5a037c79506e901465218a5b1eee289452885390786184c8234039812601d4589803900de03e424c938905da014402a83dc80a301d4589806f082e00e402b8b3b0ac6167c00e81492b12024c07c84991dc6290c52d8051267a1ac41b793890c220bb49bf80af08ba1ef43dc827f026a2742057ca5b078603d2037c03900ea3a64315836d00de1af42048fef007201d474c836d0c5601bc35e8409058e0f9a037c0751d320b1c01c806f0ace157c08e897280df1b0403a8e99085e10dc0378a9f058e05240498a590e26058ca35406f81261a9401c82c702921c4c85380b101de168c24c8182807301d4589809300a2063474c82c700721a9c352837304c62b140378433086e00bc38881bf024a1cdc3b087630ebe158c0ed87c30916384a037c5670abe04944b9403980ea0144049818d1d3200e4037856708660574017406f80ea0144049818d0072) (ReplayFast.packedGroup 6 0x1adc03d919b0cb2197433a805d2a55023637487330c4a1e7432580430d6e01ec0088edd0c0608ac0b2904f011a19d43a4408da6461e0433b8686810b130428896f70b2101ee374856880eb1ba40a340618022290c517856120b901561be823280a71ae412586b680a316847db404d846e010c3d38c4d2d15010e0008a5680430e8405f401b8022290a009d3d31c3211840988b348003006c4ff800113a2004c52a802114b63c441bc83811cf22962010c01b13fe0af400089d1002629540268335292a162a009c04d0002274419a801b13fe01ec52c801307022894010804314b60ef40289009292a0af449285ff14a21e8414c83eb05d21cb40ab86df0a65010e9de8050804301ec52c804d016a006c51a80210086268c0a88011148614fc3054043809a006c05a8a3511761c9a000c1dd00a60184000804314b601547088a250026296403d8a55003627fc52880a51eee184c5218a990a72268c4d2893b1216344c430896b0dca2fb4162857880ab01d42b8818080870044521806100a60134021857108360152021c00100a615ac52c8013144a043c0214055803627fc0088a430fce294405a807b0ae220541478a55144a284c0fe861300aa2dbc8a98af300ce01b449b8b27129a294c7d1869b03323aba02ac8150d821f72000c06100a6013405a801b067e000452c8571144a0c6c57988b316e601543f3801114860a3c29c80ca80ab013405a833f0036014c0008a590ae20c6c455807b14aa267452d400180a6006c0098a250b2a00043408dbd05e6296a000c01b13fe0cfc4f4800111a222e4189806114a2013452a86d5190a015495b406180a6013400d89ff00ea024433d8a5900260e0451285950ca22d9c189963d25fe27a400088b911a22e2c6428a5b002236f452a846d132a22bc16f8055816e329a029c04d016a006c4ff807500aa01ec3408a590026008451280530f86043c0308819003a3ec452d89e91d4a00044d0405380aa01ec52c8a35003627fc19f805309450186528805500f629640098a250042006c4ff83810d0228d403a87c3021e20645098a5b08aa0ef46d28ea51316042c36f86e1134626847e38917118a04341c28c7280ab28d402680b5003658f439388bb13460154a6a8a5a80ab013405a801b146a1c9c45f88850022290c04a8a59003627fc0088a43009a0c7c15e963d146a20540308f4b14a2184c3a6404d811a28d402a8075136e02149858a1300f6006c4ff804d08aa296c1de8f7729aa03344d18a531a26125c33d8c1519510236042805500f626dc00d89ff0ae234ac04880a5144a20545288a4314b6184c29c8f771e3e2a62042c05500f6006c4ff89d1010a289404692ff13d20dec19480af0022290c40a87dd0a721b041668dc91e962942057c08d13d2274402a807b14aa006c4ff8c2f14b502ae46989a302220fbc5b089931695023602a89b7011a20543eb804c811b02144db8055011a02f40528a4313a201ec52a801b13fe296c38c8a99049e24b44d1408d80aa01ec52a89b700ea4a8440a8f20810b26dc1b189b70b46274402a807b14aa006c4ff89e9065230bc52d804d0ad658f406d80432012294202ac055136e29640098a250b46006c4ff807506863054123880314a22954ad386d5132a24ec8a9841514fe004c51280752616284c60a8a510daa006c4ff95a7132a24ec8a984190c2647445de898f1186004452189e92c7e065478d963d1a0d015652c801b00aa22e40f14055936e004c512801b13fe00041b189e8809b26dc00d881500aa22e448a894503c601d45568eb12616013424b85e50155015640a807517ba22b402a8aad1d624c2c0fe80d514a1015640a807b003627fc03a89d100c23d2c9508a5112ee27a2028c07b14b2004c512856b0086006c4ff869d06c63eea021c051146a010c02a869d0ae201d460a808480a3014451a808d0ae22742046c01b13fe01d452c838114a627447b6869d082a305465d8a5080c3006c03a806080a3077400d89ff00a2010c02a8a3b1e22177c1bc8e7880ab006c03a859500aa18942118123228e159432e817f0ea20b44ab640558b2a010c03a868b16122e4c0428ddf068a111cb414043803601d461688190e66010c1d9880d0b2a3b741438ad10abd014600d807500a2296402a80618fb25294180405583ba01ec7d181cd003627fc02a938b153a299a02ac81500ea165461b801b13fe0af4529963d062101460ee801b13fe28d402889b706c6078c029c9e9000222e2028c0b50d3900e60be83d4803700e400d80530c620184052808d0026296403d8055015e1b040fb87dd056a20541038050815f02bc00d8a52815f006c046801314b201ec7d18061014a295402a8a430072137c02986130c620d340768301102a13cc3f08ac3099e3bd456f886111b225444b4894516321d4c1d68ab9212e228c4808524811b2894030c039146a006c029863100c201ec52c8fb90c2602340578455016230ac52d40b1807201ec52c80210022290c829853f28d6263c0dc8dce815f01840468247007201ec52c80210036014c3188fb9015e296c0088a43277a414c29f82ca815f018401c807b14b2008400d80530c623ee403a83c3142636940aa83fc811b018400d80530c62023498193bd14250236030807b14b2006c0298455011a0044521853f14a602bc4a2949517dd)) (q (ReplayFast.packedGroup 6 0x29642ed85d914a2184c3d18f3112fe2f7400689d118f603e2006c733003e02cc01d8031008618ac74686b7002210345288a430f4625f46108a350a7e184c79884bb0982003403f8065136e355451a8aa90bca1c9c15a8053160227a42a1881280ff28d43098a1308aa06e2032c68301ad00fe52c8a510022290c3f386910c261e8c63e897f072a0e4c5cb87d102ee1b7c4b1884d064218d405240318002295c01880111486007ca8e803b01661ccc3a587a312fe26144be8aef1842019451a8b3913d229640088a430a7e2e5c3f386910bb6176452880bd196e184c46e8045109a212401f882d12ba0182032c0312a3a112452c4031803e547401d80b30e661d2c9e980310086019404492b1031e1e8c4bf8bdd0ace3f2452840658022290c00f803b008628d429f8a51136e184c3d183391e6226144be8aef155230845a0809d013e0b040f882bf08b2013685c8a8d077e0c3a018c00114ae004452187e70d221e8c4bf898512fa2f745cb883b15de30840268a350a7e2ce452c85db0bb229444e88613066e31ec7988177109a258c0308031058a00fc02289fe80c3116404a8dc0806320b48c9901500621cc2026ca5900024f4c0088c7d06f201349a480452a22588a026d3d301124a5caed86bb028612dc2b396d3088500ee06480bf0e6602cc032823d00865474026803b0c563a34113404d802215841638ae70f3a2c0401e881322661794070804d0122018201dc0010e6602cc03280450f3a180c01d852b0a1635ec2c896f70b5d00ee39980b300ca02fc01d8603008a1e7400f807f09f2163423185112afa111427880ca80ff180c01d8065017e2adc39980b3008a1e7400f8b3b010200bc03f80cba3d60b1caa882f92bee07d43c04081896e13c428e847f0101032603280bf058e1ccc059804515ce1e7400f8e992d060324af4856708863f6456884eb04563b7401e88130a3a0dac11f40c9808a164c17f40bf80021ccc032823d008600ec0ee951d003e1d2c3498a5916f20004349801114862e5ca3588ad0fce1a4405f87d50bb6176452889e90dc2472415a8177109a258c05240bf972e2f743ce801114861f9c3488379072253b41ca839329661b7c0bb884d12c6029415982bf0c6a02c4b1488130c7a460c580841f13c20b3c4f140a58f4a25f4554898515de2364894854503a238ac6ee85050e6101963a5801f0076010c0ee8011148629443d1897f12fa26245cb8aa9107e136c79e86e113fe58f40bb8381057a0c8445483e922520a82026c01114863b74058822b22660de435d80e10faa129c32385c2807700043ce80b32a3a007c39980111486019401d803729e2013440985e5014a08ac60586b90d760de43ca862b094e131c899802d1ce6038402b81bb0286500c2b083130b86248c4438bcb13321e943ea8a74814b1ccc02680652a3a0004ae18a5706421e940e089fe809b0004032803b01661ccc01b94f10f3a547400f801107ae534414095430f2a18ac82784c7278e13949f7878110021a3424483832dee55f42b0834b05f20132032c0010f3a007c3998edd10260194052803d029a02fc244868c817f1e743998edd10260194052803d029a02cc00880bf268200b42728a9a817f1e743998813160202cc35b86bb268e48bc1288c510f01029600080b3003e1ccc23185110a161a3435d878104a20aa2032c79d0e663b7440980b300ca02940228ae71602164405f862b2ca255f4b7b816101921aec28e835d044a14a4093802e819302fc3ca80b30e66142435a87811a660aa205fc0b30e661adc81d80be814b1e7439980a4817f142415440658e663b7442b80b32a3a007c3ba8065008a1e74052cedd1026194c1ed406580021a343ce8edd10260ed400884891af6194c04b859b0b26058401e85610a3a1304b28957d07b6010c03281d913b5019626084b718fe31f44f4837900ca029205ec9ff080227a2059c0b30d8254740218a7d12fe2e5c79e8a588167010c72d86ed0d82547400f801114b21e8c4bf8bdd172e1f44a35856114a2022c30988db0c7502c676e88011c8902be30982b51e61025650c8730811b185c30c81bc80f7226c413871f230501d622a82ee80bb00041908228803f023403d822b0e661ba431286b7003e0f6401e84c10a1250243fd8b3a803f0004046809500f61ccc37480450c4a1adc125805d00ea1d2432e86750cee007ca328bc105e20e7c17a90cf0482169a03ac08d012a090c03d87330dd2011431286b70496010c0088e8d09ce4cf417d837121520de4ab183210f4e025c4bf8b972a92023404a8243008601740088a430ac228d403a853f11c2284a04ac08d0486010c02e863100221f9c348874b012a1b3c2b08a7d12fe2da45cb8a59144a088c2aa4095800202543c9807b0e661ba404680450c4a1adc125824300ba35dc1d985ad0ff6157c1b8818509ce47aa04ac0010e661ba4046862500ba02546bb85ad01660bb204ac733011a01ec04a955b1025029609382fa812b023412180110ac21f9c02e86cf0086189439986e90d6e129c52185e50b7e02466218922811b189439986e90d6e01ec008808d0cea196459b8748811b189439986e90d6e01ec99181ed0cee1a1c02140858f3a2b9c022822b007a3b74042405d8e6618943ce807b011a204c02e8367228d01763ce8733011a204c3f286e90c4a) (ReplayFast.packedGroup 6 0x34c00780c10ace18ac203914700de4cfc01b8161020a049a0ffc02b0fc62c9c37580c8805700ac3f193fb0042010c05f86c10f56261457781d583aa00420fdc415002107565298a1314aa34fc062c471018906960d285e9091d069651c93a1147505068bc8a3481ff0874ae240c180fe158a015c04300561f843f186c10182037e20a823480571f8401580c88183159c04580c081a71f8cb7791b52a7d032e85b83a10e0a10fc1bf80ff0acd01be83d814118b1003e1d082c71196156cb7786f90dee102c0b0808b019a049caa881a700de003c2598567228e10bc03f40bb859e02ec5808edd274d00263f0879d0b260bfc00480cd1d2500269fd800880430cac1dc802101162e74b2487e3087e03fa015c6fb2c920cac1dc87e3005600b417a8ec681874e249c040c197b6032205fc321008502a6309871b169d02960ac884a80bf19740c78cc680270efc153401194a23cbc3d5897f17ba0cbc31c40098f3a164c8368013005242dc0d882fd00220022014c70d04710046167906d0a62164c3ce80290022034c091805f047602a413180a4815300044f480630c0a0b3c2c98aa500863b9c065897f14021c044e3405faa2242dc7494029a0da164c3ce80c3017e42dc0d880130246118474b81ff05ed002683682cf102e14c42c9879d0b1a002406196d326b6501c43840098086205c2c9879d0b1a1624230957d20da0b3c29880091c3242dc0d580da801300442c9879d0b1a1624230957d0052018c00d89e90002416c06580a90182286c00484a500be105406f40c380521e740fd80bf0b1a416cabe80191436030c0d281d5054608020fdc4610a3e006474b40cb856e594a05fcedd0f3a0a8c11e821b047502968368239059e006c5df855f1992158c3f19649082a10bc0318379158627a40c480cb014a00046b780de814b41b411c85630abe10bc00d82cf0312032c3f1825b04be0954561964919921f745df8029014a02fc4ff40cb8f3a39d40fd957d0b1902fe00f89e9085e1e7405f885f019608f42c68589291e416c24180c3041508f63ce8edd10021ff4acb823baada235211cc02f0ac604943f141fb8c0a3b7416785932c22257ca7881fa846f1f743f0826302362c940c1423382f2046a114c7950c5a18ac586422782ca1af2109c8c51ebe17642a385bb109a20b41098358830303dc1118ec30301088e0b9862b0d6d08861e9872f03a609da10fce2b0cd619a40e98452843b179408d42198d6e40ec0b2802e838305d408d403f807e010a048c0c90fc100fe04892c5007e10f433e865b031e29ec0318b7513d1024633e843d007e29ec000403f807e0ee4000803f043a4b1431395e1173a1f8c1bc867d087a197c0c783b900c6010c66389e8807f2efc0288091007e4b147f886450086296c7cd87a712fa2d6424785e514b229540c18103235e28e2048c67d087a0b8c53d403f80362efc02889e90122086401f821f0a7e28e451d81c10f4a25fc5278d40843f00fc10c8bbf13d2014415a905f147226ec3d2809f12fa2a0c8888aa912a500fe5df89e900a2024400d80bf014a00fc032861b0a7e0ad404f897110c224541498eee843327a4028965d063200fa048c01b012228fc53589c10a7e0ccc15a905e842f06040c14215a4b21702108c2f905fa06d406642078c520baa0fec677036a30741d8865e83ef06040c241f58112451c1d8913c82f716341ce817a83e71b24363884883e30ceca88417d894e046a01cc99112f600e20bac17d02ea00f20f6c11b2bba06120f2cb3d1baa5a3c0c141e18b422f3a0edc5451099075e1a883590472039c54441c980ce43220e0ca3b14721b1451f4147828e27020dfc79d20da164c5898ac303f61be43f141bd8a7e01d20ddc61b22ae504a0dcc61b0e4a2d3a0d9c393105506b698f803c835325f430e8c21165a1ffa051c0a30441068629c90c722910676190831d019506663aa84dd0eb502363c4808c80631e3401841918f1606e20c6c4550f89004e2c9801280a7011402941038d8a040a004c5b10011002e2d8800a820b16c4082418b8b62132a0c4c5b1098d061e2d88606830b173c52141838b96290a0c0d589148505feb1c8a4281ef03dc52140fd81fa290a0bec5fd148505e62618a4282eb17e45214173898a290a0b2c4bd148502363c5808c806717540194163916202420aecb2d060905563c581e482a3198405241498baa1dca009c2110025051e3798090828b0cb40ce41438cee0b0a05cc31f017104de3d18090826b189410b4133862a4992098c0370d41048e2c9849a823b1bd40bc411b8b92290a087c5d1148500060008692821b0004b11410b800215f207cc00109ed03d6000829081e30004a7440ed8002570a06fc00128fd036e000939a81af0004a9040d580025262069c0011a710336000834a819700044ec40c98002208205fc00114d102ce0008348814b0004537409580022072048c00114e90206000882280ff00042d64065800228f2027c00113e100fe00089be807700043cf401f80022982008c0010d1100360008691003e547401d800d14ae1f9c36780110ac2290c52c8a2514a228d43d1861318fa494c798897f130a25f41c083950726107c21388d715de30844248b4110e623cc25880318b7e171409b804e801b00eca8e801f0022290c3a5803107e6010c01f8a350a7e)))) (q (q (q (ReplayFast.packedGroup 6 0x18c43f183791586456421f832505760d02015c6c1173a1a6c083932a80530154014802b14b60024007800125fe27fc1bd81090f4a19dc4bf897d115a2d6416e9667031e3e0a02ac029001e00ac37d800900021f8c561843f056a0d02015c0090002003c52d80c91e964e8c5bb8f32805300244f4401181ce0eea007c043001e2942003c16d104a001c414829f12b628cc3aa81990dcd003e008800925fe000400789e9003600a434887a512fe25f445688c5155227fcb1e820306f6320c894861306a23c540e8871f0a8a227a014c01100124bfc000800f13d2006c2a58f2f13fe294cb1e837b166646643d2819512fe25f44c488c511b23d7c554883f1a0e151c4138267190a039443180b72db9007eb1e8a35167223dc6b540118086003c00f8011037e41b456182cf0b261e749ce801b0052062c05d933d085e11841e6401194a20024000801f001e4e7400881050b2e1e7458981c28023003c9ce8009000227a450987a512fe25f4554898515de006c52a88ad17ba05144db82b506fa184c05488f70022236401583c101365b8a015c5470c2621647ca854500d6462a00fc0430012000400787a712fe27a400d8a51146a184c90b40118dae32ba007ca5b008600240008b770012003c0088055184d004600480010f4e25fc007897d16b2231461385e513d227fc0c183bd2a29003e52d804300120004686800f002241b45618593003e01bc22e80c90dd608e4112802b27121d943b486a902464cf2015c22520da20149c087910c564ccc0c440118022007e007800900f601f400f8593070600ac2b1401f801e019400f407d8b4207842b18ac3010e024200fc009003d01ee22e80c90dd61f8c06f8ac280cb00242f2818301ee0244561843903d5004600480d6801f296c0218009001e00440008d0b00ab000497f8a5113fe27a4366837b0f4a25fc4be8989118a2d6441f83532d2e0fac07485bd239e3bac785400f94b6010c060845d01921bac032800f0012000402a859700f62f7c3898045038501ee2cb85ed0bde29444f487a5056a184c110897f12fa3d5467e8859032a151202ac009003e002400087a712fa2aa44bf80650bda17bc4db89e912ae026415a80552551019652d80118086003c00480110bca007e0008d0a802301ec0c1811b0b2e0042007ca5b001e030c004807d009e019400f89ff056e0ef409d407d801e030c00480010f4e25f45ac86cd0281003e03e800f14b501f606180bf001249ac37587e31bc602941d58de504aa097c04685670abe07b403f8173019e034403e862d157e1d9410594b8801f010c061800f00fe02fc00480010f4e25f45ac80e10ace3f6407f40e180120004007855d010e2f6c4f489ff056e0d02061c0bf0012030c37587e315860e9402180df030e296c00087a712fa2d6406f814103560ed43898ed5021a4cf407085630ace01fc7ec84eb15a208ac1b284692ac614740d640e19daa01f4070410d8c5612ec35b40e180fe07bc7f8928320b6157c0a98fd909d62b441158ed081bf05940c280d9830203f49c440c38086296c00480c301af00043d380cb92fa2d640a081ab0fd2309a061c0c301220de400480cb1fb2046c2f280011ea5032e00094f913d1030e07b81610ace157c043807e817f02fc064800901961f843ee8a9f024a047c2b38fd90746010c52d80010185032e00480d8817f010c064845d14b6002400087a712fa2d640d280090192117411b85e5017d030e3d2826112f902fe06b8f9b091e2f7c4d18d13065a529a052c125023e159c7ec8184811b3f6490186bc80f73fcc08d402b9fe20582008cff12465002600483a12c7a00449fe8a35017e00241bc8043216e032c01593fb0742006c267853f0f56262441f83e912fa3084554897f118a29444ff8a55053a0af40968f3106a60394046404987d20fac0ab80a48023002485b83a1008602fc008906d0361004600483a100564fec05f804306f242dc06580112c7a133c52a87ab131220fc4be8aa912fe23145ee869107d20fac14b829d142626dc52889ff0406056465c82bd109202641a8816f00f5004601593fb0036002485b80cb0742010c05f801120da294c52889ff03be28d430a82bd202222e2008c01b099e0de4b1e87ab131220fc4be8aa912fe23145ee83e914aa0a745098a5113fe00442398419052a0af4139402b80120e841bc8043017e00ac52d86cd14fa25fc4be88c516b22aa46138b61040627fc2f78f3b057a37fc024805591ee2a32015c0c1164e032400490b707420de402180bf02ca046c0c2814b01c2030c106834f0f4d008610681d6801f04342b1400980125bbc04587e30d82393402180df0acd00260078043017e03049fd8021001202242d081fb0ac9002600480c100424fec00787e30ace10e4217802b0e1900260608021001e002402a41d594be274c3478ce880ab0304021802127f602fc0318aa3165a006c79787ab12fe261c4378a51146a26dc52a901101723a54160805480574f4c01541b18f4e25f455481de835746bc51a4161830a2cf40c141278a7e05042f483b5042902460488bdb0fc504360f681e50abd04163d5898515de11cc0ea40d387b2002a015c2fd035600aa060c04300df296c12e8d9680570bf40d8810c801f00ac0ff800f27fa03c40158e4d0fc61b0406f8042801f006cb77808b1c9a) (ReplayFast.packedGroup 6 0x1b6c2ec8d40810b1ae40f4877f04fa0aaa041c9930e5249241044071822e0464172406d823218ecb0c82491f8d00860218001144a29443d3897f115a2e5c5b489e90042017e0048a58804332dc036802100bd01b63d3897f0f161e3403640218f12186430b8387004101b65ee8b69172e154446c8cb724be0242035c0f71cb60362032cbcb1359017e3d4897f0aa21e8c4bf8b97196e2f744da8fe310923c6479882bb21920b64911403d807a1e8a027c7a712fa30845ac89df050900fe3d3803d93f225fa008c1750021008e04989b6802308cc0c180fd0079003e29c8e5c8013010c004804f22ce008a004c00f009e27a41968023003600245128a550f4e14e415a897f130a25f44c48f3120be2da445688c512d62aa4610883f0c22294c03886f100be00fc09483c10ada004424c830b146a27fc35b86b9013602144db405f809e006c29c8023001e27a44908069031e2b5c2ac403f809e006c00789e9056a23dc29c832d20be008c31887cd007e21fc02f90fd2332056c647800680bf008c1bc8e4c8047010c007804f001200044f4801b0046294201fc8f722e62362011c08d14490086079835505c1003e0078042803f272c70580831291003e004804f0036021c007803f001a1bc4312801f004604d43d1897f12fa2aa44c288ef118a14e44ff963d03c6295403582bd036a19f40e988d91fc2284c33284152a56108423b86bd0a42008200fc04f0036017c3d1897f12fa2aa461089ff06420af400f405f801e3de401fc7a3007e013c00d80870a720b6c4bf403f809e006c0438539007e003c1d08d6306421e9c636898500c62bbc8a581b52a4d00fe027800f0036459c04385390bae174c52a8a5306421e9c4bf8985129e15044b58aef1d2a4a441d6861b20be21248aa82bd1136317cae840258c3602fa007ca51001e013c00d8009144a14e415889fe801f2944043804f001e003400d8539004a0e84163855b093200fc3ce8af90162204c1da87a3187e25fc4c2898916d220ec41f855700c6452c0c7806305f20c4c29c805f0c26071ca218f31136e0afc03681c8807f021c027800f001a006c29c802514aa28d43d1897f130a25f45b48aef184215b4309837d16823cc40678858804b021c007804f07420b1c2ad8499001a006c2eb85d3164e232c52a86c106421e8c4bf897d13122f74554883f004a28d43ce80b1102608d41da8613038e0a548aa90c8804b262441f897d18422aa44c28aef11de25ac4bf8b6917ba0c8429c856d051a0f24425875d007e0194012403f86420efc728878b0611003e02793fb14a2294c027801b010e14e41e58009009e006c52a80870a721e8c4bf8bdd192a107c944818f0c2a2da401f914b00c6155c2eb9155014e232c8c7800f13a1021e0048a24809f010c52d8087009e002400087a712fe25f4512853915522d644f483c3056a4aa49da87ec810f010c04380a9018202bc609819d069a19243d240af809e0024057808700860c843d38a250a72294415e8ef2815f010c5128a5113d214e4057408793fe02a406180c0809f0304064862501521bac00480d101ae021c027800114b627fc1bd81090cee081c6548f830cae24640c784310286370c0bf88ab03062d645e34087801202a406086eb0192034406b89ff1f7619dc1038ca90c4a195c2188919028605fc0c185e501c2021c57b87a281c3000477640d78c4a1bac59381351d360594b2440d18152030437580df018202a437593a48193010c52d80090192030405480d100021e9c4be8b5907861bac3f687ef0e2617941118045042d034600480a90182030c064ca250d9a0322067c78d07f5032652889ff06420af43d18613044225f46698b591552445c88f40c38dd6232a05fc97f11b22614577897d032245542a084a08177321c52e40b7813e495a054c0a10085029688e8a548143296c7bb8d9681330adc1bd90571905024615d90c920f218f2038c5390bae01c2046c539056a3be2043ca0b026a3e0c13489f480ff0ad413288f70c3e20b4050832280570fbc12283ea804b215403f8025005501560cc805480ff2a2442a882b0b0e0c0a03ec4e109c6339203dc16509e1003e1d082c722960bdc19e800e805723ec015406b86422dfa032c61308490156818875a8057161c015403f8a72109c817402b8a4a212c3ae40298c6a2162007d65f2d0e4252004c043001200a44f48001001e00ac02a843d22ce00fc37886251fc213b40c787a512fe2614456883b1906435a01fc00f001200a400d89e9005601548b3803f00024bfc4ff8a5306f61cfc82f80630a7e0ea451a405580aa00a4006802b001227a400d800125fe27fc5098a5506f61e94599897f130a25f44c488ad118a2bbc554883f05ba004447b963d040645049e880410e36055410f40558056002401489e90036000497f89ff1426294c1bd87a50c3625fc4c2897d1312236445688c511ee2bbc554883f0a8e320c00881b903762a244148167040500ae00480290002003c0158055273a1bc431284ed087a3f840c787a5130a20ec02fca5513a2525486c4055801e00a49ce802b007e4e1a015c0090002003c01589e90c4a1bc43f18379158610fc2b3806300bd00ae004800f000200a44f48a13273a29543d2898515de25ac4bf894f115a0d3474a8a5325220eb47ff861b1a7e113c015952703ba)) (q (ReplayFast.packedGroup 6 0x2f0c1f187ed021e053438986b502e61ab40598218820308b4482862d23d61bb411340ff80021e8c4bf8b97002e0de48f580b11acd03ee0f8800081db3ee400ec01d0f4503963d1897d184229444bf8a1317ba261457789410c26295451a82790ffd038600090f324ee335a06fc327024502f600084eb01e102ce41b800081530c9c06b40178642005a042c3371395016635b86b9010a05940bc80592811028e9fe8000809f14dc027409988b242e47ad812a80ff1ea44bf897d00fe2362047c9f9145501fe5548c21064501c67e287a4802f017c00b936480d329445098613037a28d200bc05f002e003400b801b0f4a25fc4ff8bc9172e176c529963d05b63cf436982bd04250196a028000807b00f44d84047807a2892020c7a9003b25fc5cb80fa802f007406480e1007e000400e80c9002e039460980ed1b2d0076020956f00821b3400b863116be0074502404194b6005c04a80010f4e25fc4be8b9716b23cf4b2686c10e261c8c529862518261ae435b8085281219d49914021800200bc08e835f030612042499592802f017c52d80171402573400ecb5f0f4a2f244bf897d131200745cb8b59107e43dc7b7922909c6472a00bc7a512fa2d64309898515de23944bf8bdd172e02bc4c4883f13fe02a400b80b3057200761de9266802f0e041de8a11223d001e16980018086000403289e90036007404780d1189a14e415a897f12fa2aa46109129000e030c59c813d00fe2162003c065000200840478017019e006c00e80d10a7227a462681050c620ad482f897f11ee2364003837b026e01c2003c61f189a26144b582b5233204b459980691052001c5198100803b0004010806513d2006c00b808f019e313415a80410186007429f80bd1082189405180c709da02fa020c017011e033c03289e9189a261457782b5003625fc47b894f00820dec1c6838f00e204dc09280d9020a38ac2a38c5f104e07cc07f40418002023c4f482b5002e31344be8aa9225226145778021166604b403183a9018e01040928107020a38ac023845280830004047806513d20ad4626897d155244a400d897f11ee23144568691026e01c409480df013201040e89470811f051403289e9072200040108631003631340438b9b12fe26144c485db172e22b44b58aef107e0e5c54a882b011e21f415a88f705ba051c14f8fb507e204bc9be815a828f16cc0f34145802e295209bc0170227020407a4105930a2bbc4f48017024a041c08286651e2d023e0478205022620aa032c04314b6000409b8065002e050e08d803e826f005c0af8b5f13dd04d652986c514a904ce2f28142824313fc01940fb8fa203be2ea8a24814707344bf897d02722364554871b01460c3205ed0ed03521ea2059c5f307a21fba053c1d11c560c3404d8a32807f2d7c06740178002010c09b89e9001a006c00b87a712fe0ad451a853f0241007600d80c301b214fc0a2401780be04dc4f4801b0e9600743d3897f002e289200ec13713d2003400d854b003a294c3d3897f130a25f45778aa9172e0ad4a358a0304ae1b4436980fb1606029c0e88e2b061a1c94157401d807e04d409b80b30f3a27a433b80ef003a1e9c4bf88ad017a2e34321827e81df2efc09a403f826e1e744f4800d003603bc01f80d9017e0ad430d81cd21963c5c4c2897d0a722bbc55480d1028e362201fc0b5026e27a4006801b0e9600fc07780b5026e27a4006801b0a96294c07dcee712fe2e5c456946b14060ad407d897110ca5b7409940ef80be02d409b89e9001a006c3a580ef007f00fc30d82b507220684512403f807e28a2077c13500a2165ca64843f086e053c0774147861a112c04b8c4e828b186c78b401796d2005c8a24143929e05f434c4141996628e209fc2572432212209bc137008504ee38983b2826f27a402f806514b503be33b870b0286081c07741358042010a07ac79d25ae2be4580895f01e90026004814682530024755412580121c52091c0090a45042e004810a823f00240b1411b80120fe208bc0090d5d0436004957481f3002407c41098012134a083c0092aad0416004963081ff00242fb40f5801203d207ec0091a0503de0048c9681e700241ee40ed80123fea074c009026d039e004953481cb002407640e18012571a06ac00901a9037e00487f881b30024535409580120252040c0090101035e00489c081a3002451740cf801229c2064c00914f1031e0048a1c8187002451f40c18012298a05fc00913b501c60048a0880430084528406580ca1e9201ac7a517be35044bf85b52a7500860048a5900e227a4010854b006a2952038c00900e200344f480210a961e944bf8a5909a2294a038c00907ba296c4f4800914b21d2c05f87a512fe22b41cc8b9b0056066c03840bf8f4a25fc5cb861317ba02bc4be8b59130a2bbc5e582b9078e211a058c6ed01bd00d630987a512fe2e5c65b8bdd0daa2a1c16a8bbd0fa658640ca811903b656f2015c7a512fa2d644c28aef11ca25fc88a861317ba2e5c0578989107e00d48b583c724ce04fc01540358c26273c47282b9006a0e54454826d173502be37087d3049218ea054c7a512fa2d644c28aef12fe02a41c5853a81532e5c1c48613139e44544978f2b230d029e45689711c9e076a049c7a512fa2d64063884901230e5429d408d9092317c44d8288810f) (ReplayFast.packedGroup 6 0x26e40288a370f4626144be898915de2aa4610883f00c2006c29f809d1672548c2f0809f12a6116403f82bf05823e5485c8297211d01863a580f280a301343a58fb9000e011c06f911d0fe501367dc8691000e00643f3801b001a26f452f86e10c26011c51d87a30a7e25fc4c2897d11b22e5c5778aa918422ce404e833902ee258c030809f057e0b040268190808f005c01fc00d022500be19c802a8033001c02e80188053001c02e401d8056022200cc1dd14b600ac5284015802e001c09e816f016201ac0ac802f06e2022cb7e4013827a02c4035815912f60042003c01900a225f46108985107625ac00e80c300d200fc0038321008e033c05a8259002602fc07e818d19ea1c6c00a80c68027001c0c480128033005c00380a3003a011c00980290f3a0062009c047003a0c843d2898515de01a40688539007e001c0678017027a04ac097818b002605b4063815300c6036408380c5121100fe01f8051803a03a201fc01d007e030c3608013017e01a40038321008e033c05a898512fa063409c883b1842031c38e871b19ea0056028801501a2210c2b68854807f0074360801300d2011c0038321002e1e94047879d005304f460b80d48033007408d80c90642011c01f4013800e007400b813d025604bc0c58189030e038c32e816d01a21054a95843500c605fc48481310a7207040864007803a011c19087a5179625fc5ee897d16b2262441f8007017e0064067898512d636e407e871309f600a40618aa915de03040e68b29002636345f7819307820b0404c4029803a011c067829f064202d400b856b005201d40408af88027247c8a984d9002501d6064811b249602aa014c01b0192046c9258c2707de45ac2fa4019803a001c05f804706421e944c4883f12fa2aa44c28aef12fe030406786d70db2004c1da83bf0782184c0e6801919862fbc061871b08b200a46c640198c26042c6614013803a011c067829f002e0d347a7811102b5001e00c800700d20774023801d06421e944c4883f130a2bbc4b5897d12fe030406780a301a214e45ee861310362ca48a98cfd22aa107c15f883110522234009885b0295001e003801980d20074061853f008e0c843d2897d1842261457780c1019e184c1be807519fa031c15f82c1030a03442b690b90321001e00e80c10c261b040238473003a0c843d28069011e005c05180d10a72033c06086d90dae25fc46b8b6912fa02d48aa8cfd057e001c2eb95ed0aae045c307859b0bca0062047c97d16b22f2c00e8321008e033c05a80c90236492c3f6874f015502265038a3680f728c40818a2880e72e5c239869114be275c51d81510dc21b7c0bb8d8d0c2607344b1866d0a0a1164398863504de09ec088884c808327dc52f4039905605e4009829480331e74095801902f6011439e849916020374117401d808e02d400e803900d203bc007832114fa01044bf8b9711ae023c3ea86db0d8a1b7451280b518da0454013884d11f221940a4807280d3011c00d80a08073007403d806900a200e2034c017008e007403d83210f4e25f4044898515de25ac4bf8b9700d211bc52889d114aa250440d80ac8113006c52d803b2d460164079407b811200740238017027a06240928163030a05d409686c108e6056407280bd02ca01ec21981f6803b011c04080170146043c0948a5b01ea011c09a801c82530c8402380a4821f043c19080470036296c3d2898512fa2bbc55489d11eee0f0c4b7410f8146043c0238017027a04ac0ca812f0316061c1bc80e302da43cc3608a550cba1b14a95843514a647bc0bf410f808e020400b80a3021e04a407a80ec8253011c079410f808e006c079406588b218d2023c05f008e0c8400d874b016a1e9c4bf806513f22892032c12900a2005c09e8065021e00e64e88a350d2e284a000c0390001067e0fe8000824f049c000419d845200020cdc211000106666098000832f0ec40004195854a0002003c0070515038e071800083170ebc000418984a600020c3d10f00010616b69800083071824000418185ae00020bfd581000101de003807682fb26440004179800e58a20bad2b1000105ce71f800082df2adc00040f181e200020b6d2af0001058ea21800082c3554400040db81b600020afc1f90001056e003839a82b347ac0004155a3da00020a9d07f0001053e5e080008117022c0004089811200020a6c0070345052e003819e828f0bf4000414585f2000209ec2c7000101ce0038072827706dc0004137835e0002097c1b5000104b60d3800082570cf4000410f8002011c00d801702520b1c0fa810e8253017c0008047001a3ee400b801b058e03b419087a51cc225fc1bc8bdd14a236fc94b41258002005c1639299068d032e01d8124808f017c0238a5a80b30004163862500b638fc207404780020164065874b012a0c843d2897d16b2011c9fe96a3027606aa092cd5f000101660008017058e032c03283210f4a25f45ac809507861fb4389825d0dd2189402c406580020cf40da80e300c9032e065805e823b264c08e40858baa17644e58a27010a024eacd8197012504160828a5a8197296c3a581050196011a08ec39505710416082806e821f1d2c023c0b5008d032e05180cb0f45041600b80ff02030004035810081ff00043d1897d16b2005c03582c701fe26444bd8bc1076a))) (q (q (ReplayFast.packedGroup 6 0x32c00b4005802a1e944c4883f130e21bc4c28aef12fe253c5cb8003000e004400289c314da186c9308b0322aa009c015872516ae38ac27e845708261a62015c8551512095c6a08e610bba06ca013c007002e04f40ab83c10172009c1f540058ad61d2c3d28989107e261c437897d16b2000c00280070042005c09e83c3247e447c50880b9004f0de4031819a8043001c64389ba800b1e944be8b5912fe2e5c5b480030c6217548a49213049a498478984e1000a472a008c97f172e2da40038017027a00448a48379092a066a008c6e90c4a43c4008401f800e26da00ac01500dd0076016813b02a900660978677033e01e4385808b02c1005600180170332005400186250dd206643d28989107e25f45548b59130a2bbc5e58007002e04f41a68019146226c44e5923f019a3d1c1e1815f038a309c87788f50fda499c91d81d90bca0c1c3c582c10e26025c04d815d00a6213c42c8a8908a621e431a882b141a03ac1f984cf041e02cc010401980061e944be8b5914b602546d583b2802b00ec02c4013878a3bea007c11b023d000e001805e800b020c42440038006006c0028007002e04f4009800f1f723cbc76580710f4a35041bc897f130a17545ee896b003e036c0c7863b03a9003e0098003003600140038691002a3b2c3d2897f130a261c5ee8b9712d62bbc437800f1a821f4c2ec85db0baa28ac4d88a2713960e4c40d91531b723894415884d015a11d4544886502ae01da007c00f0fe1005600b8003000a001c09e87a312fe25f45ee8b97155200543e98379007e00640c795db06de2ca41da89b913a628dc0e680b6803304f406d4015800a001c76587a3131220fc4be8c21130a2bbc41d80130006006c02380151372274c52f8a372642490c043809d1672423c55d884d039e072c445814d0ccd00560028003008e001c76587a312fe262441f897d15522614577801300361f9c36a80728027000c00d8005000e00347dc8ecb1a8203bc001800d1f72001400380171d961e944bf8b970fa60de44c3886f130a2bbc41d894f003635042ed85d91e5e04f41c980cd01b620ac0708145031e26e44e98a5d00c63e3414180b91511000e0098fb9000a001c00c80031d9600546a040038032004c7978fb9000a001c00b813d069a152c76580350f5235047308cd712fe26144be85d90bb60de41c9818f17ba253c5778b59109a051c31c88df00c600744ee89c314da064ca0a8545011a252c001804b17ae10a200cc01700263cbc7dc8005000e04f476587a912fe25f45ac8019019a038200ccf2f1f72299452e8f2d0266333a009c0f300261a4400280071d961e944bf898512fa2bbc5ac8105002a35045cd824d001e28c408e8a26802b02144294013802e00140098019002900764c982b8803300140038ecb0f4a25fc4be8b59130a2bbc46b801700322e6c51a8379024e296a00ccbdd0bb628d452889d114b637d463d82b8802b04f4058806b02b200540be4013802e004c00280071d9600642ec8a5113a2024c52d4019800a001c0668ecb002e04f46a08b9b0d820de40ce91e512da0056aed80da800b0054002801901da006a00cc01d0009003e29c85d5002e0d343d18c7d187e25fc1ca839316d22e5c46b91450fa21384013883311f221e481083f70241001600a81dd000e00147dc8f2f00321d2c03d80df00c21e940388d4119aa0e541c9897f12fa17740bc8bdd172e05ac2a68cfc800b0054003802b0f4625fc4c2897d13122da45cb8aef16b22aa4610883f000a048c08480df01ee14dc87c800f0bba027c07c9195005e43cc1c9884d10920194846402f800e048c3f987cf1bea0f0c0248040801f03dc3d1897f172e2da487c853712fa2d644c28aef0fa231f43f9807d049a37d45d9917b009e40e40204005802a00ac34881dd002e1d2c0178039000e1e8c4bf898515de235c5cb8b69002e0d3400785d5228a452401e9261072615543e8806709c20a6c8e58027106600140b8863311f221e40198503006100ae01580f2805f001c4d88a31005e289a018c4b1006100e608080ff14b5005600a801b007201340ee800700a23cbc02e8a7d1a8225fc4c2897d0bb2176c5ee8b97129e2bbc61087d300d226e451b8a5d013a2ce41c98b03157501a62ed85d90c7602bc0bc816b02d233f429f85b90d3e28e2028c015003b006c01c804d03ba001c0068a7d00ba26144be8d4112d630842ec85db003a26e452f8a37013a490c12c8b39157500760038a7d12fe2f7402e897d130a2bbc5cb8613003635042ed85d91552001c31d80af02f220ac0b58cfd0a7e26cc0538a3a802b00e402681dd002a3cbc2a5800700ba29f46a0897f130a25f45ee8b9715de2d643e98119003a5864057863b02f2059c0b58cfd00da14fc0a08a40803b02ec532401581e600e402681dd000e1d2c00a805d14fa35044bf897d0bb2176c5ee8b9716b21f4c00e839314ca290442686130a7e222c4524039809a07740288047000e005c02e813d228e184400d8a7d1a8225fc4be85d90bb62f745cb894f15521f4c5288a53072618ec141803880c3297c532810314b90146079802b00dd00d6797800714ca29747969523006900ae3a5804d03ba001c00b801314fa01744bf897d1a822e5c5ac85d90bb61f4c0158a6520d6264c91f8270805700ac52d404d800e013436d86dd0daa) (ReplayFast.packedGroup 4 0x453e897d18422f2c00a801b14aa00241498a528003005c00180190002000c00b8159087e0054007801e8003005c0018005000e033400e801b027a066c06d808b026e002c00080d300ad002e00d813d06de0dc41188057006e002a00fc003002e056421f891901e1005600b8005000604f48a38197001f060c2b3400d800a003400b813d000618948a3801b000e1e8c4c2897d12d6308402e8a552486021c048882b003e28d429f809d0012179c04f884b193e28cc02a4009800a006c0038022800b00140078007000a035c00480d101521ea44c4883f130e21bc4be8aa916b22614577897f16d203240018017027a046c91f8c87184e009c3f68b6110b22a2406c87130c4a21040cc8053008a02fc0e2957703b20c1c3c582c10c6a025c0ae83f507e624fa004c0050192001c06b8339028600140648003000e005c00c80cd002a005c00c80bf039a001c312884100b635dc0b98009031e03ec0c0401581b221b4073401381de31f2002c0290009004609f82572519001652d80a50f4a262441f898710de000c00380150a9600140088013138629b452086cf004e0092009c7a512fa2d6401087a512fa2aa45ac801314720f0c91b809f0fda15cc0c840138f4a25f45ac801312fe2e5c930898515de186c7b789cf078e00aa008c0050006)) (q (ReplayFast.packedGroup 1 0x26144c3898916d22e5c577886f107e00240cd80632d0e45140a789b114522c045818091004e13cc42a8010801300041bc80050026006a000c005001a) (ReplayFast.packedGroup 0 0x86017c0038017000a003402e80010036000c09e87a912fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441063 : (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) p2441063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h32 h44 h48 h51 h52 h58 h59 h61 h64 h91 h105 h110 h112 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3247,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z998,Z4083,Z998,Z998⟩,(R u1 Z1656 1),Z2424⟩,⟨⟨Z454,Z3472,Z454,Z454⟩,(R u71 Z1144 71),Z1828,Z2691⟩,⟨⟨(R Z627 u69 69),Z3694,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1327 27),(R u7 Z1974 7),Z2793⟩,⟨⟨(R u65 Z828 65),Z3860,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1485 32),Z2203,Z2908⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3315 u96 96) u112 112),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1035,Z4113,Z1035,Z1035⟩,Z1704,(R u57 Z2505 57)⟩,⟨⟨(R u27 Z490 27),Z3522,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1186 u8 8),Z1849,(R Z2726 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3735,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 (R u27 Z1382 27) 32),Z2017,Z2815⟩,⟨⟨(R Z868 u2 2),Z3882,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1514,Z2264,Z3052⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3341,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z4131,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1741 u66 66),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z555,Z3579,Z555,Z555⟩,(R u57 (R u27 Z1232 27) 57),Z1890,Z2753⟩,⟨⟨(R u71 Z717 71),Z3783,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1417,(R u57 Z2078 57),(R Z2853 u115 115)⟩,⟨⟨(R Z897 u66 66),Z4030,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u32 (R u27 Z1540 27) 32),(R Z2299 u61 61),(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3403,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1102 70),Z4150,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1774,(R u51 Z2606 51)⟩,⟨⟨Z580,Z3641,Z580,Z580⟩,(R Z1293 u58 58),(R u6 Z1924 6),Z2771⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z3823,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,Z1459,(R (R Z2165 u105 105) u110 110),Z2887⟩,⟨⟨Z963,Z4051,Z963,Z963⟩,(R Z1584 u96 96),(R Z2351 u48 48),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3257,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,Z4088,Z1002,Z1002⟩,(R u65 Z1673 65),(R Z2430 u112 112)⟩,⟨⟨Z463,Z3488,Z463,Z463⟩,(R u71 Z1152 71),Z1833,(R Z2695 u115 115)⟩,⟨⟨(R u6 Z635 6),Z3708,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u27 Z1344 27) u59 59),(R u71 Z1988 71),Z2800⟩,⟨⟨(R u65 Z835 65),Z3864,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1490,(R Z2217 u105 105),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3319,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z4118,Z1043,Z1043⟩,(R Z1715 u2 2),(R u121 Z2523 121)⟩,⟨⟨Z507,Z3550,Z507,Z507⟩,Z1202,Z1860,Z2732⟩,⟨⟨Z686,Z3749,Z686,Z686⟩,(R u32 Z1386 32),Z2040,Z2820⟩,⟨⟨Z875,Z4015,Z875,Z875⟩,Z1526,(R Z2271 u112 112),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3372,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z4136,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1745 u66 66),Z2573⟩,⟨⟨Z562,Z3596,Z562,Z562⟩,(R u121 Z1251 121),(R Z1901 u69 69),Z2757⟩,⟨⟨(R u71 Z726 71),Z3789,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1424 u91 91) u96 96),Z2086,(R Z2858 u115 115)⟩,⟨⟨(R u27 Z903 27),Z4036,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u27 Z1545 27),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3103⟩⟩,⟨⟨⟨Z431,Z3432,Z431,Z431⟩,⟨(R u7 Z1113 7),Z4159,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1796 u67 67) u115 115),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z599,Z3652,Z599,Z599⟩,Z1298,(R u70 Z1941 70),Z2780⟩,⟨⟨(R u1 Z798 1),Z3828,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1466,(R (R Z2169 u110 110) u122 122),Z2893⟩,⟨⟨Z981,(R (R Z4055 u48 48) u112 112),Z981,Z981⟩,(R (R u32 Z1609 32) u64 64),Z2394,Z3231⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3261 u125 125),Z141,Z141⟩,⟨Z1019,Z4104,Z1019,Z1019⟩,(R u65 Z1685 65),Z2488⟩,⟨⟨(R Z471 u66 66),Z3508,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1158,Z1838,Z2700⟩,⟨⟨(R u6 Z647 6),Z3715,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u27 Z1348 27) u59 59),(R u71 Z1997 71),Z2805⟩,⟨⟨Z847,Z3874,Z847,Z847⟩,(R u32 Z1494 32),(R Z2222 u105 105),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3325,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1053 u69 69),Z4122,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1722,Z2541⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3568,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R (R Z1215 u72 72) u96 96),(R Z1875 u5 5),Z2739⟩,⟨⟨(R u7 Z695 7),Z3756,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1390,(R (R Z2061 u72 72) u112 112),Z2830⟩,⟨⟨Z882,Z4021,Z882,Z882⟩,(R Z1531 u96 96),Z2276,Z3085⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3378,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1086 70),(R (R Z4140 u48 48) u112 112),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1751,Z2580⟩,⟨⟨Z569,Z3615,Z569,Z569⟩,(R Z1263 u91 91),(R u6 Z1909 6),Z2761⟩,⟨⟨(R u71 Z732 71),Z3805,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1450 u61 61),Z2126,Z2875⟩,⟨⟨(R u51 (R u27 Z913 27) 51),(R (R Z4040 u48 48) u112 112),(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1550,(R (R Z2328 u105 105) u125 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z440,Z3439,Z440,Z440⟩,⟨(R u7 Z1122 7),Z4163,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1800,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z610,Z3658,Z610,Z610⟩,Z1306,(R Z1952 u110 110),Z2784⟩,⟨⟨(R u1 Z806 1),Z3835,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1477 u125 125),Z2188,Z2899⟩,⟨⟨Z986,Z4060,Z986,Z986⟩,(R (R u32 Z1613 32) u64 64),Z2399,(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3295,Z187,Z187⟩,⟨(R Z1028 u5 5),Z4109,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1696,(R u57 Z2497 57)⟩,⟨⟨(R u27 Z477 27),Z3515,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u32 Z1174 32),Z1845,(R Z2721 u61 61)⟩,⟨⟨(R u6 Z653 6),Z3721,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1378 27),(R u71 Z2003 71),(R u51 Z2811 51)⟩,⟨⟨Z858,Z3878,Z858,Z858⟩,Z1500,Z2257,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3333,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z4127,Z1057,Z1057⟩,Z1730,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z550 u44 44),Z3574,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u57 Z1225 57),Z1883,(R Z2748 u125 125)⟩,⟨⟨(R u7 Z703 7),Z3776,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1394 32),(R u57 Z2070 57),Z2840⟩,⟨⟨(R Z892 u66 66),Z4025,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u32 Z1536 32),Z2281,Z3095⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3385,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1095 70),(R (R Z4145 u48 48) u112 112),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u51 Z1760 51),(R Z2589 u122 122)⟩,⟨⟨Z576,Z3629,Z576,Z576⟩,Z1277,(R u6 Z1918 6),Z2766⟩,⟨⟨(R u32 Z751 32),Z3816,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1454 u61 61),(R (R Z2141 u44 44) u58 58),(R Z2883 u64 64)⟩,⟨⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z4045,(R (R (R Z949 u67 67) u91 91) u115 115),(R (R (R Z949 u67 67) u91 91) u115 115)⟩,Z1576,Z2337,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z448,Z3446,Z448,Z448⟩,⟨(R u7 Z1129 7),Z4167,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1823 u44 44) u52 52),Z2687⟩,⟨⟨Z618,Z3670,Z618,Z618⟩,(R Z1318 u122 122),(R u7 Z1967 7),Z2788⟩,⟨⟨Z814,Z3841,Z814,Z814⟩,Z1481,(R (R Z2195 u44 44) u59 59),Z2904⟩,⟨⟨Z993,Z4079,Z993,Z993⟩,(R u1 Z1649 1),Z2419,Z3243⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3254,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z999,Z4085,Z999,Z999⟩,(R u1 Z1659 1),Z2425⟩,⟨⟨Z457,Z3477,Z457,Z457⟩,(R u71 Z1146 71),Z1829,Z2692⟩,⟨⟨(R Z628 u69 69),Z3696,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1333 27),(R u7 Z1976 7),Z2794⟩,⟨⟨(R u65 Z830 65),Z3861,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1486,Z2205,Z2909⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3316 u96 96) u112 112),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1037,Z4114,Z1037,Z1037⟩,Z1705,(R u57 Z2506 57)⟩,⟨⟨(R u27 Z493 27),Z3524,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1190,Z1850,Z2727⟩,⟨⟨(R u70 Z673 70),Z3737,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1383 27),Z2023,(R u51 Z2817 51)⟩,⟨⟨(R Z870 u2 2),Z3883,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1516,Z2265,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3351,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),(R (R Z4132 u48 48) u112 112),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1742 u66 66),Z2568⟩,⟨⟨Z556,Z3589,Z556,Z556⟩,(R u57 Z1234 57),Z1892,Z2754⟩,⟨⟨(R u71 Z720 71),Z3784,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1421,(R u57 Z2080 57),(R Z2854 u115 115)⟩,⟨⟨Z898,Z4031,Z898,Z898⟩,(R u32 (R u27 Z1541 27) 32),(R Z2300 u61 61),(R Z3100 u122 122)⟩⟩,⟨⟨⟨Z421,Z3412,Z421,Z421⟩,⟨(R u70 Z1103 70),Z4151,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1777,(R u51 Z2607 51)⟩,⟨⟨Z583,Z3642,Z583,Z583⟩,(R Z1294 u58 58),(R u6 Z1925 6),Z2776⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z3824,(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,Z1460,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2889⟩,⟨⟨(R Z973 u52 52),Z4052,(R Z973 u52 52),(R Z973 u52 52)⟩,(R (R Z1585 u91 91) u96 96),(R Z2353 u48 48),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3258 u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1003,Z4089,Z1003,Z1003⟩,(R u65 Z1676 65),(R Z2431 u112 112)⟩,⟨⟨Z466,Z3491,Z466,Z466⟩,(R u71 Z1153 71),Z1834,(R Z2696 u115 115)⟩,⟨⟨(R u6 Z638 6),Z3710,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u27 Z1345 27) u59 59),(R u71 Z1991 71),Z2801⟩,⟨⟨(R u65 Z837 65),Z3866,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1491,(R Z2218 u105 105),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3320,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z4119,Z1045,Z1045⟩,(R Z1716 u2 2),(R u121 Z2531 121)⟩,⟨⟨Z513,Z3563,Z513,Z513⟩,(R (R Z1210 u72 72) u96 96),Z1866,Z2733⟩,⟨⟨(R u7 Z688 7),Z3750,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1387 32),Z2043,Z2821⟩,⟨⟨Z876,Z4016,Z876,Z876⟩,(R Z1528 u96 96),(R Z2272 u112 112),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3373,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1076 6),Z4137,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1746,Z2574⟩,⟨⟨Z563,Z3602,Z563,Z563⟩,(R u121 Z1252 121),(R Z1902 u69 69),Z2758⟩,⟨⟨(R u71 Z727 71),Z3792,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1426 u91 91) u96 96),Z2117,Z2859⟩,⟨⟨(R u51 Z905 51),Z4037,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u27 Z1546 27),(R (R (R Z2325 u105 105) u110 110) u125 125),(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z433,Z3433,Z433,Z433⟩,⟨(R u7 Z1116 7),Z4160,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1797 u67 67) u115 115),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R Z601 u5 5),Z3653,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1300,(R u70 Z1944 70),Z2781⟩,⟨⟨(R u1 Z800 1),Z3829,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1468,Z2170,Z2896⟩,⟨⟨Z982,Z4056,Z982,Z982⟩,(R (R u32 Z1610 32) u64 64),Z2395,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z3263 u125 125),Z161,Z161⟩,⟨Z1022,(R (R Z4105 u48 48) u112 112),Z1022,Z1022⟩,(R Z1687 u105 105),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R Z472 u66 66),Z3509,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1163,Z1839,Z2704⟩,⟨⟨(R u6 Z648 6),Z3716,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1375,(R u71 Z1999 71),Z2806⟩,⟨⟨Z849,Z3875,Z849,Z849⟩,(R u32 Z1496 32),Z2251,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3327,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1054 u69 69),Z4123,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1724,Z2547⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3569,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1216,(R Z1876 u5 5),Z2742⟩,⟨⟨(R u7 Z697 7),Z3757,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1391,(R (R Z2062 u72 72) u112 112),Z2834⟩,⟨⟨Z884,Z4022,Z884,Z884⟩,(R Z1533 u96 96),Z2277,Z3086⟩⟩,⟨⟨⟨Z391,Z3380,Z391,Z391⟩,⟨(R u70 Z1089 70),(R (R Z4142 u48 48) u112 112),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u51 Z1752 51),Z2583⟩,⟨⟨Z571,Z3616,Z571,Z571⟩,Z1269,(R u6 Z1912 6),Z2762⟩,⟨⟨Z735,Z3806,Z735,Z735⟩,(R Z1451 u61 61),Z2135,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u51 (R u27 Z916 27) 51),Z4041,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R u27 Z1552 27),Z2334,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3441,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1124 7),Z4164,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1803,Z2684⟩,⟨⟨Z612,Z3661,Z612,Z612⟩,Z1307,Z1958,Z2785⟩,⟨⟨(R u1 Z808 1),Z3837,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1478 u125 125),(R (R Z2191 u44 44) u59 59),Z2900⟩,⟨⟨Z987,Z4061,Z987,Z987⟩,Z1640,Z2401,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3301,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1031,Z4110,Z1031,Z1031⟩,Z1698,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u27 Z480 27),Z3517,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1176,Z1846,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3722,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1379 27),(R u71 Z2004 71),(R u51 Z2812 51)⟩,⟨⟨Z860,Z3879,Z860,Z860⟩,Z1506,Z2258,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3335,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1060 6),Z4128,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1731,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z551 u44 44),Z3575,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u57 Z1226 57),Z1884,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3778,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1395,(R u57 Z2072 57),Z2841⟩,⟨⟨(R Z894 u66 66),Z4027,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u32 Z1537 32),Z2283,Z3096⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3386,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),(R (R Z4146 u48 48) u112 112),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u51 Z1763 51),(R Z2591 u122 122)⟩,⟨⟨Z577,Z3632,Z577,Z577⟩,Z1286,(R u6 Z1920 6),Z2767⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z3817,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1455,(R Z2142 u58 58),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z4046,(R (R (R Z950 u67 67) u91 91) u115 115),(R (R (R Z950 u67 67) u91 91) u115 115)⟩,(R (R Z1581 u91 91) u96 96),Z2339,Z3199⟩⟩,⟨⟨⟨Z450,Z3469,Z450,Z450⟩,(R u7 Z1130 7),(R (R Z1824 u44 44) u52 52),Z2688⟩,⟨⟨Z619,Z3689,Z619,Z619⟩,(R Z1319 u122 122),(R u7 Z1968 7),Z2790⟩,⟨⟨(R u65 Z821 65),Z3854,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1482 32),(R Z2196 u59 59),Z2905⟩,⟨⟨Z995,Z4080,Z995,Z995⟩,(R u1 Z1650 1),Z2420,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3255,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1000,Z4086,Z1000,Z1000⟩,Z1661,Z2427⟩,⟨⟨Z459,Z3483,Z459,Z459⟩,(R u71 Z1148 71),Z1830,Z2693⟩,⟨⟨(R Z632 u69 69),Z3706,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u27 Z1336 27),(R u7 Z1977 7),Z2796⟩,⟨⟨(R u65 Z832 65),Z3862,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1487,Z2214,Z2910⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3317,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1039,(R (R Z4115 u48 48) u112 112),Z1039,Z1039⟩,Z1707,(R u121 Z2519 121)⟩,⟨⟨Z501,Z3525,Z501,Z501⟩,Z1193,Z1851,Z2729⟩,⟨⟨(R u70 Z676 70),Z3739,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1384 27),(R (R Z2033 u8 8) u48 48),(R u51 Z2818 51)⟩,⟨⟨Z872,Z3884,Z872,Z872⟩,Z1517,Z2269,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3352,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z4133,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1743 u66 66),Z2570⟩,⟨⟨Z557,Z3591,Z557,Z557⟩,(R u57 Z1235 57),Z1895,Z2755⟩,⟨⟨(R u71 Z721 71),Z3786,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1422 u91 91) u96 96),(R u57 Z2081 57),(R Z2855 u115 115)⟩,⟨⟨(R u27 Z900 27),Z4032,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u32 Z1543 32),(R Z2301 u61 61),(R Z3101 u122 122)⟩⟩,⟨⟨⟨Z424,Z3415,Z424,Z424⟩,⟨Z1105,Z4152,Z1105,Z1105⟩,Z1783,(R u51 Z2610 51)⟩,⟨⟨Z590,Z3644,Z590,Z590⟩,(R Z1295 u58 58),(R u70 Z1935 70),Z2777⟩,⟨⟨Z792,Z3826,Z792,Z792⟩,Z1462,(R (R Z2167 u105 105) u122 122),Z2890⟩,⟨⟨(R Z975 u52 52),Z4053,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u32 Z1589 32),Z2382,(R (R Z3210 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3259 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1004,Z4102,Z1004,Z1004⟩,(R u65 Z1679 65),(R Z2432 u112 112)⟩,⟨⟨(R Z468 u66 66),Z3495,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1155 71),Z1836,(R Z2697 u115 115)⟩,⟨⟨(R u6 Z642 6),Z3712,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u27 Z1346 27) u59 59),(R u71 Z1993 71),Z2802⟩,⟨⟨Z840,Z3868,Z840,Z840⟩,(R u32 Z1492 32),(R Z2219 u105 105),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3321,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1048,Z4120,Z1048,Z1048⟩,Z1720,(R u121 Z2532 121)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3564,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R (R Z1213 u72 72) u96 96),Z1869,Z2736⟩,⟨⟨(R u7 Z691 7),Z3752,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1388 32),Z2049,(R u51 Z2823 51)⟩,⟨⟨Z878,Z4018,Z878,Z878⟩,(R Z1529 u96 96),(R Z2274 u112 112),Z3083⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3375,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1077 6),Z4138,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1748,Z2577⟩,⟨⟨Z567,Z3613,Z567,Z567⟩,(R u121 Z1260 121),(R Z1903 u69 69),Z2759⟩,⟨⟨(R u71 Z729 71),Z3801,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1428,Z2122,Z2862⟩,⟨⟨(R u51 (R u27 Z907 27) 51),Z4038,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u27 Z1547 27),(R (R Z2326 u110 110) u125 125),Z3158⟩⟩,⟨⟨⟨Z434,Z3434,Z434,Z434⟩,⟨(R u7 Z1118 7),Z4161,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1798 u67 67) u115 115),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R Z602 u5 5),Z3654,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1301,(R u70 Z1947 70),Z2782⟩,⟨⟨(R u1 Z802 1),Z3830,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1471,Z2181,Z2897⟩,⟨⟨Z984,Z4058,Z984,Z984⟩,(R (R u32 Z1611 32) u64 64),Z2396,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3291,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R Z1025 u5 5),Z4106,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1693,(R u57 Z2493 57)⟩,⟨⟨(R Z473 u66 66),Z3510,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u32 Z1168 32),Z1840,Z2706⟩,⟨⟨(R u6 Z650 6),Z3718,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 (R u27 Z1376 27) 32),(R u71 Z2000 71),(R u51 Z2807 51)⟩,⟨⟨Z854,Z3876,Z854,Z854⟩,(R u32 Z1497 32),Z2252,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3328,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1055 u69 69),(R (R Z4124 u48 48) u112 112),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1725,Z2548⟩,⟨⟨Z527,Z3570,Z527,Z527⟩,(R u57 (R u27 Z1220 27) 57),Z1880,Z2745⟩,⟨⟨(R u7 Z700 7),Z3763,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1392 32),(R (R Z2063 u72 72) u112 112),Z2835⟩,⟨⟨Z886,Z4023,Z886,Z886⟩,Z1534,Z2278,Z3087⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3382,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),(R (R Z4143 u48 48) u112 112),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u51 Z1754 51),Z2586⟩,⟨⟨Z574,Z3619,Z574,Z574⟩,Z1274,(R u6 Z1914 6),Z2764⟩,⟨⟨Z739,Z3810,Z739,Z739⟩,(R Z1452 u61 61),(R (R Z2138 u44 44) u58 58),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z925,Z4043,Z925,Z925⟩,(R u27 Z1553 27),Z2335,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3443,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1126 7),Z4165,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1812,Z2685⟩,⟨⟨Z613,Z3663,Z613,Z613⟩,Z1312,(R u7 Z1962 7),Z2786⟩,⟨⟨(R u1 Z809 1),Z3839,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1479 u125 125),(R (R Z2193 u44 44) u59 59),Z2902⟩,⟨⟨Z988,Z4062,Z988,Z988⟩,(R u1 Z1644 1),(R Z2404 u48 48),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z3313 u96 96) u112 112),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1032,Z4111,Z1032,Z1032⟩,Z1699,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z481,Z3519,Z481,Z481⟩,(R u32 Z1178 32),Z1847,(R Z2724 u61 61)⟩,⟨⟨(R u70 Z664 70),Z3724,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 (R u27 Z1380 27) 32),Z2005,(R u51 Z2813 51)⟩,⟨⟨Z863,Z3880,Z863,Z863⟩,Z1512,Z2259,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3337,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1063 6),Z4129,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1733,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z552 u44 44),Z3577,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u57 (R u27 Z1229 27) 57),Z1886,(R Z2751 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3780,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1415,(R u57 Z2074 57),Z2846⟩,⟨⟨(R Z895 u66 66),Z4028,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u32 Z1538 32),Z2289,Z3097⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3388,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1099 70),Z4148,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1768 u3 3),(R Z2592 u122 122)⟩,⟨⟨Z578,Z3633,Z578,Z578⟩,(R Z1291 u58 58),(R u6 Z1921 6),Z2768⟩,⟨⟨Z766,Z3818,Z766,Z766⟩,Z1456,Z2158,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z951,Z4047,Z951,Z951⟩,(R (R Z1582 u91 91) u96 96),Z2346,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z451,Z3470,Z451,Z451⟩,(R u71 Z1139 71),(R (R Z1825 u44 44) u52 52),Z2689⟩,⟨⟨Z622,Z3690,Z622,Z622⟩,(R Z1320 u122 122),(R u7 Z1971 7),Z2791⟩,⟨⟨(R u65 Z824 65),Z3858,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1483 32),Z2201,Z2906⟩,⟨⟨Z996,Z4081,Z996,Z996⟩,(R u1 Z1653 1),Z2421,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3256,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1001,Z4087,Z1001,Z1001⟩,(R u65 Z1670 65),(R Z2429 u112 112)⟩,⟨⟨Z460,Z3486,Z460,Z460⟩,(R u71 Z1150 71),Z1832,(R Z2694 u115 115)⟩,⟨⟨Z633,Z3707,Z633,Z633⟩,(R u27 Z1339 27),(R u7 Z1978 7),Z2797⟩,⟨⟨(R u65 Z834 65),Z3863,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1488,Z2215,Z2911⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3318,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1041,Z4116,Z1041,Z1041⟩,Z1710,(R u121 Z2522 121)⟩,⟨⟨Z504,Z3531,Z504,Z504⟩,Z1196,Z1852,Z2730⟩,⟨⟨(R Z682 u110 110),Z3746,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u27 Z1385 27),(R (R Z2035 u8 8) u48 48),(R u51 Z2819 51)⟩,⟨⟨Z873,Z3886,Z873,Z873⟩,Z1525,(R Z2270 u112 112),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3357,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1073 6),Z4135,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1744 u66 66),Z2571⟩,⟨⟨Z561,Z3593,Z561,Z561⟩,(R u121 Z1249 121),(R Z1900 u69 69),Z2756⟩,⟨⟨(R u71 Z723 71),Z3787,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1423 u91 91) u96 96),(R u57 Z2083 57),(R Z2857 u115 115)⟩,⟨⟨(R u51 Z902 51),Z4034,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u32 Z1544 32),Z2317,(R Z3102 u122 122)⟩⟩,⟨⟨⟨Z425,Z3417,Z425,Z425⟩,⟨Z1110,Z4158,Z1110,Z1110⟩,(R (R Z1795 u67 67) u115 115),(R u51 Z2613 51)⟩,⟨⟨Z596,Z3645,Z596,Z596⟩,Z1296,(R u70 Z1938 70),Z2778⟩,⟨⟨(R u1 Z795 1),Z3827,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1465,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2892⟩,⟨⟨(R Z976 u52 52),Z4054,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u32 Z1595 32),Z2393,Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z3260 u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1013,Z4103,Z1013,Z1013⟩,(R u65 Z1682 65),(R Z2433 u112 112)⟩,⟨⟨(R Z469 u66 66),Z3496,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1156 71),Z1837,(R Z2698 u115 115)⟩,⟨⟨(R u6 Z644 6),Z3713,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u27 Z1347 27) u59 59),(R u71 Z1994 71),Z2803⟩,⟨⟨Z845,Z3873,Z845,Z845⟩,(R u32 Z1493 32),(R Z2220 u105 105),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3323,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1051 u69 69),Z4121,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1721,(R Z2537 u115 115)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3566,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R (R Z1214 u72 72) u96 96),(R Z1874 u5 5),Z2738⟩,⟨⟨(R u7 Z694 7),Z3754,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1389,(R (R Z2059 u72 72) u112 112),(R u51 Z2824 51)⟩,⟨⟨Z880,Z4020,Z880,Z880⟩,(R Z1530 u96 96),(R Z2275 u112 112),Z3084⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3376,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1079,Z4139,Z1079,Z1079⟩,(R u51 Z1749 51),Z2579⟩,⟨⟨Z568,Z3614,Z568,Z568⟩,(R u121 Z1261 121),Z1905,Z2760⟩,⟨⟨(R u71 Z730 71),Z3803,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1449,Z2124,Z2863⟩,⟨⟨(R u51 Z911 51),Z4039,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1549,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3178⟩⟩,⟨⟨⟨Z437,Z3437,Z437,Z437⟩,⟨(R u7 Z1120 7),Z4162,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1799,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z609,Z3656,Z609,Z609⟩,Z1303,(R u70 Z1950 70),Z2783⟩,⟨⟨(R u1 Z804 1),Z3833,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1476 u125 125),Z2185,Z2898⟩,⟨⟨Z985,Z4059,Z985,Z985⟩,(R (R u32 Z1612 32) u64 64),Z2398,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3292,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z1027 u5 5),Z4108,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1695,(R u57 Z2496 57)⟩,⟨⟨Z474,Z3512,Z474,Z474⟩,(R u32 Z1172 32),Z1841,Z2707⟩,⟨⟨(R u6 Z651 6),Z3719,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1377 27),(R u71 Z2002 71),Z2808⟩,⟨⟨Z856,Z3877,Z856,Z856⟩,Z1499,Z2253,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3331,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1056 u69 69),Z4125,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1727,Z2551⟩,⟨⟨Z528,Z3572,Z528,Z528⟩,(R u57 Z1223 57),Z1881,(R Z2747 u125 125)⟩,⟨⟨(R u7 Z701 7),Z3775,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1393 32),(R u57 Z2067 57),Z2836⟩,⟨⟨Z889,(R (R Z4024 u48 48) u112 112),Z889,Z889⟩,(R u32 (R u27 Z1535 27) 32),Z2280,Z3088⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3384,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),(R (R Z4144 u48 48) u112 112),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u51 Z1758 51),(R Z2588 u122 122)⟩,⟨⟨Z575,Z3620,Z575,Z575⟩,Z1275,(R u6 Z1915 6),Z2765⟩,⟨⟨(R u32 Z745 32),Z3811,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1453 u61 61),(R (R Z2140 u44 44) u58 58),(R Z2882 u52 52)⟩,⟨⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z4044,(R (R (R Z948 u67 67) u91 91) u115 115),(R (R (R Z948 u67 67) u91 91) u115 115)⟩,Z1575,Z2336,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3445,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u7 Z1127 7),Z4166,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1820 u44 44) u52 52),Z2686⟩,⟨⟨Z616,Z3665,Z616,Z616⟩,(R Z1317 u122 122),(R u7 Z1965 7),Z2787⟩,⟨⟨(R u1 Z811 1),Z3840,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1480 u125 125),(R (R Z2194 u44 44) u59 59),Z2903⟩,⟨⟨Z992,Z4078,Z992,Z992⟩,(R u1 Z1647 1),(R Z2406 u48 48),Z3242⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z3314 u96 96) u112 112),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1034,Z4112,Z1034,Z1034⟩,Z1701,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u27 Z484 27),Z3521,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u32 Z1181 32),Z1848,(R Z2725 u61 61)⟩,⟨⟨(R u70 Z667 70),Z3733,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 (R u27 Z1381 27) 32),Z2011,Z2814⟩,⟨⟨(R Z866 u2 2),Z3881,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1513,Z2263,(R (R Z3050 u91 91) u115 115)⟩⟩,⟨⟨⟨Z368,Z3339,Z368,Z368⟩,⟨(R u6 Z1065 6),Z4130,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1736,(R Z2566 u58 58)⟩,⟨⟨(R Z553 u44 44),Z3578,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u57 (R u27 Z1231 27) 57),Z1889,(R Z2752 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3782,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1416,(R u57 Z2076 57),Z2847⟩,⟨⟨(R Z896 u66 66),Z4029,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u32 (R u27 Z1539 27) 32),(R Z2297 u61 61),Z3098⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3390,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1100 70),Z4149,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1773,(R Z2593 u122 122)⟩,⟨⟨Z579,Z3635,Z579,Z579⟩,(R Z1292 u58 58),(R u6 Z1923 6),Z2770⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z3820,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,Z1457,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2886⟩,⟨⟨Z952,Z4049,Z952,Z952⟩,(R (R Z1583 u91 91) u96 96),Z2348,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z453,Z3471,Z453,Z453⟩,(R u71 Z1142 71),Z1827,Z2690⟩,⟨⟨Z625,Z3691,Z625,Z625⟩,(R Z1321 u122 122),(R u7 Z1973 7),Z2792⟩,⟨⟨(R u65 Z826 65),Z3859,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1484 32),Z2202,Z2907⟩,⟨⟨Z997,(R (R Z4082 u48 48) u112 112),Z997,Z997⟩,(R u1 Z1655 1),Z2422,Z3246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441063 ok2441063)
