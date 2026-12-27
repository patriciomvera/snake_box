import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2474028 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 66527500640313) (lf 286727) (lf 286727)) (node (lf 6644097059) (lf 11274616839) (lf 6644097059) (lf 6644097059)) (lf 855786745484361882) (lf 1761367)) (node (node (lf 1302673) (lf 3162383) (lf 1302673) (lf 1302673)) (node (lf 128105521160359) (lf 128654135607336) (lf 128105521160359) (lf 128105521160359)) (lf 35738221944865) (lf 121510733455517)) (node (node (lf 47830433718291) (lf 3178813) (lf 47830433718291) (lf 47830433718291)) (lf 91277957943850287122169894) (lf 1630403) (lf 13134550210374361710628)) (node (node (lf 2214830107) (lf 3408241) (lf 2214830107) (lf 2214830107)) (lf 4228276263) (lf 6375989323) (lf 1941613))) (node (node (node (lf 73733) (lf 208915598770268) (lf 73733) (lf 73733)) (node (lf 55528357437477) (lf 15704342535) (lf 55528357437477) (lf 55528357437477)) (lf 68723570810925) (lf 1108007568553853078)) (node (node (lf 1319057) (lf 3522841) (lf 1319057) (lf 1319057)) (node (lf 10994736874783114616866) (lf 125356808634426) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728417) (lf 6376054815)) (node (node (lf 1253401) (lf 3342661) (lf 1253401) (lf 1253401)) (lf 3288703017) (lf 1044949476048404616) (lf 16040878279)) (node (node (lf 14832378013) (lf 3506553) (lf 14832378013) (lf 14832378013)) (lf 3825541145) (lf 5436465229) (lf 68726792429613))) (node (node (node (lf 1630343) (lf 901182) (lf 1630343) (lf 1630343)) (node (lf 8412526037914533249156) (lf 14227767313) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139101174472885) (lf 12765561280206010400794)) (node (node (lf 12013723795) (lf 3309863) (lf 12013723795) (lf 12013723795)) (node (lf 3288703019) (lf 138552693194836) (lf 3288703019) (lf 3288703019)) (lf 6644392003) (lf 17248690337)) (node (node (lf 101715094462601) (lf 3539285) (lf 101715094462601) (lf 101715094462601)) (lf 483379) (lf 120410416439491) (lf 16712016101)) (node (node (lf 10805829787) (lf 1187845) (lf 10805829787) (lf 10805829787)) (lf 101716973658265) (lf 14698586323) (lf 909391))) (node (node (node (lf 1679505) (lf 3350935) (lf 1679505) (lf 1679505)) (node (lf 57727112241189) (lf 102264782405656) (lf 57727112241189) (lf 57727112241189)) (lf 4362592303) (lf 51133398294605)) (node (node (lf 86321931657363) (lf 3375413) (lf 86321931657363) (lf 86321931657363)) (lf 12685025453) (lf 11953940561512599404548) (lf 15369789635)) (node (node (lf 10404368998033204142098) (lf 3342687) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464596172608782372) (lf 7315628109) (lf 13355938164705535475754)) (node (node (lf 10805829789) (lf 14362386518) (lf 10805829789) (lf 10805829789)) (lf 11584834534455804051498) (lf 51132995510293) (lf 1657384043480219696)))) (node (node (node (node (lf 9518817198302440767492) (lf 1693419987324829752) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 12482723847) (lf 11476967587) (lf 11476967587)) (lf 35738222026781) (lf 12617996333166656897094)) (node (node (lf 1433735) (lf 3293455) (lf 1433735) (lf 1433735)) (node (lf 128105521160357) (lf 105565196386356) (lf 128105521160357) (lf 128105521160357)) (lf 11806208974138999439392) (lf 16980353237)) (node (node (lf 5838659603) (lf 3350935) (lf 5838659603) (lf 5838659603)) (lf 16040468655) (lf 13893165251) (lf 128108474179749)) (node (node (lf 2214830101) (lf 3539313) (lf 2214830101) (lf 2214830101)) (lf 1396149973103820822) (lf 7449862223) (lf 7315742765))) (node (node (node (lf 1122437) (lf 141304224653533) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 16912449543) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 95509714816837451367415836) (lf 66526426882073)) (node (node (lf 1543675923) (lf 3277083) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 116561118134336) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595545776) (lf 14967070879)) (node (node (lf 18143619768329) (lf 3342663) (lf 18143619768329) (lf 18143619768329)) (lf 106114751783085) (lf 1663051) (lf 16577519783)) (node (node (lf 8117414157133615939732) (lf 3375485) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953542169) (lf 1712333) (lf 139104127639757))) (node (node (node (lf 11342651529) (lf 7382745150) (lf 11342651529) (lf 11342651529)) (node (lf 2751782947) (lf 14630469649) (lf 2751782947) (lf 2751782947)) (lf 139100905971869) (lf 121510733439131)) (node (node (lf 7748434236364146507923) (lf 3457321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288703013) (lf 136353804124246) (lf 3288703013) (lf 3288703013)) (lf 14161584323) (lf 1153043565163184288)) (node (node (lf 101715631349897) (lf 3490135) (lf 101715631349897) (lf 101715631349897)) (lf 3959840787) (lf 981897982156300482) (lf 16712016041)) (node (node (lf 10671579287) (lf 10201636888) (lf 10671579287) (lf 10671579287)) (lf 136902151184553) (lf 14430134467) (lf 16040943823))) (node (node (node (lf 1417373) (lf 3514795) (lf 1417373) (lf 1417373)) (node (lf 89462576903014139050622984) (lf 119856968712216) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4228341791) (lf 68725718605853)) (node (node (lf 117108525670547) (lf 3506485) (lf 117108525670547) (lf 117108525670547)) (lf 15906349229) (lf 117111747289283) (lf 1859747)) (node (node (lf 120407194837147) (lf 3375461) (lf 120407194837147) (lf 120407194837147)) (lf 11363464596172608667668) (lf 15906480331) (lf 131407546245347)) (node (node (lf 106113677893785) (lf 15301910628) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559979) (lf 12544200348022960848916) (lf 203416228479026)))) (node (node (node (node (lf 1204359) (lf 141303956185273) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 14227767303) (lf 12013854883) (lf 12013854883)) (lf 68723570860085) (lf 12617996332616565440534)) (node (node (lf 1695919) (lf 3490067) (lf 1695919) (lf 1695919)) (node (lf 8560118005452542083208) (lf 125356405981236) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691389089) (lf 139103053717709)) (node (node (lf 118207768879251) (lf 3473729) (lf 118207768879251) (lf 118207768879251)) (lf 12819226791) (lf 15637995717) (lf 1044961022799544484)) (node (node (lf 6241361941) (lf 3473779) (lf 6241361941) (lf 6241361941)) (lf 1515577) (lf 13893198023) (lf 68726792478797))) (node (node (node (lf 1105927) (lf 140754468831452) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 11274616849) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472891) (lf 52233044189211)) (node (node (lf 5570224147) (lf 3522851) (lf 5570224147) (lf 5570224147)) (node (lf 102816082649251) (lf 128655746220096) (lf 102816082649251) (lf 102816082649251)) (lf 9445602263833815416992) (lf 1004422578034032798)) (node (node (lf 84626873552489231146975240) (lf 3342667) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 864788446912544912) (lf 12175256455500821782594) (lf 1108013066850189478)) (node (node (lf 4228128799) (lf 3473789) (lf 4228128799) (lf 4228128799)) (lf 66524279119897) (lf 5704933443) (lf 1135037413930598604))) (node (node (node (lf 630801) (lf 17249018049) (lf 630801) (lf 630801)) (node (lf 11342766243) (lf 15704342545) (lf 11342766243) (lf 11342766243)) (lf 9298023808194401632412) (lf 122610245001371)) (node (node (lf 46731190509587) (lf 3260715) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315234853) (lf 136354072559706) (lf 7315234853) (lf 7315234853)) (lf 15235342531) (lf 7181475939)) (node (node (lf 828746454143238280) (lf 3490139) (lf 828746454143238280) (lf 828746454143238280)) (lf 12550824099) (lf 5167996997) (lf 15638241449)) (node (node (lf 14966579351) (lf 12080685108) (lf 14966579351) (lf 14966579351)) (lf 1116998273120764072) (lf 8043744303020015894674) (lf 7449976913))) (node (node (node (lf 253969) (lf 3211529) (lf 253969) (lf 253969)) (node (lf 89464347826477860678565896) (lf 138548666662936) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691405471) (lf 12839492372788973043740)) (node (node (lf 117110136316053) (lf 3424567) (lf 117110136316053) (lf 117110136316053)) (lf 3288719399) (lf 15369609413) (lf 57731139264549)) (node (node (lf 102815008776339) (lf 3506533) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447589) (lf 15906480325) (lf 131407411962027)) (node (node (lf 7084274890716363292816) (lf 16644087928) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105015911276715) (lf 117112149942421) (lf 1859795)))) (node (node (node (node (lf 1597587) (lf 136905708339384) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 14630469639) (lf 29139809902627) (lf 29139809902627)) (lf 35738221977629) (lf 1108007568553951430)) (node (node (lf 270353) (lf 3227927) (lf 270353) (lf 270353)) (node (lf 58827831877675) (lf 105565599039546) (lf 58827831877675) (lf 58827831877675)) (lf 106115557171361) (lf 6376087639)) (node (node (lf 7895918115861830975622) (lf 3178821) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1450033) (lf 15638077637) (lf 16577847529)) (node (node (lf 12684861595) (lf 3408249) (lf 12684861595) (lf 12684861595)) (lf 8120639541) (lf 16040714439) (lf 7315693613))) (node (node (node (lf 581639) (lf 139104060407996) (lf 581639) (lf 581639)) (node (lf 125906229469349) (lf 12482723857) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021037) (lf 52232909905995)) (node (node (lf 10403094675) (lf 3309861) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 119860995244116) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570601027) (lf 17248805025)) (node (node (lf 84628054252200188107194376) (lf 3375445) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 434227) (lf 129206509478091) (lf 8121032805)) (node (node (lf 6375596059) (lf 1105925) (lf 6375596059) (lf 6375596059)) (lf 66524279021593) (lf 5839151123) (lf 1135037413527748780))) (node (node (node (lf 630829) (lf 3195139) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 16912449553) (lf 1384489) (lf 1384489)) (lf 4362592315) (lf 999920078253801626)) (node (node (lf 46732801155093) (lf 3178801) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 138553766936676) (lf 11611234469) (lf 11611234469)) (lf 55530505150531) (lf 7181459491)) (node (node (lf 32437539397651) (lf 3342685) (lf 32437539397651) (lf 32437539397651)) (lf 31339638579237) (lf 6241787981) (lf 59930565173291)) (node (node (lf 35736342749209) (lf 12885991488) (lf 35736342749209) (lf 35736342749209)) (lf 1531963) (lf 51132995624981) (lf 1657385143260479536))) (node (node (node (lf 385055) (lf 3244301) (lf 385055) (lf 385055)) (node (lf 128104447402149) (lf 116559507521576) (lf 128104447402149) (lf 128104447402149)) (lf 105015844126878) (lf 16980353243)) (node (node (lf 7822230218758660702340) (lf 3359035) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7449468971) (lf 1630279) (lf 59930430971973)) (node (node (lf 837756402579759250) (lf 3441003) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571348) (lf 5436465227) (lf 1071986469458690218)) (node (node (lf 3422855203) (lf 1105937) (lf 3422855203) (lf 3422855203)) (lf 855787295844221098) (lf 120960574963860) (lf 2040055))))) (node (node (node (node (node (lf 286739) (lf 206716307046488) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 11275395112) (lf 6644129827) (lf 6644129827)) (lf 1548349) (lf 52232775721043)) (node (node (lf 1433745) (lf 3211535) (lf 1433745) (lf 1433745)) (node (lf 97318121808009) (lf 136350717116456) (lf 97318121808009) (lf 97318121808009)) (lf 11806208975238779568176) (lf 139103053766861)) (node (node (lf 2080579607) (lf 3195197) (lf 2080579607) (lf 2080579607)) (lf 11879702699) (lf 14430101703) (lf 13134568226422339960868)) (node (node (lf 1946378261) (lf 3441009) (lf 1946378261) (lf 1946378261)) (lf 4228276247) (lf 7449731147) (lf 7315742821))) (node (node (node (lf 172037) (lf 208915598770236) (lf 172037) (lf 172037)) (node (lf 55528894308389) (lf 15704580202) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810909) (lf 9076798001593970114710)) (node (node (lf 1450129) (lf 3162395) (lf 1450129) (lf 1450129)) (node (lf 10994736881380318609451) (lf 128655343566906) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197695665) (lf 12913148743045081579550)) (node (node (lf 18143619768341) (lf 3162439) (lf 18143619768341) (lf 18143619768341)) (lf 4362477613) (lf 127556637982856) (lf 16577847495)) (node (node (lf 12684861589) (lf 3539321) (lf 12684861589) (lf 12684861589)) (lf 8120639529) (lf 1513254010252525584) (lf 139104127639781))) (node (node (node (lf 1122313) (lf 770110) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 14228267092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472877) (lf 12765570287405265141786)) (node (node (lf 14161207443) (lf 3375401) (lf 14161207443) (lf 14161207443)) (node (lf 3020251173) (lf 119861129461846) (lf 3020251173) (lf 3020251173)) (lf 97322144410151951708749891) (lf 140752388325584)) (node (node (lf 88520954912905) (lf 3359063) (lf 88520954912905) (lf 88520954912905)) (lf 417827) (lf 129206509461699) (lf 1908965)) (node (node (lf 10805829783) (lf 1089553) (lf 10805829783) (lf 10805829783)) (lf 136901614280873) (lf 14295916739) (lf 909359))) (node (node (node (lf 1286277) (lf 3416479) (lf 1286277) (lf 1286277)) (node (lf 31339370061863) (lf 105563317338136) (lf 31339370061863) (lf 31339370061863)) (lf 4362592287) (lf 68725718605909)) (node (node (lf 99516071190675) (lf 3391797) (lf 99516071190675) (lf 99516071190675)) (lf 15906250925) (lf 13758931139) (lf 15369789603)) (node (node (lf 10404369013426501156891) (lf 3514795) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11363464596172608782356) (lf 14027432139) (lf 13355938164705535279146)) (node (node (lf 106113677910169) (lf 14630469637) (lf 106113677910169) (lf 106113677910169)) (lf 11584834534455804051482) (lf 12544200349672429731908) (lf 811091)))) (node (node (node (node (lf 1204357) (lf 1693419987324829752) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 12483354682) (lf 12013838499) (lf 12013838499)) (lf 68723839311931) (lf 12617996333166656897046)) (node (node (lf 1695879) (lf 3326223) (lf 1695879) (lf 1695879)) (node (lf 6789194545579406164104) (lf 116560312827956) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421881) (lf 14832803997)) (node (node (lf 5838725143) (lf 3375425) (lf 5838725143) (lf 5838725143)) (lf 11745452199) (lf 14430036163) (lf 130307497435301)) (node (node (lf 4093911069) (lf 3359091) (lf 4093911069) (lf 4093911069)) (lf 1396146674166186006) (lf 14027448523) (lf 68726792478821))) (node (node (node (lf 1220741) (lf 141304224653501) (lf 1220741) (lf 1220741)) (node (lf 99517145063587) (lf 16912539772) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187765) (lf 66526426865689)) (node (node (lf 1812111379) (lf 3178785) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 117660629778496) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595545760) (lf 14967038159)) (node (node (lf 48930482233367) (lf 3162443) (lf 48930482233367) (lf 48930482233367)) (lf 106114751783081) (lf 58829979623499) (lf 1108016365787955398)) (node (node (lf 1302559) (lf 3391869) (lf 1302559) (lf 1302559)) (lf 66524816023605) (lf 1728595) (lf 139104127639725))) (node (node (node (lf 6198790635083801870468) (lf 17249050873) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154452519) (lf 14630920282) (lf 3154452519) (lf 3154452519)) (lf 7084401006900703232156) (lf 121510733373595)) (node (node (lf 1220629) (lf 3162411) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 138552827412566) (lf 4094042157) (lf 4094042157)) (lf 15235326147) (lf 140752388227232)) (node (node (lf 6789122479188201341064) (lf 3359067) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550840499) (lf 1053955576194228418) (lf 1908905)) (node (node (lf 12819095707) (lf 11274616837) (lf 12819095707) (lf 12819095707)) (lf 136902151184537) (lf 14430134419) (lf 16040943791))) (node (node (node (lf 1679517) (lf 3547567) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582308) (lf 125354526933016) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 516143) (lf 68725718556749)) (node (node (lf 117110136283283) (lf 3522869) (lf 117110136283283) (lf 117110136283283)) (lf 8707709976289488486564) (lf 125907840311491) (lf 15772442819)) (node (node (lf 102814874558611) (lf 3391845) (lf 102814874558611) (lf 102814874558611)) (lf 101716973740197) (lf 14027432133) (lf 131407546245323)) (node (node (lf 10805813401) (lf 15704342533) (lf 10805813401) (lf 10805813401)) (lf 105016045559963) (lf 12544200349672429617172) (lf 2023651)))) (node (node (node (node (lf 1335431) (lf 140754200477928) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 14228185172) (lf 12013887651) (lf 12013887651)) (lf 68723570860077) (lf 122609976631447)) (node (node (lf 927837191354318982) (lf 3522835) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123400) (lf 128654940913716) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744825) (lf 139103053717661)) (node (node (lf 118208171548823) (lf 3522881) (lf 118208171548823) (lf 118208171548823)) (lf 16040452263) (lf 13356277897) (lf 1062975421309026468)) (node (node (lf 6241624093) (lf 3539315) (lf 6241624093) (lf 6241624093)) (lf 4362543157) (lf 14966972619) (lf 68726792478765))) (node (node (node (lf 73735) (lf 140754468831420) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 11275477032) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665325) (lf 51133398278219)) (node (node (lf 5570256915) (lf 3178789) (lf 5570256915) (lf 5570256915)) (node (lf 129204361715875) (lf 136352327729216) (lf 129204361715875) (lf 129204361715875)) (lf 1597507) (lf 17248805085)) (node (node (lf 84628054252200188107210772) (lf 3178833) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 864788446912512144) (lf 12175328513094859710530) (lf 1108016365787725990)) (node (node (lf 6375612447) (lf 3539325) (lf 6375612447) (lf 6375612447)) (lf 35737953443865) (lf 5704933395) (lf 1135037413930598572))) (node (node (node (lf 237573) (lf 141304157634752) (lf 237573) (lf 237573)) (node (lf 11745435815) (lf 15704662122) (lf 11745435815) (lf 11745435815)) (lf 9298023808193998979228) (lf 120410684874907)) (node (node (lf 46732801122323) (lf 3309867) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315365933) (lf 138553095848026) (lf 7315365933) (lf 7315365933)) (lf 14161633475) (lf 6778806339)) (node (node (lf 828750302635278472) (lf 3178845) (lf 828750302635278472) (lf 828750302635278472)) (lf 12550824083) (lf 6241755211) (lf 16712016041)) (node (node (lf 14966841503) (lf 12482723845) (lf 14966841503) (lf 14966841503)) (lf 1116998273120764056) (lf 1744981) (lf 7449976881))) (node (node (node (lf 385041) (lf 3227913) (lf 385041) (lf 385041)) (node (lf 97318121824421) (lf 98967321215016) (lf 97318121824421) (lf 97318121824421)) (lf 105565935583406) (lf 12839492372788972978204)) (node (node (lf 117110136348821) (lf 3473719) (lf 117110136348821) (lf 117110136348821)) (lf 4228259887) (lf 15369674949) (lf 59930162520133)) (node (node (lf 120407194820755) (lf 3539301) (lf 120407194820755) (lf 120407194820755)) (lf 103916265447573) (lf 15906611405) (lf 131407411765419)) (node (node (lf 1335331) (lf 16912449541) (lf 1335331) (lf 1335331)) (lf 105015911276699) (lf 121510330671253) (lf 1859763)))) (node (node (node (node (lf 1597603) (lf 140754200363192) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 14630838362) (lf 55528088969251) (lf 55528088969251)) (lf 68723839311925) (lf 999917328870719638)) (node (node (lf 401425) (lf 3408153) (lf 401425) (lf 401425)) (node (lf 58827831894059) (lf 116560715481146) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728441) (lf 6376087631)) (node (node (lf 963853893275631750) (lf 3195205) (lf 963853893275631750) (lf 963853893275631750)) (lf 35737416622121) (lf 15637979273) (lf 16040927399)) (node (node (lf 14832345243) (lf 3424633) (lf 14832345243) (lf 14832345243)) (lf 4362543145) (lf 16040845519) (lf 8389501005))) (node (node (node (lf 1122439) (lf 1153060608667254972) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 12483436602) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021021) (lf 52232909905947)) (node (node (lf 12013707411) (lf 3162407) (lf 12013707411) (lf 12013707411)) (node (lf 1053937981860438178) (lf 125358553464916) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644342851) (lf 17248788689)) (node (node (lf 88520954929301) (lf 3391829) (lf 88520954929301) (lf 88520954929301)) (lf 3959857203) (lf 120410282221763) (lf 7047258153)) (node (node (lf 4228112407) (lf 1089543) (lf 4228112407) (lf 4228112407)) (lf 106115288703145) (lf 6107586627) (lf 1957999))) (node (node (node (lf 9887797121271134814212) (lf 3219847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 16912621692) (lf 26940786663461) (lf 26940786663461)) (lf 4362592303) (lf 990912328639266970)) (node (node (lf 46732801187861) (lf 3211569) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 136355146301546) (lf 12684992683) (lf 12684992683)) (lf 55531042021443) (lf 13060772240729089523746)) (node (node (lf 50031738724379) (lf 3162463) (lf 50031738724379) (lf 50031738724379)) (lf 33538661834789) (lf 7315529805) (lf 61030076801099)) (node (node (lf 35736342732825) (lf 14227767301) (lf 35736342732825) (lf 35736342732825)) (lf 34638710399019) (lf 46734814781461) (lf 13577299093589848621104))) (node (node (node (lf 647199) (lf 3260685) (lf 647199) (lf 647199)) (node (lf 101716705222823) (lf 117659019165736) (lf 101716705222823) (lf 101716705222823)) (lf 1581121) (lf 14832853149)) (node (node (lf 7822230220957683957892) (lf 3391803) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228243495) (lf 1468216364241534982) (lf 59930162274341)) (node (node (lf 981871590655615122) (lf 3457387) (lf 981871590655615122) (lf 981871590655615122)) (lf 828761849185206420) (lf 5436465223) (lf 1071986469458493610)) (node (node (lf 6644080675) (lf 1187975) (lf 6644080675) (lf 6644080675)) (lf 855787295844221082) (lf 117112082825364) (lf 16712130775))))) (node (node (node (node (node (lf 548883) (lf 206716307046456) (lf 548883) (lf 548883)) (node (lf 87650737709102135901454371) (lf 12080021511) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738222026805) (lf 52232775720983)) (node (node (lf 1695889) (lf 3244303) (lf 1695889) (lf 1695889)) (node (lf 128104984289445) (lf 138549740404776) (lf 128104984289445) (lf 128104984289445)) (lf 11806208975238779568160) (lf 139103053766813)) (node (node (lf 47830836387863) (lf 3277117) (lf 47830836387863) (lf 47830836387863)) (lf 11879702695) (lf 1695943) (lf 128108474425541)) (node (node (lf 4093878299) (lf 3457393) (lf 4093878299) (lf 4093878299)) (lf 4228177943) (lf 6375989319) (lf 8389501035))) (node (node (node (lf 303109) (lf 208915598639164) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 16643981319) (lf 55528894341157) (lf 55528894341157)) (lf 95507501207548606221221916) (lf 66526426882133)) (node (node (lf 1712273) (lf 3195163) (lf 1712273) (lf 1712273)) (node (lf 10994736881380184383522) (lf 136351925076026) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 141300197630113) (lf 14967070935)) (node (node (lf 13745439023113) (lf 3211591) (lf 13745439023113) (lf 13745439023113)) (lf 4362477609) (lf 127557309087880) (lf 16577847463)) (node (node (lf 14832345237) (lf 3187075) (lf 14832345237) (lf 14832345237)) (lf 8120639513) (lf 14027448525) (lf 130307900350669))) (node (node (node (lf 9739988966106397196292) (lf 7382745150) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113757855876) (lf 14362001425) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139101174472861) (lf 122610379350219)) (node (node (lf 12013756563) (lf 3408169) (lf 12013756563) (lf 12013756563)) (node (lf 4094009387) (lf 125358687682646) (lf 4094009387) (lf 4094009387)) (lf 13356277955) (lf 122060556337312)) (node (node (lf 101715631349909) (lf 3408215) (lf 101715631349909) (lf 101715631349909)) (lf 417811) (lf 129207314800843) (lf 15638241449)) (node (node (lf 12819112095) (lf 1187973) (lf 12819112095) (lf 12819112095)) (lf 136901614280857) (lf 14295916691) (lf 7449960527))) (node (node (node (lf 1417349) (lf 3449251) (lf 1417349) (lf 1417349)) (node (lf 26940786663433) (lf 116558433779736) (lf 26940786663433) (lf 26940786663433)) (lf 516155) (lf 51133398294557)) (node (node (lf 117108257235091) (lf 3424565) (lf 117108257235091) (lf 117108257235091)) (lf 12684992677) (lf 14295802051) (lf 1925347)) (node (node (lf 87421711769747) (lf 3228003) (lf 87421711769747) (lf 87421711769747)) (lf 11363446580124630417428) (lf 13758980293) (lf 13355929156955920744490)) (node (node (lf 10805829785) (lf 14630821978) (lf 10805829785) (lf 10805829785)) (lf 11584825526706189451290) (lf 12544200349672429731860) (lf 811059)))) (node (node (node (node (lf 1335429) (lf 141303956300009) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 12885426183) (lf 15235063971) (lf 15235063971)) (lf 33539064504365) (lf 12617969311018801217558)) (node (node (lf 1433759) (lf 3358995) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123428) (lf 117659824472116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421857) (lf 16980353229)) (node (node (lf 84023517438318590189256710) (lf 3408193) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819226795) (lf 14430101703) (lf 1062977070778040516)) (node (node (lf 6241394717) (lf 3391859) (lf 6241394717) (lf 6241394717)) (lf 1396149973103722518) (lf 14966989007) (lf 59930565189709))) (node (node (node (lf 1351813) (lf 141304224522429) (lf 1351813) (lf 1351813)) (node (lf 125905424130211) (lf 10200743953) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187757) (lf 1794139)) (node (node (lf 3422724115) (lf 3211553) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 119859653066816) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595480224) (lf 14967038111)) (node (node (lf 48932092846103) (lf 3195211) (lf 48932092846103) (lf 48932092846103)) (lf 106114751766697) (lf 58829979639883) (lf 1108016365787955366)) (node (node (lf 2214846491) (lf 3416479) (lf 2214846491) (lf 2214846491)) (lf 31339638497305) (lf 5839167571) (lf 139104127590605))) (node (node (node (lf 237585) (lf 141304224751809) (lf 237585) (lf 237585)) (node (lf 10846892702916925472774) (lf 15301640209) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 9298023808194401697964) (lf 122610245066955)) (node (node (lf 29138736029715) (lf 3195179) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315267629) (lf 125358956118106) (lf 7315267629) (lf 7315267629)) (lf 13624729795) (lf 140752254009504)) (node (node (lf 720660063086346376) (lf 3391835) (lf 720660063086346376) (lf 720660063086346376)) (lf 12148170915) (lf 1053962173398212802) (lf 16712016101)) (node (node (lf 14966579355) (lf 11275378728) (lf 14966579355) (lf 14966579355)) (lf 136901614182553) (lf 14698569923) (lf 131407344681134))) (node (node (node (lf 1679533) (lf 3383707) (lf 1679533) (lf 1679533)) (node (lf 89464347826474012186542088) (lf 128653061865496) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 516127) (lf 68725718556701)) (node (node (lf 99516339658901) (lf 3359031) (lf 99516339658901) (lf 99516339658901)) (lf 1433647) (lf 125908377182403) (lf 15772442787)) (node (node (lf 120407060603027) (lf 3424613) (lf 120407060603027) (lf 120407060603027)) (lf 101716973740181) (lf 15906513101) (lf 131407546245291)) (node (node (lf 12953329821) (lf 15704563818) (lf 12953329821) (lf 12953329821)) (lf 103916399648923) (lf 121510330785989) (lf 2023635)))) (node (node (node (node (lf 1597575) (lf 1153058410315186360) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 14362001415) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860061) (lf 118211661586583)) (node (node (lf 1187857) (lf 3227925) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034107016) (lf 136351522422836) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744801) (lf 9298154428528259072156)) (node (node (lf 118208171532435) (lf 3547567) (lf 118208171532435) (lf 118208171532435)) (lf 16040583343) (lf 15638077639) (lf 1062977070777794724)) (node (node (lf 10805813403) (lf 3252619) (lf 10805813403) (lf 10805813403)) (lf 3825639465) (lf 16040714443) (lf 8389501029))) (node (node (node (lf 188423) (lf 140754468700348) (lf 188423) (lf 188423)) (node (lf 99517413531813) (lf 12080021521) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665309) (lf 51133398278171)) (node (node (lf 82814444134824463330082835) (lf 3195173) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167055019) (lf 138551351017536) (lf 129205167055019) (lf 129205167055019)) (lf 4765294659) (lf 17248805073)) (node (node (lf 84628054252196339615170568) (lf 3211601) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 864788446778294416) (lf 113813212455107) (lf 1108016365385072806)) (node (node (lf 2080595991) (lf 3383707) (lf 2080595991) (lf 2080595991)) (lf 66524816023593) (lf 6107619411) (lf 1067481769849749676))) (node (node (node (lf 630789) (lf 3162371) (lf 630789) (lf 630789)) (node (lf 11745419427) (lf 16643981329) (lf 11745419427) (lf 11745419427)) (lf 1564735) (lf 999920078253867210)) (node (node (lf 29139004497941) (lf 3522861) (lf 29139004497941) (lf 29139004497941)) (node (lf 90673421238059478307651620) (lf 128658162139236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8338874188302428700867) (lf 6778806307)) (node (node (lf 828750302635262088) (lf 3195229) (lf 828750302635262088) (lf 828750302635262088)) (lf 837768498751226002) (lf 7315497035) (lf 1925227)) (node (node (lf 8191210140627843104918) (lf 12483338298) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116994424494424216) (lf 48933972369477) (lf 7449944113))) (node (node (node (lf 647185) (lf 3178765) (lf 647185) (lf 647185)) (node (lf 101716168335525) (lf 102265856147496) (lf 101716168335525) (lf 101716168335525)) (lf 105565935583390) (lf 14832853205)) (node (node (lf 6641530511650192507012) (lf 3506487) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449485359) (lf 125908377247941) (lf 59930162520101)) (node (node (lf 120409073901723) (lf 3359083) (lf 120409073901723) (lf 120409073901723)) (lf 101716973625493) (lf 8707854109071898132676) (lf 129207851638955)) (node (node (lf 2617548835) (lf 16912523388) (lf 2617548835) (lf 2617548835)) (lf 105015911211163) (lf 120960574963908) (lf 1728691)))) (node (node (node (node (lf 873787397950718084) (lf 2072701) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275619) (lf 15301640199) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311917) (lf 1108007568553951382)) (node (node (lf 663569) (lf 3424537) (lf 663569) (lf 663569)) (node (lf 58827831861283) (lf 117660227125306) (lf 58827831861283) (lf 58827831861283)) (lf 106115557105825) (lf 6376087583)) (node (node (lf 963857191877664902) (lf 3227973) (lf 963857191877664902) (lf 963857191877664902)) (lf 3288719401) (lf 127557309087940) (lf 16577798311)) (node (node (lf 10805813397) (lf 3449251) (lf 10805813397) (lf 10805813397)) (lf 4362543129) (lf 8781650092566125297862) (lf 8389500973))) (node (node (node (lf 1237127) (lf 7449862207) (lf 1237127) (lf 1237127)) (node (lf 6641602578041397330052) (lf 12885426193) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557138605) (lf 12765570287955625001034)) (node (node (lf 14161191059) (lf 3211559) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064430763) (lf 128657088397396) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5033746499) (lf 14832771233)) (node (node (lf 84122774184073) (lf 3424597) (lf 84122774184073) (lf 84122774184073)) (lf 3557187619) (lf 129206375243971) (lf 66527500738601)) (node (node (lf 6375596055) (lf 1106053) (lf 6375596055) (lf 6375596055)) (lf 106115288703129) (lf 6107586579) (lf 909419))) (node (node (node (lf 1286289) (lf 3227907) (lf 1286289) (lf 1286289)) (node (lf 31338833174565) (lf 92369177608216) (lf 31338833174565) (lf 31338833174565)) (lf 4362592287) (lf 999919527894007962)) (node (node (lf 83417800140907063963435012) (lf 3244337) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218155) (lf 138554169589866) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 1876195)) (node (node (lf 50031738707987) (lf 3277151) (lf 50031738707987) (lf 50031738707987)) (lf 29140480991253) (lf 6241755205) (lf 61030076801067)) (node (node (lf 10625473221738958618640) (lf 14228168788) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 34638576115755) (lf 51133264076869) (lf 1657385143260282928))) (node (node (node (lf 647215) (lf 3293453) (lf 647215) (lf 647215)) (node (lf 97318121824393) (lf 119858042454056) (lf 97318121824393) (lf 97318121824393)) (lf 35738356260913) (lf 121510733455565)) (node (node (lf 1237015) (lf 3440955) (lf 1237015) (lf 1237015)) (lf 7449468967) (lf 1468220762757849094) (lf 13134568226422340206660)) (node (node (lf 981886983818403986) (lf 3285391) (lf 981886983818403986) (lf 981886983818403986)) (lf 846776247694688404) (lf 6376005711) (lf 1062978719843958954)) (node (node (lf 2886000675) (lf 10200743943) (lf 2886000675) (lf 2886000675)) (lf 855787295844155546) (lf 990909030104334484) (lf 2023639))))) (node (node (node (node (node (lf 548899) (lf 206716306915384) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 12080701492) (lf 11208532131) (lf 11208532131)) (lf 35738222026797) (lf 52232641470487)) (node (node (lf 1302663) (lf 3260687) (lf 1302663) (lf 1302663)) (node (lf 101716168319113) (lf 102266661453876) (lf 101716168319113) (lf 101716168319113)) (lf 11806208975238511067168) (lf 14832804045)) (node (node (lf 5838675991) (lf 3309885) (lf 5838675991) (lf 5838675991)) (lf 12819243183) (lf 1761479) (lf 130307766132901)) (node (node (lf 6241361947) (lf 3482023) (lf 6241361947) (lf 6241361947)) (lf 1396149973103820838) (lf 7449731143) (lf 7315742797))) (node (node (node (lf 565253) (lf 1711436585126035516) (lf 565253) (lf 565253)) (node (lf 88253503491431971867082756) (lf 16644104312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 95509714830349899919622172) (lf 48934106603545)) (node (node (lf 1204243) (lf 3244315) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 138550948364346) (lf 102816082665643) (lf 102816082665643)) (lf 7121298999747529801888) (lf 14967070927)) (node (node (lf 48929945346069) (lf 3227975) (lf 48929945346069) (lf 48929945346069)) (lf 91880723694654925561987088) (lf 127557309071496) (lf 16040648871)) (node (node (lf 14832607389) (lf 3219847) (lf 14832607389) (lf 14832607389)) (lf 35737953542185) (lf 1712335) (lf 130307900350637))) (node (node (node (lf 9740061023700435124228) (lf 7382745150) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1368103) (lf 14362484822) (lf 1368103) (lf 1368103)) (lf 139100905971885) (lf 121510733439179)) (node (node (lf 14161240211) (lf 3424553) (lf 14161240211) (lf 14161240211)) (node (lf 7315234859) (lf 128657222615126) (lf 7315234859) (lf 7315234859)) (lf 13624713411) (lf 140752388325536)) (node (node (lf 101715094446217) (lf 3424599) (lf 101715094446217) (lf 101715094446217)) (lf 3959840803) (lf 129207314768067) (lf 2040041)) (node (node (lf 14966595743) (lf 10200743941) (lf 14966595743) (lf 14966595743)) (lf 106115288604825) (lf 14698602707) (lf 7449960495))) (node (node (node (lf 1679493) (lf 3482023) (lf 1679493) (lf 1679493)) (node (lf 57727649128487) (lf 117657945423896) (lf 57727649128487) (lf 57727649128487)) (lf 4228341807) (lf 68725718605901)) (node (node (lf 99516339626131) (lf 3473717) (lf 99516339626131) (lf 99516339626131)) (lf 15906218149) (lf 15369543875) (lf 1859779)) (node (node (lf 102815008792731) (lf 3309923) (lf 102815008792731) (lf 102815008792731)) (lf 11363464594523139899412) (lf 14832738507) (lf 13355938164155175485482)) (node (node (lf 12953329823) (lf 15301640197) (lf 12953329823) (lf 12953329823)) (lf 11584834533905444192282) (lf 12544182333624451366932) (lf 679987)))) (node (node (node (node (lf 1597573) (lf 141303956299961) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 12886007872) (lf 11476983971) (lf 11476983971)) (lf 33539064504349) (lf 12617996333166656798742)) (node (node (lf 1695903) (lf 3391763) (lf 1695903) (lf 1695903)) (node (lf 8560081976655523119240) (lf 119858847760436) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744829) (lf 16980353181)) (node (node (lf 87421443301523) (lf 3440961) (lf 87421443301523) (lf 87421443301523)) (lf 16040452267) (lf 14027382981) (lf 1062977070778040484)) (node (node (lf 4093878293) (lf 3424627) (lf 4093878293) (lf 4093878293)) (lf 1396149972701069334) (lf 16040730831) (lf 59930565189677))) (node (node (node (lf 1613957) (lf 139104127525053) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 10201735192) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187741) (lf 52233044189259)) (node (node (lf 1812127763) (lf 3277089) (lf 1812127763) (lf 1812127763)) (node (lf 129205167038635) (lf 125357211287616) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933327044768) (lf 122610245099679)) (node (node (lf 18143619751945) (lf 3293515) (lf 18143619751945) (lf 18143619751945)) (lf 797232803100295312) (lf 58829979607107) (lf 1071984269831225510)) (node (node (lf 2214846487) (lf 3441021) (lf 2214846487) (lf 2214846487)) (lf 66524279119913) (lf 6107603027) (lf 139104127590573))) (node (node (node (lf 368657) (lf 17249050817) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 15302008932) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401697948) (lf 122610245066907)) (node (node (lf 46730922074131) (lf 3244331) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009381) (lf 128657491050586) (lf 4094009381) (lf 4094009381)) (lf 14161600707) (lf 1859683)) (node (node (lf 828750302635278484) (lf 3440987) (lf 828750302635278484) (lf 828750302635278484)) (lf 12148170899) (lf 1679437) (lf 136904835899561)) (node (node (lf 12819095703) (lf 12080021509) (lf 12819095703) (lf 12819095703)) (lf 864792845361676440) (lf 14698569875) (lf 7449976937))) (node (node (node (lf 918828892453732484) (lf 3178761) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678582280) (lf 136349643374616) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691405487) (lf 12839352759550854397980)) (node (node (lf 117108525703317) (lf 3408183) (lf 117108525703317) (lf 117108525703317)) (lf 3288719403) (lf 14295867589) (lf 1876069)) (node (node (lf 120409073885339) (lf 3457381) (lf 120409073885339) (lf 120409073885339)) (lf 103915996995733) (lf 14832738501) (lf 130307900137643)) (node (node (lf 12953329817) (lf 16643981317) (lf 12953329817) (lf 12953329817)) (lf 103916399583387) (lf 121510330785941) (lf 2023603)))) (node (node (node (node (lf 1335443) (lf 140754200477880) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 14362402902) (lf 1351717) (lf 1351717)) (lf 35738221977645) (lf 122609976533143)) (node (node (lf 139273) (lf 3277077) (lf 139273) (lf 139273)) (node (lf 1400875) (lf 138550545711156) (lf 1400875) (lf 1400875)) (lf 106115557171377) (lf 1826911)) (node (node (lf 711652314142883974) (lf 3391811) (lf 711652314142883974) (lf 711652314142883974)) (lf 8781505959783715651750) (lf 14027382921) (lf 15638225095)) (node (node (lf 10537361557) (lf 3375481) (lf 10537361557) (lf 10537361557)) (lf 3825639449) (lf 14966972615) (lf 7315693645))) (node (node (node (lf 319495) (lf 1153060608667254972) (lf 319495) (lf 319495)) (node (lf 125905692598437) (lf 12080783412) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021045) (lf 51133398212635)) (node (node (lf 10134659219) (lf 3227941) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 117661971955796) (lf 129205167022243) (lf 129205167022243)) (lf 5033730115) (lf 14966988961)) (node (node (lf 84628054252200188107210760) (lf 3342673) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1466419) (lf 120410416455883) (lf 1908841)) (node (node (lf 4228112411) (lf 57349) (lf 4228112411) (lf 4228112411)) (lf 66524816023577) (lf 5839151171) (lf 1135037413930401964))) (node (node (node (lf 630813) (lf 3187075) (lf 630813) (lf 630813)) (node (lf 783718705347707014) (lf 16644186232) (lf 783718705347707014) (lf 783718705347707014)) (lf 4362592315) (lf 999920078253867162)) (node (node (lf 46731190542357) (lf 3522863) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 136354743648356) (lf 11879686315) (lf 11879686315)) (lf 1613893) (lf 7181459523)) (node (node (lf 1269787) (lf 3277149) (lf 1269787) (lf 1269787)) (lf 1482805) (lf 5436448837) (lf 61030211084331)) (node (node (lf 1318945) (lf 12885426181) (lf 1318945) (lf 1318945)) (lf 1116998273120665752) (lf 51132995625029) (lf 1657385143260479568))) (node (node (node (lf 647175) (lf 3195149) (lf 647175) (lf 647175)) (node (lf 92919941079177) (lf 105564391079976) (lf 92919941079177) (lf 92919941079177)) (lf 105565935485086) (lf 14832853197)) (node (node (lf 7822122132367603810436) (lf 3522871) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228243499) (lf 8412670172895966150788) (lf 55531981545509)) (node (node (lf 120409073868947) (lf 3391851) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571364) (lf 1695823) (lf 1071986469458690250)) (node (node (lf 2885984291) (lf 1187847) (lf 2885984291) (lf 2885984291)) (lf 102816351084699) (lf 990909030104334484) (lf 135255098540210)))) (node (node (node (node (lf 1089541) (lf 68726792364093) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 15301927012) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311901) (lf 1108003719927611542)) (node (node (lf 1187977) (lf 3490073) (lf 1187977) (lf 1187977)) (node (lf 10994520702001000833058) (lf 119859250413626) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197728433) (lf 6376054863)) (node (node (lf 963857191810515078) (lf 3260741) (lf 963857191810515078) (lf 963857191810515078)) (lf 4362477615) (lf 114362498449544) (lf 15637995687)) (node (node (lf 12684894365) (lf 3473785) (lf 12684894365) (lf 12684894365)) (lf 8120705081) (lf 1712209) (lf 68726792429645))) (node (node (node (lf 1368199) (lf 901214) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 12886089792) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557138589) (lf 12765570287955625000986)) (node (node (lf 10403111059) (lf 3227943) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 136353669906516) (lf 1417261) (lf 1417261)) (lf 6644359235) (lf 17248788641)) (node (node (lf 101715094462613) (lf 3490133) (lf 101715094462613) (lf 101715094462613)) (lf 3557187603) (lf 129207314784459) (lf 8121032745)) (node (node (lf 6375858207) (lf 139269) (lf 6375858207) (lf 6375858207)) (lf 136902151184565) (lf 14430150867) (lf 7449960527))) (node (node (node (lf 1417361) (lf 3260675) (lf 1417361) (lf 1417361)) (node (lf 22542605918217) (lf 98966247473176) (lf 22542605918217) (lf 22542605918217)) (lf 532543) (lf 1810525)) (node (node (lf 83418980732527781374738436) (lf 3309873) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 138555109113976) (lf 11879686309) (lf 11879686309)) (lf 11953868503918561476612) (lf 15772459235)) (node (node (lf 10404224882845128286226) (lf 3318163) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538661720085) (lf 7315497029) (lf 13355938164705535475786)) (node (node (lf 10625612834976808796176) (lf 14362001413) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 34638576115739) (lf 51133264076821) (lf 1657385142991847472))) (node (node (node (lf 9961593105864873607174) (lf 3326221) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168335497) (lf 125355600674856) (lf 101716168335497) (lf 101716168335497)) (lf 35738356260897) (lf 139103053766869)) (node (node (lf 1677910035) (lf 3522875) (lf 1677910035) (lf 1677910035)) (lf 7449600047) (lf 14430036163) (lf 13134568226422340206628)) (node (node (lf 1286173) (lf 3375473) (lf 1286173) (lf 1286173)) (lf 846777897163456660) (lf 7449747535) (lf 1071985919098699946)) (node (node (lf 3422871587) (lf 10201653272) (lf 3422871587) (lf 3422871587)) (lf 846779546229620890) (lf 120960574849172) (lf 2039929))))))
set_option maxRecDepth 524288 in
private def p2474028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x219a4a3c99d128d26fe595860892c326d44a1495b8e8e240e02989c7078a23263fc881890cf117c4214053820e014a096c9a71205014e0298beb13de0ec40968269804a008c19c8b9c80ab15f4613405393be1ff44e780550042008c5f589ef074a04b44ef80fd020625844eb8c230272075c02989bf100e26644cf886310ce24ec46482691082210c2c481df1156215c4ad86a316d22eca134c025004211541c2846513a610ac25684ab06320eec134496193be1ff44b04bb590d6268a5d8c9a512b525861d288071332218c49d899710da23b44ef845f176a2ec43f389db16d2258202ac9df00aa306a60ec34b08560dda60dc7fd0042008c5f589ef074a04b440389a110d2227c09c810301fa014c4df89b703be22ac42b88811836210441f846b187601fa60dc9bf136e30aa02acbeb13de040c4ef812d01fa306c1d2805500a626fc0138023136e201c4cc88631276117c42188410b121f0c03f87fd11022ec442b89db12a617ac5b4867292c326fc4db845f1082210c1c385890d460bf4445c96110c301fc430888a9837207423d885297d7041c5f54c1588220f8a604c7f30ef1301e2e38c1c97d7277c5f583910ff620643a983a113952fae62089df0ff604b407e8025004630244eb8c25139e0ce4603838506ca238c43188c517d5301e3fd8c25139e0ce46038c1b13b623a4434893f182931066048c32983f0ce41b24c15804e008c60f412d820e04b25ffc177080104b64ef812d13de18ac4ed87fd01fa2dd44ef4b73888220d2096c9df025a1fec60489d710a230944e7833917fe0e145f588c510c6238c5b94bff81fa04b44288bff1829231e4ce88c698771a5c34d8c3b0c3930fe3a988189813277c07e845f181130f661b88249877171c4f14c3989e61c3261bcaf311c930d6579893c986721444eb4c31982e2312617c5070e5530b6188809298571f043e1807e985330844864c278afe20fa5f5c7fb1026009401087370ea62faa612c3bf102d308e44f88691342201a610c9ad11c5307e2f38b690b56278c60ec6a50c39306e3fd8b73804a008c5b9881697ff2ffc4f7862b13b61ff45d84c198ff62e9260bc9ad12d5305601280210ff6205c40983bf07921cdc4e789cb067209b41c38b0f1185304e09c8c119342303e4b1889e981b1fec5ae4c0b89e61c42604c7fb10861a5c2838620980f1fec5d84c058d0e300e27785f4980323b44da890a97ff091c5b14bfd90ca266a451c9a511452fee4cd899d121d2fe60e9847697ef210c2c48840910701fc0b08883114b269c4524bf58e6e0094010832504e12fce34c8bf188aa210a5f7c7c1107d09a613489ca97db10dc1fd4beb84da272a5f4c69910852f86012802308360da44718be111c92f9e441807f17cb1f0c4204be3804e008c5ee4be190c6219448689af1082120c3e9882297bf1d443874bdd8b5a179a5edc40b10492f6643388c897af13a42fa4bd58f5e01ba5e9c4ff0c3d2f463a48bcf879220525e6c697107d2f2e4128bc993322f1e4d689aa978b1fec5e1c85110252da6013802316d12f061df8814977f1f3c4104bbd961e23825ddc75317152ee634b861c97072e0c4644bb78d5e188a5dac02700462664431893b0bce2ece4ed8bb18b7e18745d7c69710852eb63dd872c974717045d14bab8e5a2ea63dd8840974f151c32e4ba58ea620525d1c6750cad2e8643588ea97372e6c49d4b9f8d2e21225cec36511c62e6e4318b999332201a5cbc44300dd2e564cc89ad11c60d925c9c869127d2e464b188e8971f26b449d4b8d8ff620625c5c3c310312e26273801c970f1e544f34b85933626744c14b83930e267a5c0c995117d2dfe17e884096fb0f8447cc86d11f12dee03f857701252de63048587107d2dde012802306c92dd62838b6696e70efc1b289ce96e31d044094b6f8f4620ca5b6c7bb10912dae2838730924f26544934b698b5e179a5b3c5bf0c3d2d963a18730968b2d144714b638ffa141c3a387310fe2187a5b0c8a911a325f44684b5f867610441b04b498ace2d225aec5bf0c392d6e177829e96b324ac4d2891896a316645a84b57856e1dfa5aac6d10f061d825a9c7f90fed25d64da897496a30c540494b4f82de05dc0ba8b4f003a0aac158806f0a6e024a5a7c16f02ea14ec2a0806f054e024a5a6c56905ba01ba5a5c2b108012d262b48830968f25ac5a2c9ad13312be657c80089687032c2f24b4186c22cfe10b8712967b032c1b24b3b87f6074c32b4b3982ee195a59bc47107f525be433896e966b041c1c44b338c161794595cb2b12852cc643188e306c52cbe37287f6965b21640044b2b90da24e2594c7130e1a1d3c11e4b278b9e173400e4b258d0601ba591c43b160d2c861a8835300392c7e3bc877f05d215a40374b1d8622085258dc8831633016c43bc85b10ed2c5e42b80d310ab21540044b158dd6151c3be4b138012016c42a89a510e92c464cb8b0f936a23b2586c7390dfd2c2e03f85a3161322044d28932960f1eac3d4806e960b0d2c21583fa960711944204b018f2a2bfe20d882295fb141c30c4afb8a82135257cc07f10b2269c4414af7910601fa57ac82115e721944d74af18996131c3bb4aef8b92172c00e4aed84a21cc2575c73910092ba6115837a95cf0e7c4034ae589e617d2571c399073e2a22570c02b0172065c0bc808100dd) (q (ReplayFast.packedGroup 6 0x1fe43a08d3d9096204a699c6dd0106021469987a30f9934ee0aa8a2e9a67292c052809f0cbe34cc52185af1a6a135c3a1852509f2141c52386250d3221b269cc8031a6f30ac2f14d358e861c32699c743187134c62df861897231b7411c87450e2124fe49f8b9106c534be3c18d289a5b041c1ce8cdb08be24ee49d83889a57005c00d85d09a531b4437f4d27910a01fa692c4651085348e3c288209a4324342424913803205dc4894d1f8fea151c58a83f70cb934763ca86fc9a13028404f83c51a11346e2da8cda9a331e043874d158142027c3148a2f01e20ef40aa486588222092431c86510c6021404086750d6121963598d1510ca295c681c7fb102d21963598d0314b6218c34b865f1a16219268ac6b31a06296c43186970cbe0e4468a8a5710cb345c52785bf0ffa219268bcaeb1a0b1e5457a4865814602844fd89c51086219c22a8465147e28ec25684030856209451b89af067221944728363019617ec2768b211a0934563fd88131a2a1d045274d1590ce345451f83bf146d345619c839101460284421886708aa28fc25683c9080628cc689c825044634464d98d0f97420d82686c34b07f5342e050809f07220e641d28a37145e342607881549a0f2bd44024d0599862cbc5294d038d12218a680c33906c133fe0658cfa99fb0f4407883d699f7135c2fd4cf989ae147a3b8c771080133de627877699eb0fec51d4cf3814a027c672c5070e8e1492595c0d906c9218e43186b31656339452b4cf1933a23c2672c7fb19af1d1c4094b2b99ca28dc5ce8a3f07320ce443186a514961acc5958a430d2e197c05180a119ae20bc677cbf1095933b631580d917372e6c2f24c818c560364640880899af16bc34b875b136a335a3adc94b131618f43f4883f0a521b3c3ad87bb0eee294a675c7bd19d3294c372877699cb1acc6728b2a99cf11644214ce58d2e028c0508867108628fc22a84410959335e4cb8cd7132e24e405280a1013e201439b85250a4e185c26b814d019617a2671c62b076e201a66bc8070c5628ba595c86300c201743528694927725244b188f490db182459585e290d3054c51748639486291c6718a5710d21a5c32f8863145e21b45238625197921b631285ad19ae265a431c6250b5a0294050809f02a605341c880cb199a24e449d886d10c6250c4cc8609101213e439b852499c71acc66f49bf937e333266fc74717d532d622f838c96670c94137486981fa290c52385ad0d2e197c050809f19c628dc4348a570c4a182c66f8943019603644368a2f132e32d40aa48699486197c34b8ce3146e03f452385ad10d228bc31380d9166521a651b80fd1486291c2d680a50142027c04089fb00c2271408f8339003202dc0aa8391079628fc65088f510d2252430884f90a4a1d3427b851e99c7028404f808113f6338c6728a57023a0f140aa4ce581fa291c2d680a50142027c04089fb0c4a182c4a1886d1272265c2f184d7023a05541c888090e6e149a671c08113f6338605b811e99bf16b45994cdd92c2265a66dc1070c15336649c8cd7820e21b44a1860a999f333c1b14cd5864a1f62669c5ad0bc533465de8388999f25844704ccd8b5a1792624cc490dfd21d602d8531125621d2665cb470dfd332633c8834998f1ef4662c4591081330e3de883e9983219c51f4cbf8f6a20e265ec3a5100d244e2a5865c90d721ac4894cbb88be0e1a65cc7bd191532de1a0838895e72bcc4b64cb58722201a659c73d100532c60838caf88ae0e22656c45f090932ae2d885b3162532a658883888f1b1b443c68ca789ba1bf2652c05d138a0ddc1bf834f01ed328e3c588229943117c1c44c9f8da21e0c39c86fc90b3269c42c4b2d8e960a3a42dc85b09b62cb258dcb1b00fd327627c860c9937041c3064c85990a1d9264cc1070715325e19c83888ecf1d9c3b085550a61325606a836297bb03645ee4c93880a1212648c3ab067610141b04c8f8e961caa42bc4f910ae1bf2646c87500b5322e22a884095eb2bd44cd4c898b5a03642f24c878762201a642c2f9053d320e420845507f1215e26b852090ab215c42a4c8193422e4c2f24c7f90ca266c4034c7d8836209263dc0d906c531e637e8c7795ea25b2422c459108924ae4d2892a889f131c2b284f6889b113c034844c98eb170432b4c738182045a5cbc445172d31c62b6856b0e1931be2e385bf0d2931ae6358c6d8d1a1eb44184c6b97aa319a634c1ed0d1e1b1a633c83110661a3c5cb4c618ade13da592cb250f5a1ebc6304c6593d2318e36e871098c31a140378c5f888a20d2592c8311066110c342c685164931761e38c5b83de054a62cc44106f1315e282872a98ab1fc42fd4c538d2e313a628c99f1009313e3dd883e989b03c40a74bb591d62ed44024c4b89ce1c4260fc0250046307a624cb471005311e3128be2988b0e7c4024c438092054a620c2470e6930ee28885fa9867202c615cb8f1331309e172806e98471eec60dc45f1081256e372872a920727bc4ad89030ff20e4440b4bf590da250c304490392b627bc48183931865240e4f789cf17ea20344814bf593de256c1c88be18e8e20624adc9ef17c21fe402989c712b6273c40b802500460f2c1e689d713960ce41b288e310c623145fa8beb8ff2204a5f0c9ef12b6273c428884b13ae27cc22f8be09767117c2414b9d8d2e) (ReplayFast.packedGroup 6 0x26b44da88e311da0e2c12382931b86012425381c30239379660c86011426379424f882d023e07246f587ef07f537ae6f2849f14263064300882d023e07245828a8b023601243a580fd167b206459e4de9964214043954de595761d2c4648abf142630643008de1158227743ca8de514ca047431481c31006129c4cc84031bcf26b44d588229bcb01240f78155094e36d605b8db49bc310c46eec4a7105a070c08f4ddb85b20fe26e3c11f03920fea60cca1313ba2adc283874b0ffa2bbc60c86dd1b922e34398872b15162afc12387bb06720e644028997136a23b41c580fd179a188a60cc9dd14262adc283874b15de1ff430f8ab71bba306455f8a4314261d2c55d87fd0a0e27746ed832b1bc229946e383a5158220144cc899f135a261c4d589851b8a377e3dd87bd1bbd376e283874b15de1ff425484af1bb610ac21681c3022e005c1218619051a1aac12980929bbb27745098ab70a0e1d2c57787fd1bba188c34b8bcd19861eec6efc95b15792bbe3fe87f115da2bba6eecddf093e0cac55b87fd0e96141c50980fd1bba2afc6f08a65074a20144cb89b511da20b408b81c907f61fcc19b87311bc7091c1c54de19426290c4ee80490226149429180930ad6163427b85c90c31377e55d8ab70ffa1d2c2838a13148627746ed8a651bbe206455f83a5109e20144cc89ad13562b043ca88230c42100c35c84a69bbf27745218a13156e376c5328ddd157e0e946ef8805133226b44d58de09bbf10c46ef4de194262b043ca88230806377e59484a69bbb1ff461f4ddb8ffa1d2c2838049052a0a4c292820704a62bbc30f8619022616340494dd9948627742018431085e10b41b08ac100de085c27888230f021c526ebca41142220fc42080550b4606fc2358b089bab16a43624dd3980e18742e5817a96132c2403f4dd1856e0fe26e7c7ed0c35373605c83fa9b97085c1b04b3d957e0e6440283391332265c4d689b511c623b41c5824705260a442528217167a05526e1c403093e370a6e4c2391839371e21884ab105a070c08b4dc58f2a1f644118319080612a26e1c361042e0a32594c1c309422ca2416c35310590a2e123828a98b7012462d4dc1957e2adc3148a651b7f012462e4dbd852e2d525c4c22d171136ee3a788149b731e544114db78f2a36b26dac42b085e03ea6d9c5b5157136c629c854300de00742178daf82d60fea6d6c7d910462f1c4c04dab89e21c326d4c40107f2066458f4da787220e64545842b094d36963c087e08f671e043bc47b18f6201b43d94da38dfe1c0c36984de9b431cec66a4d9f868211941f14d9d80d601a43da4d9b8caa0ba40cc8b4900dd366636e8b5d8a0a1cc223ac1cf03a62d72239c475011a11ca6cbc46d1b2b1a844214d93968a0d826c8c6930d2201ba6c7c68d0d1e01ba6c6c289050e149a2bdc57b0c11362e1bd8377034603da6c4caa308162ac26c3c02f0e2136161a08457070d26364c687e89b0708b43874c2d807e30b26c0c02b005e17ea170c2e1089535fe2df85f89afb26944404d7b898e152a6bcc02b005e17f26bbcd0914b60dac52b8a4f1a8e1d6c32f867514861894682c7391a0a200a6bac795104135ce19d836099c3054c670815494a71e2c410493d864a1f82478c3750e210dae3a38a530dca1d6c3fc8d4710c60294050809f138a018432f86790cea296c52185ad0a4a149c28086cb09ae13dc4288a3f10320dac1c889af133a24f42f185e90c4e032c517814d01fa23c21b5c9c513f6208463e8781146e0dac3874d71933a24f26a0c7d71a822602529c7470ff2204c5298851147e2c9e3de8c1a92db26744b6436b86d608cc59387f6913b267444e4d6f88be35b619c8c7d0726359a6a3cd47148d35ae33a8a429ad319d43ad4d67935e359667883889ac703ac1bc48f7922a23da6b0c7bd0dca294a6aec4650711031606281789a3f1e8c68f4d478eb6171c4318d569a8326b46a34d0b87220e944344d098cf21d6a594c11718e620b605f83fa8eb7218c05280a100ba018432f8a4b1652290c34a86cb1a82213c416882914ae28fc3ad8a4708be2104042806119d2152426987fd19e92ca63448b2899d7088c1b24ce98f7633aa594cb291496218c05280a10cbe1b2c6ae83911a16295c4288ce9147e291c3fd88190e9228cc1d983a7145e342451b4d0b9a163572308c6990c2135765258b290cbe35745238ce98b6a296c527805f00c21ee43ca8699104226a44da894b0c7a20fc66185290f7633a26aecd5d19e733cc52b4d5f84a21cb26aecb29149e296c6adc65f1a2d35662df8d578ffa2bf26aac34b1a9d354e1c88d518e8220626a7c6df0fed23c64d7899d11e2117c1c68841048e1eec3de8a530dbe35363a0872c96532ca4030805d0d2a35263a18d329a8f26ac4104b299a8e20a44168b2914ae292c32f8689109e290c51f875b148e1d0c052809f1a91352e052809f0e6e352628385248eb7189457386990b6a26644cb89ad136a25343ad4cf58a1618623adc75b0c7e210c19b815708aa0f7c67a4d4790c6351605280a10d952ca63a68b289a87261c4c24d4190961b2a594cb291a7934ce27980a5013e149a594cd331652294c52587fb148e34fe34c8cc29653020c02f89c5010a01843d186df0ef21ddc2a4801b098e134c15c870d16520d2c21b87f7101a20ca699cd3314ae))) (q (ReplayFast.packedGroup 6 0x2c8400e83fb018e1fda442c3850265052e0a583c9157e0f1c53283bb15160ce412c847b0722221408386291012265c4da894311da0e241c582471422276c52089a112c6227c235846d110225ac41f48818d3e01fc443888112fa2694457886f008e04d409b80d503bd25ae31487bd157a1d2c3728df4910b27745098ab70e96141c57787fd110a2f3430c48858e961ff4442485990b2002248ec2470fd61d2c6fa4877864e016c43b88da91c730241fc48bf932a2472442c7bb0f7a2af4283895a8e530bcc178838685170ad41fc414b9486277460c814b05161d446e48a8b06721ca45328397117e0cb44b587eb10362afc3148809133226b44718885080610bc1b0806f042e13c4388488598321ca453281070516372454583970672052c3a888bf065a25ac40d8abf0c5220244cb89b511da0e2c12387ef0fd60cac52189dd09560fec1fc81d7032a2214037829109e208b438687a5057525ae1458dc915161ca4532839706721d440a58c191b762afc3148809133226b44d588e312d622140eb8dd9095525ae12c8a411422276c3948a6518320a2c0a58dbb157e18a46e48a8b072e20244d08963113e041c19c8999135a238c3a88997136a23b41c582470522085c1b084030956075c09b804710de2694440838905f622fc1958a13148611b40f38b7a917f0a2c6e48a8b0e5229941cb8c19020e1d440a584a9095e100c0eb8bbd110a206c55f48858c5220246088dc690af032c1b1428b8e96052c55d8b3d18321ca4532810718b62afc31483a5101226644d688e3132e26d447689a112c6227c1458dc50632250c4cf8987130a25ac3f58259148228443ec87e10f76167c2bf87c3110a183c42b84f904fa1cba442c6a1107a01fc1c68389110a0d0c4ca88bf0499246e4d3891a851712a425784030856075c5458dc706720d84145838a98b7052c5d248578c16183c3f18856894b01242528c5a9b8b1e043ca8ac1086220ca5d2c75310352cf655d814b1832290c4ee872914ca041c59e8319065a2e9455f8629074a20244cc899f132e26b44c389b51356261447689430e9636d46e287d915821e042188d8f106d36d63dd87bd157a1b94396872b048e13e41c587e70c192e960a58ba4967b30643948a65020e052c25484af080610ac0eb8a8b06720e5c5d28abf0c5220244cc8997134226b44da896311c623b444f83610716371c145c21705151ca63948c5a92471e0c55e4729829601244ee84a583de05546da84aa8297306430089dd167a248c3f587ef10a22afc6e08803133e265c4c389b5130a23b44a187290632129424f83fb1b9a1d446e48a8b06720e646fb814b14ca041c1c4838b048e213c5608dd71beb1eec41e8df49bef02e40cb80fa9b9b248c3f78729093e0fe4252832d063230644288abf0c022cf46e088031342258c44f8997136a23b44cf8987130a11ec5208a1113ba2aec6e6837915160ce41cc814b14ca041c1c4838b05f6091c236874b1be60a440218dc7026a035442781df158222ac3ca89a50fb222043e0807e9beb183c27c872e9be70824121414b8092052a6e6c9230fde1ca424f83f907f60cb419587ed0fd6284c52189dd0172065c07d806f183a08ac15d8dcd09c614f46f8c50109a91ca660c8851157e180459e8dc1100626844b1889f132e26d44768999135a238c49187ef0fd6290c4ee872915761d446e48a8b06720e646f88a65020e0e2c12382931b86371c0eb84a69be31d4402482950526085c116823706ca0d84065840302960fe40f4830b057637b603787a51b551ca660c8851157e180459e8dc1100626844b1889f133226b44d589230e962afc4278ac10f2a208c20184a703ae1b046e385250e520a4a6f2c65f1071248e59e8c190c02248c18c832b065a127c6f28abb0ea2372454583391bda214455f8dc10732200c4cf8997130e26d44c288ed18b62994083838b109e091c560872d0f76375e3ec87df0f36375a6f7c211041e0fe26f6c7f30dbe1b8c6f5c2bb07f137964918319167a30643008a411422214455f8dc11006267c4c389851bca29941d2884f15821e5468b87e10fb2365c2ac80550b461f0c5844de5967a316a6e6cb211b9a0072491cb3d1832180449187511b922a2c19c8deb080612844288de4977b0ce414a8293042e091c1b08bbd071537ae4918dc915160ce43a88b3d1832180425381d710a22afc6e083991006265c4d089b512c623b444f8dc70526091c1c5810718b62992491cb3d183218043a58923080610ac2508a8b067220646f2cabf1b82369c4018999132e26b44da88e311da0d846e18217048e0a541c580491bc3041c532492395761d2c59e8c190c02129c0eb8851157e370440189a112c6227c6e382950526085c12388031342258c44f8997136a250c4768999135a25ac0eb82591482276c5088c5b14ca041c1d281370716011c3f287e710de1c04305860d134a1a7c25a892309f5371e021804914ca041c1d28136967b30643008a131bca2cf43f78de1093e20b46e34de18fd6372454583390ea2284c52189dd1bc22b046ee8403085e10b403784f118e21c343888781042e208c4d7899d11ca0d841cb8a650092149a59ecde51b922a2c3a880fd183218045098deb093e20b408d8049167937ae6f28dc915160ce43a880fd183218045098851157e0e644028999132e) (q (ReplayFast.packedGroup 6 0x343a139c4f10dba1cc413e827312d5261e44f814b0e722f4455f497b930e25ea252c89f02962e9455f84a511031ce455d44a5913e2e94416842d14862774217806f08562a2c13d88ed02961cdc36e84f1094a1264440872318c631c4143852091030f1c53286dd157e0e645098a4315de2e242cc850701262adc44085a903a220fc36486990cee2ae25c4c4f10dba1cc413a827f12d71c542b68520894b227c5d284af105a10ac5458abf073210b452189dd085e01bc44f88ed02961cdc25281e70b5225ac590c5070a3923ae6da8806905b227c5d2882d1486052c39b889f174a2afc50989dd095212ac195832d0e722aec0f681e700de024c27885a90a0a147244fc89f085e290c4ee842d00de052c476827b0806126c24f84311582214455f84a11b4e2c8455d84f108562a2c19c87370b522cf448a88eb1b861c9c28e4b3d9366209441f865f16531a5c3624b218e722afa577c3bb15160f1c046831316d625ae5328a131641227e4288abf02961ce455d86dd04f61cdc5098a4313ba213c416889f06560cb457787ef1a2225ac1fc8b29045a3732577caef12d71b746888b29171120b655f814b0e722aec4c288ed14260f1c1dd8a65151625ac3fe8881105a046a4b5cabf02961ce455d827b0e6e284c52189dd12d52c8608e888092d71b745908d1116521f346cc825104ea25ac2738c6296531e9c3b687a50f9237741fe4b2186260c3c39883f90a022c8244fc851157e26144768a131b92129c54581ef14ca2ca444087fd1679220655f847b04b229044ed8a11156e37040838807134220fc4b186a1113e22046d8c46b10812e2636e8d111712318a577c6dd045a09cc57787309b5f01240aa4d118e1a1c3c6d784f1046e01ba617c76d0e1d1afe34c883e84f709ec2188ac108562a2c19c842d14862774217806f08061afc0a58737174a2afc39c839915761b74278870d18c61e0468849438ffa30ba13dc6bf02961cdc5098a4313ba36c4195832d12860fec1fc8ba5157e1ce455d86dd04f60aec128822d0e5e318c28284f11bbb024c0b3806e9b631afc0a587371426290c4ee84a9095a0f2455f81ed0e722aec36e8db100de13c46388d8d18c52e2627887b68d7f214455f86bf02961ce455d86dd13ba284c39b8943093e0cb41958a4307f60fe44278ddd05762e2411684f118c5377636e8e0a9b5f1c3438784e7045a2c846d7801c930b0e441cc89848d7f214455f88ed0296290c4ee86bf085610c421784a1085a2a2c6d38ddd00dd344641182171a2137a61b088e5933a23926eecabf15820ce420187370e7216a455d84f118222af43c28823135e26744728361107e085c34b87150ae61b12608c6dd1bb91afe4288abf0d7e052c39c8abb0dba27745098737128623b452183fb07f2213c6088db11bd21fb43fe8ab7171220fc03584f10d2e1a643868ab90ae62d3432a4b8980de1edc0b5870d17121c3a6f4c72d04a6380a6d8c94307f20b746d84c1192860fe41fd86dd056e0ad41578aef0e5e09d46ee8c6300de139c0b5801c969f1ff43fb46bf90a22afc0a587391576129c36e89dd14261cdc4a188ed14860fec1fc8195109e1ae435f86c118222d3c16e87b709e2147470085070a020ac455b801d02ee20fc6e5c69915712d3e4a183f907f636c403784f10aea14742c88b4f0a0215326d8c6dd046e1c3a608c94307f20adc15a82af15de37fc6d8859c92ef266448ec9ad12ed23b60a587371426290c4ee87bb123a23b41968ba5157e1ce455d86dd0f7a2af413d842f1bd909ee36e89431b520adc196832b15de0fec704872f0f4a09ec0378195095523b60a5891d0e6e23b42178a4313ba10b403787cf08562a2c2188ac10672100c5d28abf07321ce455d84f10f7a208c55e89af0f4a267438a88e51b952e961e48ba492871fcc3f78de891db052c48e84a907922afc1e383bb15160ce453283910e6e1ce455d86dd18222adc3148807020e265c4da88ed12860e2c1c482471be937fe70180930fde37fa48ec7bb02961cdc5098a4313ba2474195832d093e1ef455e86e51c0e2afc39c8abb1c1738243d2806f1c061fb43f783fb07f205ac15b876f003a2bbc27384d49c131b94471870f056e09cc577872e9c0f1cdc5098a4313ba1fe4701c72d0e5637bc577c5050a022bba48ec14b0f9e1cdc52189dd123a100c2158431085e12842168a8b158201bc19c87bd157a208c4d7899d11ca380c39c8da706c22aec10b8e058f4a13c438a4e0390a22afa6eec7a50eee15943864db59bce266248ec14b0e6e30444288ab7157e36d41c883c7077629945458629190e041c19c891c9b6b052c4288abf0e722aec39b8c11156e284c2538dc91bba07bc5458dc114ca0ce41cc8c87020e24764cb89b511da250c6da838b123a0e22700c5050a02024c5908dff83820fea6fec1cd07f537ee2da8ab69bf32c1c4194dd9855e0fe26ebc191104935f66be807e9b9b0b7415d4dc7884620926e2c2ff05fa0e1a62dc0d508460d8a60cc19106c52bbe0498b2115dd30465098a4313ba1eec3de8abd0ffa1b94395872d0a1a142c12982510126007435681e702e204540ea4aef95de0fea43ec05b12be21f2604c6990b6a18225decbfd10092dee0d286c4967b129c35c81ed03de079c594861d1ba61fd41fd4aef82e200724d5c785104526166e48a8a92d7) (ReplayFast.packedGroup 6 0x1a4c3488b0718cd388652580150022004c4a84e1f8796205a70cce1902bd38764188835088a2c1a44cc8991a4d386e26e85e29c33229457b4e179c2e0ed41d58a729c2f29dc1d78a889c2b0e8c1cc8a72937310144dc4e1386820e1a708c2a90ef516362c685970a4913466ef84d10c3d383e15b8da89c1b2f246514e0b81e610fc1bc4e09820e183a703c3a507462972701c4f50e2538061878313042937fe12a87349bef34945524df389ca17f26f6c0910b261dfc4d382b89bbf010401e861e9bbb074408e4dc99a4a29826ddcd251b75370e0e681789b831e2c37e4dbb90ce2a626d3c97d12c6366636886fc9b0f00b46c34d7b805a00ac1bd4d118dda0d343fb4d0f8b861bac3fb411983a20462670c4ef0a3d32a6272851e98d71b9c3954c618e761cfc56b4a2b869a1fdc1068376944f0de41bf834d047d288e1cd839d14b9287e3c2879515a9286e0838a68942f17ec0d285f494270d3c2e287f6941f131c27489f8941710443ca89c5140f30dc4114a0380d605e24ffc02d00560dfa4fdc041007e1cd24fcc777134e1ee24d2c209134927d639f880484271b7c3bc870f042626924e2c22316bd26f61bd837905ca08fa4dcc33b074e088c1b049b588ae0e6c24149ad8a8e13524d3c77705ba1dfa4d2c2d90479267660084828e470ce43914995909e31aa00ec9e1003926464ee8990931f27644c7498d93ea26324c5c9f1131525f64f6897c92cf27444b34965939225924b1c9e912c5257e4e6895e92ab27544aa495193ca2542049c9c5012525364e2894c9297270c4a5403b805200ea018c9bb0061242600f8908932700b4630428386060a0a025c0290095011604b8044808f025c023404580660112023c033008d024e4de8092802b005404940138026024a008c0110125007650b801c9323284c00e498f941e00724c6ca2b0039262e513801c92fb288c00e4967940e00724b2c9ff0039258e50f801c92bf280c00e4955941600724a8ca1b003925364fd801c929727e400e408981120072043c08700390106020801c807f00fc00e403b80760072018c031003924264dc801c8117022c00e403d807a007202dc90900b501fe4af807e925f257c497487b92fa21ea42fc97d10bd00264be8008923f25f448f46db932a1b6a42ec99510b922de4ca88b69133265444c4895932a2252439c99510e525264d38954925b269c49648cd934e233245ac9a71169232e4d288ca9177269445d4893933a224a48bc9ad1319130e4d684c2816b26b405a4915935a253247dc9ad11f522464da889090ff26d443f48ff936a252a180c91506010b5648a82d4840b24541024889922a222246bc91511fd228648a88a0910f258c44348d592c62542458c96312911fa64c987e89127263c3f4489193161fa2447c9910fd11b6e4b286da911b259c36d44c3922e130a180c8d706010b5646a82d4840b22c410240b5911e02d2444c8930169221e44880b490ff223405a407f911201fa43dc88700fd016e43f805a90f321e402d485f90f6016a004c85f0011217642e800896af1bb45ab4c8187623202489c5cf122532763a18d98979f1d3c5e74bed86962fb2634c84f18d109a61cc8268821b00d408641df8132077a0eec09903b9037e01180de864f026c1934227804a089a114c0250451093601b824c89fb00e427e44fb807213ea270c02709c1137e01384de8b4702742d1404580420112023c021008d037601180dc98e71d345c64c6185b237ca23ac7fb08e92f461df8c1c8507028c1414ba5877637225c4c02f18c12dd601e8c7296b71ff45ba40f5805603d207cc02b01f103de01580f681f700ac07d432f81460cba199c0a306650cd6051833483e302840f8404b8076012a5a8c2c116b52cf60208b50822f00f408b4119807a046208ec03d0239046e01e811a84af00fc12b411f807a047a198c0a306610916016824489ef00bc27b4243805a090a11fc02d047d09060168240847b00b411e4aef805637da4cdc5651af5113e017844e930f1d3c40c4985871a0e2412387e7193a1cca4b5c62919b51c8e3f28343044e1bfa141c2d7066109ee036845282971c8c55f827b029611541418391078e0eec5328a8b06721ff455b8629020e32a4403428392d6052c521845513ba0a0c5608431106a20cc6c787ab094b2af424bc7bd10810a0e3918abf04f61fb43f5814b1426290c2378471012611543fe8ab7092e26744cd84a5130e0a0c40344a5956e18a425281ef14c925ae3918abf04f61fb43f5814b1426290c2378471012611542498495109e2b043fe8ab7094a261c55d8985100e266c4ce849792d6210c42087810f0a1a643dd84971579261e39c879510062ff44b544a5956e284c31484a492d726bc41088431082197c34b86990f7a2ae455e88ed8a8a195244fc5450ef920b62188cc88e471fe413d44a594ca0124670449d8a1a1cd224bcab90a8a1dda141c985157509ee0a58a13148611bc238809308aa09ea13ec5450dca1f243bb427b8a0a1d2c6ef884084e70e5c59a414b84f6052c39b8a4313ba20b4217842d00de129413987f90e462afc39c8abb0b5213c4290828318c509ce41684a5093a125c195842b151610c45608339085a290c4ee842f00de100c44f827b11da052c39b8987157636ec2788abf073209cc2cc87cd0f4a16a438a8b3d042e)))) (q (q (ReplayFast.packedGroup 6 0x2aba7c4caa913722aea7c3caad13722b327c2c3ad06760f6478886791e2a3e0c7a48403080a3c3c5584f839ed22af2788cf69159d3c161d6833b0e6e1cfc6308ab31c86101448788e51ae63d2410b8ef7157d3c0e5d489429d87213c56f8f7f075e1cfc4cc899f132e305c5c78c2111f62f64587846517ee21043dd87bd0f862b74372867112b22b2c675c7fd0a0e1cd41238e1292b339941d789f314b228a434b833b0d421a646938af715a621cc466804506be2b0433a8f8118ea2b640ab82231e060f9a1afcaf7119a229473283af067616b474386251106224458c8ec306760d7c069826d02c208047824671875e1a5c19d8671159635647888ac115b203646754671875e325439f89f314b228a419d86a10c521a644308af712b23cf47bd8ad91f0615745ee86709f0718a434c8ad319122b047c0c6750b822b92721cab3080a390a7bfcadf1efb0ebc4fa4f7b84461e5c1b286ff019a3b123d9c7b30fc13de63ce8f7786421f827bac4131ee71e744114f718dba2ea47884f6f9cb22a527b6c2d110453dae3c988229ed31b943d187431e621de248dc91b163208846d14f679e3617f27b2c7431c5931563a684f318aa1c427b1c87310f13d862d785e29ebf16fc2fa4f1d9e3a07723acc2030eb13bbe19d865f0c6235fc1f180cb1ddd3d7647283629eb7168c3ee4ef190fa234c208833b1de13d665fb8841043206e417c8f5795ee1ef47834f55978e23ba7a4c3ad18f530de61b83629de32d7c7788f489ea716dc3044f478f3a1e547a38b189ea32f1c75c4f4f86421e743ec4f4d804600941b34f4b852e1eec3e182a111a621f47508a509e930f9410c82a09e8f1d044f34f4587962f827a1c74d0e213d063a389429e7f3b0448b4f3d875a32542068b189e77116471bc4051c6d3ce63dd87bd0e5a3cde3728ab099ff245c2d58cfe9e6b370c32d4be18ff22f82799c5910a953c7e78f86549e6326943874f2f8e861c42796c8cb05413cae56d86d115ad3ca607e8b5a9e4f2c444024f258dda1fda791c63f0aa6190a25fc4bf09f53c8636e8f109e3f073432d4f1d90f622ba78dc197017203d278cc1970bf93c5e47d890c9e2b170433f8d790bea17e463a86550196065c05c8179098e15941b1808f0102100c2a58b0710713c3619d8f0c9e271ff430e4f118e86250a441c33b06c60f8c1f080d30372220a787c7a310713c362078c189e17158458c4f0995ee3c1e46682a09d6b1ff475a4f0585420f9a781c2a103fa09b264ac33b081e3252780c2970ef13bfe2098823058e0f82715c7c31c553bf6234846715ed35761a08d5c9df728dc00880150026259a109c2130fed3be64cc88fb07c618c44214ef789e6318a77ac5bf0bf53bce0da80af02c13bc60db8ede96fb0cec2088865104615845be8eed030e06441f18eef86c6239447e4eed8cde217c4ab4eeb8026257a668c0131315240e4818cd116ed2df619d8b7c9dd302a42dc860a9dcf032c6bf47598eb20a82772c0230042014c09a4ee389e617ea770c4ed0be93b7e19d840d06c6217c05588a902c13b765fb8ed98676104443d8d7d11523b6443288230cd619b46468b7d881a0b1c5be88e09db30cec4d789a911ca23e476c83e28ebb1d741504edb81b60d9a76cc33b1d0e0d8c06981609daf16cc06985e49dab1a7c3054b798d3e2de2769c5870c1139c615083e49b3719fc41888350b8239c46cd4ed18da22a4a767c7bd15253b363dd8b029d971b743874ec981fa32da763c0a90711216e76288910e020d1c42d4ec58daa1b4c42c4ec3999a15742f34ec18b6216cc42c4ebf89ae1c4275ec6df0e1d3aee10782b89d7323bc1c48843177303f45dc4eb7912225a437f4eb58a0e187a759c87300893ac604b809b04e13abe17a82fd04d53ab64dd89f7164a2872755c9c3012a2c945264ea98976245a753c9f114ae2c9456b489997fa23f2086c3891b8a22640864ea5880620d2751cac71a0629b2750c6e50ef12d860b08b6105413a7e6618ab09d3b27a43d187bd13d93a6e3de8ad49d331ef45584e978da22b1a74ac0d91d27278468189c89d23171c6cd4d038796340a747c5b10dae224a746cc2906c53a2e37682ad0ef13a262d6860a9d0f0cec2078e8581b60d8a741c015002200fa722c7110e1a081c7224e818156058273fc6df0f4e1c4a73eccc315a939ee111873d1cf32ed46b94e77982e39d611187029ce311145cb8b490ae2196c73885fc91070be44414d9b906a20c46cd86569ce7164c4cd4e718172370a737c5c10cfe17e2736c74318c539ae3de8b029cd31f1c4204e6786321f7a732c3af081b0cec2064e6386ca176e3f185db0e01398610382569957086410f8caa9cbf16c42d988549cbb1d045574e5b8d2e03f46064e599c2a201272bce4b122e16f62de885c9cab160c58d4e5393b228fc5588833106a1a4c5834e5199ce29da727c469108539363fd881299ff305c610870119fe0d92725c6d70b76245a724c7bb1285391e388870d1c8b0b9c11e4e439c6e2a0a720c32509051036206821f06c138fe3fd8b709c7b0ebc4034bf597ea265a71dccc3157938e62328e129c6f0c941d384829c6b0f2c40d4e338dba1d043fc872a9c6324a427d4e2f8dba1c32716c6dd187138ae18e87de9c5311a42338b1a9c4f27c452b8c6715b5389636889169c4702bc3214c679c3a) (q (ReplayFast.packedGroup 6 0x27cc52c8a2906760d940658b0b158216b47218be69617170433a85f88ce70e5433949e58e7620da339c33b10a21ffc339846512063b0c2ed869714962c0c5fb87bd1a5e088c39d89e50d3a2c2c47388e112de2f645878eb117aa0e2457b80fd1d2638745638ea30ff2187460680ff0b56216c55e4e9390a219c474985af01fe216a585c8510bb634bc1118b0b06ca387474a867093cb34bc111833b13ca239c4708bd9161e3ac45ea8389037a222e44586a29d87176c19d846512063b0a4f2cd2f13ca088c2018d729d87119434c869f0d420cec5258b030f7a34bc111873b13ca100c6b988e711c22f645878eb117aa0e24756caf70c0e0424755cec5112127964f28cc9159d279670e88350cf22792697c9e91c3a2b5262fc7f916e12c9634788349617214456a8ac71d46088c1ca8365019603642078abc906f088c697467390a2176c3a688130fd6361c4ca868f18bd0d7e1af8a8514622804541867314ee385c22c8843149621045fb87bb0f7a2a0441b8f6914fd22661f08899100920de202833b15d6266461088fb19220f841f1821d044a06e4784467386be2a144278a83140227345198a3106763ab434b867314f631a441b8a7d0d361a745928a7f0e723b0c53c85af1d562a043de86d10f06245c448898112d21f5c525878d16153c5649985a29d87213c4e68a3318ce3ace7358a80964b31a44e68a33132919ce50089cd139628cc5188a8506760f64350869f0d3229f45928d9b14fe29e439c85ad0c4a200c4cc8b8f1842245c5258af712923b140698ed70bce137437b8edb0ce53ab6732884f139a28cc70ece1d0d1e3aaa753c6ad0d563a0a748c0cb0bcd39966618a809ca73d247c14e4384460cec2068e8706ca2c640698f851d8a35164b7888e99d7350c3eb4bd5806600dc50e822304d92c5e04e809b0fbd292e2338be492b31eb45ea49579d62088c52648719ef61b7c3d1802d005e1c4a431cec5122d176e2ed8d448ce300ac01789dd0d1217fa2edc0a1014a218c366440f8d1235fa1afcec306be3acc2078ab51efe11645fd8f82881f3acc2078ceb08ca390a207c40f19ce2aca207ceb319ce1cfc4fa89d7147a28344cc8c1718423994421883f19861eec3e08ab11ed22abc73d8403081e394c7148f8515510d7e761833b07b2349434b835f13e2295c56f85db159231a43388ad718c2088c41b8ad110e22afc2d78eab15b61b443c18eb690e31a247138f590d861ef43c18c170b3e26043eb48378cf23a42338cc6914ae27c44ca45db94ae27c434b869915a219e46cd8ea7157e16b41118a5713e231a436386c303de16a45378b97075a036441b8365160e238456d86d111210d7e34b83af0e7e27d44cc899f132e305c5c78c2111f62f641af846510822fdc3dd87bd0f862b74372867114e225640f78acb0d963c8428387fd0b4e16a430c85c70b9215244fc435f875e27d44cc8c211cca0cec5bb899f17b2305c39f835f12ae3a1c5258ead04463e147588365163203642ed8871122e011436986d504da00dc58b4ead8d2e27a45278c691d5639ac56a4eab9c3a37e42218d8e94970ebc4fa899912ae0cec34b83d91d5616bc48b86cf1a8a292c3a18d8694971a5c5254eab9d563ab46a28a4a9d5b31a400589e50cf2171c7c4865703ce05e2755c9e1148e2c945614957875e27d44cc8c170e7e1a5c4ab82231cf6100c7528a4313ba31a46fc8d2f15793a96344883492af255c34b8abb1ab22b124abc69712ae290c4ee8a4b98d226524abcf8b18d22784523899486bf0ebc19d89f5133230845bb899712c2267c5ec8c170e7e1a5c34c8a4b0b5a189448b835f04463e1436986d51d622c5c48fc039006a18321afc3af13ea266419d85ad122e308474386250d322e3c48f895706be3ab450c435f88ca125c1af49579d5629221afc6990d3e1a841d789f51332308419d8b77132e267c5ec88fb171e1cfc23288410f860d7a48fc5ad01b232242f384bb0aba1384339891f12ad292e1d789f51332308419d83d91f1a292c55c8abb0cf23a9473d4a4b8d123c5436189e5149616a45cb88349f1b3e3452189dd164a2ae27c6cf1518d2279452589949f1319e435286c69f0f168c02d893682b7190c31e815d02b619845894edb8676103c76d4b17867610347438365162e32327c2c4dd0f2e39d27bdcb6f088a26527acc6891f163d7c7138ad718c2135c79ec6d11e231e0c37e4e2d8d1213cc71685ff0f5a1ebc077806e9e0b19842f14ec39a4a3b0c42984651d6633ac721cba11842268c4868e429d670ebc1d38ab299d7119475988410f761ef479e899713462c3c4358f8315622aac3728cea9d67119475988409c8727d47214eb38d321a7c3508f0508ca1a5c19d83d90f761ef43e18f111e2a3acc79ec9f515662b6c4dc8f6915ad3ace19d8b771332267c4cb89a3171e23ec5ec886b1c861cfc7c18a3d141a2aa41afcd271d660d7a788cf111f0d3c1619d83ad08ca3c1479e8805144a29545598e43080a3d26487890d11ca23ec2068d7307c63d641f04f3d875a1a5c19d89991346305c610886b16ee2fdc42087bb0f7a1f0c7c2869d0d323d247c18a3d141a2abc57b8f7b1e793e0e2028e409e930cec7c48f8b1f063d242028f6915613e2e34485bf15c93e267b48ac69f0b0eb419d83d91f0a3e1c78a8f891e92036420283650446) (ReplayFast.packedGroup 6 0x3ef63a3872c9f770bfc58d4fb980ca018c1a583c508a227fa7dbc4dd09b62c4a7a1c7f3005e00b47a14fb58f021e547d9c71313d13ec644889a89f5f164c32d4fad93a20d2c4aa4fab801a002c1aac44108620d527d4c7f51b0134a61128d289f4f1e9c3d2806e9f4b03c41bc4fa3888e11240374c27906620c438781a7184d11fe49c8941161e22841c4847f02653e8621c843b1f413e6e22b8f9b07113e866c8806f0ae220c27cfc9af10453e762d6862701b224fc2f34f9b922e23ba598cb3111dd3e661fd82db08013e5e3eb8b8510093e560e086c49f2734341ff830d1b993e4611c870e9f1f0c9439f87de9f1b106c1d382231ed13e2e36787f11d461bf26b3c45f0672359c57f4f898e761b443de86fd1a8b368460b8980906f1b446a288369237168c48d89349f0f107c0ed84889eff0e24777845d1af93dee4118821083e10742ac8f869ed325b44728f598dfe3d5e3f283609d271a24418883505d23a4c037856d0d861b3424c81c7838e07c2749c19f03463a4a7a6c55109bd3d2e6a286fc9e9310843d088229e631b5419e89168b0b00e458c85849e130ef460e4f078392045a77ec6e70dd225f22c2c5851de306fc57b4eef87120bec1c54edf819a0cfc1b14edd8ea201242914edb8e7a201276cc4ef1ebd3b0e009801500793ab60f781549cf70ebc73d4eab805600bc2ff4ea389ae17d2744c69b107d394634c8ac49c8716bc31f4d659ab22b2a09dc6890cea2b4a03bc13b0002119403b4b7d92ba0f8203bca01139628c4208833b00ee2df45418843149621045fb87bb0f7a2a046b289af1352239447c83e107c606e443d807f15ee22a4469895d16be0d9c76d839101a6058434c85af14f6224c7628c7314fd3596372841110461e043ca8a7f0ef21d047984b7d80ee280451884110676210c6b289af135223945fe88f907c20f8c5258bf716f9359650089cb1462104419d88651eea19ac3368b191aca23945fe8e1506c6177c4034d6591fa0f8c5258bf703722bda68cc62b01b2321c61dcb4506c5084e3128e8880ef28045188411067629e403b8a831086292c4208bf70f761ef454087f9042626bc4d488e511f20f841f181b910f601fc44b88d312ba2d7c1b383910156060c06f88170752214453b495d83ee0b0c15042138ff21b9450089cb146210444118e430f021e5453e8a7f0b821d04109407794f228044e58a3108220cec4218a4b17ee01dc4cc895d135e26a447288f907c20f8c5bec1b91a4e22dc70a8aeb06c207dc161822892bb28044e58a310822208c721879512ba29f2505c73914fd25767c08a7e920707ec114440d8c4a16b43058cdd100d000609d8e511a4a11941ca800080ef104419d8bc711f621944118f751c860f8c3cd81871dd900065058b7d1206104419d8077081a2df4481800111c22572000c8650cda3dd4335887d11a6104441187850cc60cec47c8ea307c2292c00082a092bb2df4432866d1eea240c335885f12ba1044331807706760d8c2ec85df1aca3b7c75586a307c600e401a88fd128e183203bc07b00ee01f434d8edc96fb240c5058b7c92071ffc19d89029417282c2088a4d18be1d044288a3d1876243c48686dd11ca2f1c5af8823042e34625bec41106762fdc5be840d935e26a44728cf111f22d7c20683e107c6292c420821903721ef415088d300fe00d41c44b7d882221945be86991c8628447778a149c3f214470f475791fa1d5a728c13b1a4a0e542328e5114aa28944f7841106763ab434d869d1c8626bc4d488e511f22d7c20683e11496210410c8f569c871a7434d88651eea199c3348b191c853ab67288a55144a27bc208833b15a23ab44d789a911ca3a8c1b18abf01962c2a756ce5114aa28944f7841106762df47558d65837206f41f18d6511f93aae5258edc9d47104419d88f907c6292c5fb81b91db139c63ca87d69ca3104419d83af0e7e27d44cc899f178e308447d8d4310ca208c7ba8f4d06c2292c78687810f361e1410c8e5107c23d2c4204e519e1a0cec2088f4d107a2c5c6468ef1119618c4738475787c21d5c4204e298cbe2192473c6670cd238a242dc9a911fe18f2339c8d71365080e39f89f5170609ba09dc35f0ce62a14728869710962804518833b07b23a8c53b885b08b210141c98a7d0d361a7434c8a7b027629e42d788e711c2308447c8891121a0f8452588410406120c57b87bd06463c1a473c40508b22804518833b06c63a1c06c80d311ce1164487848514963c72751c84b139a28cc70e8eb29d2b1b444494e5383de1b1a728ce531ca131ee1d48c7a9d27212c34485ff0bf21b343f685191025394e42589cd146638747324d038b5a29e2339c35f067634943398be71452296455a8459080a0e9c7294be79096337a09dc84b0d12103c6068be702761b1a61dc4591f052f9e4258689081e303436380b7033a03d2473ccf1021a210242dc6790d8e20c441a819f05d2112a339c8510ce6317c56c82230e762f9c56587fb15b227cc52c8a2910a21a5c19d8bc51a06205c538839108ca30ec1b288e711c230844b78b0f1d720e245258bf70b5616fc0de80ff15ee216c5604c3b8ff6032c06c8ac10b7e30ec6984e4395ee3bf45f24be78d322b4c34f86a110a2317c56c89f314b228a419d8465072a2f9c4708b0f0712292c7564d2f9d562bda5f3c73b0446))) (q (q (ReplayFast.packedGroup 6 0xcdc4e189bb003e2db476287990f2e22446468ec101b608741b24c8189463eac6408d79909e20ca640cff11fc2265c41f899f1a86266460b8d870fe6270c4dd802f005a1e043eb857d15ee2db47974bcd8b5e32025b6c9ff1b0e0cdc4dd801f17991916007800d0016128c3f98697198625f45b68d791052191467b4d7989460034007800b173a263c7d586971fe23f844cb8cc312fa266460b89ff1b0e0cdc3fa89c31376007c6bc89dd10723c3c3c089e9175e11ac232846d12aa0d2c4b3883f0f822bdc5e6cec511221bfc10e8ec096db1a5c421800f001a002c25186971fe23f844cb8cc312fa2db43d189e90f02266460b89ff1b0e0cdc4e189bb003e11ac232846d12aa0d2c4b38bcd0f822bdc6938ec511221bfc37e84b9043a21725b6c00f001a002c34b8cc312fa128c3f9883310623eac32289d90eee117c5b64645801e019c2c986450a913f8e007800d0016101c20b8fac9ba70c7c6e287d88947002c007800d131a3fd44aa834b12ce11444c583991f5227747f08999178e3fe44e189bb003e208441181930cd6108458c8fe309461a5c41f88430f861f042368af68947002c007800d1fea2554228898b1ff20d2c4b383991fc226645e38fa913ba208433189510cbe1fd432b865502ea1514049800d001e002c228898b1ff23fd44aa834b12ce0e647f08999178e2bfc4c78dd303de3fec410865f1f52277433189510fea195c1fb83f3132e2c3c6c38337005600a40aa814d0d8a128c07e859f07163e5c12387bb062d3f8e007800d001611444c5898d1fea25541a5896707323f844cc8d87066e1fcc032802f00ce00b43db87131fc5374e005800f001a3fd44aa834b12ce11444c583991f5227747fc8fe113322f1c410866312a2197c3fa865702ea208c21081930cd6265c4b08b0f0fde0cdc03189651e0e3fb46e989c3003e16b40838cdb07123bbc2c2860c9ff7002c007800d1fea25541a5896708a2262c1cc8fa913ba3fe47f08999178e208433189510cbe1fd432b817507e6208c2018aff131e2684607899f1a86361c3f780631ff6394c4b28f0701b240040eb8133020e374e6e9801ca00312b436483190b3e1f827fdcfed0d8e07bc4e44ff59ff63fc6006800f00163fc47fa898e9fff213c41a4fed801e0034005845113161fd4017802b0c563fb24ffc00f001a002c228898b005600a44ff8391073e0e947f9898e93ff27fc07f89c90016003c0068109003a03f43f787f5005600a40a6861d03de1a5c7e149ff93fe003c006800b08a2262c6c38805001e0034005845113163ea44ee83370fe600bc0158029005a26644cb8c21161e0e247ff862b1392117c232898f12aa07bc1a5815512ce0f1c069895f06ca088c797cf2f13d13ffe19b800f001a002c4cb8b0f071226646108b8f13463ea44ee85b308ca11b44aa834b12ce034c44485e706ca0d8c0c282cf08063b5c4e1800f001a007c005865f0aba323441a88a3131a198c0b14ff788be27626c3c00f001a002c228898b0fe61cdc39c8d8693ff0cdc4ff89d91fe2117c7ff8ff707113ffe3f787f5005600a4007800d001603f408480ff003a272430e86b902993fde47b89a31fc127fe007800d001611444c587f5109e26347fb8fe11332265c4d08bc712c23fe441088230cbe100c6bc89dd13fe198c4a88fff0d2e1a944f0810904253ffe3fa8d7913ba16cc3f78337001e0034005865702ae221c07e81091ffb187400e4ffb9fc226645e38ff910421fd432f8d7913ba19ac4118193132e2c3c47d8337138626ec00f84651dfe34945258bf707122c640de8af69ff31fcc7dac02f005a3ed27f0c00f001a002c228898b0fe620145758fe09fef002c006800f1feb11444c5802b00520e441d28ff39d5a27224ffc0d3019e27444e483bd13fd3fc6007800d001611441cf898a9fdf11ac6e288409fdb17ec4c84feb856a1de27f4c7f5005e00ac007800d001616d42d68951132219fc2fe412b83ae03f40158029025605344e44fe7984627627f2ce570a611bce5e386f310413f8e4f48bc7182e003c006800b13da1e2c36888211b4e175c48b45e18bc20d92379cb8f122e1bcc2f14fe18e6e361e6c389e89fbf092c57b4fd99fb226427eec1ef09613f6e39e82231997332c4024fd98fea00bc01586890bf93f5e34b8d249fab091c07e8b629fa71b4c36a885488a31d1c2284fcb87222062228c451005e00a47a1c5070a4511467a189e9001a002c007845112ce3ea44ee8fd312ca03645f3898d1f960cdc3ca8fd5140f281c1b14fd58e8e002c006800f17ce263422889670fde106c5e1898e9fa71fbc66b800d0016003c228896717ce26347e783cb13b2106c1e6895f1f961fcc4088d8708be27a43ca8fc89f9f002c015802902aa05440f2811e9f731d2403b445197ce00ac014845113923ee41e28eac88a327841a589d51f96002c006800f17ce263419b806500c6041c7e7885113b21144232840b13fe0e241e18cf112be243c7e8c32513693f3e3f78cd69f972f9c3f7806500c60e447e589d1069627fc2288fcd90a230927e5c3910fde00ac01483971392055440c81ef13b20e9c3a489cc999f16b431380d9199e336a696c6271a593f26111873b064a3da448784829f8f27647e2c69910cd3f0e43389d89f831fbc40b4fbf801e003400587370e821d244f4883712bd) (ReplayFast.packedGroup 6 0x27a23e2c7c51af939b6017802d1cd92466017802d0e6e318a26fc7430e290d7e1ec835f1fe62404111873d07320ce423d88051332267c60b8c2117b20d941b0818f084e016416582d304e23f6c73a86d3123221bc02280d909bd3fce005800d001e2634111873d07320ce44dd801f100a2664610836506c23fcc7ed86d50da6215406986709fe7063c23d89c3003e0b4c21389070f2e21f21afc2230e7a0e6419c83d91386007c4028999132e268c60b8bc718422c3c7a4836506c2108c8018c8d10f2228c45f90071fe60364066815f06be1f8c38084b909bd401e2368389037a210a801c79f1cea15744104ff39fe6400a802c0ab02bd400e1cc8d169fe727241cc822306721cf4402899918420d84211840306ca2f1c7a48997161e305c19889c3137600ac014800f001a007c005881f1fb639d436886d50da615744be8855163202a41c48eef08aa2bdc1fc83fb0aee0ad40f78093039205321afc3391376007c48b8f310da6215407f80cd111101961af80648bef10847b944a388da040c1c4435f8cbe003c006800b06be25943a58399005e00a4007800d0016148c27c84a30a0e0072251c5f709463fc63148fb9900e2f3666e860c8bef00bc015800f001a002c2d585ad0bee2642032cbcd0732345c4f4881d00ca00bc033802d0ea21c543db86df0e212f36093800f001a002c1af896500160034007898d08623194005800d001e26344278bcc9f53109c482c85f12093ab65c785af0bce1bdc48b4bcd801e00340058cc9106a254432f8689179a27721afc3c71d59049e4ea81271f720d7a79fc8f7134620221afcf3f1392003c006800b131a3ea44b381ef005600a40aa83c706bd3f8631288069e7f003c006800b131a19c4005800d001e26347d4800f001a002c4c58967005e00b479f835f13d21d146314f3f81b218ac1d284650682270c4dd801f190e26644cb8c21161e0d94692884117ee0e241c381f5037a371407f8af71d8a3cfa7dcc00b001a003c0938ef99b0e2632760c5bf1b012d8e5b1801c9b0f213466f44998da2317c4f441b587963ab2093c9d5024e27440da8d8713e106d609389d11d8220742328341138626ec0da88071332265c5fe8bc711f62c3c4208d2517ee0e241c38dc5037a01fc46984988eaf19ac41044998682119477f83310056003c006800b005a0dec1be83bb0806257c41183e104921d5c15041b5866200bc015800f001a002c01681b5132e201439b837b09320eec3f8895f0e221cf44f44499866200ac007800d001600b41bd8d81077a3f844ee41b588ca0d04007800d00162c3c69283890d2e181407e801d1e260cc4031802b00ce00b4637837b06fa3fc424c86c6824f11941a089c31376003c006801f001610447f98fb913163be4093836311c2239458788f9135e21046928bf7071237141f18eff10ca208c0de8d7d0ac2061c6464127882211941a089c31376400c4328b03135e26a467888f9071234945fb83e30152049c0da86050219400e007800d0016197c2ef90019d56264277cc41108ca0d044e189bb003e23ac4038999178e308447d88651dfe21046928bf71df23c342b088831dd93ee64288357001e00340058fb9079200044af4fb990360d5c7dc4ead805600a47564ff3805600a41c883971fe53ff625b85309ff712443634ff98216182a7fac85f120a10927f8c331005600b41bd849b06f9319639b802f005a1ce46324fed8e2227a241bc73b106d361e198802b005a361a7f4c8051fc722444cb4fe18c5625927d9c40311d53ea6198802b005a3cbe220837c9d830cc41c883991af627426c3c3bf06f5333621583f899030c241974b6d87623462596c69904251916007800d0016197c33c89510b5e1792198c645066e003c006800b1fe23f844cb8b0f16da0e2407e87ef0fea0cc47fe49ff8f821a7c4234331801a003c0058331131e0cdc7f88fe1132e2c3c5b683890947041c4e480fd005600a40f7814c88a318946664331866e003c006800b1fe23f844cb8b0f16da0e2407e8645134621ac4cc8b8f1f52277419884a308a212140958fad1e5e0072228c00f001a002c596418b890e062c2414331866e361c7f88fe1133e350c4cb8b0f066211443228b6d07123b047d489dd070e091c4cc8c17138626ec014802d19021f5c3f087c106320c9457b89cd051e27fc3a289e893ff32044ff8d871376007c653cec5194d32063f9802f005a1e043cb8fb289470cdc6c38ff11fc2267c6a18997161e0cc4228864516da0e247608c81138626ec00f8c8d1afa1f045b6884088a30c7c6e287de86633fc423d8fe1132e2c3c19b8b6d070e0cc43228337001e00340058ff11fc2265c5878b6d071203f43f787f51ffa191419b800f001a002c228898b1fe23f844cb8b0f16da0e247608fa913ba32044d1886b12c226645c784a3138626ec00f86251fd23eb47ec8c8d1afa15f42bd4fd98aae15646694fad9f5612140c6818919993eae0c9818f19993cbe3f787f50c393b0607e87ef0fea003c006800b02163ff2596c40908323eb2198c24700ca00a401682ed04960cc459689cc99032db47f88fe1134621ac1918fe309052db6007800d0016128c235845f08ca11b44c789550696259c7ec8ff11fc226646108c17132e128c3f989c3137600bc0168c810f822bdc6be8b6d13d23a743894b6d93fe)) (q (ReplayFast.packedGroup 6 0x268c587886b071203f40a6815103ae0f4424382590e523c4c2d58ca680cf002c007800d005e00743fe800b001e0034017801d15fa0ce403289d90726117c03380fd071223dc4d1831b0016003c006802f003a1fc430a872b0e6e20147a089f080cf0c6c09389c90016003c006802f003a00ac014814d02a2301c30e862103ae07943f885ab00ce140c04940678016003c006806513b2117c09389c906720e4c1ab806701220bb42a4849913160f4412c8ca7195b31944024ca7938626ec4cc8997122e2c3c5fb8387200e349c650c201127f2e04126449986ae003c006800b079a257c1928001090e25544878893093225f42e8c2b50efd0c6e0328fe680c70c5423b402f8636003c006800b00c600bc4ee833900ca27641c9845f0ba226344208ca1127e0e1a650c8ef19e22f1c4878aff0fa6322249fc12713921fe412389c3137601944ec845f17ee365c57b88410f76106c2d68339072600ac014893f029a075c242890f121a23944498bc70ce21b3c57f872d0f363d1a649c8e519e221ac1b0838704b632222e8c00f0016018c300802f13ba16b419c884b19261744198800f001a002c3fc88131f7e2cbc4be4c9380c6212c03289d908be003c006800b024e27243008fcf079a257c1c9867919ae20c43c08c5f1f9227a218dc00f001a002c09389c900c618047e783cd12be0ce403289d90726116c18d824b070e33c44878c89131a324c4a8867919ae120a649c0651f8d322620d848293db0ce41c9845d02160e22338c4191d09099e18c8247005200b439b8267051e2732031c02f13ba003c006800b13161894300812713920ce403289d907260d5c4e189bb005600a400f802d1f9e0f4403185d108be201c4cc89971346305c5c78b0f10d60e241c38fad01fa04240858247029a075c24284870806106c20b83190e52263414786790e6e20e43c089ff15ee2c647ec8f97194e3a72031c35700ca049c4e486011f9e0f44007800d0016262c01789dd0c4a049c4e4806513b20e4c0158029100e26644cb89a3182e2e3c587886b0ce2018c49f814c80c701944ec800f001a002c0eb888500c62552442c39308ae324a031c1d700ca27641c98063080632b2031c127139207940eb802f13ba0ce403289d907260cc40318029001600b4442848507120e1c7d68487082e0424085824706321ca4147873719120fec1fc817b199219e435c865510721dbc24b89ec991322140328331138626ec031800f003e019c005847701220c341ff817b199219e435c86551072152c3c089ff1e1e2bdc4f48ca7163119c603289d9072600bc4ee8625100e268c4358997161e049c4e4802b0052003c006800b131a106c49f8671029924fe19c806513b20e4c07e8ca08ce3075c656402f801e003400585d30ce22634755867512a216d46c08127139218047e78eab0cbe01944ec841b06720e4c015800f001a002c016802f13e230f41b083cd12be088c62a89e8805f1fc420d802f005a31f44d788e517fa224c1b088050e6e1bc47f64127927e197c005800f001a01944ec83930672049c4c58ccf131a32248004ccf8016003c006806513b20e4c093898b127e197c19c8ccf080600ac41c878118ca117c4028999133e265c6108d43161e374c1c484a3020e00746bf89dd01b218ac1b28cd91cdb270c4dd8d1990862fdc4454cd99d5a3a744204ccf8672003c006800b1a32400249fc00f001a002c093898b00ca27641c9893f13ba03643158ccf12a216bc5cd4ccf80160034007806513b20e4c19c8127131624fc4ee8c89131a19e431580d902422e6c2d585ad003a1a9432b8f070ffa301a644c41b1a3124fe007800d001600bc015893f12a2170433a85fc927f24fc4f0c0651f8524fe007800d00161a64760801c91d3171c4a8488580ca3fda23fc30f0801049e19c806513b20e4c09389e1020e2214425867101b2189c23f8ccf127e0d8c34b865f11d2303c09981d70d8d11fe09389e1110a19c431380d9020e0ce403289d90726335c23f8644910b01944ec800b001a003c4c6812713c2041c442865f1add24fe06c8627127e3222442c06513b2106c09389e1020e0ce41c9802f005617fc4ee80d906c623845878ca0824f3b044ee88850cbe03643fd833900ca27641c9812719ae0d8c610845f1d71335e007800d0016100c20d898d109620d2093cec113ba22143fd812100ca0d5c007800d0016171c4a88663024e2632442c06513b2002c006800f110a26345e8c41b06720e4c06c836311ca26bc63e48858ff604840328357024f212c40b88130ea60f3a032c00f001a002c03289f1024e3be20dac5af0c4e322434c8cd8824f0034005800f00ca27c40938991005e00ac42885fb0fda335a093c06513e2049c44289e10c4e06d2442c02f00521d1c7a1412780ca27c409389e910a200bc016874d0e221fac409412780ca27c409381b5836a2722093c00d0016003c016812700ca27c45e8896708f61fe47f9895f0f2a0ce41cb80d904460d944708b0f094623944d788e9181e270c4dd801f1cda3d2450388210496108c335885f163222bc57b81df110a2fda7f9c3c90e92206e428881a9cdb003c006800b11c2239458789af0716208407e81070cc60074603895080cb049c198802b005a01944e8842b06f90d7e3de8b5480cb049c007800d001601944af835f1cda) (ReplayFast.packedGroup 6 0x2c6fc4c678016319a6efc00b1c59309e0058c269b53002c7494da780163a0a6cdc00b1b35364e0058e0e8113002c04440878016021a01ec00b0079022e005808a807f002c01f4d918016377a020c00b008127ee00589fa89a3002c2684d8f801636426c5c00b1b1d33ae0058da8972f002c6c54995801626525b2c00b172d1a160058684969b002c5a6406f801601ba58fc00b163d2c1e0058b069647002c59149f1834e066c1fe43dd8fde1fcc5b2435599d6267a1a4c00b13e2258c3448355129a0f745838d93106a212c1a4898a87bb002c1aa87f50d1217d44f884d70fde377c00e85f912c61e04020803b01de03cc0d1896512ce20d41ee85250e6e369c4b7899f1c3a212c4c54e1d8c52200a6d3c7371cea1d2c4af43dd93e2258c42586b507ba262a4f8c6890fea2b921eec3550692002c01e87ef0fea0104311801d07ba1a241aa87810fe600fc4a689f1160e259c2fc85f501de135c4b28629190e266460b8e7512be1d2c3984d9385d21fd460187b49af73f8c40143558d1220c4425883906aa263c6bd898a9b0315942a443dd80161fbc3f9803f00820f726bdc00b0fde1fd43f9803f008217e41b78d7b12ce30841d5899907ba20126bdc403066e032c1b7896707560d8a63fcc7f121d336639f873912be08e44b14cd785b20ae2656c00b19ad0f7639b87308343213c0058441011206841ee83bb065e0b8c41943dd801606842208089129a2dcc41989f105c615cc197806f0f6a069411c837e8343110441a800b08820f74258894d034237e441989590ae61ed4173837f03de1a2407b43dd88820efc1ee898a834311040d084b1077e262c5b983dd87ba20ca0d0c441034220d2632c19b02f52b861cc83391b262012417c57d1de10d264be87bd0f0200c44a589090dde1b4439c87b1198621040df882f100a3e5c4cc899f00aa305c48e8d430dfe1bf43af8b550fb207dc2ab84b705ee218403f8af71a4e24c446988590a622d441a48e56905f25f43de884108ca117c1cc8955131e259c1a5843118c90f764f883dd06962554232849712f90f76005882f0ae627c44be8781129a00c44a589090d1e2564037896305ce1b4439c87bd06ee0e444028f971332305c48e8da70dfe2d543af8cc31082319402a855703ee0bdc25b81bf12aa218469383dd12623f924f8c00b129a1eac6c78cad131e306c22f800b0f4611ec3dd8cd9129a2c1c22487a90f5600fc02086e50e6a1cbc3f687fd003a2fa44f889511b761d2c34b823f0cae2b841be4cd980161fcc3f7834b12aa11944208cd78f7627ea667c37906fa0f0c11f4cad929a27a2653c6e519071ff439a49e9801627a2632c00b011237346414b6383fa0932589c6a108c6211a4f8c00b131e021c044894d0f7a25f4583847708be2fb45f4816f12a1209e20d8826820b0414350860a93d3213c70e49dd8442086c58949d98b5a179c11189d509b60d941b487e5067e3eac37f885d05a621e24eac21d067a0d924e8c1070265273661585e693931b943e58fea93871a6467349bb8afe168a4c2c7a1083a208a48cc417044a0da246ec13704ca121a444c42301aa0da2394c84f199118de2da86368c8b118c58d46378d32182a30dc5ad0c19185632a859b0eed14560d881b3108512ee241833190462f1c486426783de129a0ffc65f104104ae0f386c4805f0bec017406583fe07d41b0402f85e2120a016c3450b66245a015cb8111b9007e7d9837c801f03f4123838c801b33c44a389848017002c006800f005e274400f834112aa12ec4c68331005600b41bd837d08060194133882280cb01944ec845f025600bc4e889af13662ff44358cad090627c419283c3139912ee198802b005a0b0621b837c803f01944ec845f003d099e3c287951f6a25f436f89e8803f04ac00f415b8c4e336a095c02f13a20cc41c88d7a803f00bc4e8806513b20cc4015800f001a002c016801f19e223dc48789a3195a18544f8401f801e00340058389003e243c5fe812b131600bc4e883310056003c006800b005a0dec0ad89c90782257c402873d123227a20adc06513b2003c006800b020e338c00e8ec1132104ae1c38247071203f401789d1066200ac007800d001600b41bd83c512ca041c5b140298cc6209200fc01f111227c200fc7ff07120e1c12380fd005e274403289d90662270c4dd802b0052003c006801f001600b41bd837d0806121424181d7035e04ac18c872904ce0534405896507ae2664083812304b20a3c5c788fb122a007476089dd18ca263421b864513aa14542d585c70bca179c4a8891707c60f8410084bb0c6218dc160815a8a2b3b044ee800f001a002c28a89510b5e329a28ac6a50c3614543624c659cda27862d786630bc9222601789d100ca2764198802b001e0034005802d0c2b0dec1be83c3080639044af4499882e0d8418dc2c90905049e0698888812724fc6934067916e08a2017c06513b2002c006800f00ce263420d8127139200bc19c8393138626ec015802908be024c1c480fd029a075c242890f11ca0d8c4208bf7200e02a408640938836270c4dd801f11de33c45e38c21121e2bfc63e836119121214421884117ee0b442b0818d05ea06cc58d406780ce1a5c4f0406780ca276422f81271392002c007800d005e007419c839306ae00ac01480671096262c6328805132e))))) (q (q (q (ReplayFast.packedGroup 6 0x296c436866b0cda160c2d68a2f0c4e201c4cf89971342268c6a18b0f12c2303c435810719b6183476a82a5103e2ecc20e88dd08b62dfc1c648dd812a27dc4e08c8d1efe0d0c43e88c11632161457b838d03b223741264bb3820e3b544fb8095020a2ecc165902b1a4e218443d8873126e22bc2d181df0fc204dc39f8046a0571f0c6d84bb393ee02544e0805b163224dc57b85a30f862f943ee42a5900e265c4b081070c1a336c58789a31a12296c04a89c111d62ecc51f82a51dde2cd43ce85849767201c4d1886b012a27045d982cd163227dc04a845f05ea1212152c34114760ce451b8343020e3b546848a5b13ee02544e087950f0a1e740828a4f10fa2c645d288d315ee28cc1528300a01310743ce88ea9f770b2c3f04ed38f3a208c16587d899e716247694b7992c22de259cc5cf16713296119837c90db32942c18a2f0c4e21b439b88030e8e295a436c5830b5a28bc31380a5013e32f452b836b2012149c29284d709f221b2652c5830b5a28bc3138d0914b635844cc8b8f178e178c41084d70f021e54527870d0e86293a2c1ca470b0633ca61acc3513c1160e5178583149e0e946524f439a12296c6a38083010202146b58e211a2b1e547f64ca58c56291c6848a5b13ee025404180811382021465286970d4a388433185af100e2e6c4cc8b8f0bc620fc26d8f42994b351c05280a10d89160e51785d31a2a32943158d47148e342452d89f7014a028404a80830102270404286c50d2e1a9471086630b5e201c5cd899901ae2e3c5e389150bc600a44108e430c7a20fc421855105a606dc2c18fba9a2b100c517862b1a8e291c6848a5b014a02840418081010a34544038999178e00a4814ce210d4a1b12805d00b1331409e2058822a04b1fd42e5902381ee0df2652ca2f07220ec41dc8a37146608e4652501b8afa16243eb4d09814a028468485db1652406a810c45f1669407e2a386549ad702940508d6b0d89407639f8cd49ad71a946b5501b909e330280cc7831891405e1bd80b7172d40561668482a0270ce41b14d778f021f4c41c8403090535ae0518a46968f200c5a387009ac3358436e8d768eb71d6c6a386251ad540463c586fea01f199c4104dd798422f1c2118dd706d131e63ca8c78a0172f1c7f6c663104135868048d609dc3132c27b4d619ac220fa736c697198535260bb865a9a77245c4778b348183030c06087f6814721a43128a430bb635245278d770e72028a423c46b0f86211a180c46b0f860c7412583009a17170c770492589ae1c32399c7eb0e6521a64fb80a5013e27046858a4f1aee402469d87370e963fb45198999132e305c4b088690c1e182c41f84f90fc616e42db87c10a3e13ec26b89250e02086c42c48699a1634ec39b8fed132e25844cc8c21171e305c3a58a330142027c07e8e6d07220ee44344e6d81fa1d2c51987371aee402452789f7014a028404f8095010602044e08085020e28bc0a680cb0216042480584d71cda147c27c86090b5a20fc52187c30f8203c457b8efb13aa2162805c0cb01060204042900b0bce290c0788efb201b088c7fb500b93ee02544e087e30b6e20fc38087c30f82086c57c4d3b9a1635dc8048a4f0c02029404f80610a4a149c27c84c509ee34ec4038999132e30844b086090c1e1f9c07e884320163824517500b8142027c0418081010a05340a980cb01e23bec1b2822308be28cc1e38a3ea01302940508b289a77028404f808107220e945178d3382a6055405b811e9a170294050809f0e8634cc2928527148613e426b85ad1a1625144588b8f1342179c40380cb07220e9469d4d0b8b5a0294050809f0c12183434b80fd0d8a197c2f18b8f1332342c4034d15874a28ba051c601010a020405080a50d8a1ac431686971fda26645e38c170c4a18a45218a2f0b8234540518a371fd703c42fc40a3947e021404080a1014a1b1435885c11332308460b80a3013e0eac7f58a5b1cde17d406580e509ae13944a68ff7042e088c519874b200309441474ff78e021f941b24d158c5228bc3128a430146028404a8083010227040428d15109e3bec52d87951e92210c411882108aa100c21184a71dda0f1c8018a329fdb1804050809f0102201440183910c4a18a45218a2f02aa054c072811e9fd726645e38a3f014a028463e865f1fcf2e7436245998f4a13ac3bb859909a93f962228b069f9f10dc7e4c34b07f13f1e3c1875e9f8721ac2414f1788ae0d044da8f1707c13efe15b877c9f4f0dec1bb81a31f4d3ed61a583771f6710cc21a806e9f5f0d34371837b06ee1c3c38881a30ae23e9e174806e9f471ce44014b1d8dda1dac1738b1d19d52f961798be4882b2084412879b082a32327d0c3c3078a012a7a9c42f02de06a22dec573034e01ba2ddc5bb0b793d1e1a58fa49e87245431e8e431086160c0db80ab03060bfc43d8d2715ee22a442e8ec502be0d1c48b4e198c8618f40db81871c313be6583844910693bc6129872c85eb21045fb851505ea2bda761c027004a1c0a760caeb168e327a620c46516060e1c3dd8c409d5b03ac079817a9d5717047d78c748233030c08c4ea7945e004c00a801112c93a7619c8393070d3a4e05e80f89d0b0dec05e8b969d070c8c58d4e6d896a3d4a005c00b1f41395e0058fa29c5b002c7534e1d80163b0a4acc00b12b1383e0058fa69bf3) (q (ReplayFast.packedGroup 6 0x1745a6404b80ba012a59ec05d167901be02e806e963f017458f4b0780ba2c1a591c05d164542161698ff498cb0ffc1fc81cb18c93f8e2d68fe31fc1420e5f48ad2a10301744a08011002a004c020872ea0ff0174340867d00dd41f63128802a0231b44808507b85ca090a83cc05d1cae20cc83bc2e706f9334602e801519a141d602e8d8f0f6d41ce3f890718ae215cc2fe506f80ba08e47c887110ae23e9a836c7eb0fda4162796c39f1e5a20127d9c05d1f65384e17482e706fd024e5818a4b1a4a162423283411c26401c0494a2781da0ef4513506b8e8e1472834c05d160e1de2775c05d002a3baa833c0b7022d37f60e98dfca0cb1fbc3f9873118d6418e1898256a0c30174343868b00dd332e39c8ccaa0bf1df43bb830f0571417602e8013002200544aa505b8eee1dec376830d05713be602e8ef91061416602e84f315ca1c343888a170ae60b9c0374c3f8ff230fa82bc591099a152282ac01b0a860aea829c05d0a7e01bc33d81690cad41463fc87490e592dae3a58b6aa09f0d4c1a88966a0530724814504d8e861cb2825c2af0ef141262818618917722ec4595047883a0c8c2415045991a21e46be88b70e46374a796c9a310d6265c587899911f62f1c205834117b6409c7ba8e1307c60f842b081870f0a323401781fd1e594016320863d0372401208ac115010d410e0e780c8a083245c75c493b88ca0d0449d503f88ca0d041c7503d821e021a81dccc5150d40e61288290a06f11944244dc18da2370281ac341150d40ce2b3854a995f0e4c6574fb19f622082818caa1044629d2817c65d0caa066c0bc502d8f2a2a82814c0bf02f1387602e80111c394096089861ca043068c2294b3196622cd280cc05d00260054008898c9fcf148c292856b09ed3f7e3c08777143d3f6e02482949f8f0c4c4a0c05d128131061a08c40800309640004f898f063e2229ac6eb0a693efe2df90249a530e748104cab8f1e34a2268c7eb09a11cce02e819700dd1cbe399872e9237027448d49dd804a277203bc35700ed16660128caa8a6b14d42cc4d678726359a7c2c3af1fb5028e26580a29eb31b447e34f4d8e763e126f6c59b1bd913463f884d0905f02744174dff8dd237fa7a1c6ed1f7d1d6625b8f4c858f0b1c3ac4ebb86163aea66bc20919ad3c1e05f8f069dfb1b9477e4f2380ba004c0088015131d315e62b8da780ba004400a801313f530b602e8c2c9283004c6d348a191422502741c4311069395610b84d70e2935ae39b870c972f005c1198b969a03106c1c98d009ad30d443fb4d61840e1cc26a5c9a507f1351e269854881eb005c07a4d09803205e267cc3991df533a62088a06998303641cb8362996f102c7e84ca9872e2caa628c69717e12efe07883c106f52ece2088822975b117c74e4a5b859e0b2c1354a57848e2eb2527c0cb181e04e2464c7411191291e104823e920b10dc41c4429920a10a2521c2b70ef128fe084838a947703c41be4a3792de3142519c457196d283e1e080f11b5d27de60b8c211eb1270619c838a8eb7040c09b45db8daa07d437f42738e721b4480c40a5867209ca050c01901e9027e3a3872a810b118c42140838f161b4465186ff0806085c1bb4081840e08fa030c3b51db5017e3cc8c8c80bb029405080830bb61b1434b805d14ae2144660405d80ba290c04180a1014a1b1404280811ad61ac42df8ae51a121a5c04f805f00c21ee42838ca9107e1524674436b831a1212152c41b2025055633486671631028e2768a0e810701746b48a4280bb017405280a10106020404285ad0b5e291c6a39028812b06ec305405d8eb601741b58a3f054a342452d80a50142027c0418081010a176c4288a570146351c3628d6b0d2e388433188690bca032c0aa83c7012a1cfc5194869971e35c44cc89af107e2efc401475b80ba0dac51f8d0914b60a9405280a10106020404285db10a2295c051875b148e1b146b586971c42352c33185af012a21a46b889af107e3d0c3dd8f21149d02564fb8095010602044e0808507220ef44028efb1332265c19c8bc7122a2c3c80388250bee18f441f884708463952434c0a50142027c0aa81530196185c67c85e880bb0dac51f8d0914b60a942e980a50142020c04080850cd628dc41089af135235c45fe88ff10d2176c4288a5701461d6c52386c51ad61a5c7108d4b108616bc79188051a4a11540ab839114762c1402e48699a12296c33580a50142020c040808510d2291c6a386c50d2e1a9471085af0c7a15442f1486986d628fc43485db10a2295a51bcd090f36296a517c5ad1a71253620f88dd8cda20921b5c36b14ae029405080a31a8e3f9a1b5c0a106d602947f3405d8142027c02e815502a602dc07d489b873e0e32436c31f1d05037606e81dd03663ba2407c63d104214a43c087768b0711545d442a58bb6160c2d68a2f0c4e342452d85d31ac2020c040805d010a21b433686630cd638841528a5710a228fc23b8b7f146e226c201840b14760d2c1fd83f902ee03dc1be83790412203c4a685cd0fed226e22f839d020e35844fb80951382226c5e388230f021e543ce8a4f16321d347c88a33064a120c487890b19e2251c5bc838d020a3f7a44dc45f073a041c44d88ef121a25141c6848319b6183476a802f064623725bfc39d01b2106c19c8b3120410a9651783a51a12) (ReplayFast.packedGroup 6 0x96c12688bb04510b3620d890f135e32242428aff18fa0b3417a818d1e153cb63f8877f134e3aea614c48318520d82698c7fb1a6139e621c8dd8984b0e941cf8a62838f1b340e386c294b71cfc7cb4899845a1c422f7c4650b7e17040498ac90b8a170c00e87ed0b561fc42f78aab14b62b2c2058c2506821e0456188430d3a21043dd8bf7148a28544ef8a4b0f7a2bdc5638e79158a208c44c89af07c6224c0ae8ec49cf31e943a08e330e5a415c107877e984b16fc2e08ac30fe2296c56585ef1556102c1a0884117ee1eec5228a1513be1ef444c8ac71e020f8252dca5b0b7e024c56487ed1096205a5a8c22b06ed296e2df80931592296c546884b078a36a252dc5bf01262b2442585bf01262b2403b83cd1b5117be2df809315921fb442885ef184a0f24473c077151917be3f68851102d0af61198712812716fc0498acb14b62a742e08ac3148a28544ef82bd02aa17bc402415593322f1c525815511ce2ba63e08e8891cf11a47ba88e71afa10520aaca4b13322f1c7ba884317ee1a746be8af702aa105244cc8d71366292c4218f75104a1a743338669163517be1c885bf0b8a170c00e87f507320e941d18a8d14ce29ec0788ae88bdb115c79642bd8b7e17142e1801d0e721cfc5628a7b045a2d4207fc2b30025024e2df87f51cf203fc555809308820df42f78ffe812716fc54683990b7e296c54e82bd158a17142e1801d151a1ce40f98a45142a20140008997161e024a07fce790b7e0af4562873914b62a742e285c3003a1fd43f880ff151a0cec1d584052142226207fc5bf14b62a7422c8e79057a2b1439c85c1158617142e1801d03e6291450a89df0b5617b44028999132e268c587886b19ce292c5fb869d1afa2bdc455834101260e2448b83251d8a121c0c580ff03b917b62df87f50bd939e62df82bd158a1ce452d8a9d042e3e0c5468e7915560eac5da8c909cf31a242df8f83057a296c54e90a91ffe2a3410b8ac50e72100c73c50a98b7e3e0c853c39915193e0e2df85c50b8600741178d8f1f062aac852c84f16e5428e6928a9c9f0716fc2e285c3003a08ac53d822f1b1e085c15e8ac514b62a742e08ac3148a28544ef83b5064a1ce422c880519ce26644cf89a30d3a1a6c60b8d4310d6292c4208483031635f46bb8407191a1f842ab87029c071fd4117844706f917b61c883b706f603c453342bd8b7e296c54e85c50b86007415e8233151a08b403b42bd9c0617b43d185bf1c0617b43d7909f151a296c54e85c50b8600743fa87ed0fe20af410a8251000229ea15ec20f1f060af22f6c7f1107217b43894f839c024132701c5bf14b62a7484f8a8d067617142e1801d0fea1fc42018e03088a2aac1d58b51214622641d5825114f63e0c5fd89f4a147116454e4899842a0a5c22c88989c0716fc84f8a8d14b62a742e285c3003a1fd43f889591c061c3c16d8443042a2aac39b90a18756091c22c8805132e2c3c74e509fa13e111c2248e02a13f1fd41be909d0bde256441c509d8fea03cc1be5099885e10b403750978e86315a849c839212310ec21c806e96a31fc484e4a5b8b7e2d445629091133e350c4cc891d178e17142e1801d0b822b0c3f88a5b158e330c3de884121260a5c10482ab21322b2c84b909d8e6e302a84ccd230f0a18bc3b15097a0c216fc2e08ac319861a6c34e87bd148a28544ef8e0302fe10ec41c88350f02213c3ec876315562f94191852b8a562c6a701c7f100de2564701509388aa16fc3fa83f90802100c0cc89ab159626547a3c45f1555296e2df85c115862d445629091133e2f644cc8bc71e8e17142e1801d148a28544ef87f50fda1fc415b909708aa21045fb88430f761f0c34e8b570ef235f43c08e0f0f461e940bf8acb20ae208c41087350cce091c1289093191a296c53d5097803a0adc1fc8401080606640bd8e0f011e3d0c6c087130e1a085c119873715c22a325a8d091133e350c4cc891d178e0f642df85c50b8600740f985c11586291450a86ef212e1ce484c840316a22b1c84d87bb1082117c55584311b722b2a5a8c6d10f06330c3de87610d3a1a6c3ec82ef15ee23345a8509b8fe22d5c3bc8b2305d215a43dc50998b7e17042e285c3003a1fd43f687f107fe0fe40e5845502f6210403580690f761ef45638b570ef2415c3dc8dff13d211da67ec37719fa0df284bd0911332247484b85bf0b8a170c00e82b70f7a2b1a84bc5bf0b8a170c00e82b71b7a2b1a848cf470b7e42445758ac4a123424439b85bf0fe2170c7a385c5003a13cc388822d212b27d453d50938b7e1cdc2e285c3003a1fc4103825114f61cf46058ac4a12320147a3c5bf07323d1c546508f94f60ed45554f4787220e7c1d28aab14ce10ac7a3501585a6405218dc2cf063542361cd8343049232ea845c17b00de072c21c908985560fe2843c39106f638527f2c7f10fd62bf202ec05d1fc92c7602e8b1c8b7b01742de4fa180ba3e827d3c05d1f4d3ed602e8fb49f5f01747d749e980ba27a2005c05d0015395e02e8e569c5b0174716495980ba2562707c05d1c1d37e602e8df898cf0174633487180ba21c26efc05d1bbd309e02e8c269b5301746d44d9b80ba366a6c9c05d1b25004e02e801280230174008401580ba00526c7c05d1b1d362e02e8d8a99d70174675499580ba26525b2c05d16c91a1602e8684969b))) (q (q (ReplayFast.packedGroup 6 0x11e28b7c20d22db1d0c5c4516b839e38728b4ca0311cd459e5ed8aa8a2cb1fdc688834f010d458e33d806ea2c32b042d68acaa2bf1fbc1a6834f1b2145766918a92a2b706940d3837ca2b30e248abca9d020e2982592cf0b164923b63a188ec8923124424986caa2ab2a6c03b8a8aa2a718ac3128a66986730cc66951518b36005244fc2ad00261bb444f514f8822102c544514d95422f6c557513d9e160de2476c20d0cea23b2897c6cf0e69447e04781cb1336197288bcad718f22b7a517cabb145e2b5a4b8c97112de2e4c4cf8803157e334c56448ed88aa2ebc1068b890b9a113c00c88ed0cb93aae3658491102d3a865608acb15be280e2d686251a7123b60cd81cb02f11c16787843908760fa403785650ef908363a1820c88f33ecc1be420d98a21c14106847911760abc2c18ea08e0b083423c8455089e2ea43bb877b0fe20fd432d420d940613cc628847914061c14890820d08aa1cdc80f85110a321d44278874d223e23b44c8803d12be262c310801d222e189478791110806395c4c78eab17f63902476c5cf11da004288fc1cb010e173c32b511788aa26444c6895512be262c00e86251006268c43586c50d86075c24a898f08160ed4242505b8b8244f432b4a03841a11e4501912f0b8217e488d8c5118e937b61d28a6a9407113c88f9117140644dc32a8ded0b363b84036905a9407113c50180150cb613dc3f8806d20bd445e18a8e1120b5352621c843b09e201ba23cc20d08f21c2488b8d4908aa2ebc59c91450fda173402088410f7643828a2cb39227e19526a4c091061a0c1c898899b00ca196c04483eb02de13ac8a240658b9e3522017c065005d43365528adb15be433454a51058b5a4412869c33b21a5445e2398455175e445a8a5c7cd1b4d445e28c91169ff7124c7fd51499e160df28a3ce1710094516175806ea2872a9c03b8a9691cf239c54e51058f0a2b1a772cee5138d25ae8878a9d12d62982880c33b080a0f8a23cd1050b8211e410690eb02ee440489fc99b098e022a23cd105225e44fc23c5031a0622a1a8a0c7bd1b1144fe62891050b820244046899b0cb244f688d85f8a26b2a8c5508ec1154944361e08378a20b44d4886820d0e8e113c88f845509ae1cdc5d78b390caa17342e391371322262c4be89632172327c3129104a277330c4be513995c60e4c55951378b9a173c045510da26a44340e58478940700540088a0309ed44d61069134a23702e488d5135a262113c88048d791ae1fa2898c5cd0b9e0222788cad91e222b72895ca1f10453cd6560907d159508361068f35225e004c8959130a2672abc20d8a90a263083479a85c113364402897c1d3039631d2896c325155d449e50f912715b144ae37691209e6b1d0c79a512986a20c44885c2b104293cd679a820d089e1444628910aa24f1e0c56e511d984a2012885c6590caa05d43f68013062a37fa87bca7b00c22aaa79ac01b002e43dc3f8870509ee113c0358f350ca943de106851922161c2488e899b224243dc00951259c2a202a890c315061a1de288ec455223a2ebc890512395062a940008a94a24319640b48013185a0c3410a87f50ca9442e00d84f7089e447c035801702f2442a88ed11d223f074c0e58658a23b005c0098c2d02f20c3432d87f50429446e0cb8178a233446456c4c158676305288ccc9f15b9445e36184950d8927364e68802a22b05440a9819d01f508361069113811e024423c511196ca20e2887ca9d0b5a2a6a886c44f221711545d78658a20f0ef47d24eab9c2e202a38fc6e916a508363a387430e3e3aac88386510b161b0c3628495041944263688f84a20f1c7c2e09100a20b25bc4cf8803092e2b6a38fcc51003613dc2b5871f0d861b1424a8852a2072b741398ad8a203314432a471d8e3a1fda87fccc315b943f64f28a78901b2b245628c9f158d1c7e38f853721251c7e32c83eb10710cce38f8214841b14dc1a8801b002e43ec32b83f507d605bc41c8853101a1d343a987f7041a0cca87dc5c109ee1d348498852a1f310ec03750f78d5207143624cad995a1ef477e50f58ffa187a879c5591dd943c60e781c9080143be1888476a1db072405f811ea03f173480f4b2584720eec1bf4995909e2c944ca4c498f2a3122160c34b058143ae2e08eab21d3266c32d4dcf80de3c2c6e750e7845640e2872c56f1e15438e3f9837aa1871b7412890c2a1c31b7439587350e8a095a86fc0931fd5437611a837ea1b703c477a50d98dba1d143964e41876a3902856c5072159435e1888256a12f1b7484b50d58dba1d0c82c4d4593ca1e0c6a250d388222ecc868c67307c5433e41a844512b1433620889aaa1971acc2fa50c98a160102863c41b090943167e38730a1871d143984a4f949e2682860c59b03a60c5400950bf8f961f2470e50bd916e21e27e1cfc3136542ee0cf81f0a17300540088013003942de8408da70e2e1fc431150b5834a03da859c06f09ea17d2858c6e90dce00f2857c2df065d42b63a5872ea15741842fc50a99a861f82281c5030c41414e35490528f8b1f1c3e24bcd8c4a16b45e6907c9b9f03b41bc46219b9e1882850c39f155d3ffe3158c869f07198c32043338122023c037817b0a8a0ccc3d882ea9e1710fc21e806e85eb0bd432b48bb8b8231d417ac65502de14fc037402f883600bc24183610932) (ReplayFast.packedGroup 6 0x21d63ca8e7713310cd62e787f50fda16ac3f88bdd066a34b443a8a8315ae2a5456d8339106d21d6893887515b22a1454b910915b921d62bb85c70b821fd439b862d0d4e28bc36286c306661eec42983f903de0a5c8c78e07224a3e5c4cc899f134202745c78bc7123a350c607887497bb0224045808722952d2e60d8ab490eb3b9443a8abd15262b1c5ee8a6c90eb1ef44d58d230f0a064c3ec87610ec60b2c36b887486672d2c3fa87f10cb216741f7833296971fd43f8871b0b3608541f7865892cb106c4d543d18b82171c2e785ab09ae1cdc5a583d11316264400e80cb0c4a27321e8c7510a36171c2e785ab0602135c39b8b4b131626444b3803d003a18944e680d912ca05340f783d122292d2e27887f50552083484486a70d52193c5a58012a11314643fa82a9041a1b1436190fb094207b48444ddb856e1002180c2a9041a0d2c180913f0ade17cc83f8fb31bb611e28b6c34b0856441a844d08900dd44fe10682a9060217042fc80eb01e60d2c2778fb300de0fe415782ab131f25f47369144860345b43a38300866b1ba4047808d02ea46cc3e68401041e1cd2180c74309ee01b403582a9120a083489f806506964734180833508560fe44c780890575263e1a5842b07f201941049022866b1d2c26b833510a6460435391b112be25f44b18f89131d46c61a586e900260954158831708021c6432787f686030aa4106913f239a46fc3a584f70a9e019448284d70e6e09f43728f43139242e43bb877d131626444af80311212252c4c685ad0c4a1eec14b88031f2a267c4cb89a31a862de41808d97236147360ba86a90cb1442e88580129a5b1fb44b58d2d2295408e1a5842b1e12408a89fc34b0aca113c7d9870907f2343423c81770e660abc155913e85531d1c154518d8b824634875899b2237023c88d51cb86fa0ddc1e280f6818b1fd432d8f1f018947265818aa4a38f2a6c5018a9ca2d345a48aa51c5904a453c5438c7d1531470e8a79151150d470641288210f0a362282ec08720b946fe2e386a50ca946f603b8cc5151146ee0838d5ca3731e143ec51b7954601dc54951b5817e00f25dbc5c7176d46ce3f68f1e85531d0c15451b19e9e2c6a8d7c0ef0bf118562a2861486530ca417551ad81fe08528d5c399089546a62a286a70ca9469e1f081b702c1463e8a98ac9157e189c5375153a2a62adc3148a64a30f0f941f182f70541454620d8a98a0bb3344009905d20323c8c484894b0bd92dde5bb89ce9a5b1fd4700913091db03644e642a991da454415485c10b9e13dc28c844f00d6462c696512da17a089a7cac9cd032234e273dd12d14fd34b615485c109ee01b4035844f0b9e1fc447691511a5a1ddc3be918f20bd34b647682a90b82113c8a885cf09ee01ac0bc865918771a5c8d2496b9b4e37fc4fd42a991da45447ca82a8889730ec40242a991da45444b588390896416c585918d0a7e395c35384030e960aa4008801320ba3bec6688eeb1cf6258a4b5c44b11da454439b84f7089e01ac28d86550cb6463481486970d4a20c44f486b9029a25ac5528ac9157e2acc53785ad068234b24b5c96b132e44724b5c9611a4a25aa8bfc0b70079112e476915122fe1a9c4cd865b231a461c22551a5908611946618aa2889713dc035806d0a361d2c06281792052005c4188839109e1ae4225814d1b830f5c4de48ed9b8223b43f885c10b9e2e2427b8519089e01ac03687770efa417c8c7918b8d52462a8d1c3bb06f5463e0bc80ff0b361962476c8ed231e3e5635486570a323e528cdc777061e1df28c7cdc123461a9c476919b09de0aa47eb905c85531b943e591930ef20aa48c785f8a34723b432a905b089d46865818aa0849f093c10a519f87320d8a8cec7951765466e372827d171213dc227806d0efa3c7c07f905e9b8337042e08b8909ee1464227851100d6173c3f687f123161a5c35486a72296421c8984dc18e96370288fc23506ed37066e088ed223e43ac8c285f8a10f313c6ff4dc38b2a266a6e0c4d70e6e2e2427b844f00d601b432a865b231a3c7c34b8dc3018a005c11f8df7210e37028ccc45f1531465e20883e4a32b187c05b8d90a3271bb407f8778a3231aa463a518f80de0ae40748088a31b19548c2865aa06b0ce481a518b8cb23e540bc5189877a054a8c3d0eb1cde46160e6911a9b83210c40291831332305c6e0518388ca2a9a6e0c4651b81460628c86c29b832a846e08aa2a2ff195488f844e9e7b3cf4550517d954e116455a517b95461164558516f84462a5a8a8c67f1711447e32a905b011e266a79ec457155d31461df8378841b1d1c1064a2f8d4e1672476c56f0cea13da106d16f09ce08321f5c30d060e0baa106c8ed22de0fac272820c87d7132c26385cd0efa448457883f50cba074c8a8420d841a19e41f5497192e228bc55d8abf193e2af2517c971101a28bc5018f3d15b50fae476916f0b9a447c106856f0a32132c26284c70cbe135c628867b00de1cdc2e6865d07e60fac1fa874b22f245ec23780150b3a1c643fb517ba22e115423b830705d6085c8bd511795ae2b6c3689116a2f7449c4208e9b0e0625bc4b8899f136243dc4108625158145e63fe8618a2ef0e645485175855e1df28b7c20d0cea45ba88fc1d3223d45ce3fe87f706a60d446c84e979d2e2b128b8cacb152e029453844798696)) (q (ReplayFast.packedGroup 6 0x2a52868c3410816409c22b90d0a4db1ebc1188712a4d729d466a8a98a4d32aa45448b2b14c5499e5638b3514d949961cf8ab0a4b70a5c92d4b618906121417781ad16c1498e29f8776a413157490452619c1e1dac33d81690cb1497e3b98214a4bb08dc73f525b82ae0f9a92cca391fe9495e2a289a68bdb279c5268aa10bda2aba8a6c1c5039e054a6bacd752299495600880130f2a258a929c3bb04560dfa89ec3bb2279494621e911ea49f0eec1bc524d865a129a925c5670cb914de29b86549e03102c5e388fb204e0f843c08f00a4930ebc4e25247958218945655245802600544b144af878e12ba921d14f1045185637585470c294906587838ca47f1fbc1bc49ad8b9a26b291ec111007948ee0d781dc9b373a0c6cd5239925a20ba91bcb0b176e3c6c8755235950e0ec4530488397ee220a919cb0318362a62918cb071071457e1e080ed03d636ba872d0db21ca13948af50e5a1b63fac8729106a45f2aec3158a6a9f77168c7dd522d8732325a915c2b7042948a63f78cf522bd489e33b85a90d8548961a883fe861b0c341fd522386762242153c2a707f148864ba89689cc7305c6108e63122d487e00b80f6a43b0d744e64eafa1323aba90dc35d0bcd2bce6558af31e914866219823506960dda8b3ca9308222a8a7eec3c71fb9410e8b38a9a9d430d4c75090430021485e3f8864722e9364e37683511b2548561a98ea0a42726bc166864588c2191245dd07f117548460228270a41f0d2c7d98eaea41b026404d84869dd7004477550f99d5e39e487c520b9cae20e2757c3fb07f205bc90342fb9d5e210417982fb04d526b637589aca413158437e5207855e01ba902c7810dfd0dae4d1886b13322f1c20f836b1049480e2af882091bb108c46e4bb78b822eda523c2d9148d19164a68644a40319b47d58824a3ff13743cf86fca3fb16047fe4083982e2f1c04151fb838206540f851f988be29da8fbc223202147d61da83b714b947ce8f9823b0d0a3c3a8f9c2e50f461b7c1198e570a7e417a8f8c66d0cd632328f7c0ed06fd2cfe6108bc717662d7c3c08b3ea3db0e6454551eb88220cec1f051e98b8219d47f551e7874629d28f2c6972211478e21682dd07f1478683f8c74a3ab33c474e51c788721a128dfc90504761a128c4cfb307f545a615791639c760bd288bc4ff09a93a860bb8b391f3238ea1e8c42d1bde0f42250c6c309421b12154c9a5055208f26e7c3bd1b9d33460088cd0851744841454e3b8cee458a5dbc6750be925c611d84788a3734341ff830d05751446172845285530b941fe420d8dc21b8c01e401d8e8e00720bcc5cd002a05d432e401d803a19e471d801d0ade197c10687430a223a8415480190b9a131c265865d033640a40bc806f03822edc28d8af1162a1eec38c82db05ae139428884d70e6e14643658853094e0e448e391c88a3714442e684c70cba066c814801902f22edc0e0865f09ca135c39b85190a361d2c365911712e2214c8b49189231d3a868df8743003a15bc2888e3b0cbe135c39b844f1dc213dc2e691791d4219ec0379175222e47548938821135e25b45fe880d1b3241f455d51c7a38e20144cb8b0f18812ede3fe8bb6a3bf2acc20d8a94a3ab475456351dd9f660d2c8e551db8ff618628ecca9318fa2ac28ebc4ad095207bc1ea51d595b6280c55e510b88f20d2c16c910aa3a7010401e8620a39f0b6c3be51b1a1320ff271dc747003a19e48df91cf0d2e007432f84d70e6e1a948d88e3b222e280c6618ac6a363139c8d851d19796200a8e7d1b118a62bc28dfc4e5236300742b786750e8613da8c0c59b0f9945be35386a9002944fe1a587f6a27744ec6cc8a92a277366473a8a808e131fbc1fc401d803a1c2426385cd0ca9326664c8a648e13007426387090996185461d512588be2a2288aca8b044629e273bc10713811c2600e84c7099618542e6865b02de3c7c27187090d4e0054106806f054e1d2c73b834b22173ecc1fc4e778036090473b47098e1213ac0378e778d2e442473b8329885a0ca2884ccc31ba10ca61538328a1f7117c559508990ce2aba73bc6a70029376e1cf83a314ed37464338ab08c2b173478f861523360052696c3f70ef900763a3801c99ef0d446e8487586a2376a38ec45f15610076154820d0e3a09f44e4801d06a20adc009830182ea100200ec71d0dca0074154820d060221d434b8d2d0dca1fbc38c88391cf21ddc21d856500dd21d600e82a905ea10e441c43018e961c743a182a90dca0074180820d09ae1cdc43a86971cee1fbc38c8cf70ef215942278651055e01bc2fc81a307f539de34b8d2d931e259e1a987f690eb2ce44c5896712be258c4c683af10ea27d24c7ccad107d1c7600e82a9041a34b48758177131e1ba41a890eb02de13bc03782ab07f20b9438e83d09a5b1d0c00e82a9060213dc227806d0e96019478f8655048a1a5c89d86a7145f0d44374910b04aa004a1e8c2ab04290cd63f7835117b900763a3801c866745bc542401d8b820f4427b806d0a22113c28c85cf05520c0439b874b048a007441c8403239a0ccc13e8f4313923bac4c5896712c6088c5704333a39a173c3f687f117ba34b43538332803b0f442e084f700da0c043a582450a9e144422785190b9e171c154820d09ae1cdc19a8f43131626444b38963131a00744af86251006) (ReplayFast.packedGroup 6 0x1b7437486e70fe219244898089010e1f343a390808c93022c59c8b890a1105261188148866b2b140528a6a850f21445f54179845e1cca0a4c74712ce0cd41a8801b002e05e41438091011e33243fc8b5d04a2081c1078477080237bc324814917ba4b6c38741498ff214142d388191fce1b140a4804a92cf4be419a45098b4e4bfa19ac179226e0a1c66487f90a121d043d8801d15f60cd43fb450982f244dc04887f916ba4b9432e817701161424395858f04ae1fe4180451199322ada180c52504fe2062143d3050a8a1f2492b91371c7619520bcc1790463214466f41798e8e259c1a881790ff208c41438a2f011a05d43e683ff041e1cb2143c351040e0824396930307f108c63fc896702f24bcc40c8017199208c41438fb3086a0dc47d086770b5228bc845899b0a4d0a1e20187f906a20a1c95c8a2f011a1f34180872d08aa091c42087bd13390a1e1a8825120a21f341848e0126060a1c96b42318036005c6648bdd25b61c3c38682310a22143c71d819f0d89259e3a381790ff230b497989130a020102323cab508be4b820bcc74702f248544b385830c8d36e65e38db88c8f0adc1a887f9242a2cf40ba83ff038a2d5c395872d2136191c1038c6325db143c3625215a38e4bba4b3d2f902f31d1c66487f9185a0bd48b18179167a485497693010f4e151c00a87cb13f105e63fc8c2d02f2259c043491382ee244c59c427b80d609ea982c5450f922d5a925c2ab07fd244e9258912985b17342e79300967b47746168b3d0e593a861868ea0a6070c543e65301807e010439852ff8a0a41aa57dc50915f54bf61a58b52a5f7213474152f986a21c7a01ec015002600f297bc71d108126765498ab10e3a2a04192899ca5eb0ce454852eda42a471c4e480150026010497652f38e621cac18987cca5e31fe43a482530e614bbe6c987cb00254bb6862896aa5d7140483252e98f7a2af2180c72d04aa083c1809080a3bb1cc47e3872a97bb1d0436e87f923ba08cc5ee49ad8a02139c4d652e78b9a006c80f9144a5cb16542c8872aa5c73abc17ac06d0cee0bd2970c49715b94b7e5d4877ea5bb2aac531815b8b5a056a96dd2af08a52ffe1a98bfea5b31fbc3f582b519d5090e1738242a5af0234048830f1f8e10041fc828f02de144296acb3114e14b4e36f82af1c1e1df2968d2cd0e1a15a40374cc186723302967c51509094b3638882e70e194b2e19c83932569471e0bc8175242a21d40434179811a023c0bc4cc9909619e466491c7212215b436152c980d601a43dc4b1b93d628845288b1aa58f279c50e8a4d16354b162b987b6807b010401e86229b232a5c19c8a97195229c26b4c6e31ad10c3618683fe841b187430c811109fe08346b48d9097a7364408b8bd29e4b0d4479252c381b204e2960c3891aba466295fc3cd171940ce32e90330cad132e29184cb1fcd4af61c9839b14e5325e1c98c96a57711dc1fc52b985ca0912229c2e908a54ade3a98812a56b30dc41252b3868a2172958cc1b155126fe2d689bea55f01ac95751dd8e1e1c442b891dd255f01a43db52ad8dbe0d2c119922aa5570d2c7d98fb506f208ec076806ea37f1b7c3d191bf25531c4c00e870ea54f3e6415d445b88b60c7c24352a590de3234022821f04e1471e41891c710654a0e3a9928282f3151c0bc52a38a8e1dfa950c843107e11543dd8d92a53f0ddc11d8dcea53b49c442151cd865a08dc7ed488f92f6223a8c5c1e50d8d42de2c4857d0fb9411606d85e4882b3dd420a47058f461c120bec01702f936a64258da896630ce4598433586a60cd27c1c7fd216d289e21f8a26963b0d4458e4ddf8e86377a636c5af1f05049e19f8126932b213c4ca8c6d16c92f8e761904493b32f8c4ec491b9d86246a7bdc09d1ef532be22f8cae9d4305dc750508ba39a462a6d1cec31b4526761c9899c82fb422c0be47239d861c8a92cc9d324b10cd63f983348a370d2c28d43d186a20f42619c625186542de70e90b6a1370adc84d507980da41e2513c069144d2c7615b8b1c9f270d2c7c9400186ae000292ac01524a949863549260a21701b4885518d8be64632624c7391891419600d906499d30cec67441278b66049a914c7f5245143962df90e4a32f0cec8cb52958b7e4122826c6dd2099437e30090dea0eb15cc83a4b6b8ffa2daa936c47b252947f6371926ca27315448fe505586ae44e2827c09120a93ff62a88ffc90e3213c43846138696413a08cc613023136062638d808b7b0ba42de4fdb878e3f6a94dc0990136122275ec7a31d79461e0559186a5332adc5548cb114c94a5e2b487b49bc3378455b481b877e206a7d7c2331f5d2cc606c839716614a1e22c9286a52b4a241ce8a5e91e723cc5ec826aa527466c66b877c9d7f085c75f5291879a3542947c3c5103132be1a08393195d38d64288e34a50f102c19d928699630d041ce8cb0a51b1e54921528b99e20b32944c393072e298a657c2cd19e232ba943c3a901b23d767ae82cca50b0d0448b88ef1a5103de05c819701ed4a0e1e6881896870cdc3f38b4306f14a065488783152549fe5488a731b422a2293ec19f0d8d489e4258cc9244e395a4cec99d1d391d3e3a78076a4f715cc3dc4b97869a2e5a93cd17f137949160089244a4ef081c01f4d039a0629ea93ac217202149ce00c8116a4e3119454d526f872a)))) (q (q (ReplayFast.packedGroup 6 0x141c3104e2d834e1a52265c6871ba90c4e3fe85071fce132c00d84c918d61cc46ab83131c59185e3fe861703a247729bfd0af094d3d062838ce51e82163c979537d8ff21b747199063a0c61cc29bdc2390e16012c29353798fce0ec41b153778fde1fac1dd906ea3131fbc8c45375812617e25e5cbcb1009473e2de81a70dd615bc26391cf00dd4dce2e184ed0bfa16f43895219877648629b8c005015631b472193238b0214ca7cfcf691f3d27ee421883f1b76374422a87bb06961b946c98d0f142627ea204c40926454dbe9b38842a6db0ffc1fc81cb00c536ce6d99347156d4dae3dd9232a33311948cc478b959a2b4c3c58acea6d3286c561536788be2ab26d9d3471b654d9655a866315514d369a68acaa6c714046354e8d86723a328a8cce922a2281a810cf9920420fea9b0c5a70d854bbe34492eea6bf20844128555030a42129aec90f19e236ec72d92c09d1b10147468884a6b70744833524b86a2492a88fd11f00dd017e3cb805ea6b320d43d58d8aa6af088c39d87951ed14d563558502a6a720cc41884391b154d4636c89169ebb106c7ae534f89de17fa9a6ca9d21a22aaa6d5c06f12b236aa9a5c7f30fea1352087c10f1b7d4d260f48daea68f16bc2d68ac2a57716a428f8b890d8915ae0f78dae821f0f1c024874b21ce4d140878e1d0a0a4aec292852301e2038c8bf858f09ce132c4a1811e821f1d2c1e3804921ce043c0e781e3010e36bc28080ed0a4a148c2b58f0b249a01ba9a2c25306560a4a9a1cb2509e22e4295dc3c7009236bc292852303d215ac953cf0b21ba01ba91cc019023d44661d8833f019a0d9287fcc17202208746558bc70da2294c651920906b6108c48b88790b763bb269ac6dd1a693ff6418856d0d9939be3a6906c9b371a3472b42f186960de47da80f305ce01ba015c1f505e20b24126802b064d324e3fc904c98eb106c22f8c7d059a324c4d94b598752117c9458d2892ef08443f787f50fe62d7439687cb0ed63c7c00943ef8dba2d3a0d8c5c1105a06c456e912725ae1ef41f78c1b156a355c56586750c5229c40f791e90d8a2d6454b43ef95ba1ef496b8ad92612449c514862d10060fbc1aa89990af2305c48e91190ec2330c4208ffd05ee48e20d8c5c1105a19fc63a86551b3606c21f7cfa312ee3d620d8c67f176e39bc4cd856509ca46340cb80b9011e024484892a707de4aea0d7c1b1035e0e22416c69721fe479434b884f105a46926cdc84f0cf2366a9a0c46d021648b299fcaab0c4a2aa299ece9b23414cee1ce8a6ea6730b8c17484aca66f08ec3874c339fb23e5c2af856118653c763a28f90830306b40c08f1ca4af167c49e51f18856408c16c83f892fb0054008801312f9472e53b83b914c51d5e3cd8756a05f3dec49e424b864a092c78e8486895f078c2574f75a2b6472a01ec01100790ae62a287eb0fda495c3bf902f002e0ae220acf7523e2105299ac20f04ad4cce36887391af54cb61cc932ca65321e4646885d2652042477743e582c20f924dec6e913790b6616c82baa66308e41e08376a65f0c8c3c487d8a65b0ce47f1461b807200d430d8a14a6571e2419087d8a65335f442a81091da94c9e10b80cb05814c966308a0b1505101e906886d1632101c2415323880e2c62908c32524214c863a086dd23b93c06780890ca63f2794557509b8e96426a98ec4f90e5d4c6e129931980920a3a98bce17100d4c5651a895714614c4e3ca8a84866b0cd454850778b7a41da73bcacb14e22a5c1d88e76a05f023c2a2902e87a70f4c1465311a0aa2b8c54a48998ea22262987c399074a297a986c7430dba4b32621c3c718852e565ca880496b3167c1cc8f968eb31d645ac8ffca6173b04548530995ba1b4456c43359e7a0cd2983c73915214c1654989ab152d39fe11d8e7e969b2564037883905ca1c3a1f7c3ef169a20e297fc3c120dd4bbe0058834a5c32b6454b8f85150940ce0b99032a5bb309440352d78e722b62965ca8519aa2ad21aac78306aa200a953c3510691485620d844aa267094c86c509b84a61cba845c34b08f210cc16c83fe904f0ce420d882698532ad45428ad9154e2a5c1928223080a0cec6144c3788364b2a413cc37104d3e2e60b8bc71f16197c52950818e7631e2778c40b1bcf379c4774c01871230048634cc9869e2d4a64cc7cb1de12bf63fc8afc86031fe45ae85050b4e0c02616ce9910812ffe96e8aa897d71e043869126933b1f2c3bf403f808200fc04493010e5e1b943e6409f878a2f82032c149013e1b9c37486e500ca05d40e9899c8e431b743f887f90a0e132c30f88190282012a032c747050e1d1c032464999e2325a032c7f90292027c4b386490d4e1b7437286e90dce1fcc409881910962fac3908041210205dc032830d1ce6152c2938fa104f52fae292851d0076113c032499d811a021c1a98afa813f1d1c3fc8bc3013d193e22f8ab48b2f165c2cd872a856314ec32d409f813e05243fc8beb0fea193c4ce82b1011a074c2008875041e1f347de42b18ff2004c15884010e8e2cf25f5d2f9133b1d1c4ce4bdd904220943ca913295f74a9c200499d813e05243fc86a923ba2cf457d899d0f960ad43bf8bff0a8e010257dc6a922de0044980499da3ca05224b3c6b51025244e185830f0e5919263598812813f1fe40a4859b0b2e027a0a4c1490dca) (q (ReplayFast.packedGroup 6 0xffc32582e71ff6307217fc49705773c8c4aa8efb0856005430980130022115415d87bb107e1a5c17f87ed0ffa0fe485c86bf12a245a43e642ff8342406462e8cd10076336415d87bb107e1a5c0088efb0026005422a846d08d63c8c4aa842b0c260f644cf8d4313322f1c01f8eeb0082252c484803112821f343728731160a0fe439b82af1e9e0bfc6a788e915ee04b44b1842516321e6c411496398ba334401d8cd913322f1c5c78015002600440bf817b1176171c4c89201217123a600a801300221a7c34d88e921710bfe0d0901918ba334401d8cd9133e350c15d87bb007e3bac4a08013002a004402089550f9a1b9439887371e9e0e8c1ec8999178e252c484896324aa34144118f97032615647fa42bb80223bec009801508aa3c8c4aa842b0c260f6462e8cd10076068480c8cd913322f1c60b8041129624244a0872f0e6e0bfc6d390e10d9e3bf4372896307f20aec6518a53057e064c9048ff485ff004c00a8011008225043978efb08aa3c8c4aa842b0c263174668803b19b2265c4b087eb0fda1ff458283f92172338417f8dcd02de00745db91f099c3005400886131df600fc01d82af19c238840bd863700d6041c6e78ea699c30abc8b1920f02de19443bb8e0f0ae2291c5db902292ab0054009801112aa1194268c0150022004c4aa8c5d19a200ec0d0901919b2265c5878999178e00fc775894b121200c44208bf710861eec34b8f8321721a64350895109a23bec1d183411b8a2cd46be8ea7082a47a44c844d1802a00440098955007e01da0d0c4d11e4606844f4897c995b0d941b0818f05a63ea20d0c4d11e4606844ca9244834300fc7758c5d19a200ec00880150026068477d8e3d1332305c4f2498d8f7a25f2268cc1b002600540088ce1132231746688cad0dca250422f803f1dd60ed44c689a310d6265c5878999171e11ec01d8041129600c43dd8c8312d611dc85c87ef17d23eb43e0895109a24e3487c86a112aa38e4658824a99c332b437280110026005470e845f08f60d2460d8b5b0f7642e45f4847712a2134433f938d21f21a5c82d4cad964e25f24c6cc5d19a200ec403486399c24d4a17fc0150026004477d861315f605ec03484351bd500fe17f8f2308be26344be803f2032218c5fe8c5d19a20bfc7918013002a0044020894b121200c44a0884110861eec34b8b091df632b43f587ed19061cbc85c84770e6e2fa482e895119f30bd49074b0987560b324c6c49705fe117c791403f85fe11dc3a5803e89a31ea4931403f9e46004c00a801100822504397803f0f761f343f687ef0ffa331441f90b912aa1a5c34c8e7922c625421eecba90e5d0bfe17f90b90026004470e894109a22daa17fc013002a004417f898d13d201044a0874b07b90bfe0098015002201044a082ff0e961cbc3dd883f0d421a7c00a80130022258c62e8cd1007633644cf8d43129600c439c92551a0a1f5c3ec85590b462f9458442ff85fe1d440098015002201044a083dd8f9a1cba17fc6df0ea2004c00a80110082250417f938b07ba1cc44a887bb0fda210441f8b0308aa1a5c971895490c73174668803b19b10bfe34c85b518ba334401d8013002a0044020894b121200c44a08cd91332265c4b08b7917d220fc31b81bb0f760bfc3978af70e8a218c4b14ce196464d62305c8b10c1531760088013002a1fe4656823119f12d6619c8b589023117c1c983391eb900ee01d8013002a004462e8ce1201a204401f500d99be00ea67ccc1b1e4533863fc803a98bb2f8401d498f9cde35424c5ccf1121e121a01dc0150026004401d87ed1316474c34b898e931700ec3f680130022005466890b90c4a26442e08e210d32263a4afc0ef03d605323b3c5a919c100ee0098011002a010470e90f519a2257c0098011002a262c020803b1c3a42e4312862913223a9c9c28efb201a201462e81ef13323bac0a68c171842032c67c83390a460d941118766a70b005400980111fd603c432f86890bf640642798d1712c540367918cd1217218a47538013002a0044312899112be262c01d8e1d067220144d1886b201a05340eb92152032117c86352158d1217e2806c0cb01de112c90a8403080a26344aa83490d1220e423b8b071b9a0fe267cc4d709e640344b1495f92be0e7c791495f8026005400883a312be0e941cc938498bb005400980110076387485c862918ba3a9a4c5c013002a004467c898b0ff21cdc00a8011002600fa67cc0111282004c70e801500821cdc67c90b90076189429189910e7213cc9224cf989a21ff43984cd9900e200c39b8391002a004c008803b12820e8c4af829119b233e29c6c8671e454e2e3a1872ea7131a24572486382120e0c431538780d20abc834504b802a004400987bb0082250439787678e8649122dcc7eb0b6f1e9c82541fda17207f434f883e83fb42e44cb8b0f268225f419c89990b6e0e640088013002a252c484803103fa0e2c1c3810908d62bdc42c86d9122e181c41f41fda172265c587934112fa0ce44cc85b713460e643f78011002600544a58909006207f43f186d91b622bdc42c8109245a357422a895515f6055c43f81270196264441f8699161625420fec5b7122e16d40fe8af708d63bbc30388488b6f16dc36b891683fb24b448e89170ece16e40fe8858a70b3a9c0878efaa70717ec2b78d7ea703) (ReplayFast.packedGroup 6 0x25ac3a18f210e621eec107811721e247224b5c5cb0b92021c3f887fd12d62dce7f3873104a2012a4b5cad704ee4e0407e85c715a22afc53785cb0b92021c3fa87f10e962a0c4b58c83041e081c08b90f11d0a0e8455283d71aba122c4778adf178e34524b5c7f50b961d2c541804b0e6e09dc9c085c9010e1fc43dd896b15be122c5b9851f0b52163c72b8f7519de313a7bac8330d7620e2677c1cf03922fb49194c4fa17e00443da82e71c012dce27b8b890ae24aec41c81c3217525ae56b85c715a22afc2e487950cc63fb46a089af1362167c4b68d430a3e335426b84f717122acc381806b0942085c7df46b78ada1ed2245c441109e2dcc41990b520ee362a13bc5cb0b921fc43fe86970d5602fe3568c4f12d502de8c787fd1df6187c8bc81d1022e09dc3a5918f0ffa3bec30f8019017e0d3c00b848b0ffa187c025917903a2006405b834f002e3cdc34b927906fa0f5c11f806d05be13dc28f86b50d6e33ba245c7fd22f2187c0e88f370d2e1ff42454f5da17e1ddc4e485390021122e3fb92790dca0f5c2458b05234909de77d918f0ffa45e430f81d1003202fc1a78f370d2e3bf47f386e500963d7413b90ad0b360044981830f080246927aec0191df6463c3fe91790c3e074479b8fe700963bf437280b7017e0d3c34b9017234609fc856859b00224c0c18784011b753cde36e87431df93c8e173823e9dfb165c8ee40898e8a0222742c7f51d093bee283918e9de31ce45664b258dca15a482b8b249dd73b0c4f34ee983a234ca753c7ef06ed39e623883f89cdf1f2471ec7cb002109e639582790e69387623880109c132b4c34c8aca9bd7043c6f54df380de0cb47ee4deb88820eec4278deb069e31641bb80e705ce01bc2b98b729bd7213c1dd8deb1c26362c5b94deb909e017485a8b729baf173c2e6808686933e8c6f6880681131b74837405d8776017404585710ad215cc6eb808908820d241bb408980ba022c2b885731bae2e44044825104561ba410a87b10eda17d43f6874b0e59375e07585c50bf9022602e808b0ae215a404443498456022604386e70b8637c2043c08701110a364b08be914361832045c3bb1c163c2c88f405d8e9601743f7834f069a1fcc98087f5077613945c8828d0f6a0b9c045428d8fea1fcc1a4408b8f6a0cb414682530a0237c439592e50f99022604580890021369e50a8a4513be2b2c54e81551585346e34c8d2499f3420c565405d80ba0d343f787f501d61b9498084e50a0237c4592c76b0e550d262b48df080bb1b943a58b2500ba41c41a44ce18ae217f2592c7ed0fea17142e191a304564c021a4c3bb1c262c943dc405d8776384c02e8d8f18b2494c3fa834f1be60d2266cc5630eed33467788e3899472afc3318ad098cb213c5b284aa98672f1c39e8af716321e7c4108c278ab224f25dccacd0e7629f25b8cad90e762a121e9d31907a52dbe16b832e932318a468d498d86822a724bec0f300dd258e5878d250c0e35724aacbb91ab925468cc8c2c929703c490a49418b5e3ec2491d07f1fd524261e0875104724bfc7d78c630fde0d3c273930091e300d401b89c091d31d4461c48bba6a62564347843b106919fe34c8d3f13f5161e3a6898f09e639bc5b88fa10a4e1aec57285ff0fe223c2268c629100d0bfe2b78c2685771f4c24441fd906a1a3c6fc41a18ae217d201dc84b007501060488476807f125c563403b886e20d401d803f0cfe019201dc437106620d42b9803b0696005c0208df900de3e4c05c9078808301a40d28cce807f10dc41988350ae600ec1a58c6505ba363c0378f75034a0824667403d99863cda01dc34b086e20cc41a8b6f12b21ebc0cd915b0466146a018c447106500564918aba802300fc7758c5d19a200ec0098015002201044a589090062068480c8cd917fa00f423d83b508be306c166884309a21eec77d86971f0642e434c895103fa25f477e896b08ee1fb467c41fd964e00f662e8cd10076068480c8cd91332305c01f8eeb057600f44be82ff0b0e49140fe86dd2295161e39e91f683fb317466887fd03f90bfe01e898c85eb19ac3c88820807b0aec62e8cd10076068480c8cd913322f1c00a80130022252c484803105ea210441f8697037e0bfc23585f70b0e42e401e88e901262bdc4c888dd0c271d5c58c45878342406415d8c5d19a200ec66c8999178e004c00880150dca0bfc6d385f712820104398873705ea2104791895508d620fc0df869708aa00fc77583af171e252c48480310d7e1a7c4a88af70b0e3abc3fa8613132219d432a876b003a17d2309c5f711ba30cc58c458792962424036854f11762c6446e899085ff0bd441f8697108211544aa8f23002a004c00887ed0fde1ff485c86bf25c6254217ac6e5007e3bac62e8cd105760ebc01d81a1203233644cb8961161e26646108bc7182e004c00a80110082252c484803112821eec3978c830e6e42e49a083391b8a0bd482590031e92088c6eb83651632323443c8ee915ee22547e985871cc6382406f42f598ba334401d8cd9132e2c3c01f8eeb075e0ce46e290b92682266400a80130022252c4848031107a16249168af70212181c48b8ec520950aee4aa8f23002600540088efb0c260aec42088430f761a5c7c190b917d2254417f897d05ea3bf46d342f588561fac3f6916305ea45a44d3920f0ef2))) (q (q (ReplayFast.packedGroup 6 0xd3e00991b320990ace06487c924c2004a073c2b3133903267c080c9135a021a064c7a71c76173c8d48e0f02da069c32d876b02921e9436f874302da38ec2e786570d5200443528697069e1fbc35c80e7019204746e78dba8d7314d439782531c8e448c8aa88e71c2a135c2d686251fc210344cc80fd171e3a44064453589f2428c94e8df7089a0e445718e15268a01246929234869f00442e787f723ba44cc1a784f9224645544738e15089b16b43128bf51fc1069e3d38e3b0292383c3d186df034e173c0b686570ff233243fb8cdf0176214435c844d0351069e3d38e3b0dbe069c043901f0a8e45bc3fc8741122626720d3c1a70f4e38ec0a48e0f0dbe05a43fc874112ee1fdc3298b390f923cb45ae41a78f4e38ec70786df0a6a1fb43a08c930cb215143b58d4d1c66069c103801318c607849764c938d521a9c3268b3998ba03fc4ce45358f4e38ec32d91a920a61dac00881a784aa324a0a4c1490d521a9c707816f0f4e38ec00885350d2e069a29ac5352262196a2e6c45f155114d643a90c116ad069e2a3876f06a62fc420041499c1e05bc29a8cef034e1e8c3d391e102921e9484c885324f914d6707816f0b9a0d4c3d38b390a6a021c2de81a50b9e3a8229acb39226e151432e819b02ee01bc29a8086a16316b43128b789a6f18942d68d371fc10d4e1a88352a15f07bc3624c5780221f2462b45d78fc620842eb86fca06711046f58832860f0c1c8574f038e9a38d2689c39b1a253ade9458e9c9bd302347c146938d2610e45918d8f10611a4e41a86931bf1370e19c82231d6d344e20d83391a25358e3a38eb515fa044608890b0987b30f41b04717a5a21c5c08890f495f70b3420d8de886031d1c781427f8fe6358c968417382e60c0461f83c925c640ec5858bb70cea3c6c6e191e50cb105ce1808c3f0e921fe42e0903304fe004457d872d0e560944280808702e619d435490b284ff1414397827f0b4e149257dcafb002140ce18092e3207602442e08b0b176e19d478d90e895f74b4437487f3187e0f240b990330d2e074c57d8dba86030c0481dc3cd187d2bf657e894286034b8c0328be71fe60c048939301268240ec98c5341a6122a9c8b08acb250a2ad281dd035207648cc06c8e990752454298ccaa915364ba46625301989e29846628a62a0772a24767903a86030c042e792f18d4a355a819c5cf0032023c81943018ff21d24980936326024b44180850125e10c063a492d106021f32980c7490ff24b4404382510e5a1eec0328ff3246514b63f9834d0a594b8e3fc8bbaa5a31b9c3748086a57f142c63552bb867231d61d38c74a5130e9c580841b26ae26ba93cc5cb01fe40325e9c5c9003600643fd84ff0c32187c0e88bd2a4db49b49448a88a19309445b5452d869e4324831452b8a5a14aa6d4cda9102d49de3468b64a4c729f42d78a78a4ab2ab422c8a9ea4a72fa454652458192021a768ced1152139467288acc85ff0bfc4184afd8e8e141c57e859b0c2d24be2c0829f11a624bc03f869d22713f0e2018fc300513bde2b985bd1ded3a5674a8a80a44b07bc366520f94ea331c5405063a0c61caa8f7c3c123dd47de220884f107547c68ba93870b2a360266dc7bb163d24ee08383a11276336a8e9cd930b9547261a6834f010d468e9388496a2d3039c04351638f5e4cda8a5cd2b1ad1447e1e288c8978321445e050c3895612c4183832ea1771d2495f50b9852e1dea269c01b09a6417a85ac74125a10d4e1a98086a16717d44cd8658a15b36042ca8778a0ff0adc36f870d203236047a1471b8036005c93b871b0e1d3c7e8298f1e883324641b289d506d20cfc20c8fb6a0f3172c1f7485b90b62082838c6d50499184e48789af208e25343094041811e010282eca8f20b72a247e28a8ca097286c6b38aac89b3216426c8b18a0470d2c1ff50198fe2405e3bc85950ef912763e4849ca01b1fc42e485c71f7f1de43bf85690a91172e2e585c9010d3ebe3f88fb306e617e42b785fa84d70c9439d826a9f533be46cd81fc86bb0d742f44fa7a6ce21027c1c3ff07f2072c23b4f758ace415a77dcd2b0e3d3bde1fd91e3033601ba074c0e9010d32a619c8ca89673407c59c8086986b30d47f64ba78dba318c38785711f4d17362e68ba699df0adc91248998b8a170c04387f109e6226218bc01104aa03fc3e5831682571ab40954b738dd20954700872c92d71b9c285868ba2f21aac30bd0f50c2e45e2245c743091513de83090b2891702dc05f90d484ef1c3c386823b038713d4037411981e61a2c2fc40bf8b8a170c04382331ded02de8c78efb0ffa02dc3f885c90b96021c13b80bf0e8608cc5cb90c31e421c3c1c8804b0f761e04292859f1f2e1cfc52e862b14f102fe8c78efb016e172c2e487f10ffa046431093550d2e02fa08cd18f1df602dc13b87fd0fe217242e5808716e61d2c02587370b8e1fd408c896b041e081c38d81171c0e3a1404781c307ae4aec24584f70a92147c3bf859f224e3e5c627862b25d1313e3de8a6c92d702dc08c918f1df609dc3fe87f10b92172c0438b730e961cdc2e387f51906045c3dd804b010e023c04681c3039e07243e68e07257621d427b85490a3e167c4b5848b23423e5c3ca8a710c562b024b5ce0707ae201480b899f2526350c3c087d684ef09dc9c085cb0b92021c3fa87f10ffa) (ReplayFast.packedGroup 6 0x365c3068af71afa13e442c872f096a1cdc3a18a91064a1bf40c5805ea7232a3c15c8a8ca71f0f3c5f0538d80ca03329c5d12510814e1652f8a8919c62a2c0308a9125ba18a49b8c09321a925ae05080f512d50d7e1af8adc8e2f1fc438b4f518672117c7a88afea6b3170c9abc6e522e54d460eb86caa2d70c548b553418b6a34ea980c795204d3ff60a28ffca5e3198c5ed52ed898a391a921ca6901b22ae27b7ca910f2a3dbc9218231152229cc39d8a35140a273c54a82b9151e055472c4f6f935e2ff45488a730e763dbc4d9886b14e632dc1188a88a5a301dc54452cf9e3617ea94ac6ab25294a7623192ce9b8f19a46e34e53a0c2394a945c6ab1ab1412604987fd209149ae35586ad002148d61a19350a3c31ff4576861e82231ff457690f50c32044c0888efc95db1ff43f88aed0b953fe63508ff8839347840e48016a3c346d40e4817aa357323402f82250e05456628a81dea0632a1c0668aa5206a46aa7dec8031792237272dc3990672401a60cc3390732108c60c8bca9613117c58440858d3a02126c3c41b005135be0668aa5073e2a640668aa507320e948f38a87021e29822f0c6f70bc1344e2d187e097572a7469f8aa2904f212c7d440cd8e8e08c46898a991ade2a9c6c391991ee229840668a9b175640b44138313150d361e0668a9b1a26298454e862722ae35bc5538a99073a46648f0481590962052689cd13013e2a1a689cd13154e35be3fc8d3c9a27344c5508f4515324a2481d8a749a273d145d58a990ff2274c51c8a0925224aec53a40cd819a2a646898a6122b22a1c5d589d3147228245f38aa716b236ec6b78e5b1539049634b8d58819b361c3fc80cd0e822f0a066cff31542456453a9031206a1cec6898a6122b22a1c1d68aa70f2a2eac3fc89d3147228244108c3d135e1084211896d11ca1c0c37f83650d9e03340928fd3048e32342ab8d410f763ef2689d03b14ea45645438bab206a0e547a28a9917ce2a9c6898c3723862a840658c3d18ab085c62a5159813e45645f083bf0d12212c77c9199092e2a8a8accbe1077e0f0c7d08391154e161c53a8a99064a29842e98bab154240b439d8d75135e26c44d9896d19e2350c435926b127a3e1c2bf91991236167c5d58557210233943f29158a32b11740ec848697572eac54d865f13a628e45048cdf109621445539199153248d4543881101962c2c6bf9195153d48d65d58a9b246a197c2df8feb24fb161c189523597562a6c66f88512332197c3fc8a9d092e2a8c6dd867f0d2e2a7c80fd01f0b822c2c901cd11010d08f6103823ca3cb1d1c2e38afc97571fe45d58747013e34f453092e310362a9c4bb91990cc62a7c15c8a9d22ae189c8f0ca990ff2274c51c8a091b2a44c491989ff15ee1eec0068612a367184c57b48a18202033c2f388a102692eae3a38bab04622a625d5c7f91a7a2eac5534bef8d3e2fba5d5c47b150e1fe44e98a391412466481a839310223a3416685d9048e224c3678baaa32b2fa454e516f8dc2021a731c21d1cc63cc28a2c62515390c4e3fd8bbb0096337c67287470a0e148c18986b51a6101ee2d7863f0c7a4dc40af807b0a6508de11b8d8aa13f427c11980eaa26f1ab4089938081af035c5cd51339fc226645e3866b240634da17ac94d05ea323432287c51081105e3cc8417044a3d5c5864d9588c63652898c7c308c22102894c3ab15d62f2458050e9867e034c1b24e638fc61f9c73150b39182093226ccec50dfe1bf410e84d8a14713942fa50978dce1ba48bf50539c1e09da339cbb30ce647aa7a3c23b09e2373a78fc1d1217d3ade2fc8d0b01c93a1e07587f684970e6c12548839d0e220a746c3931d6d300619c8c009a3f0e4c74643558e720d5267ac5c919e925ae2e591949247375c8a247079a3e0d4a2e2c34d0e0d170e2e4896a81f3170449140eb8b8603e2043c0eb010d05ae0b5808682cb0594043417182e2021a070c0e1010d0396072808681c7038c043417782ee021a05dc0bb010d031e0638086817b02f404340f98b8a021a05cc0b9010d030e0618086814f029c0434019803203e207dc01901f505ee00c817a802f005c0bd4117802e045a08dc0170235047e00b811e9d7f29f4750c66314f13a469b28aac9bef383c80c48ed8c5623b2413c39d01b2209a664c5af0cc2155c69c4c9398362ab435f8aaa98570d4c6a74bf59b222b0259cca8f00ee2a7a0cac19f032a33ba571cebf0bd1284e06589e08c1736cc5698ac122e229c456588f5020e189c34c860a935b059c43a40c18182046a4c3c0ef029925de5118a63074229da383c23304291ae65098d0f010d173e34c8f468a6b0d2c36f82b7046633dc8948f828a2f0f0c4c3412599e2231c1d0826d024a0e2a183c4b1060e12aa1a7c10f14610ace64c8c56834f38ec78f416d93b6311c615907c829305b404340e797fa1cfc83e40c98b3e1b12009c1a70f4e052470787a50dbe03247c080e70a8a1dbc3b582b300260ae62e392f08027004c12a80171c7641343f687ef042a047c119822d0e0e448c8aa872f11ce38542d6862509f214d47dc86970cae1ccc0ca810705721b1428b814c8573455c03b8a5e8567039c3b580c90f4e38ec70786df03c21aa482987ed209a081c3a18c6325da1caa073c0c90f4e38ec0a486df01ce0acc3bf8ebb069e023c35382b9212d)) (q (ReplayFast.packedGroup 6 0x1744569871f9f8a2ad22e8c9770ba2334474845d192ee1c7c41043758dbe0dd48b48e0f0e1d165e025859d1ee6165a1b8c6df06e238b4388870f0a1e383c0cf8baf0d89165e36f837d04764a4c037937b0d761b040d445358e9a0844025859d0ff21b7c97e8fb30a6a4df428080c70b2d16762d484f10a4d165e7b98fb3061a0fec12b845517524132281cdcb156d084604f8be70a061b7c3a687f90422169c2cb92e50a0a1f242ce421197ce4ac43fc85030dbe1d341088d4d1c8a1b7c2e880cd228640d48cc807725a2453c53983251e0226d22e8c6df00ca452c6c085d104ad08463a68be70a064ac410885010ff21b7c3dd87cb0022079467d8065185634ac05e8e47207a144c0a642118ff21b7c9be87311c664c84108871b24c23bea958c5030dbe1d343fd93950a0e431689b87c921894a3e36f8ebd0f46269438690ada15a1df28decb03019946562e587f6a2cf1b7c75e87a325261c346c084f109ce024466b8d6c9ffb375c5a94f8786a61fda57ec7470b7e2bf27b9d2eb23910c1618284a69e07072c00b4dd186961ae415b8b1f19dd35b63bc877d0b2a15226a5c69915592d2e35f8aca841f1cc4107906286230fe49b68f8306221cb2358c07701991426048808d0d61140e78185090ba6140c13b8b4b013e3e9c0328cfba37a03325a5c7f9252114263a68e351696263c1e6874d1c6a13cc2c3874d19f601dc2844cfb89e6161c13b874d15123314284cf6521aa31ec6318509019a4b6c3fa93031a952d2e13b92b08a0733ec04f8b4b0cc634fc316874d0ff21b747a288c92506140c82e8a7b148a277c50a92bb15552d2e13b874d1c6a2d2a67dc2770e9a38d497b45038ff2141c7a092f30282165c2814ce98ff634f263dc7f9209a31e686a84f301d6081c6314c5f879620625e7c94317832d6c6ac90970d6635fa38fc9af06821194678838684ef1fe43a387bd17ce2b7413b881920760f2c5408bc11d324a2438f8e9a97831fe43a3928f1d9d1c7e13b87471c6a3a643de8be715ba29444f58a210ff21eec36e911f1a9a3b3c123871d1d1909de3de871f04ee4b8c54042778e8e1fe43de871f17823a6462783b304ee4ba45f38add14a227ac51087c10f861c743e98cf1179e24345e3894d0eae374462f8f731635317e34e8103159e35749c64bcf8e8e1fe43de871f17823a645f38add04ee1eec65b80cd00ca4e7c4338699158e3c8418947d387660c944878613232a2bda38fc27725d21ef46278be715ba1f043e187f91d9e036438f8663159e019406691670fa63a645e7912702e633a41d68a80979f21445e791b68fa70cec06c83a918f633a4610890d0fa51c7e13b92e9189e3b3c06c87bd17ce2b7452889eb14421c7c4088e988e3f3b3c38f827725d21ef46278be715ba214462f91271d36208411189af11ca32a238fc27725d2313c3de8be715ba2a0438f8ff31d311c7e06c8a5113d6288440842778f7a313c5f38add14a227ac51087f90e8e2f0c74c8819072209dc38f8ecf23b226cc435845f102235b409190c68e3f09dc3a387f90f7a20645f38add07862a0438f86cf0fe21b7437386e91d36021c39d8cfb18f11c7e3a387f90f7a2f0c74c881907862a04192871d04ee0e446278be715ba1eec39682470b0e449c74d88210e7626bc094c9b3118e33c44358b33071a04a424342778e8e1fe43de881907222f0c74c85d3189e2f9c56e87c10f863ff41e1871d15020c947c3890d178e374434b871f04ee4bbc7b9c41d1ee509de0bf841f104644ac3c086dd04ed4bbe52889eb273a3bb238fc79b0cce208c567871f1b113e1e82384831f0e465458d8d890cce0d2c5678d119a222c2c91bc6e70dd2021a7fec65f0e8e1fe43de881907222f0c74c8c4f17ce2b743e087c31d9e3ff44d9886b246e4e7c33392ef0cd22c6c22f9046a5df118c0ec90c68fa71f4c3cd879d05763e1c0ec8b1a9ffb1ef45f38add08362bfc89587811ec936a642588170d124bbc7528da90bfe3ff4848539f8f7a2b3a9cec08516354e6e42588628b9317243fd91db0c3e1ab4939539988223302717c7411c5d4e5e26d8700a6e745a49224b3b82ea2cea973c7bd1eb13db62108f6d1ead489e3fa85f4860f110418383769cd30ef4626446188c239a28c3c37b26e60dfa79cc0df0006461a688c0650ff217043fb436d97d21a648cc92a1221100f65c58aab06da2ab434c86bf17d236ec3dd8455069600f48848f391b2633ac489825686db0db469280cd069601942e0803d16a50db655587f9141a275c51e86970d3e1a849138ab50e3e2a6497389af149635f420a8aa91616170440c923306da3a643728d110d714b9e67886970e3e2a643fc881907220f148dd8a628e3f0d2c0328b0b0b8219d45db8ba30e3e4b9c05c53958e8e250c3f88d62a6e71fcc9b991c8a2df1b8c8b74b0d8f322c329c9c5071aae1ff49c8c6ad1e6d4e3e3fe8eb502263cdc8bc53858dd21fda95ec24709390bf64cb89611321003e17e905b15124e1495e912527161eec76786e510861a5c2839381001e320a9c2d38f152a23dc4d1938514e5264634c899085fb4e3c54a8a5f15124af45398a8f27220bf447b89a300c2338c5488f8115150bf652f8107152a18a49c587bb1512449451a89cf140a34a4846838d0fca1f9c1a2824705fa4e144cc89971346305c4b08b7910d6) (ReplayFast.packedGroup 6 0x286435f8a1491d31a7c34d8ac2919f2f9419348978d52195a3a7ce8b034f069c07f46358dbe4cda2ecd1c9011511a63548471238d119e37585470c2a45d471d43e587763072168c32d00dd0b1e3f68c04830f01bc8308c02816746d4311407981be15ac47d8c21178e104440e833b06ae0f645d98825135617dc3c085610f2a01e42e981870cd20b1c6b983670046217c43e889711a63ce41d883ad219a2b5c0598a82858f061c47d8bc7082226ac2fb8825176615842b58669004a21f44698af90c6a22e419d89170002240a0c3c0790ba62f1c2088825176615842fb856b18420b441638025030e0ebc7868eec830f0b441638bc717661e5420888250bee26ac47d818685a30f641ab881d178e037c5d987810f2a01e48668ad7224602ce36f88e880f32f1c2b580df05a227bc55f84151196228c46e874f082220945d988fb18420cec00080b300f20d9a168c74f178e2ecc3ca85f7082226ac41288fb058e00040c3c0b3030e465c57c81f700ce233a059c025178e2ecc3ca8411104a15842fb89ab0ad623ec19d885f10fa0b4445488b911a6245c1148af9016607dc8d342c7978e10444128bb30ac217dc4d5856b11f6308419d8d7306ce0ec4011819110be21f4454889711a63ce403cc5d901a6245c03c846708d20b1c1f24079a3d6305403c82c68e9f2f1c20880df104a2ecc2b085f7135615ac47d8c21067618b401486691946276c508885f10fa21e444b88d300021d3c6b9836707623ce23a7cbc7082220943348bb30ac215ac47d833b0e9e25da57cc41106760f8c8cb82f712b925de168891690cb1e5455d4857944a27bc57c48458cc62aea3a7c6350b7607dc8cb42d185a242f4481407980f2058206fc23101be2f1c8ce87f918422f1c2088aaf1cba1b745d987810e1e085c6a98d728c6320642fc839110ad037e5e38c7d11f6116460a818715fe15848f5833b1dfe15ac61084110e9e008c055887d10f232344698895114618c46b983a901be4bc42ec816100f20b1c48b463198fa061c4b2895d00f21f0c0b0863110891d3e1b18367074e00940fb887d160225da2b5cbbd01962194520856b14aa30845e38411176620944d587810f2a197c5288a4d0dbe347c5af82170e9e1c3a68fc395072e28c451692910fda17e25dec56b14aa3084208833b06c60e541cb8a31138b40ec516456b9842104419d856b0196467a468cbbd121d15ae6108051009a01cc03a804f00e223449639249146227141c883ab076228f42b58a2c967f1e545a049c5978e2cfc5248c2100a201340398075009e01c446892c710ca290419d8b5f1a3e245c2da89c51489347e37a8bb2967f21945208bc708221704412865f0bf123464328a4111a23e0452448d191a216d45228865148230845e384110676467c06589c59c5235fa468cbc717660cec48b86cf10ca29043c088d110ca29042798b3e91a30ebc4748a3090cb2f1c4328c2111a229543fc8d1f01b228b44e28a4d252201da4e2cc21178e0d5c6a58a31072a27126a5c7491c6a4a3268fc07500e601c40288099009a013c208833b06c60d9c1c89399145a2324963822314621d2471a8d1f147923466108411067623442ec919e91a3234419d84110cc630846a580d3233d352e19d8917178e2ecc0398071009a23ec6a588a7119e058416391969a970cec48b804f1842104445b8903073235ca481c6f5120523465e38663176601cc038804d11f63084208833b075e11941b191eb182a034c2ec8161122e22a446882c6897312e47544d2b8cd22f2a633c84f18cd1a5603680690d29155658c85550abe33ee80285e899f327240084cd186a60ffa63bcdd7124639cc32d4b3782ea2cda5b9c7f5194a172a5a9cd5916b6074408b4b4190062c365c287e0936b1c3496687b6868f1b541a3889092ef22e411447d38fe60cdc5a0464d8da221f443c88d310ba12dc6428f58889f088c39f83af089e2c341658fd32549113e43e8879120e21cc9088426862719d40ba919084af006c3768d6c807b0b940d1806e801b14d404f8313009608c43a38cdf1ee61fe44da87bb04ee1b94396800d00ca3ff42398b53018209547968c57089e194c32685270d820752006c9b50f821f0c13b87bb0a6a027c18982310e8e1fe401e800d0253193c67c403d8ff200f2006cb731b661b94396824712ee003456289df148a285453d8a6715861e54192873b08be3fb409487d2801b1b9439689771b2a003434c82570f2a4222006ca1926ce29a49b48627001a278c52491b284af1b9434c866306da36ec42d82570a520ad44ce4b7395522adc7e28ab8936b14d404f8313046217462e88c928ff72aac6a58bfe8f3f1e7c63b91fe836f18fc3ca8821135e35c441f8843108e1f040db8af7125a1fec2a884db0a651fee84085e901563b1229ac2310423059410883cf119105960b282770a6a174603291bc8a6b0594108804b0a6a1fec3a686dd1e81173e5a58ad28a6b059413b85351082165e2e793668a6b05948844371959e198c55e41658e9a3dcc3fc86df0a6a0594119870f16e6383c62b915b03c20dc49b58e3286e31d3436f82330e2203342878fd70d8905963a68be70a6a46640668211009616743fc8d5119be3dcc36f8ffd26fa1404283850520ae0dc41ba837d0b2e08ec0ab806f02ca00443e589131a9a1de41238781269a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80c52c837d0806110451e88d12535080e027807500a201cc0268071163620144cc8bc7034f0df420189aa82cb026c04b837304fa296410181651226206c52a8b2f0fda1fbc3fe8a4507460aec40282171332267c4cb89a1178e350c5ec8961181e2be41378247034e18945af8a41058e45220d3c72f09f21b946048a490a0a14045c181a716b92e0e372914906fa304429f84031fbe208a5aec0970132032c07181391459069e10a82ad034d2cbe12c837304060594489881b14aa1b9404d8097165e200c4cf8d4317b22be43968247074609ba597ca551ee62cbc59f8a4516be18a451683bd1f4a3c2c343934e967f1b942e185070b7e35648b28efc965f29543728a41016e18945228507218a250a586c09b013a2cfa489c16504060dcc39f881b14a90e56083813682cb0dcc3728a3d02ca29541da83950e0a2932488cfe10e9f268c43582408e0b026c04e873f0e0a27d410b899f0e1e350c6d24395947a059452a873d165d059610187f906e609647e583950e7629342c38164872b1fe451e89110483117c906420384fa296404d807500e601c4028804d013a013c10192c70f2a1cec3f08a35009e0144038807300ea013410192c70e76260c463839512ad080e1018241146a0dcc372809b013a1fe43878a550f020ebc39f8b0d13e9080e51a83730dca1d3c4898a55075e1cfc4fa8203133e091c6a18af90e59244e120827d14b228d41b986e501360274489870f0f761e043ee8981178e2bfc592cbc31479080e04d8097075e080a489c24106e61b943878013164a1dfa3a7c3730dca244c3a7872c922709041b986e5185d1d3e37283731226096499a4707875e3b6a120ca3504b201d4039807100a201340278217134a1d3c96382412572082c103827d14b20dcc372809b013a1e5439d870714aa1fe43968b5d0f761f2c3ed8c5d130626047c680df147a39e451c474f842e09f452c8a35013602643a78a3d08360e9c244890f11ca34023a7ca3504b226943a7821704fa29641b986e5013602743838a550ff2391c7178e4504161e043968b5d0f761f2c62e87dd13022f1c06f88231472100c73c474f842e1c2c3838a550ff21b9412c8b83162a1d3c2e085348e9f3e1c3a74b838dca42b23a7c07714711c1e1d787058e7e0aee4028b831d6109f615d8a4d0dca0dcc3d1827d22c61c146c589048e0b3af48b391bf23e509f612c83730576293437287a30e1a3af451a928f134a09f43bc877d0f9615940008011147219e435487070e0a43e215dc373057629543fc8fcb057629543fc89e9147a1cec04d80990e9e00ec51c891108b2121a488c3730dca026c04b890f1222231c6a1826f14ae2c5a3a7c373057629543fc89e9147a1cec37786e504b2026c04e8a35262a23145ec88c7184224444c189b925361f8458b8a3908061e043dd938710721cac3bb86851ee90aee39d86ef04b2026c04e874f074620144cf89a31a862f6443587e1162e4c543c082bb10651d3e3a7884f14791d3e3ff873b0dde0dcc37282590136025c04e847b076a2bac5fd899f0806350c5ec87e1162e4c54758826f0f021eec10b82470eee1de441c872d0e5e159c3f687ef1d4e133482b859106fa0f5c3a780e2965f0ed404d8099100a268c435845f090d0dce1b98747074629521b9c3730e8e295257cc7bb162d185642581fc86e718544cf8bd906e51856027805100e201cc03a804d0e863b6c9634373809e0144038807300ea01343a192c715f21cdc12c809b012e4c541378eb1048e085c1b986151012265c5878c0506fa100c5974c058dca0d2c8e48a390a023102597c09b013a2fec51e8441167e296230ac7ff0c2a0df41bd8403165e2fec51e83bd145a02dc314809297f72bac5fd929a8c2b1fd48e48615148a18945208bbd89ca17ea30ac6e517790dce04d80970e6e09bc1238eb10e86096498a8af9009e0144038807300ea013496386e506e61fd48e4861516be29145dec50b0e6a186478f861e8c2b032c39b8097013220244cc89a1171e303c09c8a2d01e2290460a87810df617ac2f3865f0b5e1854524437381961cdc75882170136025c13782470e86096498a804f00a201c40398075009a4b1c57c86e501322ef41b98c05101226644d08b8f181e04e451680f11482305437d85e70b561fda60ac737013602745a04c058dca2d7c522849d165e172c0498e85042a44dc07f4bbd8e6e3ac410b809b012e09bc123874304b24c5457c804f00a201c40398075009a4b1c3728377177a30145af8a45093a30540788ca396b64d6c6ac4c1596be29143ff86e5016e04fc75a9137235a172a602c0cb0e6e025c04c809d1012267c4d08d43181e04e451683bd127a28f25dec0cb0e6e025c04c87810df62ef4404899913422e3c6078139145a03c43ca8a4114b237942f54bbd8ffe1b945af8a45093a2ef405b8507226e38f439a4bbd96be1b9404987f696bf18a43128b5e95f3013c028807100e601d40268743258e1cdc12c809b013a1fbc3fc87fd14aa29141d188051332267c4d089a3171e350c5ec8c0f10d62c5c3f093151d621e043ca86fb042e296415d837d1072032c32f8af908a218a45afca4101e228b257cc0cb15f217ac52042bb8132100c22082bb14792be604c80cb01e227445164977a5da4192481c841107e06fc474890315ee292435f8a449207) (q (ReplayFast.packedGroup 6 0x3e5a282c0e714621d2c17f82bb013601d4039807100a2013404e804f209a1cb496386e50e722bac58d899f0f0642a2257c0fd2701090615d824087bb226457243818ea208e41bb87f3189647221a7c049078e07bc6df8d3303a2073c729832d095d0bfe1a78a3908ca1ff452282bb05fe28f490687db121e33c46ae860519cd0bfe1a78a3908ca1ff4522870b01ce28c43a584650576125c52889e914b2201c17f8999149a15ac9bb8a34869f039c518834f08aa0e043ed8a3d08de11c4008874b0a0a0f721c0c34f08aa1ff43858a44869f0e043f787eb0576026c04c87fd148a1c2c1a7890f090e2fa424b8a3d14922944757853f0a6e2ea43bb434f97fa0d3a385c2bb01ce28c404d807500e601c40288099009a0274027862514821c2c16392c715d61ce44cf89a31a8621ac3f08be9090e1e043ca813b147a444452c480b8856493a3edc2bb18fe48321c0c80b0702290431287da90170e0422f8a3d0fde0b1c84c83fb0e9e1f6e3fe8a448e9f039c51886010c5243b46df8a2c8e171d4483643818702303c385438187021c2e4d0834e8e0b05ac03743958576025c04c83948a6f01ac03a807300e20144026804f1c1e1ea496382ff14b10e0622f8a3d057601d4039807100a20134027838114b2201c4cc8bc7184214dc201842b104628d43c0833906c2085c3828795258d1c163f580e717be28c229bc45f147a0e0452c88d50fde0fec1fc81570a6e3bdc0cd87048a6f039c518838114b20bfc5268ba50fde0fec0ab87ed0e160f1c0f784a7249a0cac3a78a4115de1f6c5248f53167601bc00886a70a6d1f6e17f8a4d0576201c4cc8bc711aa2e4c3f5866318da16bc7f68d230bc614a43c08a5109ae1ddc38c870c8e9f1fb485580ef09ed1c2e51a82bb012e02645168f1b026e04e408380d9148a35fc52047058cbe0aec403899f1a8626645e387eb05fe348c5268a51055e418471d806f148229242b78e430e1a20f439b8b1687031fbc427843126a63bdc41a434f8576201a101c20b04050bfe39c8b0c85770e641d2839f146a28b451e80e7069d082e5df822b01d5080e0788bbf046a42aa0d3c10f145905968cc84968263106c94d40e782ca1c1452a8381147a0aec51a80e70fe6013c03a805100e601340388b1b04b209dc6a28131149a082c3a08e470e16069c52c884b05fd069e0b28381147a0aec51a804f00ea0144039804d00e22c6c3c281a682631c1452a816504ee0e0451e82bb146a04c407387f50fe6013c03a805100e601340388b1b04b235141018a4d13121d04435929b080a28e497c897706a51c161c082bb009e01d40288073009a01c40b28b1b04b2026c04e873f228e267c6a1874e87030aec51a823107010aee073834b1472013c03a805100e6013403881651cd62c6a098c3a306622952073c0e70e0a29540988217009e0144038807300ea0134963873d07460aea382c165009e0144038807300ea013407392c70262085c198873b009e01d40288073009a01c458d809b013a3ac4463898304ee1e0c3ed433187222f82073c0e70e861b7412c833114aa1fe43988c790a690cc63a186dd07461c12073c04f00ea0144039804d00e2059458d8259013602742838a450662290429a8a550e7e039c4c1874f8f7a1f7a198c507148a1d0c36e816509e63d9496690750662295413b8ae50b820e9e35f8a4886633d943c08131042e026c04e873f0662231c4c187e086630e8c7584131826228d4198838194aa0ebc027807500a201cc026807102ca2c6c1c087370e860e9a1c0c3af009e01d40288073009a01c40b28b1b0e7e0e041d3c07500e601c4028804d009e4b1c4ab8c3113c90e0636e8704866305940988a35009e01d40288073009a01c458d8203130625b44f28a4d0e82318c12c84f30a69069e20d83a706624a6a098c13114aa1fe40d38a2d1f9a0594101898910d628f41d982408407013c03a805100e601340388b1b04ee026c04e87dd162e1e043c187371d9629320d3c131013e2952098c04f00a201c40398075009a202c963873d02ca0e0452c81a702622c6c65982031346100c435837701960e443a7881a90170e0452c8131009e01d40288073009a01c40b28b1b0dba202c5d383910e09202e04d809d0e6e1e145a0474f812e02641c883bd100e304c51643818e9e069c0658131009e01d40288073009a01c404b809907024b1c65989a11346303c4358139145a202c1bb83bd1037090451e480b8806110494d8a3c8e9f0e441da8377088228f21c0c6dd0196025c04c88071342303c09c8a2d01da25643a1870e834f04c41c08a2d0772069c52c8f2f06fa28f4201844708924a6c4878bfd1db6202c52687370dba36aa0d3c381145a0ee40988165100e26645e3804f00ea0144039804d00e2069c58d4381826209f451e83b50e9e201a13ec3bd06f5080e706880282630e8c3ff804f00ea0144039804d00e2059458d809b012e026410180cb16be291413e8a5910364b1c39e86d11db626644cf89a113462f64607886b04de0e0451680b71e5204c21c0cb5f148a026c04c80f114820ae452485af122e0d041c08a39090e3c2451e481b8dba122c3a180ed22c636aa13ec20316be29143ff827d194602da1b9c6ad20cd09f615c8a49009e01d40288073009a01c40b28b1b01e22904331873f0f0a341a101c73f02ca) (ReplayFast.packedGroup 6 0x186105826700e2289415d88f713462b9c0308241943a13cc120420b9402082c4fe8071144a0e7c01b803508be226c47b89a310ce134434b82a514290e4e1338071144a00d401c85ab1fe2024a15dc071072a2892105c071144a00dc01a845f113623bc5e3826705762814105820312963fac1a58a290cbe2f6c50442bb841601c4512839f11e223dc4d1826715d6435450e420b80e228941cf8267006a00e42d587f5012617041058a19140a23c415d88f484cf01c45128267141a28441c989fd0c560edc4038997161e0e5601b80350791099e13383951439099e5088071144a0e4c4fe862b04ce280401b8033006a1ce4401899713422c3c60783a5207e23c41c581351412281419b80cb10150e561ca8997161e15aa1caca1100e228941c989fd0c5632f21c9c39504ce2804508899712c206341c9456b806a00dc81f8a0904ce28042b58ba505fd15ae1338a0100e2289401b8035207e0e645048ba514090e561338a01142201c4512818d142a3f841ca8a0d021e15561cc8a04872b01c41ca426780e2289439f826688d31c6c398439380e2289450a86250c35099e0388a25074601c45128805006600dc4cf8bd904da09bc18c89a1181e265c5878071006a40fc4e0838b071a2824502833708aa117c506842b072602dc1de82668727085c5048a0d085600cc01a837d1e12032c09a89fc854b141c3a58aed1aad06363a58507022101c60388b0f0e8e1fe401b803517c22f0c1c88cb5141901c63a387f900e22f0c506407191861d1c15287f9006e00cc69e8a2900e2281404f8bbb144628040068b330b0e1cec50e4071809a117c50a88e1121626a401b8035136e2eb44338c7d15fe0ce41c9841b00e223d434c818d202a15841b188b11dda177c30d42a5854a337a1dfcd63079d0a961528a1d109621445148a0d0f2a11a4500873b077d11a601a92e31ace28121dfc037006600d41cd8b3308be490446142a58e820a946748a28854b11a450c8c7307221d043fc83bf140a23c44778bc71842204c152885114190a9663e8d87054a197c7738a10877f31cc1df8a0d093f117c7b844698dba47921e6ca01021e27f21e4c45f11350e561cf8a248707265c58788f085ff23c450242bb916218420a8c0f1141e080c02483c103ca472491c81508487202466e891e84831d0c1098a150c4a284486a8c63113203ac50082331efa2812109c7430dba1ff428389430e62147463182070b1e172c30b41e386864aca0d3c04d0d361a744028999178e3fb401482d30cc616bc48a8b8f1a4e2bdc45f892d034e015c0c781850bd2190425b853314a613820d3c04d114a16bc48a8b8f0aa904e60268961042604248588843108e0e0c6974131809a18244df89450cc2305c5c78c2113b1039e56f8acb15823824226409d95362a9c0148a9e81370adc157817102ce14f40374099a0ae27e204bc1e3207a310a03ac49f05260a54128907a80e7264c121877880a319ac70d404f809a00847b18046809b013452a80e71462013c9718a34809f039c518804d14aa1d243fc8b2500a229140278a59009a29540738a310132117c0388107138901460278a5901ce28c40268a550e921fe45c58a3506720144520903b178616fc9368a3d1ea204c49ae878526b22942028c04d14aa039c51887f90e922e2c51a804f14b202642e980510cc62924603806501fa2f148cc8a3d00e30e4c6004051809a29540738a310ff21d245c58a35009e29645e290bb147a2f44516404f81ce28c40268a550e921fe440a80e71462013452a809b01320e441e183cd079228d45168a3d08be0ce4243890f19e234a474e83891faa2912026c04f00a201c40398075009a025c96387390576013c028807100e601d40268097258e20144d1886b133e350c04d809d0fc21e0c3ca8a5114b209044f48a3c812f039c51886dd02723c7451a82bb012e02647b28a41034e28b43158c8701b2304a0d3c0e714621b7409c8f1d146a0ce417f8251048e0aec3a78a450e16265c587838b01fa11a209cc2ff048e0aec0738a31013602743c08139146a0ce40d38807133e265c4d08d43161e303c3ee838b0f7603f47908a45072a28b4234cdbf0ad628f20d3c2ff01ce28c412881a7145a1d3c522862508d11d3e2e582818a0e4e3a0d3c62b0c524dc452041398ffe039c5188281147a04e4087848a8273039c51881a70576039c51880970132201c4d08c0f0272032c9a1428185fe091c15d809b01320a0451c845713163612140c34b01ce28c411c82bb0ffe025c04c828114821d1436e8b9125fe15c4516848b08f2293c671428181ce28c4140857117210a060738a3104720bfc23c8fb522de0a04605456b85fe091c120845f23aa243a282c7f10b96081c38742ff8a0a15ac047808d05fe1f32385c2bb01ce28c47f0846994820e9e44c90d485ff14143dd870b149a15ac0738a310e960bfc3728b6b0e62291427c846900260e9a234c2bb1eca11a4520891114791c2e15d873915d62e1458b44698dca0aec0738a3110e23d9478e8a59148228d47f0844d13321a6403c8a4908d228e22b5c50501ce28c43a582ff0ad6294437287cb18ad15ae2828c23147a1eec15d80e71462026c04e8537149a1b745b58a450ad61f743c2899514b115ae15d898317fa201c7f0883f0d7e1d3c52086971746292229bc7390f06))) (q (ReplayFast.packedGroup 6 0x21ec03f896301da22a4469889100de080415f875d05770f841f381851de50ac6026803305da09b44cb899f1a8626645e3847b154e2a7453a8a9b1b2e42c431291330e7e218449b85a30562210424b87bb15461b9415d84a722421e0441088231682064c190925885770c6418187b28563115441e8e67094d09be692826f108509f634b86a70d52004413e882d13d23494553842b08de0ad47e4427d877a1a9c354801103de34cc021869723d200d4087826d13322f1c692883f10861eec13784031e1610ac411902d234a1d0c608426f88aa09b44cf8bd90486129c54e8a7515360c64206873f070a09ba136d0951fc22014133c73f14f1090e2378fc90606129a120c04d100e26645c7816d226608367d590848417031488341b79ef22c6208fc441021e0ef40f7820a806b0e8c01a40c38b5219dc362407183de0ef41bb8379047608cc0718dcf0b961b8427184ff0b5213542b386c480c3013401986630b5e1e5442d8821135223fc66181b6807307bc87280f1220e39a421e81d1247242ac08f80c2806b00d48e4834b0fea043c1de81ef00723c2c21f836f029e40a40308a7d0cee0ac201cc03900e1082e41980f989620b8c86140c5a3921fd40788bbc80e3043c53e8061869629d469286970d3248a453d4039a3920d2c19b810f23d21ca45428061007201ac33b853b018901863ff8a7f264a018201cc4e70071018653c86ef057229ec681907d0c4a266410586f280731fcc3a1870d002626d201ac10f006a29e401c862514f60ae40878039006a29e43128a7b03de03e40308a8510020ef475f80710d8a167c2d485a71e16083494f8a7e841b2a149898d410f7a2a040ffd1371aae4e0485f927880e3043c34b8071021e00d401c8a7903de189453d86970d5a1aac0088bf1077a129c1848e6524f234943fe86e5227e479a07cc10f007200d453c862514f60ae40878039006a29e40308a85077a189453d865f14fa1a540ff80f91352348c4108a81262629fc36f837706f2373c119856f0ace172c88b80e281f3043c01a8a790072018454283bd0c4a29ec53e81ff0d2a498c0f780f90cbe200412091e7041a090c1368841130211545e384a71a460cbc184830304cd08363f587f106ee0834515823e84db043c0308a85077a07bc121884108aa129c18c832f06120c0c8dc826799d62a02121c10f00c21eec3de8a811e4244dc9c0927b1eba373a120c341160622443dd86cf0ffa141c6ab873519ea0ddc1bc8207017907fe2018f0b085616f4014856714ea26a41a08465160623e424b83e10f7642e454040f98d2e1a943598695218601c62158d2514e901860f7810f077a213c1834039821e00d41de803900c229fc07c8241150a31641bb8a270196085c117806f0486200c4cc8b8f00e21a1491881fe80e3043c038856d0ae6213c912424180c200d412089991006090e0878a0a8483043c53f8d05041700cc0268a7f04162f1c40e8a7913961ffc336866b057229ec6819313264a3e8c411899f132e350c4b090b11ff240ac4308af7126e3eec58c420b9d7e341207cc039077a0de407180cb021e018453f8039006a0ef41bb8217148e3c8c07c8b1503ff09cc54040f994fe01c45c789991f4501c69318a7d14f227842f28a850cbe47da030c039077a0ddc1bc82330476038c6e784e70dc21d0c2808c710a3900e601c8f0b021e10ac53a843f00c2383c759406189e234d201cc10f08822a142018a7f1416200c4cc8bc72626208a01bd097137900d608783bd21ca03c48b6910714f631641bd8a7508060b947858a85068203e42778a7d0bf617fc2da87f101d6197c2b98567046620949498a7f1d2a26ba019c071144a01845068033006a0e8c1d283cc806b00cc0388555144900ce1208997161e099c01986dd09e61d0c86a871101d608cc17f403380722804120899f17b20184506826700e2289401b8033143a082c39e8a0504da085c12181ff006a1fd44fe80f104f9090e50e82bb0f2a28a20ffc241133e2f6401c8a01041628144cc8bc7057628a4133803513fa07fc7f540358072280450e8241133e2f64019803700e2289439e826d0442085c133820b140a01845068121009600d450a850716b635643b386ad1e16419c5ba837c806b013412089a1181e266460b8071144a0aec51482670ba600cc01a89b70c52090c09b81350fc616d40c48d0724123bb201cc26704822684607899712c2266415d8a2900c228340388a25006600d401c874b072a28743ca87390706281408783bb13fa0e4c08c83c9142a18a43078137026a1a5c0eb80cb09964a9a1e4c267057628a43fe8507167e1a2c7c58a20872b0e9c133424180e2289413383950e720904403439580e22014512438380e228941c1880485770aec030899514190aee1338061141a28744278c670d1228847418a090576281419d83c90f060e521e4ca1d00e21ce451243958da201c45128267006e00d41cc838b11de305c48b8d990b563a8a15dc2bb1402099c3448061141a01748fb42bb80c2283442782670d123a0c5048a1d00e2289401b80350e7a0aec4fe83b91e4e40fa15dca1d00e2289439e8061141a213c13386891d0628246338a210da20aec50283af0676088c1058cff11890aee133868900c2283442781ef0d9a319c8fb80f1077a384c35b420b943a01c4512873d17a9) (q (ReplayFast.packedGroup 6 0xfac153491189da0d4a47bc5ff0bf6363c8fe80ea91eb1b9c6f848f1925a0dea46ac0f1078208e48c348d1a1aa17045698c7b0f761b7457e8b4a857b1fc415e80ea918f0dbc78a48c59a7e2a4a461c1d116e922c60bb8c7690e309dc438489f8dc21b8c071488b84560f92441ca6b0c522b1243ec193072921ee56d8399152521e609f85fa90ef287c41048718f7a2b6a3c9c5c109da30ac87547918f261e44176486d97020dc2430ce1524de2a0a42fd23d0c391d761198f088013002445443cba19e20c207cc851079607bc7ee80f88c7f253c4d7863f0c7a34943ae485d87060bb242cce6b158d215e22f8b7f17d22a3a38dc9db14ca1c6c545485586de0bb20f1c9df15961ecc54641a18fda41840d0806e806700cc0f14139806604e2098c0330261013602688568c9b0134019864c889f0134019844e905f00cc0268b08905b0134879481b809a46aa40ac033009a3462295c04d006614aa26cc04d00661362408c033009a3a32405c04d00662bea17ac033009a0bd2400c033009a24ba204c04d0811017e026805e8c2701343094419809a00cc20c47db8066013461947c5806601347db47b380660134408475d809a4d7a39dc04d006643fa394c04d19591c6e026803316b10606019804d03011c2e026912c8de700cc0269328880f00cc203424b809a00cc1254415809a105235bc04d10ed1a5602692a48d0b00cc0268cae8c8b00cc026886c8c8300cc02692868c3701347fa461180660134909460f809a00cc44546098066013432242cd809a00cc16645df80663f4a2ddc033009a1f120aac04d006605522ccc04d21091626026803317c510a602684288b0b00cc0268e188ad700cc2dd4555806601344ee451d806620ba281c04d00663dfa258c04d0b0912860198e5e887f00cc76243cd809a00cc44143c9806601342cc4395809a3bb2086c033009a0432004c03300110e4e0198858870b00cc42e4383806621521bdc033009a2bda1b8c033009a349a1b7c04d006635f2197c033009a2182184c033009a21ea03fc033009a01fa183c04d10bd0c16026887c80b7013402d4303809a21e217fc04d16310bb60268c8c8567013401989df151a29ec55592bb159509f6026803315224bd44f38aaf14fe31d456c4241885639e2105d1f91085047e7a1856704ad039e830897d0bf1030e8308d7e813b0d0455240818efe164c7df4071a3a644fa01cc74b0dca0aca01bcb03153d00d601c8507226e0ef408f90e5006a043c03884031e1610ac2d480372702128407e865f0ade147439b88051796265c5538b0f1ab900de15c87fd0a0e1aac79b8011018643d404087f3006d02063fe86170e6e20144cc8997178e2c3c620809c80e300e43fe8507226e00d408780710d2e1aac00880c321ea03f404087f3066e3dcc39b8805107e265c3dd8b0f1bc61cd2040c0390a0e43d41de810f03de1ff41bc90970101030e34b87fd210e172a040c83f0f761cd46ff90d7060901c6283913705720ef40f7810f245245e49c08fe500e2172c1bb8a27045e005c523808107fe320c0738c81217e030a038d22900e106de1a380b0834f072430f40b1809a00cc47d8341160634942328d5d1fde401c2c4810d00fe02c405788d3122e367c1f382c50eb9039e048911326fd030e98184a68063110486180f9006100e601a810f03de030c08f820b00da16a407390af0d2e142419781a7018a00e20d3c3bd04da06dc2158bf1094d039e08f820b0b52153c06181ef006a043c1de835708f61ffc32f86870ade09b44cc81b7171e2f1c48a83d908560d2c120851d09f2039c4128821034e090c106826684871cfc53d420d809a1894623820c84830f641368999122a2f1c23d8737034e2b2c3a18242834f01346d98bcb1042069c4ed8503157242140c2863e834f01340198bcb0482277c5619085205606140d38e4284831894120411f909e047a105cf0b0416030c0f78035021e3c2c1de826d13322f1c0db834b2556090c55b8ac3159634545624243806601341368997133e350c4cc8bc7171e36cc6cb82430c4a311c858827d14fa2b4c5668ef12266480481587951afa24cc64682b18b463dda13ec033188e18946cb89610d3218dc09c80fd15b2284c0a742439582140c55c8abb1a7e20fc4218d1706e21eec22a86e519d6129c15a8b6e836f265c4cc8bc7171e369c0db80fd029e032c121927117d22ae2121cb0f0c4a311c8588243153e27845534243806601346cb83411a4a3fbc7048d7d082906de4b08b0f1aba2a7c5968a9a818707bc13e80c31e161ca48f48035021e09b44cb8b0f048606dc6cb826f931a401a121c1ef04fa090c087803523d2030c785872904de00442d386c50cbe09b44cc8bc7171e0ef495582ed01960ac4565845115810bb61a5837f029e291c87683fe856338ec32f801110421e0450f8545113e119c90b81770cb909be78581ab036e0d2c59b41b7806601341368997133e350c4cc8bc7171e09bc5538a9d13a629d454d902b21621894899873f10c22bdc49b85a3240206da137c04d00662c3c47d862d077a0d046ae8fef08ca38e417f8b02848707bc13e80c31e161ca401a83bd011a34cc02181ef018647a4087804d00660ef4785824305da09b44cb8b0f133223ec316835704de0ac41a08d5d1c721194581900705ff03f45fb8d19029e) (ReplayFast.packedGroup 6 0x2e342e192f3079e3f9c0a093548fff20742e9878b0ff21d1c28382310dca2e344a18731079e1f2489b8fc68f171fe45dd800c8e83009c01185e88e2303dc67746e1a0fe172a2e7c9bf09c114be49285e2830702ac0c1815e875b14bc019438187022e442788f0a850f0c8c39141f3973e476a098cbe7025304a40988ff30ea6193c28382a50dc22e7a098c129050e1d1c3908cdf060221443274129850e04a40328acb026200348a14131850e01948c180cd15821fe47f98bbb156a4a0c54b840525a904a60948ff3050e003454b8ac10e2229c406c8a8503e62b640038acb22c22dc43138e09075a04c427c87470dc2173a388cf45025105c60b883fa8dc31fe43dd895b04ed18c631881dc8627177c380428786260a1c37087491c9a170c5a98d5915fa2d6c8bf86b309751b8614383130096191e3fc8d5919ca1d1c4b3428784620a1a318c309115d0a1e14386470e8e0c4c56587f910320f3c3aa864f0ff22fa44fd90830276182e34b901e850f2b2c1898a7103e61fe43a492e317862a5c3278ab5067202944778c2117d2420c09d85c102e618c4143878a8a2f168c02d893686271fe49418312878701047df43138e8e0c4c56585bf1ac50c4e3fc8819078a317c1c881f30c9e30a43239083050f1b943fc8bb70cea170418991a91f0e13148ee41f38e9a0a1c71f81f30b7e13cc82c85fb21961b84371917f181907ce143864d156a1d345c683910dde27cc3fc8ac10a6a096494883c30c9e2a5c19c82b90a2e1c442d786650cc2182c48588e10932364418188b7045207cc0fd85cb20811c463a68287171a14d41e18a9706722b043fc929114e20364326864f156a0e4428b85af0c1624e447085e91b22135c10b87110d9e1fc4820460b8c9e224442086cf1c910a1e3a0874d0ff214d4948828714e22b045658ab50c9e4b8c54b860b166201943c5c40501991d063a688d08c9b1d34143430b86164cd230acddb04d917c637084c70e190d361a68ca48b0f23341bd43b381a6036c42e41b1a3e249720bec0ef0765046e08d86891071046e2bc86890f023a94427811b176e17d404980eb02fa06c47288e7c8363174c39c8aeb1332305c48e910911d21a649cf8acf1eb21d646cc417d8c522c1c077819714c629a4677869919ce298208dcea5109e1a24272817d160e03bc0748197033a1bb46778473023636ec91986970f761b145d181d50b4e03fc7df417d89ca15c42f884d71d4a213c2bc87ff1b3a161c3da894b01ca0b8c173817d231a44d40d88737260e01dc1b6c049200106c63ff88051332305c4068c9306da4e7a0bec0e5103a492c1a981b102f9161e4418ec1158e18a453645798af2068c9c480eb213e377c07a45798d1215e49c48093107218a44ac80ef07ba29722bcc57927121a2478787f10b82024c2f887130c5225640778a691a7e29b22bcc68927121fd404980eb213e20e4314820912b203bc0cb8a5f07fe000453042df875e0b7a25dc7f10bf10ece1e39348863b15ac48b42df8e7a088c5ca41b385220b7c14940f988be001c56883b5064a27d44d1886b090e06cc60d87c30f82183a01dc65f1a6d001e3fc80f91f9a12ec534803b000e03343a08a7d0b0e2b3455692550766125c5678615063912ee0038741013e2ce218ecad3081600b201dc7f900763f3407cca8f000e03343a080768077100c00380cd0e8229f42c38acd155a495401d8fd1092e243c56788e5104e26e4547403b8e8229f4556839b000e49542018587159a00b456940078e8229f401d8ad30b0e2b340038a8f251208c4556400780761d04003800c805b1e5419284ba800f03e42c38741000e00b45568acd00762b4c53e857917721e541928faf137a0c722bcc007005a0d2c3fc86e5137a1d1c18840f98b0e1d04003802d155a0d2c566803b15a629f43fc80f910321cdc3ca83250dca26f418e8379204637a4756431d880610d466d8dac81f300ec3a0800c805b1fe47e640078ff2001c547802d1f9a2ab2016c587159a2b3c368803b0f162b4c1ec874114fa278c13b8bb9064a3e246d08db71306260420e841f12da2f1c48e90111042086c904887d005a1932003cacf0b0e2b3401d8ad307b21d0453e89e317721ef44f28af312d225bc60b8975136226045aa92e71a4626ac8dc8e710aa6108c18e857905da232c495829f000e14c201dc74114fa161c56687f9109600ec6d4935327362a3c55c8acf044627944b98ba111922ab497d84311b160b8c07c8ca914d127f63e0837a91932c9c56747418e8204842c38acd1192212c4288ad3155a1e549718a8f26ce412c6b3810322622052464c7f9256d1d0681d8a688b0f337c28b88511559145e2c3847b17ce145c56987f913c61eec13b86df0e82447c3968a8f048e4d9c408458788f63e9a28bc5170a6a232428b847b0b0e0f3a28bcbe715a611ec3fc89e3250629a428b8a8f07524d9c19c87b31016032c62a92428a2f1fe428b49dd91d20dba4ecc497159d272e9a58352938b0d2c666452b9df2366c6fc414d83ca40f40a6429985360a6429549c199e246ea4dfc05b124126f63fc834b056e3a1a4dbc8f10a65263649582ec93171e0c55749898dbe414a4bec34d2709255e1e090dc929f021c2fc491f8dca247a497c40706f5247e3e4877e909b21341e74829905246bc583491386220adc16e87b4854f)))) (q (q (ReplayFast.packedGroup 6 0x80c3fa90ab087a255a2bdc0eb17ae0a3a2bcca4b082b0dbc20a425f800e097c568447d83de01243a5817d099606cc037445d84721b8448443ff800e2b445618fe1157241841ee42ef800e2b4439c8795188a267c6a182ef08ba39c41cf8d170ab20ffa22ec00715a231144cb8b0f1332305c1cf85db068632ea177c7c105dd0ffe4f1800715a21ce46228999178e1e54411841d073e345c0c9899f1a86265c58783ff1ba60bfc45e8579049a0e1c23e845d0fb21d343f04579800e2b4439c8c45133e350c3ca8da1127a15fc17743ff800e2b4439c8c4513322f1c60b839f0f2a1f9468b88230dfe064c1ff42ef800e2b4439c8c45132e2c3c4cf8d431332305c4f1839f08f61e54177841f083a44c49b385090af21f941ff86fe8af30e7c1c390070fb6149e49f83708a13176c1a183868963176c12643ff800e2b445758999182e0b3c3ca873913c61f940fc83451a2e1bf43e2920910f90bbe6dc8998835b063c30d416188f60f6492a8405000e2b441d583ff134621ac242833b133230841b181891c6e120c24c8c9111f6278c1f0910103ee06b405582ef16c2058445388a9116e0c1c18482290b421efc29b43ff880a0cec0038ad107562bac40389f5159a29f40078ab90c4a2db4561818d14d10f560078ab8879f001c568862b006a29a21a8c4db0dee00cc44841438cda4d1c0038ad11586189439c907d13322e3c0288bc70f2a278c62488230286097e1cc83a5073e2a3c53480351559050e36a87e50e7241f44cb8961161e267c6a18625028a08f40a182cb16821f646e288c6847b18943f286d302861bca0a3c39f0e720c142c488b90e46050a0a2c99712c2267c6a18cf3203615ec7cb414382160e240df840c826b201c4cb8b7922662152033c339100e265c5878fef133230845e389171eda23741c5838900ce299c8998fb909621032033c8071342303c4cc8c21067203646548b9b026a097c03340bf86a248aa01ed0c90a0e172c311400fa1aa13cc986800f20c217fa007c7ed113213cc3a18c63017e26943fa82170dba30e401e85d110963c6c43083ff0802265481a800f0196448c1b28579168a4c5a01ec743017e226436e8c39007a19344c78143079e051c0a2813f130e383a01ec4f3261a22643f6874318c602fc11e904d1902032c64e80eb0fea1b7461c878110c20ffc0a187a51c1e0c5c01e80ef033a26b41ea90352286129c8a8800e82871fb444c84f3261a1d0c63180bf047a413464e85bf0b8203ac36e8c390f9a4abc4da850901ea16740a184ca87ff2264279930d0e86318c05f823d209a327436e8c39167a0c541ff8527009603bc70787cc87ff072c3dd8861134a1e042cf8c71007a0ffc8918a5b109a29d242bc22d0e8a40e2426c07714e51cb6766872c81d303ac2fa85f909de03a4037428f81d6253a0a6c049051e4c6c128801101ca05323e9c9110fa5212e5f0884d19bd209e06585fe8fff2b7c65e8a708ff747d48e547d18fa2199c33189db05fd1f464f18ab90cd60bfa26fc9a310d6265c587845d035e1212033c66d0cd630845c785e706ca0d8c2f081fb0842019c181435b95723084654800715a22ae431580d9171e278c1d885e709ae085c3e884db09722b341ad88eb0f02137a3e8c0d90c562e3c2f2866d0cd62f1c1d88c210bee0c0c45f82ed0fa20d8c76f81f907051f4631580d9076230845c785e50cd6179c1ad89170bc213823c9c93513751d4e3cd8c268043008401282708e9b1f442bf88230e830dbc20e82ec8e43266403c8155151d128e5348a9f074a46ec232834109462052370c89f21c5190603f88de8ba3256407788f6846f424478782371d7914d615b8cf704f6095a15cc27718350ace3fc8675176e17043c98d0b1ad205da13ec45f102109d654980d914d9082e34c806082832aac5628a7b08160e6c016406597d2299a009c5d30ff201946a885350c9a050400382b90ba21b743fc87bb04ee436400982752551050640e80650c9a1fe42e9878b0a6a4a0c3a6862d0cc605045e9820b238a2084691878123b21b84615420b8ff220742e980650e9a14d4326878b0cc64a0c0a0827d0b5e35441c889af135235c4472820b0672117c4488a6324d21b3c06c8ae284fb4494105c843036b1a5c15241418c5a05045448a8d10ae297a0a0c14114ce3f1453141418cc6036461b81b5155501961188065019a082c03b80650416174c0a082b9000e20743c591c3005226bc47282a5031a1a5c6608dc88417174c0a082b9000e20743c58065238600a45e380cd0ff23dbc54490bb0ea6141c22c926d206a2bb475c4141903a174c3c58065019a1fe4118814115222a243a39301103233144d783910f7609dc67886e50e5a091c71c4141903a174c3c580650462470c06687f90d624a0c06f890d028229ac531879508b249b452590d117ee06048634141867603640a08aaf0f2a49b45034141867619041d480271f3a277a032c231103a174c0a0878b00ca001c33187f904162f744d788e5128e417494180070ba61fec20d8fc51982299a105c81d0ba605043c58065000e198c2d78bdd135e35c43a0881d056609f434c80610415050640e85d302821d4c7f9878b0ff2337c283818d23c20a942e18aed1e0e1ad435586ad06a61fdc59080111dc209ec1864141903a174c3c587ff0ff21d1c28382310e42) (q (ReplayFast.packedGroup 6 0x2f947ad43dd800e2b44335855915721f5c1eac00f1de108f60638a8f159e0e9c4cc8bc70bee26ac69184230cbe08f21e5c1bf05da0bfc1b788db0a3a42dc52d88ce86ab1d843b186d70aa616044c68530847b2b3c0038ad104be06f40638a8f13c60e9c9cf899913422f1c6078d2319861a5c36281d703de08f42e9882d0a6e032211eca6904be001c5688ab924860d6c31581330b564d1c07e8f12837b001c56880c7151e11ec2cf835515a6097c1d38999133e06f45e38d430d7617dc11e8acf273e1e144d58d230a6e1f7452d8423159a233c53e88db07ba1f4211ec0c7151e0d54569800715a2278c1d38721153e06f435d8999178e17dc35a899712c22c3c0a783cb104620842018423047a0f547788f21001e2b0c55c87d11b662fbc3128ff9056340ac1bd423d8dca0ffc12f800715a2278c03782b1134e0abc0478d471b02238c1fc8d57244e1e9c19b8ac3157236cc5668ef11fc644cc731823c87ff15b466c43d58b3e001c56880c7151e0d5456983a7133e350c0a789e30e422a7c0de86bb07961f8418c825f1f2e1f0c3e08999178e208c2118403104217dc36086b50b4e129c3728d9307aa004496c89c9056a00e496483f91f7e1d0c4bb43d58356059c1bd83fb035207543e887ef027e356406043a784be0e9a0dec355000e2b44569825f0b3e031c547847b1332267c5e38d430bee06f4567939f0f0a125c66187dd14b61a5c0df82f314fa233c15289dd11b106f61aa8ad3018e278c3908a9f13322f1c0a786e50796208c20181bd03da079c15885a50ada33e2158c06f134e0abc2c5854902f60ff20dec00715a20d5456980c7151e26645e38823080617dc4cb8961133e350c5c7825f0b3e053c25684ab06320ac43ee87e10f861cfc53e83c71e42003c534918f03790f2e37287810f2a1ddc566858b1b0234d21aac0c7151e001c5688399029e0f2c1e7800715a2213c2cf8355095a07b435e806f10761eac3d78acf273e14dc56643cb8b3e001c56883d5018e2a3c1cc884f065a362c1e783cb05610f560638a8f000e2b441cc884f029e2ce421889950562475a168c84f16ca319425481ed05a1053e0038ad1018e2a3c1cc814e83bf213c3478d8b0d1a110c6f9414f829e0f5456980c713c60e9c3908a9f0b4e0b5a0a7c14f03be0e9a0a7c00715a20f545698455018e2a3c4f18493092a0e9c4cc89970e422f1c6108b0f153e17dc420849710862fdc9cf87c30dca0ce4803922d070e0dc41bd881501fa091c5c08a1b0212181c3028917040210fc36d824d09661cfc0a78c19019604d41b28ab9042e02fc07243a7800e2b4440289f5100e1cdc7788a7d1e420ffc1d391cd231d077e0038ad108aa031c5478997161e21043e18339200e48b440a8a1b03de077a1eac3d508aa07f4427845516ca12343468baf0d910f5622a81fd079f16a45b243558d1a15b441d42d788de38720fec497109e07f2158cacd0632001c5688ef1100a267c6a187e10fbe1e043ca939f15a620ec372877905ae362a0fec1fd159d077e42186970d9506f655c825f000e2b444f18ac31b66041490081348287001c568873d0193003c56640c786aa097c1ab847b000e2b440ef8805132e2c3c1ea8a9f0c46031c372845508de11c442180110192365c0de84ce81930d5423d835703be0f5431180c708aa2a7c23784710022128c55c82b114d207bc1e7800715a2097c40288430d2e40ac4cf8d4313322f1c5c789e3102a16b40a181350f3a341c411865f059603243f042b1800e2b4412f81df100a26645e38757079e265c5fb902b161e267c6a18b8f13c6174440a836f00fe2cd408385ad028624cc4608343071a04d4126879d056117463728d970206133e561838d0ffa4af2251c00715a20d540ef83d5018e11544218697153e11bc238801122da29a42518d9720922b0a251c00715a2097c402899717ee40ac5878999182e278c40a8371166a041c31487e50fce00cc7dc84b5001e347456643d5800e2b441aa825f03be20144cb8b0f13322f1c4f183d908ca0d046ae84a317ee401c07e83bd03de31342bc8ab8818f001c568835504be077c402902b133e350c4cc8bc706ae11ec06387fd15862fbc6cb836f120224cc1ea8d071046064c21280591f750f560038ad106aa097c0ef880515862fbc8158d9706de26645e38b8f13c61e543ce879b159a0bb40a183d4818f2a7c23d835706aa077c31189c5056a1b94582842b19ee0d2c0038ad104be20148158999178e2e3c4f185d10c022fbc6cb836f1202254c063879d0f360bb435c8ab902870f3c90040c786ae188c54f834b000e2b4412f8805133e350c4cc8bc71a0e208c0c9842500b20b2c167866f0fb2050c3dd8acd1a9e438426780c68c47001c568825f100a267c6a18999178e278c567939f0f0a26ac69191b91f2e064c16585590c351746215800715a20d5412f81df100a40ac4cf8d43158617445678785092e330c2edc46d2036183a2e8c34b19ee1b948ca41df800e2b442e88ef0835f06bc0ef45d1800e2b4439f8a7d07030eec1c0435595a627a45678995159a1e0c368800715a21ef42e88fa306aa266460b891d193e4b9c3b08497198601542ab84b70a620bdc496851c8ba32b4c4278441079e3a9455c43739ab22d6c1b98d7e89472a7c587800715a2128c1a08fee8b4316a4912458981e2) (ReplayFast.packedGroup 6 0xe7c5758997161e0bbc569845500fa3564561849708e62b3c43186e516461ea4583811b023220a454780a514d1046e3f687f5122603aa035c037155a2ae40078acd00d601ce53e807305de2b4a039c00715a200dc556839f001e2b34575899f1346350c4358037155a0c940038ad10d12050c1cf807d26ce3904243840303ae20e4362878124ad01ae0038ad1006e2ab41cf800f159a01f46ac82ef15d62b4c4cb8b0f26ce01ac07e90ed1466325c54f8bed151d01ae01b8aad001e2b341778ad300fa35649b38497159e01cc349806a80e7001c5688037155a06749b3800f159a0e7c5758497159e1b941778ad3134621ac4d08c0f133e350c4cc88fb02763bc42d485a70b3e01f46ac86c10236120c18c81bd1c420c5c12987cb018e01cc1e941bd83aa055c6cf8a9f2122059c918411b8dca001c5688037155a0e7c20188390f021f847cb84810f76046c3f68d5f01d5046e0038ad1006e2ab41cf8ac3242a20a4065811b13a229a20cec00715a200dc556839f001e2b3403e81bd15a604ec36281d715d6268c9b3886b092e12145678403246207840ce80390fda48520dec037155a001c03e8d5915862b444f19367037a265c5fe8b0f105e210454787bb02a229a49b486291a52226c3f38247263a0a320dec1bd000e00dc5688aad073e01f46ac8ac313c6201c268860514d205445478649105d06f601b936e829f097c0038ad11586278c9a38625129a04d2063c0eb21460a3a03ec037173a2ab2035c00715a200dc5568a9f02c22a3c1a0839f15860bbc5758ad31332265c5878cb114d2457c2958151159e36cc712402f8836204419c802e806f01f4629807d0f76001c56880c7151e278c0de81c315a6097c0a787950f0a1e743cd8acd159e00dc11e806b0f920ce40f382ff03be21020f3c6df02fe108c0378bcb187a45d439b82171b021c520efc07d0f76070c56981ff029d01ae11e81bd03862b4c0a781e703de031c547807d0f0a2b3c3dd8795159a1b7c01b81df0f361e744f1806b157207f44cc8bc711ba209442082ff080633dc144856723361eec3e4801108d60a12144c1c315a6053c0de81e703de3752142c9030b961ff4812406b80da01ac83082890d8908f60de81c315a6053c0f381ef00fa1eec3ca8acd0f0a2b3c36f80370f361e744f1865f047a174c1ca86c51a1605fc142806d0513158c27b8f4301d50a169038d6c847b2ae403e87bb03862b4c42089e3029e1e743cd866d05fe07fe0de81e70f0a2b3c23589030f9207fa0fec25f000e2b444fa8fe114fa0a9456141e7800e2b440638a8f00fa097c3c28acf0f761e5456686df006e077c3cd879d13c629a40fe81e70806426411e828515723ffc5b689990fce0d6a142c5d309ea0e54389870d042e1cdc5da8888847b2b3412f800715a208f45e584f51ad507f65348acd0dbe01f40638a8f0cbe07f411e8cf720c203ac157917507fa16546c092ce847b29a412f800715a2278c55c92431ffe18ac5cd89990b622e3c5e385eb11ba173a0fec65f000e2b440638a8f080642644128687135e2ae45fe8ffe83cf001c56880c7151e01f43c28acf0f761e54566803703be1e6c3ce89e314d2079c55c92431ffe18ac4cc8b8f178e30841ad88dd0b624de402d881f124213842f541e799ee03ac57241df8f920b5a0e1c1bd109e20c442781bd1b16110c41941bd800e2b440638a8f0f02053c569884f037a070c1d783b114fa29a40f781df0d8d06f63c0814f15a6001c568807d0f76031c547847b1332267c0de8c171a8607b45838959159e2b3477889e51986125c65587d9203606fc1798641119d070e3c0814f15a6001c56888051de231a44ac41bd8f02053c569884f000e2b4403e87bb133e350c0de86c90b3e1f5c4ca8ef0837b213c3478d8b160e4ce465c8ace829f001c568807d0f76031c547847b13c6097c0a7873f1de229f4152800f158636cc55c8339037a3f8431281ef009236fc1e38d33132e23ac07e81ab161e108c2108eef026906f655c8db304be001c56889e326d2454c033414f84be001c5688d07100a26644cf8bc71a8617dc4118423079504ae18a81d30b360042064c3391fdd01f60038ad1018e2a3c03e8ad301922b3c09583d90862265456686d10f064e7c0a78ccb1d822bac41f821d044a266448e81fd1eb22d5417b8800829f01f4569884f037a031c547800715a20ebc1d88a7d14d2077c912412b81922a7c7358ace819301f44f48ad280fb053c0638a8f13c608f41d389990e422f1c6108a9f1b2603242fb807c8193097c0bf8423104a208c46e81910f021e5455c8369159a03ac3e982170dbe353c38985b9038501f611e81bd029e031c54789e3074e26644cf89970e422f1c6a18b0f153e364c06487810f2a2b3436f87770ef20ad41ea807d104a100c04d83fb06a617c42a18af100221c4c0f382a905120a14253409b856a0abc04d80110a72413c382407d93c61e6c1768bb105fe031c547865f072a174c095807d108e1a5c35185ad06b642bc534412b86f615dc3e080110256240a1eac0071cb62b42064cbc7182e001c56880c7151e11ec41083cb0f821f0c249866b0ab22ae472d807f11be032419383d50fc103260038ad10e7e400c0644493800e2b440638a8f13c60bb41eece5b06dd0f2e0038ad104be278c41f884107ba0bfc1e5893500fa))) (q (q (ReplayFast.packedGroup 6 0x1fcc1a581c91e361dfc04c8e1f16ce094c892825e832b364c47187791f66424484c87f30dd602e4810412b8ae6159c3bd40a3810204ac4f880a2825702046c980eb0bf1028e0408d9301d61fe43728f8720d2028c2fd40818ff204ac1f980810dca3a1a040c5830ff23c940f085c102563c0c1f982d7033606543768d0f07ea2d5c040858b0d89078609583f50ff23c942e083f31a1e1bb40e58063078504ae3fc81ff047a04ac79282b719de047c12282571e86043480c85650ac60b5c13d8e2f050a0784393906a850b1fe412887491032363405f424583fe04ac677811f056e1bb4122842f091e42642468b1f0ada43043644245825607fc15b86ed003601042c18fbe823f0adc2de811e825708f43fc80eb0256091468786eb07e20a1423a80630efe131c2668f5f142e17ec698861f12d61acc09f8fc0850b1fe46d487f9048a343c1f886eb08aa4b7c09487f9048a343c375812b01d608f40ff8455098e489c50b85fb0cbe032c12fc00724a6094e2948c37216a2abc55587950b6a1a6442d412b848a0b5c3fc8d0f0dd6150c1f8877f0256163c4288eaa848b03ac3fc81fc847b1fe41a58d0f047a10ac6288cef017a480a11ec7f908aa08f43f880eb19de10d45d48dd0847b1fe41a58d0f1e4a44fc6aa9203248a073c11e8063048a0abc1f48cce848b408c3bd90731f6508f63ba90231f66159c2b285fc83ff1fe42e086750cb6151c0fec6e51f0d079e229853483c302fc95c824500d248c205fc6ed017d077e7d982f083b3008c012836883af033455241c59b1e01ca0e1c28b1f0506c61118f8505be0d840c7805e821b1bb452140ad815a3b1a058cbf7068202c4001810c833b1cfc13841618fc61bdc4e6414f867e0e120a3c7fd0e5504be5b182ba8207141c620410188560d2c1be8379077608fa059c6ed0dd61dd42c985910166408a07cc1c1095901ae2e582b7203100de67b8875039a066400b4007800e01ac53e4007800e00dc556845f0c0203e442140dd8a2a121a067c2af1b1501f60ec8103026501ae003807d0549001e0038ad1029e2b4c0b08a8f01ba2b34035873f14fa033c36e87af1e39033e0b08a8f029e2b4c067854f1cae0374566819d1b163c3c4ec406b82c22a3c0a78ad301ba2b34067854f1cae06740038ad100d62b0c24b8acf1e1e197c6c581b1140503760b08a8f029e2b4c067854f1cae01640038ad100d62b0c3129347006e2ab439c879709ba200c50189cd1332267c4cb865f0ab2032c60b8d43161e258449e87d70f1a1bf43818a7d19e62b3c3f286d5042e089c918837f116647bc1c88a1b0a05033e0038ad1006e2ab41cf80dd0f02001c568806b1586189401b8aad03863bc440189a310d6265c587899f1a8626645c78c17159a06749a389e31f5a051408080cf0dfe0c6c0a340cf800e2b440358ac30c4a00dc55681c31de2200c9a380dd0f0205144d1886b033a26645c78fad13422b344f187e50daa1b4c8988d9506120dc41bd8645115222bc1c28407019e121a080c00715a201ac5618625006e2ab40e18ef110064d1c06e8781028a268c435819d13322e3c7d6899f1a86305c4d08acd13c60c9466a893d090e04bc3f286d50da61f0c6ca830906e20dec45488af070a101c067c1dd019e04040b18886825f1bfc18d851681bb097c0038ad100d62b0c3128037155a070c7788803134621ac4cb8961133e2f644cc8b8f159a05840a78ad3033a278c7d681d70cbe362c69b8451057e136c17f8303115a22540e28a7d064a121c06e80cf025e155413841c593322e3c035800715a22b0c32f84510196053c5698161151e362c3468997161e00dc55681c5046a11e450d8a33153d075e01b8aad000e2b440358ac30c4a070c7788803134621ac0ce8999171e3eb40a78ad302c22a3c4f18905153e27fc5258d95125d071632f8d8b08a2111c06589568387001c5688037155a0e7c0b08a8f029e2b4c0ce800715a201ac5618625006e2ab44f18fe11332268c5c7886b13fe125c7d68acf1b2a191424184031e1e197c6c58d370363135c73f4161806e2ab40038ad1075601ac0ce8ac30c4a3f844cc8b8f134621ac7d68997161e267c6a18c21182e053c5698161153e325c4f680a506723a7408484990386153c7ec81b1247622ac45681c513fe125c125836f159e29f418f87c3046e1cdc3ef41b1800e2b4401b8aad02c22a7c0a78ad30386153c848806b15860eac7f089991842268c435819d067212644cb8b0f192e04244f68625171e3eb460b848708b60c9453e89ff092e0dec56781c51e1e1e8c36f81b11b1507160038ad113c62b34778879709b1070e035800715a200dc5568ac307563f844cc8c21134621ac0ce83390932265c58780a513da18945c78fad13c60bfc45681dd090e27fc322414f833a097c01b8aad000e2b440358ac30c4a201c4d1886b208e26645e38d952262053a0decf9501b61bec20c419d806e4d9a0a1c8c7168104ee31284511232179c2ae84db05da0e1419f8670823712bc64b40a9932e2c3c64b8339134621ac4cc8c21182e12141b184df024602a40ee84d9115903a6830807381d6428c074406b9572003c5668037155a01ac3a5807280d72ae4035811b006e2ab40078acd05de2b4c09d845500fa11cc24b8acf107227248488477038a132a08dc00715a200dc556800f159a) (ReplayFast.packedGroup 6 0x1abc00344a38d52001a24ec6a7000d126e3528006893319ec00344958cf2001a249c677000d123e33a8006891b1514003448b8a8e001a241c53f000d12066eb800688eb171c00344678b82001a03dc66300f50086010869481930e640644075893601d222ecec309b11066013841888b74c24788428fa3920a3a04fc0c5013d105e2d988a087570eac20b44539cee0652221d103032910be9708194873b17b4094407d873a01f21d9c02307650fde73c8de887eb1fc426943f3804e1f121f8c0250e150fb6036908a87d33cd40ca43d7a1ee05ca120c34b04810f56372849c87a71d448e643cb87764a9a1e2c6e519310f0e372899c877f0f0422e43b1910604a2134c26903910ebe3488ed88487090c0b943a98f4e18d21d3c6e30b890d8637490c886b71ff495f416d82da0722198c88102e10c6e36e8f1c86334c1c0a04317a14e05ca180d33f03810bce96b819485e3491c0ca42efa4ca069a16cd17702510ae68f681708567311c0e442a989ce3b7214fc659000d0a6632e8006828f1b940a3428f80de45a48a4913d047d003600687fe851b003443d428b801a4c42144c00d10c10a160068dc0813b003404e404d801a013213dc00d1e5502de00680b684ef0034245425f801a4c9212dc00d21f5095e00691de84a7003482a424f801a4332122c00d226908f6006918e8463003467e4211801a448a0ffc00d101907f60068c6083e7003471341e7801a0f5a0f1c00d10a507860068a82839300344f741c1801a2aca0d3c00d15b506560068ade82e700345644171801a2afa0a0c00d152904c60068a6e8253003456b41238456093a08fc00d184a4cec55940df8b521482066c35302e1026e3bc809b0eed028e1a08f9a8057096c015400d8462003204fd1c9245213fc4618b66813345e446190f4803b1d8414c875e8027243c0c5848717ee0214318400d8262004c04c800d003a4b8c545401d801a04c4009809913b62aa400e903b14c90076098801d019a037c48688ef081611641d484850752357409187b2801b04c40098099003a03345548a79001a2a2c06f890d1e75003604c8131103a003204cc09f01464b8c00e80cd0ff230fc81d874923320e4440985ef0132141c5e787bb03e50266098801d238620740668aab13be2a34533809901be1a140918d208147027c3fc8bbb013e007408f9199014640ec3fc85c1161619d40b98f1b112e00e208fc01d23323e04051cbe9000d027e1988be1013e003c00e80cd02621fe41e29199023e028c0a0840b14c639ac8dd8ab111de2f1c6ba867f1a4a197c30580068147007404f9199078a003c0668131023e028c0a0411f813e3e8432340a3823e028c52e8a7f23763d54980411f94c62abc8dd87951bcd028e0168cb714d62704487409f801e04c400e80cd23862f841c886b114e62a2454884590059020610482d8806f161c14f401d806e028c04f87f1003a2f8411883be806f020457e801d8e8e007401b82770ff22f0c64940f994ee4c7c558401d81021fe46d480370b8219d45db82b325f2248c45887b10d4e1b9c262801d25e5027e040834b013e3444003409f806e1fe47e691090c5a1fe40408fcd013e00dc34c927d0b2e00fa051cff30e9202040518e4d17822bf2051c03704ee324c0408037056605ca040c081002604c2040c23115520ae401bc231006e020436f813100264e6c3fc8aa908be08443c592910e360c0455b40818262004c01b808102962aa422f89db0dca4b8c5458811048e2ea482840818262004c01b8abb273629e466f885115524a240068a8a80e7042421f4037810201cc07588750b8233dc0cc80170382047c01b87f91b521b14363885101463ecc2b685631e85028e43a8cf70332079a039c7f903fa028c04087f91a1e1bac1fb80730efa131c07c89f11e3103e605187f91a1e0fdc37580730efa131c1a581a70bf501ce05187f91a1e0fb41fb812900e61eec04090a313e215cc03782e3032a0724585885101f205ea0e4cb0b1925065604080a30ff2343c1fb90a313e20d2c583812900e61eec06580a10be63d145db819481471fe4039808103c2028c3b683fd05d216f459185f509d213b43dc40a38ff2020403981e11a1e028c0f185fb09d2072403741e38ff2020403981e10146343c1a581a7819602843fc8d0f069604a403987bb1b52119c70f819581321afc003412b8b36163c36240a38ff2020403980a303c104a603980810ff216fc7928129025605ac0f0412b8b7e028a094c1950ff216fc7928073010204a40379383034e04ac0f0c3530ee23e1a095c7f9025201bc68784e90a7a04aa0d3c0b91a1e1bac29e8d2c825306543fc85bf1e4a020415781a70bea35fc09481c98fe60d4c2639174834f1fe404085bf032a066c0d38f990fe60d4c8ba91cf099a187c30c85c910f21acc40b41a78ff202042df819503360fb4687935683370abc1fc83fd0fe60d4c8ba8b15099a069a0cac7f90b7e3c9403987690ed63a1c7c384e5025713fc4e540a389ca285a04cc1e3155501ce0408d9301320abc0398099055e418204cc0811b261fe404c80a30fe64a8c1a940a39a1e05dc20040998102364c3fc80a3013204a668780b90801026604c80811b2603ac3f983530efe131c2fa40998146032c00380810ff2197c4f885f3025601bc0ca82e9160e383c1fc83fd0252)) (q (ReplayFast.packedGroup 6 0x12ae0f7864b07fa120c84c80e100dd0ff68cd8f4300221204251850287f7123429a8f430cb10e664e486e5021a1ddc246848b09060b5c008909901990e3e3e189fc85231b943e4865c827b11143bb409787320e3c54382890a1a2a5c09e84030ca20a2c1c880490e96063454681ef1b7e059c6d7847d1a6643b416c8319095607441fe879513260a441288097207a149429184c90d76139427f854305710e3e1cc8651051206345468049071e0ae42868a97139e0a2c1c881ef07f634cc4cc899703562f1c858857888fb01240c6914d1a65059e0f78166871f0d04144839908ca044c32888411a4a1eec76786970dca0634546838f17d223f4233848f09fe496c3bc438f99e2194414581ef06820a242328391009236fc69980fd03a20e3c123847c8a1b04f42018289022619441458451909e3f7441d832d1b151116241806e827b1144222813d05121944145839103de01240be8dbf031a0d3e69981d1039e132c037834f00ea4932228c74b051105760dc837b102a057431d843f11251116007813c862f330c146413d87320c5c54b865105160e440f7884f027a21045818455150e10c425543d3909e125441d431785720f4c336866b0ca20e6414489cf07f626644cb8bc7104640ac3ce82ff062e10468588d9706f50fee328828b03de0a241cc82b907220634546907d02ce0c621e9c651051607bc14482b9072220944d78d711b5e032c2288317831a0c5a089c1130ca10e5e37e87030daa0b3c1f8435b8d5614341ea917904a2172a07fc01101fe0f0a195c10b02120132193c7c3064d0b4634c85b50eaa065441f8fb110b61eec3e187c10da614a44fc8d970a9e26da093c127072507a60f781e90f61074e2d6818d02e502d60ab80b48227044c14582890722074c154c18d009207bc6df8d33229a074415485bd249a49ea154c74b0d8e1b1403a85a9249a1ee20e9c11305120a2c0e981ef03d3213c2d287b50ada17ca0e9c9e9051503860b78cef03521204070848b000d04f64f48ece8227044c09e8e0f05120a2c98781e90722059e0248daf1886215c8bf8501055104f6144875102260a2c144930f07a601242ce89950f6d044e1c8828b02820e5c098858d0226004414487450bd5044e0a0839702620a2c0f782d1032a0ce42c68781051209640d581d30226100c41189af19e204f43d28e0f213206640eb84650ce6210c5258bf70d2e0dc40ea8b8101fa2d8c1c7413d85a2044c17485bd02820e5c098828b051a1edc661856d0d2e42ba089c28b051216340a0839702620b440ca81d303de0e4492681131c1e01bc14692c50ada2ca4661411385160e440a08397026207bc144858d05a206540e992af022605cc09e8b030d7e075c24c8648827b1d143dd8173027a119441e81d702ce4a841fd80cd0fde4d8a09ec84317d21a5c24c816909fe06a40ea8481027a215a0e9c1ab06721e0422a82d703a6075c2088bb321a619cc42189af092e21045fb8a4b11ca069c3dd830906f6383c45488cd06b605fc4ae817306ce1a6474042d182820e5c098858d05120a2c4ac844505a2213c7ee832b0022073c6df42d185161eb4144839105a1044e0898c428b4b0cb41748fdc8b1b0e4414582890cea4c3c0f785a5051a383c02487510b4e36bc2c68b7a8b4b19d41458995261e1d549578e6d0b4a4c3c14483d30515169603792c50b4a42ba33ac28b02820e5c09881ef011e0a241c88675009234ca33ac28902820e5c09887450a1a044232ec48d0eed196e037816f09fd0d6e3a2835b0ffa436412885cb10bd196632584810caf123432ac49d0a0513de27b80ef0185194e241850282a7054c77486c6812f07bc024818d04a2140404b8d328be7213c6c586cc8a4b012485785250a3e06942f9875101f62e22328d30f02820e5c09845e1892a1782326c17709fd192e249849900dd19260ba84a30c8f0fec3fa84fe8c3f096c30f4635892a2412316c1a70c5a096c24b462d8c4615340ca8781086235e2266c4cd1e65188e0eb8e6b034d115e0eb81c108ae187e24b81a68c1710140eb45fd86f20df411c81e68bdb135c69a45eb80924d122f0c4810a05174658181d68b9f1b8c6c145c9852e271201bc2f7006d171e0bb92448b8b0de41bb80f7010111a636e87430ffa1d3c790850708d1170623a83ee8b73096c42045b18f121e1c176459ba43e0d322cbc5290a050206811830d01011656046808107ed12a6419883109522d922c8c3db1091163e2819185000d162e739899b223613fa2c3c6e90dce03922c1c1410516404a2b9c6e922e5156e4c58ab08aab2b1c3c28aca8aa72b1c3c18ac48a9b1e140d34549959606542268ac08a8f1d0c36e85071ac241e22a2c6630b5e2f1c48a880e8a87189480588028a831c34389875113490e6e1cf839b03c114fe4018999171e15f47ec8cc90c1d14f63ec855b0fbd14ee0f584990d8914e65558301155216b46bd45378fca178222dc2f308b5105e31384168137043404d452d8fde14b21eac7fd07a914d603492d2802f18b400b417b8c5a05ea295c62d0a911486316854c800f196c00345038caa001a27fc657000d05de0bb80068293052400344e18a82001a26fc67d000d1366340800689a7192c00344cf8ca2001a0b4c169000d05be0b7800682eb05d400344c78ca6001a262c53b000d12a63418006894f) (ReplayFast.packedGroup 6 0x5641f14523892a148c241848b212201bc16e816f19dd033615b80cc8a472d5c2f045218dbe1e8c1fd849509760ff424190908a2710fc6bd44bb892a20e206bc66501ad111e24d849508ea140a1d7c8391b161a3c155436d802a2aec54586d1043b0a2c4028ccb1332267c112821d123a350c103433592b220ac0b78646820b041409840ef81de18d2103ccc3092e1ef480d81bf040d0b9655e8d3f156d0b8690f80f71f250b76240864c83e32abc5938ad4829f0cf40a741c789160dfa0e2c25b1085001600284bd0b09068e3fe91790c3a142c2b9923c81433c6c0508cd083032bac1d8880681df05bc4ac40e5918a2a32005c00b0302068c3448d7f1ebe139407280ef075e01bc58386ed055a1df480b852b093635620d1c0a90303068c0c08173038207147e28466838b002c34492150bea07c407784e52462061c07282db0dda4dac83441a38c3e060600581c700ea1a2400781c50302068c81a919905ba144c23342dd8d12071c90a8c030bea032c077806f09ca48c417280e508060b84225873706da097a0d1c1f108ce03ac0d1809283e31a4c601882921250606005800f038a04840e380750d122a445448319224a2a345758999134623ec435905b13fe119c90a8c03019603bc9188403212212148189035226206041f141c58d1207140bd81f0838b071433c8466838b002c3449215180617d4848852309ca20e417382dd06a619d407240f59d9e4e2a005c1c700ea1a2400581c104b603d40e2817281eb050419c81310d1234a44778c21092e2fa40d38467242a032c07a860b06c5002e0e386890016071620780a901ea04946dd40a9824a4422005c00f038e11244cb800b134621ac58789991842305c22380750d12071481a9199066a48cc5bb806517d21ce45468aab153a0eac6bb8405192a02a20e2c0f50bf24dd407581a38d324a8207acf1b0976068c21c80f5038912ee9188cef00d20712005c4470d12071c23385f5242a139478d800709fe123434b84a3002236ec00583530619111e0e38679088d112696e911d0e720ec2223c68908ce17d490a8f1b0cf9002e2338689212215945a4800b1ece001a103c03716a9071e1038e570d2216940e343df87be190a0e3c1c7040e10dc8cc8449088e17bc25d81870a272fa404944bb9cae1a4421b84670906163c25d44cb8ffa25f20f8c4670b1617e20e3c2071cae1a44224844709de061c2d4857b08ce071c00d882b0aea14842c9808f03e2132a25dc6910a49081e34485eb018a03c41be863b0bde437c7f592310bfe12ec06393750fda119c10381eb03521afc87687bb12be144c39a45eb8d1218ec91880f30bd6485233bca370e0518ee33b80f10c7519de33b863a8bd71fd407585eb213919f60038e7309fd18ee344863b018e17e42ff8e0309de32fa33bc6770cf71a241b942ab8556492c1fb80168cf319cc32e8aaa8cef1a2433b817b0b17119c2c7858b0be919de2f78689018e03cc33b818708ce19cc04946778036472411782ab0ceb0fdc7c18091145d0a161be822f06fa08d4142465599ce3a7a0bdc17b156234fc555417b82f62b1c6638a9c82f72fa469f917a811b006c7c9817b011a37341fb44e189c21952339c699221119765938ac68cb324746de8fce8ca315ec037463ba13e4e222f7c68904b617bc078894b1afe119c2f9cbe902e517be30f825b0d12031c2f98437088e11240eb81870bde2fa423345f38036472491880f306fa17ae1bc822b03cd1696078934e8b1b09cc557456d8736376c0e0435992da2ff444986ff06b2201204ac1bf0129159623385251e36001c27f85652195149623385f88a471ed40378d8f0bf2068c41c43f5a06e075a1e7cdc303c10dfe27288f4805700ac1c3434f891a140a18bc6dd0e86141c83142d9a3922d4404342b9a526163c1bf428da20e1fd47f542898fea2d44075424f89061df20e9c6631281074698187cd061e27120c2c42b0522272416b801102ea34320becd1b02e5044e24586eb0eed025e3748d5e80eb025c328828905160e44292807502e202f60be818d0e9601240f7834f1b7d01d604b865105120f3c292818d02e61d2c05e827b0c5a0a340ca804902820ce4145839103a634fc18b88931f621a5c4d7865f03de11f4363824f1a6601d432440bd8a4a061432f81d10d2e025c32882890092044c14583910e96063437281730d3207bc6df847d0d8e36bc69990ed00ea13fc92686490fda0fd405e81d704a21cb20c2c1d10d2e025c1e7819502820724328828904b20a2c1c8852505b21e540c681730d321a7c35081ef1b7e36bc07e90ed2056032c1bd8371170206140b8848f08ce13fa0c2c8a5104226bc67888e51ae226a419c85ad1f6217a421f90710dee21fc81f8367030a058a0e8c6510512063404b83cf032a1944144804905160e440f78dbf1a66073c0e885230cbe462c36285a90a4a1d2c03a924d00de05f415c86631a4a03840eb45258ca20a24145839102cd148e328828907220a2c04b83cf032a148c3ca81670251148e04b8173079e050419c81130ca20a241458391107e1eec69281670dca075c16c82d107310f3e14582890ca2044c0e6c84f08a249dc1e7922481ff0a44241905f000e140c0e680fe8a3b0abc8ba82d709a646c2286c48d05ad13262328672845b40ac41f851d108102fe1168251017d))))) (q (q (q (ReplayFast.packedGroup 6 0x308418f86250b5a04ec0de805e863f0c7c54d42c1873e0b0209ecb07027a01b490542c18646365424a907d134621ac4cf8d4313322e3c60b86250f861f041b78933071e22d4005816d233236ec7d68d77081a137429f86770dfa1b5416043239b2a0e3c0058a9b073e05b45758999132e0c7e587834112c628cc0398916820b05c40b985ad047a0412187c53d0b0900160028173007e10ec177c25b17d1001601f800b000a2abc555830100162aa439c907d132e25842d689d708761a647fc85e084eb157c2b08cd2829f16bc5c78c17122e053c26d84c30e0218bc1ae40f9890615d2002cc1b07b200fc3e087c301f209d41778ac50c4a16b4145843b100e1a644cc844d122a02145f4832f000a38c2177c7390f861f0421d85af010a0e3c03f88c11f8a277c546828b15d626644cb8c1718423cc458782ef14f6088c874843f272e0e4a177c259049a2eb213ac00b156e3f1421d426b94f2445413540f9807e03e413a82ab9f8a2b1213ac275007e03e415586e5019d0aae3c08b0702fe1f0c3e0808506de0e7c39c85af15d626644cf8c17171e350c775828509ba198433b93270bd109d601f80f900163f1455b40f9886e125431a80f924621db40b7902281f310dc1a584950c6a48c43d5816f0a460c346fe849d002100fe01f80f9027e115a0b2c4751aad0516283909b24d60a9209fc2750e7225440b28aa3028a265c58786550d2e141c3fe82a51fca483c1da8c4081f300fc005813f08ae0aac13a82ef1562156c14580f885df059455e8ac715262a8c8bd907d0516101442189990d32308447d83cd19890b065a0893d0646089a09fc03f08ae00fc09f82ab0aa6002c00a855b02da41f44cc899713462e3c858886b226236541b782750c4a1e0c02f917b05de3eb209fc03f001604fc155c73904eb2abc74d8cc5154104fe1ab816513d62ac455e8ad5158e2a8c8bd81450b5a26644cf89971346210c5c78d4321620d1c43586a114960dec17788b50c4a3eb4203805909ba3f641f1867681f31ef4402883f1d823e5c4cc857d0aae168c48e893325ce05ec4959138807f00fc005813f01f108fe7cb8ec100aa137446340f987b2141c114825f01f218b42ad80152502451c70b8999133e305c6108d4317b208fc56a8a810f321e5c192822304d609c4123804304ea1eec7c7859f0a3e135c3808ff70daa1b4c1d9427595aa1ff4397912f19061c0438b8275083108fe3de87830f0e125c8988e7b08c61f7c02a88c681f3097c30f91471c2e0db44cc899f182e30846a180f915622b545498a8122760eac7c282231e9a136c3f286d507660d9207cc91d182e1ef493f87d901f20c8c73d8e63040d08a628382a506c21d2c356926b0b86478484d8353236a0c3c0318400827f00fc005813e828b0bbc402413f886e0d2c0a28d9d04520b041bb82e1027e44dc9aa8eb5145e172a114c1451b3a10dc1a5808105ce165403792970b5215c42238b21002e1d2c11f4145886e0d2c482863526a61acc1d785cb1aad00fe005803f028a154c01f800b028a4a0414580150ab60aac3168fe1132e267c6a1899918422e3c3128ad51d361e243c38b13216244c4963837b06de3eac33880db116a24cc1b4833d0b463e3c11442ab8c5a3f844cc8b8f056630844cb85ad0c4a1ce43c187990f2e06f485891311b2a2c6a0a2c3d9028a187a10ec999133e305c48e8f311a8632ac1034145828a2b1c5628e97151a1ce410e4145828a2aa45588aaf06022a242d693330b1a1b4439c833d044a0d644bc8983040d05160f8873905560db431285ad20fa26644cf8b8f1a861f643eb8b13063e3f64145814489c71ce4139933303f2081a1b6c36d15790aae39c816d25d23b3c145813b8e7241f44cc8c1718420eac5c785ad0f861f047318d95071e0dc41b7813b01b6034c22e4145828a231a01fc03f0cf218d206fcd3f02e500fe30f800b007e3a645588aaf060230b439c880308aa19644cc403f88be00fa046c4370696362c24a90770556023407182e0807f1e0400580df04be00fc0b686150ada10e44cc899f134616b43128b8f1a8621ac0a2849703e23eb45408da1021624f43e18fd906de0a16499856481bf367421b834b0016037c17082c1050a0204115806f252e197433981770ae2120447a40df8e960d2c1e0910d00920ddc873808105ce038c399850109c6037a21cd2e91835033e1a58437120a033c0e1424f83ae125425d920b0806093c14b8f16862b125423a84470b4a126c27f834f091610e41578175002205dc1a983f9062a464a2b9c49508ea111c24d85ef099613fc2458149160d01c63fe86e5069610dc89f80710b960adc9b644858da61b540eb8b0f1b2a44c41b8832b170241c481f443b8dca12542b98485094612749c3813d002210ec0b782b5061a1dfc24583528bdf12542238483241517ae1cf8d848bc316b409c45a59b16126c23a844709fe120c0b7806e890b1f2c3e484850b27128c008458b8dbe1e8c089813d0902052427f45858a2e1f7a2b9c4950dca12149c38522890b1f2c3e4801102ea0a7c241876b212501c689f80710b96010415b900c881316bc57589a310d626645c785250812101c242866503122e6a2b2c05f081914962d784dd1e0910362d186450fc10f8e49e822684df0e7c137810b8d42042c206413d960e04f20acc409080e) (q (ReplayFast.packedGroup 6 0x1b4c1b88927070a12fc0848bcc84d7042431b413995162a3434c813884d31b4c1c2411b800a27a41278269092a0824046c68f000a27a4427808d0235093e344824f0b7e17d42078005109e16fc65181ef0b0e1b3428785190d1509a68528004846f08dc100424f840200146338237909e1a247418209975639ac104420f9d821ef48d042099a362b1a100c005109e1a247418c6708ce12a44ca8ea505d24a5c5b2858f19c107564478760837b0ecc1b286f102c1067e1a581e70b89060e783917f07da146a004cb8f1dae2e3c2d785e309b63cc400485af171e060a012c6d10f1e00920c1c9150bca060c721402584421bfa011c027004600947fb89ce833309a44e7417b8566277a0a7c18d14d5046e21b8832822f0abc0e140f9867610145be8c9081df0cfc1f9921b0e01033e2d78665208903061c8807520de15b2048cabd0da22aea039c3d71589002e0ba84a309fd0016039800b000a024436f87a31e421d0c28387fd04261f2475e85c3028e13c42959292812300140058f210e86141c36e87fd0e621a2c97985cb0a0a023c9aa81170f5e25646c581eb025501ce00580050e86084c2e184f106a642443a185070dba1ff4114820f062101c67ec8516807f2adc4e18a9a801700140058075023e0efc2b6400b801605cc12d803f092e069c5f480050dbe1e8c0e084950976010472b82110ea2173c5a6848103322e7427f40418b5213c407c403f84b6001430f8be90a41002e01f8473000a002c36f87a3246636ec3dd86970eee1de402087431d7a30442f88cd7012214aa020c6df0f461de43bb84950976120c24682db1cae01bc2c58541033e06648c9820909fe075475e87ed0182146429d403f8016001436f87a3019e1d0c69a8ebd09e2139c848823706a626940e1400b800a002c74c8ab1155634fc91984971986125445d84550d2e0cd4038400b800a00fc0bd92330016466425287bd0f821f0c02087430dba27ac5638aa322c616b47f0810b068236ac4cc899713460e3c448817f11f62c3c43588a5119a101c5198d850576016410082a0807f19e400287430dba00fc0058041183501c625d8d491a69010697487bd0f821f0c7678ac70e3a4cb419c8fe1021626644cb89a306e23084587886b170219c40528bad049602c201fc495069610dc8b180ef0c6a2fb428d830d0f5a2fe4020801b0a960a7a002c03f00e60704002811f031a0e6a01fc0730382001401f825b00e221043fe850703ae1eec3e1813d028a091c185821103c2219c6c28573064a1a5c67886210c32004c2e5900d0242023c08b407180e6096c094803f000a04ec42081c10f7608a4038813d03c205041238325044623cc5d64073800a01cc08f818d1bb501ce08d8aaf007e001409d8805133206f45818a9900e62ba48158841107e06fc1bd8371124e01cc0058aa913ae3084300822900e213f453b8a89044605640a741bd82362abc0058aa913ae00fc002813b100a265c587899918421eec0a285070dca1ff409e8a7718820c2c54c877900e21e045448e5b04463e141c78159a1d210fa0a3c4750936186209ec507194d046e08d803f000a46646dd92330d2e04ec4028997161e1eec28386e50ffa4e0439a80fd048e226a08dc03f000a01c409d8805132e2c3c09e908915221a5c22f811a827b00fc002822900e2141c09d800b100a01cc8988ae9010a0dbc499837b114a0f644cf8bd91a86266448a8b8f182e308c3728c83048e0c2c3bc90690efe1e040bf85291dd6103413585af09ba198467d413b8e6e097c28386e506b62bb430b40738b4a1eac18a40578a0e051a002c00500e607040eb80571989028e1418293052a08d475d405780e605cc002803f0dca1eec0e081d708b22fa424a805704a6050409e811f22be0e6a02bc7c30f8207046ca836f11560dc443981d7071e116400581710b5a04a40e4803f0146015c48581fd0faa121c0c58407008e077426e8417087e4a1202bc7c30f8207046ca836f1156075c22c8be9092a0e3c67386e50f76002c0b885ad0392015c12c8325042204f4127817f0f02028c49c897f12160a1449e84871fb2189c0ee40a3813a075c587834711224b04369832a80af027445588b503ae11642d681c9027625a449c890b037a189c3028d5d014623bc36a843f11f6056402c805709ba1e5c0ee8703110a089a0dec8b50b5a3eb402f840700b2137437e85e70e061b5421f80d3044d04ee04e8485112101ce0029233000a002c0398abb158a16b431287c30f822a8479e8aaf1b2a339c1c7836f065e22ac494813b0faa0e7c1a08fe11fc626644cb89a3097e2e3c587896110d618347d68d292476121a09dc07f1182189455789e720fa26644d18b8f10d604ec1cf8fad080d04ee83e8997161e267c6a18999171e16b43128aaf04ea14fc49e83410bd6245c058c201049901ce3dd8005007e002c0588aa915560c0454c85ad0f821f0c39c88030dca265c4b08ff9071e0cbc494813b092a01cc1458ddb023e457c09e413b8602200c4cb8961133224545558aa90b5a1a645f48c09097e13ec29c84bd07bd01ce1808803132e2c3c55589d706823574039853881630014005813b156e0e7c54e84590f861f044ef8aeb1332265c587826f071e2054204862b016104ee39c8fc5001605b46ca87c10f860e3c1b782c106ae0a2c5758999132e) (ReplayFast.packedGroup 6 0x2f1c411899f1a86042c858812506de0b2c4998d128047201c4cc8b8f18422f1c7a48051182e008c0de40518fca01420dec1d5100d01463f186d50da601440de426b8cd61e7a134c4230cda036c95a4201884208947cf40ef982e2e3c5e38e63122e3d2446e80ee83e7108c5e58191089507564cc8e63100626645e38f49182e3ef48ff82ed094235ec19f83f3243a2d1a0a2c73d04461c1c4cc8c17178e30847318f4911ba400c87482ed07e60c4a092c807132e25847fc813481a3258458785ad226642c47fc82ff01920dea04ac50309160b72046c005155e2b6450f8afe806326146ca801da1620bd200acf990c9500160028995000a213c04a812508823ea4149801503c209ec00e8689051a3a0c09881d7013a11941d0867b268205ca00ec015000a213c0928fa910e2025412f8293034e09ec3168129039202340b881d70b5e02741fa889111263d2c0ea869d0d3624e44bc84db053a0a6c00e8031009a199406885e4824b00144278095024a1a246338e83002a07840a0812903e6075c111833b0402279441b896912e616d44ba8ba102e635fc43892e701962d5431c859106cd049600289e9002a04a40b88141012a097c13d8015012a07840d389e512d225d431692e70a5204942d685af088e05ca092c095079d039637f9221043502560728125002a0a7c03a80050282213c094814502e609ac31681a704f621c404a82010d121a6474183f4812b05cc0988107067205c411e80d90b5a245c3f48d3b03aa25145d0809508ca3b544ea8363058a00da0a2c00513d20054438818d0a0e0a940a2874b23c21a5c93586ab0d5a3c1c5ba916b08fe0fd201ec6e5007a1d2c28387fd094e3bf211fc6df0a3a123429a423795d6265c5878e5b067240ac4cc8c21171e305c39c869b0a4a033c2d782c88437125c3de84550b922d52103c5bf246e2d3a0f4c21b040d04be71c8d5d06821194097403d88ea0d8437287fd007a00e4783811509160a6202bc7bb00ad07361a784ff02ea004202bc74b00ad071e04c85cb19ee09441ea82d681331ff437293570fee142c04c41b788ce071a0a3c7ef013d04e63f783530a02323a092c005039a27a40f44015802a03964ca8004802b00144f4812504be005407287fd036e00c403a813905b639ac8db413980ea20144cb8b0f133e350c4cc8c21182e001442783d90862051c57482370c5616bc09c81ef047e27ac56a8a931502398c19c8e5b2056088c48b837121d209a211fc7bd1986125c34b84550d9612b42cf8e66827329b4535813914bd08de11f8aba8063001442780b7077a07bc01841b7824a0394002884f0d1216fc74185f509ae06dc03a8245236e01dc98541b78d12437c33d40e584be0054002884f036e08f40f780351cb226640728495046e30ec36340e582c20b94072862506723a5c48b4237800a10c40f7884f092a0f4c2d092250f6a169c16b9338836f08dc0024125800a27a400a8125052a1ff4300829f00ea0b040a382db056618ac2d7814f15d626644cb8b0f036d0b6e5508a871546091454d873915d6175409c4147800a213c24a84470936051c361856309990b0614a800507b210c40a5862b058216bc16d8a6b14be1ce4575813914d90b6e00281e908a10b060028447028e0f4c2b484cc852b001414a823c824b0014427868904023a0c104812523490a7e002884f206509ce1b8837b070a0bfc3308ed682cf0f1c0b3424f8e7e29d200ac005132a005208dc11b0bcd00561358014816300040588e388237206c06985de802b093c16080750332201c4cc8b8f1842005455d8a9125ea3a6c56a933d16062104661846b08da046c34d80cf06f604b413985af1c9648d41c94273800a11ec40e80d321d20d8c167842682370014218884f092a20d200ac24f058201d44038999182e046c00a85ab04e6469434b8d5684e7001414f823f957a2a2c0a590fc802b1ce412782c100ea201c4cb8b0f02360054139903526662a4c72d823e84e7093c1608075100e1ce400a899f1a86266448e8b8f02360f640b28ae90a4a09cc067873900ea201c4cb8b0f1332308460b81990672396c81582c99af60dec1b78371087e206c1a890e884e71ce45498ecf250209cc3ec82c909c5059624d81648583093c046933d049e0234149811b1f4626644cb8b0f056616bc14991a50d3a1ce40028441047e0e4416086d107460e945408a6d1bd61142160cb8f182e00142208917066e2d0c1bb865f042e48148fb423fa34a1a5c11f84af1ab908fe39c8aa30f7a1e0c815823e8567468c55e429f8b5616bc24d8d56811b0014427808d1d050a560f481cc8527001424a90a48507330c97386970b2d087654585ad151904e63c1821c802b265c55e801515161b44911821c8237093c1418495023600144f4813915aa34fc562413980ea066409c4283800a27a4141426b93d2001209cc1610e722ba4815813882c316bc6fd4139900e265c4b08b0f1332308409c83391cb635ec1bd843f04d6058455b413995162a34085813882c3034c0b090e88213201c4cb8a4b0e722c3c80384651a4a2c0c6ae8815071e042430385128507046c1278005109e00141418e8326790a0e03a8807132e066414190350526443c4b1885885271ce440389991af64ccc74b8ed1157a2fbc13742839d060012137c33902161ce47f1902b1cc6))) (q (q (ReplayFast.packedGroup 6 0xa4a14ac0090ba603d406a80ab008a1d2c05e8a6b05261b9414a81bd8b7e06f214acac505fa0602149cad51d361afc56282719cda3562055c7390155035600280450e9600240d88add0dca035407d8acb012606f694585070c2d0356002800915b22bac4cb81b115ba25845878999182e0bcc57480450e96096407a847b017a29c419c902b1cb60dc41b780d503aa2a9c4c88acb01264d6206ac005184227cc02f8c9501aa06f44ea86f5063906c60028cc31a7e1a5c6b2404581ea00242e9825f008a02ac53f89e7100a26645e385f71b8e265c587899f1a862ba40d88d070cce0bfc49a85a31f2e396c1c741b193ce1e6c17682ff126a168c71583dc815720144cc8bc70bee371c4cf8d43182e2ba489487951a2e3b0c333830505fe0c0c46f8935117e168c6d18e710fc2088c1934045800a097c402899f17b226646108ae901ea27cc56c8a85066602ac8988325010a0dc4138836f06f621cc0229119087e0ce40d840ab800a2b6412f88051332305c07a8a8513ca0ccc48a88fb184201dc00481bd085e39d44fb87e30fca1b5436984d705be032c0c785ff0cbe418415f8427015624042a888a3200906f600289f30f2e06f2146c00b04df0a4467c423788be00ba0ffc8051a0e266460b8bc71d862bfc7a4882314ee400c43e41d588ca38e45fb85090a4d071e245877e830302f40c041bd86721ca20acc399139239bc25181cc829f0aac55740bd80120f1c05e40fb800a1c7a055c005031e27cc18282ed11a6241c1c18427015611941f3884105f20a8207ac0050012174c54b89cf152203ec12c87951a2e2bac32f8999178e208c0a28467029e11ec22f886701ea470c42086970dca1eec28184ff039a120c245816f02ee026c58e806e829f051468b879515d626645e38823132e40ac587899f1a8623ec60b873901dd051668b879515d626645e38823032640ac4cf8d430e722ba4333814f05fe0514042808c829f345c3338aeb132e40ac587899f1a86266448a8c170f2a1ce416782cb2022332c3ec87e30fca1b4c803808d06e224b421f8b810a6641c41c3838b107a388a0a2c805132e2c3c4cc8c1705fe186c45e834108ca38e47f7811b8a12093207dc0051522273c54b80090ba629cc39e8edb1332267c5e38d430f2a345c0648823032603ec4c2882d127903ee0028a971a2e29cc76d8999178e1e5441189cf0192265c8158b0f133e350c47d8c170e7a03be0c9879500461f9436886d5200e023445288cd025a252433780590542109423282bb1ab9032668b879515d626645e3882303262ba40aa86670192186c1769131010a0dba064caeb133e350c4cc8c170e720c8448d87e08047064c37f9209059e0e52004c0750012008c0b88141025203bc06489af11ca23bc0e480fb02ca05cc2d68bef0672401c815889306f61bc40ac40fb800a04a40ca87950cc60ce40e986cf04f604ec1688172819300140ca8795039223747f680c902ca05cc6cb8bef056103be00281950f2a07245e38c2111ba3d243ab8fed05da05940b985ad0672245c2ef86f121d1034e898929d0119008e0028023130223bc0048129032a1e540b88141039203ec4d7896d1ae203bc19c9007205609a404682ff08ba19ac26e85b301a617a207dc005032a072446e80c90672401c815808c81df10841128f6881933d243ab82fe811b0dec1c780551ce1008e0028009025206543ca81710282072460b8bc700f2175c580882110463fb40eb81c10cbe100c01183390bba245c73a827b03c2023423a849b0346071a046c23d03de0f1c23e8daf01c2310c67b80fb22fd008e5e387570f2a208446e8c170bae30845c780ef0a6e046a004c00915760cc403a800515822a2c8948aa90f2a276c68b8aeb1332267c60b8bc7122a01e439d8bd91e92208c54d8423029629e488a90031f0a0bec1ca82ff05da1f8c3f286d30bbe2ba41bd892b05be14cc055869d0c850026004802315220a2c064825f011a3ffc7f08144811b00145578ad913ce26645fe8bc7059a02342fb87570c1204ec5f78ac4819300145578ad913ce20145fe882e80470024064814f0e72001414580232252345c180936502c9053e002800901920a2c4f982f3156a20144cc8997182e30847318b0f075644c43278339175a396c5fb867106de01fc17688c11e9a0932064c075000a06f2004c00503aa01d40048ad925ea09a406488051ffe3f8412f8145829e2b12064c00515b2279c4cc8997178e2c3c2fb87572056396c17f8411258e0e3c562883f0d360592038c807133e350c4cc8b8f132e16b485880711c560492004c1d5001218ac06481650b5e05143318d16828b00144f982f314e2201419c818d1332267c4cb8891150a0ccc03b8c1718422f647ab8f4d05be43a406d844e81930014004862503aa0bc411e89df0f2a1ce45758d17028a266433185dd14f6305c03c86770dfa07fc3a583c7153a085c3678fdb05520a4419684aa801307544038999178e09bc0b280090046198c09d8876801300144038999171e2da406785250b5e265c5878c21182e0bcc11b8ae90192396c19c8d2500120dbc6bd8537103509be403826f0e72008a137c00513322e3c0bd8997159642c413741d580ea001454881bd952e1e5418c89cf1a2e2014331866b0cda266460b8bc70bae0594546862500a320144cb902b1332) (ReplayFast.packedGroup 6 0x55408a8bc71a862a1c17987fd0e863c8418b859d0b8639bc15b909906a60fda1aec165069e00dc15283590e7e003c52e82a314f10a96152803686b30ce440281f31332265c5e38c21161e17dc60f8358854b1ff4152850727210d6e28a875a80f74c8c03d4359a056396c19e412b8dba1ff409543519332265c5e38b0f06663fb48158e5b0f9e3a241bd434f806e1b743fe81ef025744dc3a18f210a0e0a0410984691cde477427882df056204aa179c9cf1d9e45741798f4f0cd2186a0ddc00f006d04ce45688051342303c8ac883f108604cc0dd838e83eb07d4126431d83fe003c149831d097e4cb219fd02b08210cf6574811510a90cde157864a866b10b428e8cf705b90a8e2d782a2866717dc3ab88dd05fd066e0058657002101a603482af0f4e1c240cd43278d42393a18fc4750ca50be626f84f509060ffc2ba40fb81f607fa151c66319d906260c48a8a84e303645c78c210bce39545954257a1621842124c875090108fe11f864a844701e4477833b08ca081658190071b8a2052100c0791731075623a939283130a4c03c8a9a81a713ac26a40ad89b2137c037405380a6271a046c3390f2a467403c84c91606349423289af11de0be43e090d323760572000c037028204a40ca80010382095c3ca8b01040226bc4d889b312da23946788d4310d6034c12d8583015a431c0c4845c800311ec01b8141025206540e480090ba602340b980010c5a069c100873b130221c469f8cc317de1f64233848f0d422f941b788d9119e27944b489750505000601b808d02e605040048001014e0654094879504021b940e48339000a199c33482ff01571afc6cb838e814f1b94233848f0016195c737801105ae4b6418f4001806e065409481410f2a075c19d919d00f200044d788ef12da292c80381d4811b00dc004808d04e2069a046c0090b7e00dc0a08129032a072419382012516059405583d905ae03540f082231f3e100c67b83392056029c2118821135e26c44d4896d11ca33c46a188ff0dfe39d41b290070fc6023445282ff0aa24012053c3d902ca1d542df865f0cce19a418282ed0606234c15182050bbe428c05342058672088c37f8dc312e615ac124820481ab002494585bf0e960352055c7fd028206540eb919d015626a2193c03702521e540ca43238f860e3c258846d070d0c7e15a83c309163e1a168c5bb1b620dba002c00505a10c760028548863300142aa400d800a003218ac00525910c4e002835e862300145fa430b800a193a17ec00526c90bee002916085e7001498242f1800a114a174c00508850b9e00292ca85cb001417942e3800a2faa16fc005255d0b6e00282f0859300141f442c1800a116a15dc005224d0ace00291828563001463742ab800a27ca0f1c00503c50aa60028adc832b00140ca429f800a2ad214ec005152d0a560028a708527001456041ff800a2b2a0dfc0050f7106860028ad8830300143d84159800a2a120a6c005154d03e6286800681431e8441182cf0dfd011620f8d2a806f05640228009006e07fc0df873701422a8414980f88143001400481b70dca123c233800b051a39bc01c92c9058e06842fc89f905d20abc17182e7014212340a640f9806e06fc09d81ff13ce056407c80f500f22ecc4868999135e06044728237155d0a4e24784670f021f3c14691a0837f07fc4f3803700120114247815904b203e423380f50ba620144cc899f132e2f1c03c8d43161e17dc550800b04de1e046838aff1046108c41692f5037e3e5a0ffc04502b2096407c80f50012174c89487390f2a345c5758999133e265c60b8bc71a862c3c77585f71046108c4168e710fc21f0c3e088cf07ba236201bc0050012174c07a804501f205640ff8e9b02ca2b1456a9127091e119c661849717de1a5c350933d07b2140c294829313322f1c48e875f0ec61b642fb8036852706040f841ff800a449c12c91290e72345c5758999133e265c60b8bc71a862c3c77585f72256008c43e87e50ab239c40dfc7e10f861f0446790070c81056600280f90012011423380f50ba6123c0df86e502b2122c2708503000e128c73780110eee1dfc96482b51a11056600286e504be20144cc8bc70bee01dc0ac89e71542002c1a98e6f04de1e0457f8d0710462abc43e854f0525056600286e504be20144cc8bc70bee305c03b87951a2e3b0c0ff882310fa153c2ac90031f2e29d43dd815906a60a4e4fc87b9091a0b5c8f141bf800a097c4028999178e17dc60b80090ba6449c89588771dd6108c43e882d0aba3e5c89d8e9a8237001456c8add08b60d7c9738cc3092e0bdc2c09139037e23c207cc005052609640048045091e2b645758997161e266448e88fb1842305c179846701ea174c0b28acb17de0a543aa829d156a44c46ca807f1182234c07c800b04de193c3c0811b175903e60028ab5154e45f407c429d800a00240db8165091e119c05e917123061154005835302b2478c01c92c903410a560028ad915ba116c3ac92e6852700140048045091e2b645758999182e0bcc23380f5150a450c4f2800b15ba09bc3c08005150a2b64004842f1cea1f9426b882705bd04563cd86671a0d03563fe85c3078a0d4c93580110c3a045415b90f081572c3c23289551085011607a80090ba601143a580d501560a5414986e5037a053a149c5d30156)) (q (ReplayFast.packedGroup 6 0x64442a401980060a2c00c800315120a744e780f5001e2a2c0108a8d043a3f84312899920122f1c4a6802ba2620492010c019000603d479091251751006601080190526000c145802b03fe3f844d1886b132e2c3c4cc8c21053e0ce499689ed0ce22fbc22f8d29175a092c4f68bef22622eb46508370805700840018037053d00860108003051600ac033890d08be21043ea8c8880cf00ac0108bc715fe1f3c60d402b80d20064033802a80d3008400180378516127c01b40678042106c001828b100a2f2c4cc89a30cd22f1c610886b0bee076494e8055a2620cf2015c02b00060a2c4028999178e00844b285f708362f2c57f85610f0230840ec89a310d6265c4cf8d430cbe2ff401b82cd253a115403383330c220e3c858805506323e3c1468a7b017e1202033cabd04de0a340ba82488057000c145880513322f1c2fb802108362f2c57f85611842076403c8bfd132e062412b8a9c8043000c145803713ae008439f8a77001e2aa401582a314c6063455583511fc100ae0018339051600dc0078aa904d2275c0b28aab06023f844cc8997178e17dc068402180060a2c1ac8003051620144cc8bc713ae00645548333132e00dc815841103aa2aaa00cc003051606ea001c075000500162168dd8800700840a081c9032a001437786dd003200ac1ec806902e61a6403381711a7e069c001883e80ef03ac75b40698056011c0024003867209a433185af0f821f0c3de87bb0a8a23bc803838f00fe229419989af1352224c47f8e430c7a057c26080031119011e3fe86dd0e86141c4a182130d161cc43dd84f10b9642646458dee805700640028021028208440eb817d032a01e447787450dba1ff45818a571c710066010806702e205940b9801910e200ac1ec81a70282065403486a10d3e0ce48158269008d01a601080191986069a033c00f0009011e2d68339039206541bd88a50666058c4d789b31d1e224c36c832b024d00ae01085d08033001401580a700b2426400c83fb04de0b5c11f86488033016484c87a71c1e192c0f6816f0352038400c402b804200ac0b98141032a08440eb8259067601e4477832714962fbc03f8309118222a46928d5d016204bc30388d6805700140108141032a1804015822303ad0016010800104be011c00288710d7e20fc0da8172800b011c01081c9032a000412f8141025202f4098808d03ae0ce43ca86e501aa05cc00286690cce1afc37281c9032a1eec3ea81390d321e5442180ab08aa0bfc6758f490842089414b82d51365011e01081c9032a000412f8009028204a405e8131011a075c19c81fd08f60594233848f014e05cc0d3887104f6041c5f7883f1b2e0b44141886f115625e4023889d11ca33c44498c5b035e180c09b405989261b7c3d2848307f60ff2020c493008100666778e93003202ec186819a80831e94020402b80560164286853480b311d4015842d00d100ae23a849b0c960c7c32d402180ea019c14e847b006e02940ac8077019e06ec16d829305f607fc99689f5132e2fbc5878e5b20560dc44938961097e326c39f89f513322e3c0ff833901b2265c5f78b0f1cb640ac1b8892706f604b41b7899f17b20aac18e802100b209d429f84271f2e2d04570883d005503667d580db08950086010832105fd033e03380a502b227d44cb8b0f133230845c7873f053a0aac19c8e5b205606ec149816515d216bc1a78295062218ac476821f0432033c25c8272814b00dc033829d04b20ce415281ff001e0b6c14988071fc6042c4cc899718422c3c858902b00fe23040b3831105e207ec126406780ea0664033803705e602944e78a8d14be29cc31484d10e7e26645c78bc7001e08740f98a8a814b0bcc0338199006e11ec0dd826d1332267c4cb89a1178e30846a18b0f12c2303c06c8bef0bee08f477286dd0e860ce472d902b06f60dbc19988ab14ca29e46f08511014a316c39f824722b237d409b8265061d036611e826d1342303c7728997161e267c6a1899918422f1c01b8a6714f6090c55b83391cb640ac60c833301b232a43ab874306f604cc1e482710f02406a0ccc067006e1b74179819904022a34539869913ea20fc4cc87bb1d9e15140dd8a8a84030664033803705e6003c1368999178e30842fb8dc7183e0d641ae82428333019c179819914e627d44cc8bc7171e1cfc54689cf006e003c10e8a8b0c4a07ce899920100e207be3ce8050833307bc033803705e6003c1368999133e265c5e38c211a862c3c2fb8c1f0672396c815819904022fbc1bd833314f21cfc0f982ff0a9e1e6c84c8d070cbe15643eb87bb25d20e640708e0e840309b44cb902b161e396c4cf8d4313322f1c01b86dd04862adc40a833308aa0e3c116837b107e1f5c2bb86970f020c64255917500da122c19a419991ce01dc53a89f513322f1c2fb873f13a600dc00791550c4a3ef4038406785e60d7c0338a8d14be13444d08c0f13322f1c5c78629006e096423d902b17de365c1b788ab10de041c0078047151604dc900915880cf0d7c179803704b211ec007823d0332201c4cc899713422f1c60785f700ce052c199875711ba22b4027915925860cfc5334067847a080454d9157221e019a1afc167006d0d7635f80ab0f9e403c17f435385fe0e3a179c07508f600dc1a7816506ba273c152804b14e627d439f8999133e) (ReplayFast.packedGroup 6 0xe7440280cf1332100c6c48c1724ea28ea05cc44913322f1c89591412465025e0348019027d01a600c80b9012e028c4cc8bc71aea00fc05c80970032028c073806904be1e541ce40e78172025c00c80a313322e3c0528bc7011e04d41a0902702122aba051c807100a0cc45758625158901a68168781012e02e400c81e31332265c5c78bc7014a35d432f806900021d2c37280490782028c0a9877903ca39ba04bc00101721b943fe850702ca025c4038805016e1cdc088825e81ab063401e40b9800200648cc80b9013e0354078815104be20144cc8bc71aea197c5f4937481ab00648cc844917d2277c073409f80021b943fe809f0b7e1fda05cc0010032119c0db91c901aa097c1ce880513322f1c6ba865f1fd6079c3ca8dbb10461a5c201850309fe08c41bc848302f202e206ac00108ce1b940db91c90fee1ff400c8151089226645e38d750cbe48cc3dd874b01aa019a038c01904da26645e3808f1a0e208c0c9802b204e104c53b8aab00e22aa2015c01915322a6c54e910f201200aa047c301204e0362029c7950761006600080190f02014c047800f006a09dc077408f8002014c00c8781006a023c05b80ef900e26644d08bc7181e208477286630265023e000803500a600643c0805d04be201468389990cbe305c1b98eeb01cd014e00080190f02014c047818105be0e0401a80b7100e23ac4cc8403178e20840c980ff026e03ba07fc59b0001023e000805300321e0404787430702383c3d387a51ee605fc6e785c101df000405b88071342303c7728999178e03bc121824f064e1cfc5f7857914f103be00080b7100e26846078ee513322f1c410899701fe2a6c54e910f0cd60142047c00100a600d405b88071332265c4d08bc7181e3b940b2813500d3040c017806914d5014e00080190f0211ec2e9800f00ba119c18a818104be1b940db8d072392197c0338187055a08bc10a824704be20144cc8bc71046305c7758997161e341c71c8003100a265c587899f1a86266447d8c17154240ac07740198002023400c8053016e201c4cc89a1171e2f1c6078ee5011e04cc2d7866310ee17b42f1413382aa2a6a047c00100a6006404681330dba1d0c1c08d350e1e3dcc27884e7047608cc037848122d2052492281371bba0474047899b053104de3fe83168267000405b88071342303c772899713322f1c99e8165026a040e39c80fe818f104c0c988071332247406387bd1986125c1ed8354818f2af456380711501014e00c800f143e014c1048001001e18043fe809f0b7e081c9ba85fb0cbe15bc683808b04bd014e00c800f143e02342338053091e17d426b8245041e29b40348ac680a7000400787fd013e2d4c00480c70116197c01cc25f1a0d0066000808d0dca00e400c80b7100e26846078ee500a6040c073c99712c20554073410380021ff428380970e861c3c1198316812f265c5878999178e310454d902d1fd9014e00088070702012c0aa813480971d2c28383610b961a2a00cc039011a003c00c804b04be20144cb8b0f12c2025c073815500a63572073ca6113222a7204bc0010ffa141c6ac85bf16b64a543b3926b0d5a04640c392730a561f2c708401980021d2c04b87f50fde472408c81870a020dfc6358019087a0cb43b982ea812f00043a583bb0dca022c70582c70d0e13bc2d4857b003215d4128925f012d00e600086e5011a00e43a183811a6a1c3c1d48f7309e2139c119806f090241e40a49169248a377424c84fe8073000404680e7016e201c4d08c0f1dca265c4cc8bc70072097c0b2813501ff00bc1938bef0af201e453240b18ffa040a01cc001011a039c05887ef239200e408984a30f7604cc6ad91a0816300041dd812d0162494432540b18dca02c403680fe816300041dd8f0b06ee02c41158235051d04d64038999178e2e3c54d902d153a2a84887913324021ce4028413380020eec09684ff0a0603dc0b48483079504b6000848104563a12073c0010dca119c0db91c90fee049c073848f018e0ab411787790e4a0852093c4670dca01b426f80fe81eb00043a18d351e8e1c3a070c03f01b7201c4cc8b8f178e178c82140d9a28a2a6a06ac0010dca4724128809704561fb41638215055a039a018c03f1b1223ac0c9880713322e3c0528997123a2f1c018902708262aac55483270b5a04d442387c705360d52018ca9915362a740188aa0807f0bf4331803e81a34dac79040cf900a2f2489540bd800213cc0788ee30bfe03ac15e85bd069902ee2d7852e8163000424582b8815726ac2bc8abc814b05ec4ed408d806a000203cc6291e7e46ea03ac341021101a62688b112375019e0638000805f11941a08b0f040900860018029035a278200cc001046a08ac83086508013137c76c400386ae000600180190282094c00086ef003200240b98003038205040e4819504b61ecc16688e519e200bc4f6890d178e2bfc63e85f717de44c401040378902066a000c019001205cc00181c1028207240ca8129000207f458089af11ca36545f7913106e22e0413e81f51a0100260018019038205040e481950ffa00dc12d833904fa0b34405824719e2098464b81e101fa00245d490d880132d6c00440378032000c0e081410392065412d800106721ecc16686ef11ca33c411b890d178e2bfc63e85f722622fdc80380218f36)))) (q (q (ReplayFast.packedGroup 6 0x355c03580108187021420f902b067902ce006849b08ea068a031c08d001a05340788203020635fc77a85bf0186197c3438149043a07d452380390576086410281cb00c613943bc877b0fd602cc29542ad8f0211a2152c111011100e60468ddb0071060e3c0826f057503260a684670fed000e00180c8828b000c0a2400183060002072c0e50001086e10d8000833f067c00042a380060e5a0e8c1d100010a76170800085130a240004081810200020c2c18500010a6e2658000851f0b64000428b8bfa0002091c12300010a0e35c800084ff28ec000427da6620002059c0b3000109de2bd800084eb0efc000410182020002139cd5500010226044800084e3000c31f426991160002132c75d0001098691b800084af25f4000425392ae0002127c9c5000109361a68000841b000c106424ba5560002101c203000109265b98000848b0f9400042418482000211fc3a9000108f67b9800084770dd400042399312000211bd1690001021e0438000846b0e9c00040e381c60002119d1c9000108c613f800082330464000422f9d0a000205bc0b7000108b6811800080bb0174000422b86360002113c2770001022e0458000844b48640004223a31200020efc1df0001087e00183f0843b41dc000421987da000210ad2ff000108469568000841f457c00042098006186a103d23f0001020e0418000840b442c0004201a2b600020fed16d000107ee7f5800083eb11e400041f3846200020f6d0e7000107966e7800083b32e5c00041bb9c2600020d7c0030b3106b6001842883333ecc00041919f6a00020c4cf91000105fe705800082fb2e94000417b9a1a00020bccb91000105a660e800081e703cc00040f181e20002076c0ed0001059e582800082c70ddc000415f800610920aac003044d054e1be800082a30de4000414d869600020a4c4330001051e21a8000828310ac000413f8476000209cc22f000104de1198000826b08d4000413384720002093c22b000104961dd800082230f04000410f877a0002084c00101e2436c2df84f709ea25c2081c001091e119c7f5401d883a042c00e40ff956203be00186d11042064c00683d91d86366490480a100b60c1430d893111a6117c4338c1b2272142464240e1800203c42338feb0bf6136426f84e500de11e4117817707d902ee7758abb0122008a03cc00313b629e455d8079019100665c78bc70041003600680190176376a055c0ab155102ee0068019023e00041df80e1001a00640c680bb01cf1ce485040bb801a006405d80b123320e7440188430f2a26644cf8c17178e350c017901b073e35bc555807515510386000818d02a1036e53c83b914c903662088a7a80f30e8c53c4075864e15e2032c7c9091a269a00cc019001a02347034019800211ec0068259003200d404b807900ea02dc0388ded06921e5468287391332267c068866d0cd6305c6a184131dd6292c35b82ff0fb21e4c5a04019801a036403a8465074a00644208065019e313a00cc00101b200641b98687011501d603a800c81b3162400040d19b6a200a067c00100ba06dc09385d8818f4dcc00040c582b20ee414a40bb873e0c02058c39f053d02ae1da8a78812f0e9414a408f893a164a03cc3a514c901d61d28a60806b043c0004019828e0002006c019029a01d401a82b3001a3dc407d4035803201d40a682b3001a0a7c000800f05261d0c5258497198a2fdc15487bb075201a460881ff00de3f84085817f1332265c4d1838f00fe23ec587886b114a230471c8cb1049604ba006c0010dba0e0401a8159052a09dc006873f00f2265c0ff8b0f016101d600c814d03422bac4cb8b0f00ea0acc7358b031c722fa415487bb048e04f40ff4075803206845758997161e266448e8c17029a0aac08d8d25160638e46ae87bb048e04f40ff860500e901de00080f1069a01da00fc0010e8a2e4446a8239131213b413b80f32392007a038c381000100fe2d6812480631e0405d402f970e3baa015ca2700010066018800f003200bc038809704da26645e391c1007e00c4007801900e2025c1368997005e26645e38b8f014a470498c866d005619540478319103e44143128b790d4202aa047c0710062003c00c809704da26645c780a5005e2f1c8e093190cda00ac411808f204e031c39f8a76817300043c082e30e1e13c4273823b046605240374097800200bc018801906360efc8cc878104ee23ac24b8d8880e300c400c80d0805f00c40078019005e01c40b0809704da26645c78bc7014a00fc09988210f0234d426b80db06024bc406c4097800200bc018800f00e2058400c8b91077e135c13b80e080e3000401887430dba00643fe85071e421cc43e58e6f00e23dcc7308ba7226e079a038c0011e4239bc28387fd0e861b745c88aed09ce4592017c00100621d0c1d4800f003201a48cc802f04da3dcc4cc8997171e2f1c58780a5012e1e04707817f0056409c53b873f00e1025e00080310e861b7469a870f09e2139c119806f090245a40a4817f248a3b24015c031001e0364015402f80020064018919900d2003c18d83bf1c1e09dc0bf88071332265c5c78bc7161e02945fb802b205600bc1938415253101a600087430b8203542964031803201a450f80970172028c4cc8bc71aea44ac04780308173000400c8069012e02e4062815104be) (q (ReplayFast.packedGroup 6 0x1ce33486670dfe028410f81f903ee22442da86330eca2b1a035c00d00af05040928289029a05fc1128186808729ac4c88ac4807705341348277011500e61128100803b004c53189911555005634e846d1085004e006814d002a004c172873f0075004e01c801d002a0234058829f024200340a6880517fa0a940ac8325002500e600e8015001a053401c803b854a056201cc08d002a0a7c192801d01620484006814d0b8207fc01c8103059100e618589a310d62fdc021401d802a0234058829f024220144cf89a317fa350c435801d02b20c9401c82e7127a15fc01d81ff00870a7c18591311b2a062c31884868077023400a829f064a02c409086010076004e14f830b2262004a01dc29f061644c443384870a2a183a01cc015003a056404680b1100a268c43581a10f2e1e64185808d002a0a7c19282ab001a0f64720818b035900760468015053e007401c8fc503fd00e600a808d053e06d4433401d84b2023400a80b1100a268c4358997161e266448e8b8f182e068414f8121001a05341859131023621045fb87bb003a00e40ff8d9504060dc4184829305b622dc5c088af1f5a12c40ee8cbb050e121a01cc08d002a02c44028999123a305c08d830b00ae210200ec6e5029a1e040c18113021a026c81e848101c6491200ac08d001a053401c8015003a1cdc021803b00d61b7410a861513322f1c410873f1d4101ae01d8043003a005401c808d0662039c3318af5014500ee021801d0e6e00e4046800d029a1e0403586dd042a0304386870f0486135c27884e7027e04dc0cc80e300de07ac0b5873f035200ec53c406b8086007400a8039011a219407386631a2e053a021c01d001a053410180bd04bd007600a808d001a053400e804300d6150c0b68aa9188a26644cf8bc71a86208c2018073157609f453c901d127a15fc7bd4073802a023400e804300d6150c554839f1a0e19a40b68115188a26645e38823083a0c0c5c088b705da267c6a18c1700720584039901d127a15fc48d4073988a26645e38823083a265c587899f1a86305c1cf87231fd2374c2ef9071147d010e00e801500720234006814d01e2080c6ed88051a0e26644cf865f178e2f640fd85ff104603ac26b840304fe01dc10b8a470cee08b41fc8e7b14fe43b40e5819d002e010c4af406b803a005401c808d15562adc1cf86631a0d018e0018a78803b0054031869900d6219c00e406380d600743ca8781002a00e40468121158a08ac6ed8c4517fa018a035c795002a00e40468121001a053407882031bb620145fe86790dca053c03186990d7e4a843dd80eb0b6e42aa031caab14f644c4192845f002500763cd80150072023400683d905fa2aac1808aa923a21a64434820c802b00e4046800d029a040c00a80630e6e097c12186dd018218544cc8997171e2f1c052806b0f022084411865f080602ac707873f14ee29e400e8a8080d71c3438784f1027e066432580ab00dd018e006808d002a376c0358d070cbe040c01c861513322f1c41184030156267c6a18b8f014a01cc3ab819300c6268c4358997016644c420e82ff01b2407419287c100f20e3a059c3d914ee082415f8f4f00de016474c40ab82de03b40f581a880e7064c5548a790ea610741ca406b811a00e408180151bb61854035879d13322e3c0528bc700e61894900902b007d01ce3c0808d00720034555831908be44c413781ab102901ae3ce879b13322e3c0528aa9156e117c8988bef1b2a0dac42a406380c600e4081808d002a18544cc8b8f014a2f1c6ed88650f2a1e745578ac5129a44c4312803e80c701ac00a810300e605b4312907d0b5a03444cc8997171e2f1c4b090b11f561d5c7fc806300e61894046907d132e25842d68ff913322f1c3ab80d1171e3eac858899f1a8600341ec8a7704120c847a78b410f86231a039c039011a2b1455589df00e6423c53d8d17064a26644cf89a30cd619b45e38d4310d6261480e893d22621f043a680798c120372035c015020600e40468aa913b602ac53c8abb04da341c4cc899f178e350c41189850ea621f200ac10300720234006814d02220224035873701ce012405181ed133212045e380151042197c39c81f121121a5c04a4015829a1e0415d8183051a05d48a6801480d700340a6811101120964081806b016601e40b6862520fa16b40688999132e2e3c5e3896121623eac3ab8ff900c601e431285ad20fa265c4b08ff913322f1c3ab80d1171e3eac858800d07b2082481582cb028501e601c808d158a2aac4ef839f08be3114683836b1332265c5fe866b182e2f1c58786131046261442088bd05460c0c03c8322816701ac006814d0222022412c81030072023455489db156e2aec2e6839f188a341c4cc8997182e2f1c5878509104626144208d9510fa0e3c2ae88b502aa1c0a03cc4db006501ae006814d022202240818039011a21943ca879d13ce2abc562907d0c4a0e7c22f836b226200fa031d1310e8100e6046800d029a00e43fe86dd00c61cdc14091371e42084c283874f0256151c7378e01230213c40f192f303d60ac49b04063801a00e40ea8079021202340318ddb1a0e201433182fd13322f1c411841d00d501e6156803880d7023455489db01850156042805480c709d401cc063016601ac0c680390cc601e2035c00d0f020aec4e4926b226e) (ReplayFast.packedGroup 6 0x4fc0c8402f8abe06ba001c5af0c56035a000c01300020a5400182930c56068400683d9005e0a7c6718999133e305c48e8d43009e0aa423082e90f7a0b0418992e719864cbc01d404f8002000c1498013052a00bc14f8ce3133e350c4cc8b8f076e18ac0d082ab2262013c04285af15d214941b780d70509013e0008013052a068400182930c5600bc14f83b719c626644cf8d43132e44c44d1886b171e0aac0218159064a05940ff90b11b2a0dbc027805f127a3f64142404f83b63eac24440438dca003418580511082210c24087bb0d2e02543258149055e269c269822c805f0004009829500060a4c31581a1001a0f6401782a905d2200c4cc8c17123a0b0418992e71986125c17b82c3007707dc400402f801a05040008013052a000c149862b00ee200c4cb8961004e26440ff926b1aae4e042e58f0719dd009e3728077029a00640c2819b1dee192c03282d680070004001802705520c2c24b402780020684009829500060a7c1db8aeb132e25845878999182e0aac006814d011a0c2c0ff8d29020e0d0c1a288410c522fa46cb87e50fce18341c7809b072612d437e4003800600040098295001a01ac0ac80c513ea265c4b0899103fe024c04c81b10551000e0008013001a029c0018159018a27d44cc8c17123a046a001c48f007500060098001016e200c4cc8c17178e00bc001802710ee010c331804e8087004c00080b7100626645e380272256100c001800d033e00340138013000202dc4018999123a11ec0218abb04362af2021c0130006000405b88031332267c6a18027178e21dc8958e0702ca064c60b802f001a0f6433582090596010c0294039829a0c3404784fe804f000c0098001016e200c4cc8c17005e1d5401c8027009f036c0318aba8073000c0098001016e200c4cc8bc7001a053402781e700720344410840300b61204388815080b7197c006814d00b6066c15a830d099e0f0a02dc00d002613fc0e6850301ee272424181bb037d00e6001804f0026079c3fd86e5001a05343c0818313920a440ba80391796100c7c18dfd19de0abc240809502a20a640d2844480731e0432f803907fa1204241819919dd013e0068013000202dc4018999178e01dc0c287811042197c0cd80198282120415b8cef19ee131c48f82d68007004c00080b71006266448e8bc7182e265c12c800300f221dc00c805b0cc6024200cc013000202dc4018999178e01e489588770032000c0f88a1f04b2305c05d880313322f1c60b8877143e19ac89581930026047c4cb8b0f123a010c02780fe80f300640098001016e200c4cc8003023e305c017899712c21d540418079003a034402280a48107003402886e50002004c05b880313322f1c0a684810106034441084030cbe02546fe8e6f03360ad418684cf0efd020e006805109020064009811f029a1e040c189c900722f2c2018f831bfa0abc03dc64b01290146372814d024e094491540198006004c00080b71006266460b802f133e350c5e3800d07b211ec0a58125003204b401e8a1f225621dc0c9866b04120b2c16780530bae02848088e9714da0e94028405395aa3a6c8dc4043900626645e3912b10ee19ac0c98a1f182e00bc2eb80a100a23a5a01ec00d00ee06143c088210073197c0cd40038026000405b880313322f1c001803910ee059417e8663087100e60098003023e096400080b71006266460b802f0eaa00e40138145157500e6009803c8007004c00080b7001a11ec0a5801902c900062e980010072000c01c8043143e004c7038d070cbe0dca01cc001008600e403586788073003401c8043015100e62df814d02820494134808b0462054404384e90a1613542b382768003010c50f8013001a053400080391c0e20144cc899f182e2f1c6a1802f00a6079c0f8808315622b1c03d8a8080a7010c00980391c0e287c68381810cbe119c006806702321ba40c3813906520f440b4808f1ff500e6021800d0012078c0098a1f023e341c32f846722121a5c27f91fb0d8d0026233814d02820494134808b00720a3c262837e8003119c00680130ffa0a6c0648b5b00121b9c0cc80008087174c006814d011a028c02980038026381c4028999132e305c4b0802f0086004c70380030289014e051800d029a0234009805300ae112408f8999132e341c60b8bc712c219a40178823003a029620e805480a7004c0298803132e25843ca80428147003437280130136028c703880513322f1c4118403014e0034009814d03ce07cc523936d03861dfc24181de8147119c006814d011a1b94009848f0016066c737811d056a048c0e380870b8d017602e818481371b940648467029a1e040c18185139205d400384df09b2066408b806e800f07340038bf90906088a027c04f143e03444018999178e21dc0c98c171dd619ac20e8303116e0bb44d08c0f132e2c3c48e801308be2fdc04d8a6b15aa0d6c168409b802603bc3919266811b1b943fe85bf04ae0a0a03cc865004e1e5403c407b97de40ba03cc013245d01ce0a0824108e2033202dca1f10ee01cc42240278b5e198c00683d9100600648e88d391332107c20e8027171e2f1c48a89e11042157c02d8307126222a480284b700f500664018999178e198c00c882080ef11bc15a824e803316bc331800d07b2200c8e88d3913320b4c013855f0031))) (q (q (ReplayFast.packedGroup 6 0x1f0c3e081b919e223e4184807f07c222a44608297025e071c11980c0802b000400e802102e2005401481c11f8a08a40b94029801a000400c8fed135e251c37280350262012c0b9869902b5008600e80150002053404681730d32015c0e240158002004c006801d025200643aa81d7004205c42d78fed135e26a447c809d08ca346c8158b031a4a0d1c00a8bf7071e05744668d9f07ce104c15040218002075c23280010e9600743728be9037a05ca00ec0010042096c42080010042096c0148051002205c40e080d502e604a412c87c30f8200bc678894700620414098811f00fe041c694801d071900c60008051090207043a580490222219c34b80950926192c02d81b3229a43ba017c00d002626bc4a689850eae365c1a94011836e021c0bb8011043202b2014c00d000200840e080d502e61d2c09486e503ae0274980840b198a26bc4d487bb19e223e469483e102620a5c0248111041e1dfc0e38b1f0ef207b424180e304a606fa010c0270002035401a825903ae033c04e8b03000205cc0b885ad0262041c09487c30f82007c6788947112640fc082886d20e1007e0068013135e01d200cc00d00021e043ca822b02510046000825b08ce00640bb80108033119c0cc88430d2e017c16e401380020722006c1950003003400980010e6e0064172873f0dba05640c4813302f2003c2b8802103e9006600087370026006401982270dba00f401487fb100e26645c78bc7003e198c0188820803f004c00c80290ff600cc11388071342303c772899712c226645e38b8f17fa00f401c8001001a05342e082432162007c2d68ff9007600fc0cf82f508063daa014c013003200cc703847b007a089c00683d9100e26644d08b8f178e303c77280430cc600a401789e08087004c00c80331c0e00340a0803d000205342e08243004e010c8998013003200cc703822711d611ec00683d9007a201c4cc8bc7171e48044d08c0f1dca082416585ad0002265c4b0899f1a8642c47fc873f15020b443de804592663d6a021c00d000200cc36e8737029a1e0405c80810e1d00f601c801904ce000201cc00f0067006412f800080330064007800d026608ac0bc857103ea004c010c19909ce008416f829c80430034099822b02f215c40fa814d0112000439b80bf047500660008021006600e40108125003100e6010800100d600ce39c81f080430004009800d00a2008405b8331069226645c78bc7006600e47f686631ec21be409d814e8073265c4b08999178e004c0068051029a035424080390d2e025432f84930c9620840cc805b055e04d43c083eb1f0500e64338bfe8067004c05b800d07b211ec01989e10cc62da4014802f90423d840c7802e8067120401e4021800200340a6808d004201ac39c814e804300340a6808d00a203ac009809b00ba06dc2248177010e26649228bc71bba208432f8094803b0d0c8594019801a0504009814d02d2054407b808080230534186817b17f213fa001c1cf018d00060008013001a053400c82ab052a018c149862b0dba025c40489971342268c5878c0f10d640ac001829f0616014c420849717ee1eec15483710b6e00440ff80fb1a52010c02c803303ce066403784b303b208dc0a840038026006414a8063052618ac04b8809132e40ac4b0899f1a860aac000800d02fa056400e899115d2000c00a81ff06de0dec00882a90f7a330c2d8932b0fae14fc17f401d801a050400c8013052a018c14980010dba05342e081ff020e2f3427c80270552125c22a816701ee05bc126820500de12040bb84c501a5006600c8001003a004c08f401d801a004c0be8e06803300040098227003200e40318013100a26846078ee5003a0454402899f1a8626645e3800d07b200844d58d230f7a064c0224021900a26645e38013001a0f645368abd022a00a40108fec807300e4000800d029a170400c8013100a268460782271dca265c4cc8bc7171e2ff40079109007619746ca869f007e402424b82f50b9900fe55e871d2056184c208403b80263b94006814d15522ac45318aab2162480408582d10f2222ac41191590806013c4e84039801a00040a685c108f600640098805044e267c6a18999178e018c01c803f007501167698208807f20144cc8bc7171e48042d68757002626846078ee5205607bc01f403b86322b1c66184972056176a01cc00d07b24ba455b8abd1da62fbc6cb89ab1a460b440c9890102bd008600181ae803b004c40289a1181e3b9401040198002201400c801f0022004c4d08c0f044e3b944cb8961003a0086022900900a9007e009800d003e001c0f381d90076120402c864b033201bc0b78038800f0534099822b017e1e947078481033205bc1008273061a001a00fc00d0dba004c0a680c9003e079c01d8021028e03cc14540218dba383c11c806f0e320be200fc01f0f0208aa00cc0010022003400988051342303c1138ee5132e25844cc8bc7171e0f6423d8019022a018c0108013156e26445324063801e000200cc00d000200640c287810f4a383c683805b02de197c07c4011801a004c0a69079011a0fbc05f81d904220adc12a81e7048200440a08df719de065c126402180523fb4169802080b706640a6805a80bf137c262850280b705ec1fc816f240d014e009800d029a4a7403e8403009f032c145403b80da) (ReplayFast.packedGroup 5 0x1e000800d000e078400281c1064a00540a680110b8241e40468211056e05c412a8f8304b615b47e14005802600340008015029a0044372847b002e05cc00c86990b6a00140b8866304e2251c0ad8131021e092c3d280f4800b000400c801702e6001400a4019804e005200bc01502820534008907907de023412482650e21005600680130002075c008800703c202742328015038215b42058325196e40ac78b890f121a0a5c6788bc711f642345198cbb1b3e2fdc80380fd048e055c0578579046a01340b880eb096608cc0439244802b00040eb8465002a00042f98f710021005600081d7002201a40b980010022001c0f08743001e010411f823d02e207942d68131044e0e8449d91bb0d3e33c400f4011800200340948795000e097c0f08011003205c47f689b11366350c43580150382078c192893d0b3e096c2b68867090e1a5c9a8401580260034000801902e2004400a8129000e07840a080610d2e1a640b98d572702172c00d8cef00e63c1c0158016803300040088015029a02340b982ef0002004400a814d011a05cc002cbf3028205340028cf701d10046000800d002a0534094800703c2004400c81c1003a11542b6802d0806008c0478f830042291c15782b703ce08bc03d40238f96008a010c14d1f060cdc0104023829a1b944e482b5061a071c3bf817709062c740df402183c6023c8c58476803b0004006800703c20c9412f812900b6124c00e87bb1cde36dc2018648803b016c249814d0dca33ac6c982b5006d00660138014802300340008015029a04a400381e10dca03240708131074200640e0801104b6079c01682b708064db43bc82c703bd006605380158002004c006801502e204a400381e1003200741058172803b0004009800d002a05c4094879500323fb44d488ff135e075c300809d08ca34945818a4b17ee1a5c0ae87bb1aae31b409e85291e590066000801502e2075c0b28173013a0034009800108ca001c12f81290f2a078452585ad1b2e2fbc1b78579003e24cc4d889a912da33c44498d43068e1b4c195903f0712098c12e87e10e0613742d14015800200540eb8465013e17ca00ac00103ae027400a810302610056000800d002606dc119808d02e6119c2e981290f2a001c12f81e1020e0e846ae88ef182e2f1c247882110462c0c6928d970bf2008c1c7869701961f8c21f80b509fd001e000800d003200543a2822b026638140388e0f003a053400381f5054a032c0798227186a05c200ec001002a01c412d86e5003a2fa40258172803b0004006801500e207040eb840b013a096c3a2801904b21b944118cc521a2339c4d789a90f76)) (q (ReplayFast.packedGroup 4 0x4042005c00d0002001c00881d7001207f40948a530cbe0dcc06f40098002000c30f8003000a001c0008009002a05342e08173001605c42d6814110e2005c4d789b1128e25ec8158bef1b2e2104197845512520fe414b87630ec21b5c36c84bf00320cac306854f016e043c1254017800600040068013000e00140058171001200540a685c102e60f6423d88711356348c3ab819304120b1416580170ec61d8436b8019a0562fbc6cb88f10a61005e0018001000e0014438891d13022fbc6cb82d10089005600080030c45002e00780098002000c43885b9000600040068005000e00440eb827b025211ec00481710016078412f826b01ca088400a89b112f6086a00ac001000e000c00680130252294c895866d0411002e000801103ae002400181250282053401a812d048a04d409380810c9605dc07b86e709c2140410381d104f1002600080050006001c00881d704f60604094800904be039410b8467091e002c0a6814102a603cc1308163030e019c1538a2f07a2023c2d38490802339ac003c0030002069a002c003001a00042a64003800200140e0800702e63f140028015029a004400187a51c1e066402d816f061a33bc1168bf909021dbc14c4003802a09bc0ba814d00221b943a18d35047e1c3c27884e700de04dc02d84810005) (ReplayFast.packedGroup 2 0xc000800710e2002469f884102e6119412d81d7008e000c0008005001a001c009800910e2002c0b8883f0d362104235869d06e23fb44d8897b025209ec7ac83ad03a5002e0078003000221c42dc8001001a0014003801103ae04a402b81e104be002c4d789b112da350c4bd802503d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474028 : (runProg 6 (evenMask 217) (s2474028,get4 s2474028 0) p2474028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h56 h58 h59 h61 h63 h64 h91 h100 h108 h112 h115 h120 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u48 := (R u112 Z2435 112)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474028 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3072,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z808 1),Z3945,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1480 u125 125),Z2170⟩,⟨⟨(R u71 Z301 71),Z3382,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z986,Z4043,Z986,Z986⟩,Z1601,Z2362⟩,⟨⟨Z478,Z3598,Z478,Z478⟩,Z1132,(R u115 (R u100 Z1775 100) 115),(R Z2565 u58 58)⟩,⟨⟨(R u6 Z635 6),Z3827,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1333 27),(R u7 Z1973 7),Z2753⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z858,Z3969,Z858,Z858⟩,Z1499,(R Z2221 u108 108)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3439,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1027 u5 5),Z4083,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1629,(R u63 Z2401 63)⟩,⟨⟨Z527,Z3641,Z527,Z527⟩,(R u56 Z1176 56),(R u100 Z1848 100),(R u115 Z2632 115)⟩,⟨⟨(R u70 Z674 70),Z3863,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u27 Z1383 27),(R u56 Z2014 56),Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z895,Z3993,Z895,Z895⟩,Z1520,(R Z2301 u61 61)⟩,⟨⟨(R u65 Z408 65),Z3505,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1060 6),Z4121,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1659 1),(R u112 Z2481 112)⟩,⟨⟨Z561,Z3715,Z561,Z561⟩,(R u57 (R u27 Z1229 27) 57),Z1889,(R u115 Z2675 115)⟩,⟨⟨(R u71 Z714 71),Z3900,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1415,(R u121 Z2096 121),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3328,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z955,Z4018,Z955,Z955⟩,(R u63 Z1543 63),Z2334⟩,⟨⟨Z448,Z3563,Z448,Z448⟩,(R u70 Z1097 70),(R Z1716 u36 36),(R u121 Z2522 121)⟩,⟨⟨(R Z602 u5 5),Z3757,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1291 u58 58),(R u6 Z1925 6),(R Z2722 u61 61)⟩,⟨⟨(R u112 Z769 112),Z3920,(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1450 u61 61),Z2135,(R (R u56 Z2885 56) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3076 u58 58) u59 59),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3951,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1484,(R Z2191 u59 59)⟩,⟨⟨(R u71 Z309 71),Z3388,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z992,Z4050,Z992,Z992⟩,(R Z1613 u64 64),(R u112 Z2367 112)⟩,⟨⟨(R u27 Z490 27),Z3613,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u71 Z1146 71),(R u115 Z1784 115),Z2583⟩,⟨⟨(R u6 Z644 6),Z3832,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u27 Z1345 27) u59 59),(R u7 Z1978 7),(R u56 Z2757 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3198,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z868,Z3975,Z868,Z868⟩,Z1506,Z2233⟩,⟨⟨(R u1 Z370 1),Z3446,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,Z4091,Z1034,Z1034⟩,Z1635,(R u112 Z2412 112)⟩,⟨⟨Z532,Z3651,Z532,Z532⟩,Z1191,Z1852,(R u115 Z2640 115)⟩,⟨⟨Z682,Z3873,Z682,Z682⟩,Z1387,(R u112 (R u100 Z2048 100) 112),Z2787⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u27 Z900 27),Z3997,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1526,Z2309⟩,⟨⟨Z417,Z3512,Z417,Z417⟩,⟨(R u6 Z1069 6),Z4129,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1675 65),(R u112 Z2485 112)⟩,⟨⟨Z570,Z3722,Z570,Z570⟩,(R u57 Z1235 57),(R Z1900 u69 69),(R u115 Z2682 115)⟩,⟨⟨(R u71 Z723 71),Z3904,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1419,(R u121 Z2104 121),(R u115 Z2844 115)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3337,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z972,Z4023,Z972,Z972⟩,(R u63 Z1550 63),Z2339⟩,⟨⟨Z454,Z3569,Z454,Z454⟩,(R u70 Z1103 70),Z1724,(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨Z610,Z3775,Z610,Z610⟩,(R Z1295 u58 58),(R u70 Z1941 70),Z2727⟩,⟨⟨Z777,Z3926,Z777,Z777⟩,Z1456,(R Z2142 u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3096,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z832 65),Z3957,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1488,(R Z2196 u59 59)⟩,⟨⟨(R u71 Z313 71),Z3408,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1001,Z4056,Z1001,Z1001⟩,Z1619,Z2372⟩,⟨⟨Z504,Z3617,Z504,Z504⟩,(R u71 Z1153 71),(R u100 Z1828 100),(R Z2591 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3839,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1375,(R u71 Z1997 71),Z2761⟩⟩,⟨⟨⟨Z88,(R (R Z3205 u122 122) u125 125),Z88,Z88⟩,⟨Z878,Z3981,Z878,Z878⟩,Z1511,Z2280⟩,⟨⟨(R u1 Z383 1),Z3486,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1041,Z4097,Z1041,Z1041⟩,Z1639,(R Z2434 u127 127)⟩,⟨⟨Z548,Z3670,Z548,Z548⟩,(R Z1213 u120 120),(R Z1874 u5 5),(R u115 Z2644 115)⟩,⟨⟨(R u7 Z694 7),Z3877,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1391,(R u57 Z2072 57),(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u112 Z3309 112),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u115 Z928 115),Z4005,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1531,Z2317⟩,⟨⟨Z428,Z3522,Z428,Z428⟩,⟨(R u6 Z1076 6),Z4137,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1682 65),(R u57 Z2493 57)⟩,⟨⟨(R Z577 u108 108),Z3739,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u121 Z1260 121),(R u6 Z1912 6),(R u100 Z2689 100)⟩,⟨⟨(R u71 Z730 71),Z3908,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1423 u91 91),Z2112,(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3352,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z977,Z4030,Z977,Z977⟩,Z1563,(R Z2352 u48 48)⟩,⟨⟨Z463,Z3575,Z463,Z463⟩,(R u7 Z1116 7),(R u100 Z1731 100),Z2545⟩,⟨⟨Z618,Z3782,Z618,Z618⟩,Z1306,(R u70 Z1950 70),Z2739⟩,⟨⟨Z786,Z3934,Z786,Z786⟩,Z1465,Z2152,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3102 u108 108) u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z847,Z3961,Z847,Z847⟩,Z1493,(R Z2217 u108 108)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3425,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1013,Z4077,Z1013,Z1013⟩,Z1625,(R u63 Z2394 63)⟩,⟨⟨Z522,Z3632,Z522,Z522⟩,Z1163,(R u100 Z1837 100),(R u115 Z2625 115)⟩,⟨⟨(R u70 Z667 70),Z3859,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1379 27),(R u71 Z2003 71),(R u56 Z2766 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z886,Z3987,Z886,Z886⟩,Z1516,Z2287⟩,⟨⟨(R u65 Z399 65),Z3495,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z4114,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1649 1),(R u112 Z2471 112)⟩,⟨⟨Z553,Z3707,Z553,Z553⟩,(R u57 (R u27 Z1220 27) 57),Z1881,(R u56 Z2658 56)⟩,⟨⟨(R u7 Z701 7),Z3896,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1395,(R u57 Z2080 57),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3319,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z4011,Z951,Z951⟩,(R u63 Z1538 63),(R Z2326 u125 125)⟩,⟨⟨Z437,Z3545,Z437,Z437⟩,⟨(R u70 Z1089 70),Z4151,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1699,(R u57 Z2506 57)⟩,⟨⟨Z586,Z3749,Z586,Z586⟩,Z1271,(R u6 Z1920 6),Z2707⟩,⟨⟨Z745,Z3914,Z745,Z745⟩,Z1428,Z2124,(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3375,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z981,Z4037,Z981,Z981⟩,(R (R Z1586 u91 91) u127 127),(R u112 Z2358 112)⟩,⟨⟨Z471,Z3589,Z471,Z471⟩,(R u7 Z1126 7),Z1746,Z2553⟩,⟨⟨(R Z627 u69 69),Z3805,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1318 u122 122),(R u7 Z1962 7),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z800 1),Z3941,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1476 u125 125),(R (R Z2166 u108 108) u122 122),(R u121 (R u115 Z3027 115) 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3073 u58 58) u59 59) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z3946,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1481,Z2171⟩,⟨⟨(R u71 Z302 71),Z3384,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z989,Z4045,Z989,Z989⟩,(R Z1609 u64 64),Z2363⟩,⟨⟨(R u27 Z480 27),Z3599,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u71 Z1139 71),(R u100 Z1777 100),(R Z2567 u58 58)⟩,⟨⟨(R u6 Z638 6),Z3828,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1334 27),(R u7 Z1974 7),(R u56 Z2754 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z860,Z3970,Z860,Z860⟩,Z1500,Z2222⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3441,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1028 u5 5),Z4085,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1631,(R Z2404 u48 48)⟩,⟨⟨Z528,Z3642,Z528,Z528⟩,(R u56 Z1178 56),(R (R u100 Z1849 100) u108 108),(R u115 Z2637 115)⟩,⟨⟨(R u70 Z676 70),Z3864,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1384 27),(R (R Z2033 u36 36) u48 48),Z2784⟩⟩,⟨⟨⟨Z141,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z141,Z141⟩,⟨Z896,Z3994,Z896,Z896⟩,Z1522,(R Z2302 u61 61)⟩,⟨⟨(R u65 Z409 65),Z3508,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1063 6),Z4123,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1661,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨Z564,Z3716,Z564,Z564⟩,(R u57 (R u27 Z1231 27) 57),Z1890,(R u115 (R u100 Z2676 100) 115)⟩,⟨⟨(R u71 Z717 71),Z3901,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1416,(R u121 Z2098 121),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3331,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z956,Z4019,Z956,Z956⟩,(R u63 Z1544 63),Z2335⟩,⟨⟨Z450,Z3564,Z450,Z450⟩,(R u70 Z1099 70),(R u100 Z1720 100),(R u121 Z2523 121)⟩,⟨⟨(R Z604 u5 5),Z3763,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1292 u58 58),(R u70 Z1935 70),(R Z2724 u61 61)⟩,⟨⟨Z771,Z3921,Z771,Z771⟩,(R Z1451 u61 61),(R Z2138 u58 58),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3078 u58 58) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z826 65),Z3952,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1485,(R Z2193 u59 59)⟩,⟨⟨(R u71 Z310 71),Z3390,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z998,Z4052,Z998,Z998⟩,Z1614,(R u112 Z2368 112)⟩,⟨⟨(R u27 Z493 27),Z3614,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u71 Z1148 71),(R u115 Z1786 115),Z2586⟩,⟨⟨(R u6 Z647 6),Z3833,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u27 Z1346 27) u59 59),(R u71 Z1988 71),Z2758⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3199,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z873,Z3976,Z873,Z873⟩,Z1508,Z2239⟩,⟨⟨(R u1 Z373 1),Z3469,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z4092,Z1035,Z1035⟩,Z1636,(R u112 Z2413 112)⟩,⟨⟨Z534,Z3661,Z534,Z534⟩,Z1194,Z1860,(R u115 Z2641 115)⟩,⟨⟨Z686,Z3874,Z686,Z686⟩,Z1388,Z2064,Z2788⟩⟩,⟨⟨⟨Z188,(R u112 Z3302 112),Z188,Z188⟩,⟨(R u27 Z903 27),Z3998,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1528,Z2311⟩,⟨⟨Z421,Z3517,Z421,Z421⟩,⟨(R u6 Z1071 6),Z4130,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1676 65),(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨Z574,Z3733,Z574,Z574⟩,(R u121 Z1249 121),(R Z1901 u69 69),(R u115 (R u100 Z2683 100) 115)⟩,⟨⟨(R u71 Z726 71),Z3905,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1420,(R u121 Z2106 121),(R u115 Z2845 115)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3339,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z973,Z4025,Z973,Z973⟩,(R u63 (R u27 Z1552 27) 63),Z2346⟩,⟨⟨Z457,Z3570,Z457,Z457⟩,Z1105,Z1725,(R u121 Z2531 121)⟩,⟨⟨Z612,Z3776,Z612,Z612⟩,Z1297,(R u70 Z1944 70),Z2729⟩,⟨⟨(R u112 Z778 112),Z3929,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1457,(R Z2143 u58 58),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3099 u108 108) u122 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z835 65),Z3958,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1490,Z2209⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3410,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1002,Z4058,Z1002,Z1002⟩,Z1620,Z2374⟩,⟨⟨Z507,Z3619,Z507,Z507⟩,(R u71 Z1155 71),(R u100 Z1829 100),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3841,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1376 27),(R u71 Z1999 71),Z2762⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z880,Z3982,Z880,Z880⟩,Z1512,Z2281⟩,⟨⟨(R u1 Z386 1),Z3488,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1043,Z4099,Z1043,Z1043⟩,Z1640,(R u112 Z2464 112)⟩,⟨⟨Z550,Z3689,Z550,Z550⟩,(R Z1214 u120 120),(R Z1875 u5 5),(R u115 Z2645 115)⟩,⟨⟨(R u7 Z695 7),Z3879,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1392,(R u57 Z2074 57),(R Z2801 u120 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3312 u120 120) u127 127),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u115 Z931 115),Z4006,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1533,Z2320⟩,⟨⟨Z431,Z3524,Z431,Z431⟩,⟨(R u6 Z1077 6),Z4138,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1684 65),(R u57 Z2496 57)⟩,⟨⟨(R Z578 u108 108),Z3742,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u121 Z1261 121),(R u6 Z1914 6),(R u100 Z2693 100)⟩,⟨⟨(R u71 Z732 71),Z3911,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1424 u91 91),Z2117,(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3353,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z978,Z4032,Z978,Z978⟩,(R (R Z1582 u91 91) u127 127),(R Z2353 u48 48)⟩,⟨⟨Z466,Z3577,Z466,Z466⟩,(R u7 Z1118 7),(R u100 Z1733 100),Z2547⟩,⟨⟨Z619,Z3783,Z619,Z619⟩,Z1307,(R u70 Z1951 70),Z2742⟩,⟨⟨Z792,Z3935,Z792,Z792⟩,Z1466,Z2161,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3104 u108 108) u122 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z849,Z3962,Z849,Z849⟩,Z1494,(R Z2218 u108 108)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3433,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1019,Z4079,Z1019,Z1019⟩,Z1626,(R u63 Z2396 63)⟩,⟨⟨(R Z524 u91 91),Z3633,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1168,(R u100 Z1841 100),(R u115 Z2627 115)⟩,⟨⟨(R u70 Z668 70),Z3860,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u27 Z1380 27),(R u71 Z2004 71),(R u56 Z2767 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3210 u122 122),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z889,Z3988,Z889,Z889⟩,Z1517,Z2289⟩,⟨⟨(R u65 Z402 65),Z3498,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1053 u69 69),Z4116,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1650 1),(R u112 Z2475 112)⟩,⟨⟨Z554,Z3708,Z554,Z554⟩,(R u57 Z1223 57),Z1883,(R u56 Z2660 56)⟩,⟨⟨(R u7 Z703 7),Z3897,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1412,(R u57 Z2081 57),Z2806⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3320,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z4012,Z952,Z952⟩,(R u27 Z1539 27),(R Z2327 u125 125)⟩,⟨⟨Z440,Z3546,Z440,Z440⟩,⟨(R u70 Z1091 70),Z4159,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1701,(R Z2511 u51 51)⟩,⟨⟨Z590,Z3750,Z590,Z590⟩,Z1274,(R u6 Z1921 6),Z2712⟩,⟨⟨Z751,Z3917,Z751,Z751⟩,Z1430,Z2126,(R u56 Z2882 56)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3376,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z982,Z4038,Z982,Z982⟩,Z1587,(R u112 Z2359 112)⟩,⟨⟨Z472,Z3591,Z472,Z472⟩,(R u7 Z1127 7),(R (R Z1769 u36 36) u51 51),Z2560⟩,⟨⟨(R Z628 u69 69),Z3806,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1319 u122 122),(R u7 Z1965 7),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z802 1),Z3942,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1477 u125 125),(R (R Z2167 u108 108) u122 122),(R u121 Z3028 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z814,Z3947,Z814,Z814⟩,Z1482,Z2177⟩,⟨⟨(R u71 Z303 71),Z3385,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z990,Z4046,Z990,Z990⟩,(R Z1610 u64 64),Z2365⟩,⟨⟨Z481,Z3602,Z481,Z481⟩,(R u71 Z1142 71),(R u115 (R u100 Z1778 100) 115),Z2570⟩,⟨⟨(R u6 Z641 6),Z3829,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1339 27),(R u7 Z1976 7),(R u56 Z2755 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z863,Z3973,Z863,Z863⟩,Z1502,Z2226⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3443,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1029 u5 5),Z4087,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1633,(R u112 Z2409 112)⟩,⟨⟨Z529,Z3644,Z529,Z529⟩,(R u56 Z1181 56),(R (R u100 Z1850 100) u108 108),(R u115 Z2638 115)⟩,⟨⟨(R u70 Z677 70),Z3866,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u27 Z1385 27),(R u112 Z2039 112),Z2785⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z897,Z3995,Z897,Z897⟩,Z1523,Z2304⟩,⟨⟨(R u65 Z411 65),Z3509,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1065 6),Z4125,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1670 65),(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z565,Z3718,Z565,Z565⟩,(R u57 (R u27 Z1232 27) 57),Z1892,(R u115 Z2677 115)⟩,⟨⟨(R u71 Z720 71),Z3902,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1417,(R u121 Z2100 121),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3333,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z957,Z4021,Z957,Z957⟩,(R u63 (R u27 Z1547 27) 63),Z2336⟩,⟨⟨Z451,Z3566,Z451,Z451⟩,(R u70 Z1100 70),(R u100 Z1721 100),(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨Z607,Z3769,Z607,Z607⟩,(R Z1293 u58 58),(R u70 Z1938 70),(R Z2725 u61 61)⟩,⟨⟨(R u112 Z772 112),Z3922,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1453 u61 61),(R Z2140 u58 58),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3083,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z828 65),Z3953,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1486,(R Z2194 u59 59)⟩,⟨⟨(R u71 Z311 71),Z3401,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z999,Z4053,Z999,Z999⟩,Z1616,(R u112 Z2369 112)⟩,⟨⟨Z496,Z3615,Z496,Z496⟩,(R u71 Z1150 71),(R u115 Z1789 115),(R Z2588 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3835,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R u27 Z1347 27) u59 59),(R u71 Z1993 71),Z2759⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3200,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z875,Z3979,Z875,Z875⟩,Z1509,Z2276⟩,⟨⟨(R u1 Z376 1),Z3470,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,Z4093,Z1037,Z1037⟩,Z1637,(R u112 Z2415 112)⟩,⟨⟨Z537,Z3663,Z537,Z537⟩,Z1200,Z1866,(R u115 Z2642 115)⟩,⟨⟨(R u7 Z688 7),Z3875,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1389,(R u57 Z2067 57),Z2796⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3303,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z921 u51 51),Z4001,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1529,Z2313⟩,⟨⟨Z424,Z3519,Z424,Z424⟩,⟨(R u6 Z1073 6),Z4133,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1679 65),(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨(R Z575 u108 108),Z3735,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u121 Z1251 121),(R Z1904 u69 69),(R u100 Z2687 100)⟩,⟨⟨(R u71 Z727 71),Z3906,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1421,(R u121 Z2107 121),(R (R Z2856 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3341,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z975,Z4027,Z975,Z975⟩,(R u63 (R u27 Z1553 27) 63),Z2348⟩,⟨⟨Z459,Z3572,Z459,Z459⟩,Z1110,Z1727,(R u121 Z2532 121)⟩,⟨⟨Z613,Z3778,Z613,Z613⟩,Z1298,(R u70 Z1947 70),Z2730⟩,⟨⟨(R u112 Z781 112),Z3930,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1460,Z2148,(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3100 u122 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z840,Z3959,Z840,Z840⟩,Z1491,Z2211⟩,⟨⟨Z315,Z3415,Z315,Z315⟩,⟨Z1003,Z4060,Z1003,Z1003⟩,Z1623,Z2380⟩,⟨⟨Z513,Z3620,Z513,Z513⟩,(R u71 Z1156 71),(R u100 Z1831 100),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3854,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1377 27),(R u71 Z2000 71),(R u56 Z2764 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z3983,Z882,Z882⟩,Z1513,Z2283⟩,⟨⟨Z391,Z3489,Z391,Z391⟩,⟨Z1045,Z4100,Z1045,Z1045⟩,(R u1 Z1644 1),(R u112 Z2469 112)⟩,⟨⟨Z551,Z3690,Z551,Z551⟩,(R Z1215 u120 120),Z1879,(R u115 Z2646 115)⟩,⟨⟨(R u7 Z697 7),Z3881,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1393,(R u57 Z2076 57),(R Z2802 u120 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3317,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u115 Z937 115),Z4009,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1534,(R Z2323 u125 125)⟩,⟨⟨Z433,Z3534,Z433,Z433⟩,⟨Z1079,Z4148,Z1079,Z1079⟩,Z1687,(R u57 Z2497 57)⟩,⟨⟨(R Z579 u108 108),Z3743,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1263 u91 91),(R u6 Z1915 6),Z2700⟩,⟨⟨Z735,Z3912,Z735,Z735⟩,(R Z1425 u91 91),Z2119,(R u56 Z2866 56)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3372,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z979,Z4034,Z979,Z979⟩,(R (R Z1583 u91 91) u127 127),(R u112 Z2356 112)⟩,⟨⟨Z468,Z3578,Z468,Z468⟩,(R u7 Z1120 7),Z1736,Z2548⟩,⟨⟨Z622,Z3801,Z622,Z622⟩,Z1309,Z1952,Z2745⟩,⟨⟨(R u1 Z795 1),Z3936,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1468,(R (R Z2164 u108 108) u122 122),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3158,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z854,Z3965,Z854,Z854⟩,Z1496,(R Z2219 u108 108)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3434,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1022,Z4080,Z1022,Z1022⟩,Z1627,(R u63 Z2398 63)⟩,⟨⟨(R Z525 u91 91),Z3635,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u56 Z1170 56),(R (R u100 Z1846 100) u108 108),(R u115 Z2629 115)⟩,⟨⟨(R u70 Z670 70),Z3861,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1381 27),Z2005,(R u56 Z2768 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u63 Z3231 63),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z892,Z3989,Z892,Z892⟩,Z1518,(R Z2297 u61 61)⟩,⟨⟨(R u65 Z403 65),Z3500,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1054 u69 69),Z4118,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1653 1),(R u112 Z2476 112)⟩,⟨⟨Z555,Z3710,Z555,Z555⟩,(R u57 Z1225 57),Z1884,Z2662⟩,⟨⟨(R u7 Z704 7),Z3898,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1413,(R u57 Z2083 57),(R u63 (R u56 Z2808 56) 63)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3321,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z953,Z4015,Z953,Z953⟩,(R u27 Z1540 27),(R Z2328 u125 125)⟩,⟨⟨Z442,Z3547,Z442,Z442⟩,⟨(R u70 Z1093 70),Z4160,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨Z599,Z3754,Z599,Z599⟩,Z1277,(R u6 Z1923 6),Z2713⟩,⟨⟨(R Z761 u48 48),Z3918,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1439,Z2128,(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3378,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z983,Z4039,Z983,Z983⟩,Z1589,Z2360⟩,⟨⟨Z474,Z3593,Z474,Z474⟩,(R u7 Z1129 7),(R (R Z1771 u36 36) u51 51),(R Z2562 u58 58)⟩,⟨⟨(R Z631 u69 69),Z3823,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1320 u122 122),(R u7 Z1967 7),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z804 1),Z3943,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1478 u125 125),(R Z2168 u122 122),(R u121 (R u115 Z3039 115) 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3948,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1483,Z2183⟩,⟨⟨(R u71 Z308 71),Z3386,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z991,Z4049,Z991,Z991⟩,(R Z1612 u64 64),(R u112 Z2366 112)⟩,⟨⟨(R u27 Z484 27),Z3603,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u71 Z1144 71),(R u115 (R u100 Z1780 100) 115),Z2580⟩,⟨⟨(R u6 Z642 6),Z3830,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u27 Z1344 27) u59 59),(R u7 Z1977 7),(R u56 Z2756 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3184 u58 58) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z866,Z3974,Z866,Z866⟩,Z1505,Z2227⟩,⟨⟨Z368,Z3445,Z368,Z368⟩,⟨Z1032,Z4088,Z1032,Z1032⟩,Z1634,(R u112 Z2410 112)⟩,⟨⟨Z531,Z3645,Z531,Z531⟩,Z1184,(R (R u100 Z1851 100) u108 108),(R u115 Z2639 115)⟩,⟨⟨(R u70 Z679 70),Z3868,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1386,(R u112 (R u100 Z2042 100) 112),Z2786⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z898,Z3996,Z898,Z898⟩,Z1525,Z2307⟩,⟨⟨(R u65 Z412 65),Z3510,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1067 6),Z4127,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1673 65),(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨Z567,Z3719,Z567,Z567⟩,(R u57 Z1234 57),Z1895,(R u115 (R u100 Z2681 100) 115)⟩,⟨⟨(R u71 Z721 71),Z3903,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1418,(R u121 Z2102 121),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3335,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z958,Z4022,Z958,Z958⟩,(R u63 Z1549 63),Z2337⟩,⟨⟨Z453,Z3568,Z453,Z453⟩,(R u70 Z1102 70),(R u100 Z1722 100),(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨Z609,Z3773,Z609,Z609⟩,(R Z1294 u58 58),(R u70 Z1940 70),(R Z2726 u61 61)⟩,⟨⟨(R u112 Z775 112),Z3925,(R u112 Z775 112),(R u112 Z775 112)⟩,(R Z1454 u61 61),(R Z2141 u58 58),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3085,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z830 65),Z3954,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1487,(R Z2195 u59 59)⟩,⟨⟨(R u71 Z312 71),Z3403,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1000,Z4054,Z1000,Z1000⟩,Z1617,(R u112 Z2371 112)⟩,⟨⟨Z501,Z3616,Z501,Z501⟩,(R u71 Z1152 71),(R u100 Z1826 100),(R Z2589 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3837,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u27 Z1348 27) u59 59),(R u71 Z1994 71),Z2760⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3204,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z876,Z3980,Z876,Z876⟩,Z1510,Z2278⟩,⟨⟨(R u1 Z379 1),Z3472,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1039,Z4095,Z1039,Z1039⟩,Z1638,Z2421⟩,⟨⟨Z538,Z3668,Z538,Z538⟩,(R Z1212 u120 120),Z1869,(R u115 Z2643 115)⟩,⟨⟨(R u7 Z691 7),Z3876,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1390,(R u57 Z2070 57),Z2797⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u112 Z3306 112),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z4002,Z925,Z925⟩,Z1530,Z2315⟩,⟨⟨Z425,Z3521,Z425,Z425⟩,⟨(R u6 Z1074 6),Z4135,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1681 65),Z2488⟩,⟨⟨(R Z576 u108 108),Z3737,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u121 Z1252 121),Z1905,Z2688⟩,⟨⟨(R u71 Z729 71),Z3907,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1422 u91 91),(R u121 Z2109 121),(R u56 Z2860 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3351,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z976,Z4029,Z976,Z976⟩,Z1562,(R Z2351 u48 48)⟩,⟨⟨Z460,Z3574,Z460,Z460⟩,(R u7 Z1113 7),(R u100 Z1730 100),Z2541⟩,⟨⟨Z616,Z3780,Z616,Z616⟩,Z1301,(R u70 Z1949 70),Z2736⟩,⟨⟨(R u112 Z784 112),Z3933,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1462,Z2150,(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3101 u108 108) u122 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z845,Z3960,Z845,Z845⟩,Z1492,Z2214⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3417,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1004,Z4061,Z1004,Z1004⟩,Z1624,Z2382⟩,⟨⟨(R Z521 u91 91),Z3623,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1158,(R u100 Z1832 100),(R u115 Z2623 115)⟩,⟨⟨(R u70 Z664 70),Z3858,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1378 27),(R u71 Z2002 71),(R u56 Z2765 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3208 u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z3984,Z884,Z884⟩,Z1514,Z2285⟩,⟨⟨(R u65 Z396 65),Z3491,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z4113,Z1048,Z1048⟩,(R u1 Z1647 1),(R u112 Z2470 112)⟩,⟨⟨Z552,Z3696,Z552,Z552⟩,Z1216,Z1880,Z2647⟩,⟨⟨(R u7 Z700 7),Z3895,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1394,(R u57 Z2078 57),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3318,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z945 u91 91),Z4010,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u27 Z1535 27),(R Z2325 u125 125)⟩,⟨⟨Z434,Z3543,Z434,Z434⟩,⟨(R u70 Z1086 70),Z4150,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1693,(R u57 Z2505 57)⟩,⟨⟨Z580,Z3746,Z580,Z580⟩,Z1269,(R u6 Z1918 6),Z2704⟩,⟨⟨Z739,Z3913,Z739,Z739⟩,(R Z1426 u91 91),Z2122,(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3373,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z980,Z4035,Z980,Z980⟩,(R (R Z1585 u91 91) u127 127),(R u112 Z2357 112)⟩,⟨⟨Z469,Z3579,Z469,Z469⟩,(R u7 Z1124 7),Z1744,Z2551⟩,⟨⟨Z625,Z3803,Z625,Z625⟩,(R Z1317 u122 122),Z1958,(R Z2747 u125 125)⟩,⟨⟨(R u1 Z798 1),Z3940,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1471,(R Z2165 u108 108),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3178,Z35,Z35⟩,⟨Z856,Z3966,Z856,Z856⟩,Z1497,(R Z2220 u108 108)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3437,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1025 u5 5),Z4081,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1628,(R u63 Z2399 63)⟩,⟨⟨(R Z526 u91 91),Z3637,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u56 Z1172 56),(R (R u100 Z1847 100) u108 108),(R u115 Z2630 115)⟩,⟨⟨(R u70 Z673 70),Z3862,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1382 27),Z2011,Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z894,Z3990,Z894,Z894⟩,Z1519,(R Z2299 u61 61)⟩,⟨⟨(R u65 Z405 65),Z3501,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z4120,Z1057,Z1057⟩,(R u1 Z1656 1),(R u112 Z2477 112)⟩,⟨⟨Z556,Z3713,Z556,Z556⟩,(R u57 Z1226 57),Z1886,(R u56 Z2665 56)⟩,⟨⟨(R u7 Z706 7),Z3899,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1414,(R u121 Z2093 121),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3323,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z954,Z4016,Z954,Z954⟩,(R u63 (R u27 Z1541 27) 63),Z2329⟩,⟨⟨Z443,Z3550,Z443,Z443⟩,⟨(R u70 Z1095 70),Z4165,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1715 u36 36),(R u121 Z2519 121)⟩,⟨⟨(R Z601 u5 5),Z3756,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1286,(R u6 Z1924 6),(R Z2721 u61 61)⟩,⟨⟨(R Z763 u48 48),Z3919,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1440,Z2130,(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3380,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z985,Z4041,Z985,Z985⟩,Z1590,Z2361⟩,⟨⟨(R u27 Z477 27),Z3596,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u7 Z1130 7),(R u100 Z1774 100),(R Z2563 u58 58)⟩,⟨⟨Z633,Z3826,Z633,Z633⟩,(R Z1321 u122 122),(R u7 Z1968 7),(R Z2752 u125 125)⟩,⟨⟨(R u1 Z806 1),Z3944,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1479 u125 125),(R (R Z2169 u108 108) u122 122),Z3052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474028 ok2474028)
