import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2301676 : Store4 := (node (node (node (node (node (lf 548883) (lf 1396149973036711974) (lf 128108474179749) (lf 138548666662936)) (node (lf 119307280507029) (lf 8523341879) (lf 1144045712428351662) (lf 136354877866086)) (node (lf 1335331) (lf 1477220814650114056) (lf 3227913) (lf 1335331)) (node (lf 1342097980676988962) (lf 188022797295686) (lf 3375445) (lf 1342097980676988962))) (node (node (lf 1679533) (lf 136901614297257) (lf 130857454854310) (lf 139650057355316)) (node (lf 120407194820755) (lf 175926021586976) (lf 140754200232120) (lf 120407194820755)) (node (lf 55528894308389) (lf 13893214411) (lf 3375385) (lf 55528894308389)) (node (lf 7315365933) (lf 12765696389844702937114) (lf 3375461) (lf 7315365933))) (node (node (lf 46732801122323) (lf 104466222637226) (lf 1117020816129196200) (lf 1523770)) (node (lf 12684861595) (lf 55531042086981) (lf 2089087) (lf 12684861595)) (node (lf 56628540153895) (lf 1695823) (lf 3260715) (lf 56628540153895)) (node (lf 7449600047) (lf 6376087639) (lf 3252619) (lf 7449600047))) (node (node (lf 47832447000599) (lf 103916399665325) (lf 16980484301) (lf 125358687682646)) (node (lf 14966595743) (lf 47834058006599) (lf 17249042680) (lf 14966595743)) (node (lf 1035927981531660455) (lf 1513254010252525640) (lf 3408193) (lf 1035927981531660455)) (node (lf 3557187603) (lf 1004422578034032798) (lf 3359103) (lf 3557187603)))) (node (node (node (lf 1597603) (lf 105015777091751) (lf 127558718357668) (lf 1376296)) (node (lf 7969822186296669536392) (lf 105015911309487) (lf 203417839222834) (lf 2064508)) (node (lf 2886000675) (lf 128106595147913) (lf 3260685) (lf 2886000675)) (node (lf 11745452195) (lf 999917878962077846) (lf 3359063) (lf 11745452195))) (node (node (lf 1695903) (lf 136901614280857) (lf 136904835916005) (lf 119858981978166)) (node (lf 981871590655615122) (lf 6644359235) (lf 8389615707) (lf 981871590655615122)) (node (lf 99517145063587) (lf 981897982156300482) (lf 3244315) (lf 99517145063587)) (node (lf 11879686309) (lf 122060489179290) (lf 3539301) (lf 11879686309))) (node (node (lf 10182981046451145187346) (lf 1548349) (lf 16040681643) (lf 116561655005256)) (node (lf 846764701413228692) (lf 125907840311491) (lf 1720444884831944766) (lf 846764701413228692)) (node (lf 10847144907794660253730) (lf 7449862223) (lf 3391797) (lf 10847144907794660253730)) (node (lf 16040452267) (lf 6376054815) (lf 3449251) (lf 16040452267))) (node (node (lf 100615582834835) (lf 139100906021021) (lf 1135037413527748780) (lf 138552827412566)) (node (lf 14966579351) (lf 56630687883331) (lf 3219847) (lf 14966579351)) (node (lf 1333091880732491784) (lf 1745091) (lf 3490115) (lf 1333091880732491784)) (node (lf 3959840803) (lf 6913040483) (lf 3473791) (lf 3959840803)))) (node (node (node (lf 145138219417609) (lf 104465954168982) (lf 61029808365607) (lf 116560312827956)) (node (lf 50031738724379) (lf 140200551866527) (lf 3080313) (lf 139654889193596)) (node (lf 11476983971) (lf 8560262142083443769540) (lf 3211535) (lf 11476983971)) (node (lf 1417261) (lf 119311307448473) (lf 3490135) (lf 1417261))) (node (node (lf 1543675923) (lf 1116994424494424216) (lf 128108608430249) (lf 136351656640566)) (node (lf 1946378261) (lf 1614019) (lf 8255135803) (lf 1946378261)) (node (lf 125905692598437) (lf 7315497029) (lf 3211559) (lf 125905692598437)) (node (lf 15906349229) (lf 745501) (lf 3342701) (lf 15906349229))) (node (node (lf 117108525703317) (lf 33539064504365) (lf 15973564586) (lf 119860995244116)) (node (lf 6375612447) (lf 125908377215173) (lf 141304358887615) (lf 6375612447)) (node (lf 127005338443943) (lf 13893198023) (lf 3359031) (lf 127005338443943)) (node (lf 1450033) (lf 52232909938719) (lf 3187075) (lf 1450033))) (node (node (lf 118209782145171) (lf 1135011022429847708) (lf 1648378493358686254) (lf 1785946)) (node (lf 2214846489) (lf 127007083520195) (lf 3293443) (lf 2214846489)) (node (lf 128105521160357) (lf 1761427) (lf 3211591) (lf 128105521160357)) (node (lf 1387141674136125460) (lf 6913024035) (lf 100065759117336) (lf 1387141674136125460)))) (node (node (node (lf 11275534473) (lf 101717107974313) (lf 1612345298024710182) (lf 126455917625396)) (node (lf 10404368998033204142098) (lf 1144019321196232862) (lf 141303956185273) (lf 10404368998033204142098)) (node (lf 55528088969251) (lf 8560262142083443769480) (lf 3178773) (lf 55528088969251)) (node (lf 3288703013) (lf 977398781112287384) (lf 3440993) (lf 3288703013))) (node (node (lf 10403094675) (lf 94905178124558541550665770) (lf 136904835670185) (lf 116560715481146)) (node (lf 237589) (lf 1613893) (lf 141304224653501) (lf 237589)) (node (lf 1368103) (lf 15906480331) (lf 3424553) (lf 1368103)) (node (lf 7449485359) (lf 696349) (lf 3359091) (lf 7449485359))) (node (node (lf 954862087519248530) (lf 4094074909) (lf 1639378441399271468) (lf 136353669906516)) (node (lf 6375858207) (lf 1026937276696404162) (lf 140203706269886) (lf 6375858207)) (node (lf 127005875298467) (lf 16040714439) (lf 3506487) (lf 127005875298467)) (node (lf 11879694508) (lf 140202699612367) (lf 3309947) (lf 11879694508))) (node (node (lf 1253401) (lf 4228341791) (lf 17114718415) (lf 136354743648356)) (node (lf 270361) (lf 127008023109831) (lf 3482023) (lf 270361)) (node (lf 8560118005452542083208) (lf 186922681532436) (lf 3195211) (lf 8560118005452542083208)) (node (lf 103366442524820) (lf 1603340847750594596) (lf 125354526933016) (lf 103366442524820))))) (node (node (node (node (lf 141841429446674) (lf 1396149973036711958) (lf 130307497435301) (lf 102265856147496)) (node (lf 6789122479188201341064) (lf 8523341871) (lf 1007715) (lf 138553901154406)) (node (lf 2617548835) (lf 128106595147973) (lf 3178765) (lf 2617548835)) (node (lf 11611234467) (lf 188022797295638) (lf 3391829) (lf 11611234467))) (node (node (lf 13691617436) (lf 136901614297241) (lf 127558852591782) (lf 102266795671606)) (node (lf 120409073901723) (lf 1597507) (lf 136904768684216) (lf 120409073901723)) (node (lf 55528894341157) (lf 14698520779) (lf 3424537) (lf 55528894341157)) (node (lf 11611234469) (lf 14967070923) (lf 3391845) (lf 11611234469))) (node (node (lf 46732801155093) (lf 104466222637210) (lf 1117020815994978472) (lf 136351925076026)) (node (lf 10805813397) (lf 11953868503918762827842) (lf 69826438225983) (lf 10805813397)) (node (lf 56628540137507) (lf 5436465223) (lf 3309867) (lf 56628540137507)) (node (lf 12819243183) (lf 8523604059) (lf 3375481) (lf 12819243183))) (node (node (lf 47832446984211) (lf 103916399665309) (lf 16980484269) (lf 126458199326806)) (node (lf 10671579287) (lf 56630151028807) (lf 3162371) (lf 10671579287)) (node (lf 1384489) (lf 14027440332) (lf 3440961) (lf 1384489)) (node (lf 3959873587) (lf 1144036915261587614) (lf 3383707) (lf 3959873587)))) (node (node (node (lf 13020446866) (lf 101717107859607) (lf 129757741613220) (lf 100067638165556)) (node (lf 7969822190145161576584) (lf 105015911309471) (lf 2039929) (lf 2080894)) (node (lf 3422871587) (lf 128107132035269) (lf 3293453) (lf 3422871587)) (node (lf 12550791339) (lf 136903762043081) (lf 3408215) (lf 12550791339))) (node (node (lf 1695919) (lf 136901614182553) (lf 128108608659657) (lf 125356540198966)) (node (lf 981886983818403986) (lf 11880144576919061954627) (lf 8389615675) (lf 981886983818403986)) (node (lf 125905424130211) (lf 7315497035) (lf 3277083) (lf 125905424130211)) (node (lf 12685025453) (lf 745557) (lf 3359079) (lf 12685025453))) (node (node (lf 99516339626131) (lf 4094124085) (lf 15973843146) (lf 125357748158536)) (node (lf 1302559) (lf 125908377182403) (lf 1720444884026638398) (lf 1302559)) (node (lf 100616656707747) (lf 14027448523) (lf 3424565) (lf 100616656707747)) (node (lf 12819226791) (lf 8523604047) (lf 3473785) (lf 12819226791))) (node (node (lf 100615985504407) (lf 139100905971885) (lf 1957999) (lf 139652339056726)) (node (lf 14966841503) (lf 56630687948871) (lf 3227907) (lf 14966841503)) (node (lf 92919941079177) (lf 1745043) (lf 3178821) (lf 92919941079177)) (node (lf 3959840787) (lf 6778806339) (lf 3506559) (lf 3959840787)))) (node (node (node (lf 145140366901257) (lf 101167352037526) (lf 61029808136231) (lf 117659824472116)) (node (lf 50031738740763) (lf 140200551833775) (lf 3080313) (lf 50031738740763)) (node (lf 93469629776035) (lf 7969930299079227113608) (lf 3244303) (lf 93469629776035)) (node (lf 3288703019) (lf 136903762026649) (lf 3391835) (lf 3288703019))) (node (node (lf 1812111379) (lf 1531963) (lf 136904835899593) (lf 138550679928886)) (node (lf 237595) (lf 13624729795) (lf 13946306041455445753914) (lf 237595)) (node (lf 810742502202319010) (lf 893005) (lf 3227943) (lf 810742502202319010)) (node (lf 1433647) (lf 8389353557) (lf 3285391) (lf 1433647))) (node (node (lf 117110136316053) (lf 33539064504349) (lf 1941613) (lf 125358553464916)) (node (lf 2080595991) (lf 125908377247941) (lf 140754603065566) (lf 2080595991)) (node (lf 127005875314855) (lf 14966972619) (lf 3408183) (lf 127005875314855)) (node (lf 3288719401) (lf 69825364418639) (lf 3195259) (lf 3288719401))) (node (node (lf 118209782210711) (lf 1564735) (lf 17114718439) (lf 138553095848026)) (node (lf 2214846489) (lf 127007486189767) (lf 3326211) (lf 2214846489)) (node (lf 6789194545579406164104) (lf 1794243) (lf 3227975) (lf 6789194545579406164104)) (node (lf 1387137825643986964) (lf 13060754226330580041762) (lf 102264782405656) (lf 1387137825643986964)))) (node (node (node (lf 13423149193) (lf 101717107974297) (lf 1612349146650951718) (lf 1474612)) (node (lf 102815008792731) (lf 1144019320927797406) (lf 141303956054201) (lf 102815008792731)) (node (lf 55528894275619) (lf 8560262142083443753096) (lf 3277077) (lf 55528894275619)) (node (lf 7315267629) (lf 1117012018962530456) (lf 3490145) (lf 7315267629))) (node (node (lf 10403111059) (lf 94905178124558541550665754) (lf 1117020816129425608) (lf 117660227125306)) (node (lf 499741) (lf 55530236715075) (lf 17181941996) (lf 499741)) (node (lf 56627600613411) (lf 14027432133) (lf 3457321) (lf 56627600613411)) (node (lf 4228243499) (lf 1024029) (lf 3391859) (lf 4228243499))) (node (node (lf 1237015) (lf 8389107765) (lf 16980484325) (lf 138552693194836)) (node (lf 86441664369572614550798358) (lf 1026937276964839618) (lf 141304359002361) (lf 86441664369572614550798358)) (node (lf 127005875364007) (lf 16040845519) (lf 3391803) (lf 127005875364007)) (node (lf 3691421747) (lf 140202699612319) (lf 3391869) (lf 3691421747))) (node (node (lf 1261025489527685140) (lf 8523341883) (lf 17114718383) (lf 138553766936676)) (node (lf 88521357631641) (lf 963883583378350274) (lf 3547567) (lf 88521357631641)) (node (lf 8560118009301034123400) (lf 14564368533) (lf 3342667) (lf 8560118009301034123400)) (node (lf 101167217803412) (lf 1603336999258325028) (lf 126454038577176) (lf 101167217803412))))) (node (node (node (node (lf 1335443) (lf 1396146124410372118) (lf 129757943210180) (lf 116559507521576)) (node (lf 7969714099905612644488) (lf 8523341855) (lf 1007667) (lf 139653412798566)) (node (lf 2885984291) (lf 128107668906183) (lf 3195149) (lf 2885984291)) (node (lf 12550774955) (lf 188022327394326) (lf 3424597) (lf 12550774955))) (node (node (lf 148439304618014) (lf 101716973658265) (lf 1071984270166769830) (lf 116560447045686)) (node (lf 120409073868947) (lf 4765294659) (lf 1153058409375531192) (lf 120409073868947)) (node (lf 10773132750418941878306) (lf 14698537163) (lf 3490073) (lf 10773132750418941878306)) (node (lf 12684992683) (lf 14967070875) (lf 3424613) (lf 12684992683))) (node (node (lf 46732801187861) (lf 103366643761306) (lf 16040960203) (lf 138550948364346)) (node (lf 12684894365) (lf 11953940561512800755778) (lf 1720444884832075870) (lf 12684894365)) (node (lf 56628540203047) (lf 6375989319) (lf 3178801) (lf 56628540203047)) (node (lf 11745452199) (lf 6376054863) (lf 3408249) (lf 11745452199))) (node (node (lf 47832447049751) (lf 139100906021045) (lf 139104127590605) (lf 1753174)) (node (lf 12819095707) (lf 56630687899719) (lf 3187075) (lf 12819095707)) (node (lf 1333091880732508196) (lf 1761493) (lf 3522881) (lf 1333091880732508196)) (node (lf 3691405347) (lf 778273) (lf 3408255) (lf 3691405347)))) (node (node (node (lf 1122313) (lf 105015642742935) (lf 1892455) (lf 102266661453876)) (node (lf 7969822190145161560200) (lf 140200551866551) (lf 3080313) (lf 138555109113976)) (node (lf 11208532131) (lf 128107668906181) (lf 3326221) (lf 11208532131)) (node (lf 12550758563) (lf 136903762043033) (lf 3424599) (lf 12550758563))) (node (node (lf 13825851550) (lf 833265998702641304) (lf 136904835915977) (lf 126456051843126)) (node (lf 1286173) (lf 13356277955) (lf 8523833435) (lf 1286173)) (node (lf 125905692565667) (lf 663629) (lf 3408159) (lf 125905692565667)) (node (lf 12684992677) (lf 745549) (lf 3424615) (lf 12684992677))) (node (node (lf 117110136283283) (lf 4094124077) (lf 15973843114) (lf 1638472)) (node (lf 2214846491) (lf 117111747322053) (lf 14093884496544365527102) (lf 2214846491)) (node (lf 127004935774371) (lf 14027448519) (lf 3473717) (lf 127004935774371)) (node (lf 16040452263) (lf 8523603999) (lf 3506553) (lf 16040452263))) (node (node (lf 118209782161559) (lf 139100905971869) (lf 69826438291535) (lf 125358956118106)) (node (lf 8191210140627843104918) (lf 12027664488512367419458) (lf 3260675) (lf 8191210140627843104918)) (node (lf 128105521160359) (lf 1794263) (lf 3342661) (lf 128105521160359)) (node (lf 1482805) (lf 6778806307) (lf 3539327) (lf 1482805)))) (node (node (node (lf 145140367032329) (lf 855785096552431766) (lf 1612349146651181126) (lf 119858847760436)) (node (lf 50031738707987) (lf 140200551833759) (lf 3080313) (lf 50031738707987)) (node (lf 1351717) (lf 8560226109437932765320) (lf 3260687) (lf 1351717)) (node (lf 3020251173) (lf 136903761928345) (lf 3318163) (lf 3020251173))) (node (node (lf 1812127763) (lf 67624193450011) (lf 136904835899561) (lf 139650191573046)) (node (lf 4093911069) (lf 1630403) (lf 2072701) (lf 4093911069)) (node (lf 1026915284316102818) (lf 14027432139) (lf 3309863) (lf 1026915284316102818)) (node (lf 3288719403) (lf 696397) (lf 3309935) (lf 3288719403))) (node (node (lf 117110136348821) (lf 68723570860077) (lf 68726792429645) (lf 126458065109076)) (node (lf 4228112411) (lf 954875284611965122) (lf 140754603065534) (lf 4228112411)) (node (lf 100617059360931) (lf 16040714443) (lf 3424567) (lf 100617059360931)) (node (lf 3288703017) (lf 69825364418591) (lf 3219847) (lf 3288703017))) (node (node (lf 963857191877664914) (lf 4228341815) (lf 16040911055) (lf 139652607492186)) (node (lf 270367) (lf 127007486173379) (lf 3416479) (lf 270367)) (node (lf 8560118009301034123428) (lf 1794195) (lf 3375433) (lf 8560118009301034123428)) (node (lf 1387141674136010772) (lf 1876069) (lf 116558433779736) (lf 1387141674136010772)))) (node (node (node (lf 147339658756124) (lf 136901614297269) (lf 131407277777063) (lf 136351522422836)) (node (lf 120407194837147) (lf 175926021685296) (lf 140754200363224) (lf 120407194837147)) (node (lf 29140078370853) (lf 1663051) (lf 3162391) (lf 29140078370853)) (node (lf 4094009381) (lf 1117012018962432152) (lf 3514795) (lf 4094009381))) (node (node (lf 1237139) (lf 94905178115550791936065562) (lf 1117020816129425576) (lf 125356808634426)) (node (lf 10805813403) (lf 55531042021443) (lf 17181941948) (lf 10805813403)) (node (lf 30239724216359) (lf 15906513101) (lf 3522857) (lf 30239724216359)) (node (lf 4228243495) (lf 8389304349) (lf 3424627) (lf 4228243495))) (node (node (lf 47830433718291) (lf 8389107757) (lf 15906676941) (lf 139652204838996)) (node (lf 10805829783) (lf 1630279) (lf 17249059068) (lf 10805829783)) (node (lf 819750800968704162) (lf 8781650092566125297862) (lf 3440955) (lf 819750800968704162)) (node (lf 3959857203) (lf 140202699579599) (lf 3416479) (lf 3959857203))) (node (node (lf 1261025489527685128) (lf 4228309039) (lf 140203773452495) (lf 139653278580836)) (node (lf 10805821596) (lf 1035945575865442498) (lf 3383707) (lf 10805821596)) (node (lf 8560118009301034107016) (lf 118761551593620) (lf 3211601) (lf 8560118009301034107016)) (node (lf 103366241058964) (lf 1603340847750348836) (lf 1245208) (lf 103366241058964))))) (node (node (node (node (lf 1597587) (lf 1396149973036613654) (lf 129757943210148) (lf 117659019165736)) (node (lf 7969822190145161576596) (lf 69823216705591) (lf 811059) (lf 2031736)) (node (lf 6644080675) (lf 119310502125705) (lf 3244301) (lf 6644080675)) (node (lf 102816082649251) (lf 122609976533143) (lf 3473749) (lf 102816082649251))) (node (node (lf 1433759) (lf 136901614280873) (lf 130857387475110) (lf 117659958689846)) (node (lf 837756402579759250) (lf 5033746499) (lf 8523849851) (lf 837756402579759250)) (node (lf 10773348923201055662114) (lf 14698504387) (lf 3195163) (lf 10773348923201055662114)) (node (lf 15906218155) (lf 14698504347) (lf 3457381) (lf 15906218155))) (node (node (lf 10182836931263069331474) (lf 104466155389082) (lf 15906463915) (lf 139650460008506)) (node (lf 12684861589) (lf 125907571876035) (lf 1720444884832075838) (lf 12684861589)) (node (lf 10846928735012546469922) (lf 7449731143) (lf 3375413) (lf 10846928735012546469922)) (node (lf 12819226795) (lf 8523604055) (lf 3424633) (lf 12819226795))) (node (node (lf 10256632915856673923090) (lf 139100906021037) (lf 139104127590573) (lf 136353804124246)) (node (lf 12819095703) (lf 47834057990211) (lf 3195139) (lf 12819095703)) (node (lf 1333088032240467976) (lf 1794261) (lf 3391811) (lf 1333088032240467976)) (node (lf 3691405331) (lf 193520355377184) (lf 3441023) (lf 3691405331)))) (node (node (node (lf 40134926082057) (lf 104465954168998) (lf 61029808365639) (lf 109963242962996)) (node (lf 1269787) (lf 140200551866543) (lf 3080313) (lf 139654620758136)) (node (lf 11476967587) (lf 128106595131529) (lf 3162383) (lf 11476967587)) (node (lf 837765199746654370) (lf 136903762026697) (lf 3473751) (lf 837765199746654370))) (node (node (lf 1204243) (lf 1116994424628641944) (lf 136904835915945) (lf 1490998)) (node (lf 2214830107) (lf 13624713411) (lf 8523833403) (lf 2214830107)) (node (lf 125906229436579) (lf 630853) (lf 3227941) (lf 125906229436579)) (node (lf 15906218149) (lf 1024091) (lf 3457383) (lf 15906218149))) (node (node (lf 99516339658901) (lf 8389107771) (lf 15839346858) (lf 117661971955796)) (node (lf 4228128799) (lf 125907840344261) (lf 141304358887647) (lf 4228128799)) (node (lf 100617059377319) (lf 14966989007) (lf 3522869) (lf 100617059377319)) (node (lf 16040583343) (lf 69825364451415) (lf 3539321) (lf 16040583343))) (node (node (lf 100615985488019) (lf 851282596235411612) (lf 69826438291503) (lf 126458467762266)) (node (lf 1318945) (lf 12027736546106405347394) (lf 3285391) (lf 1318945)) (node (lf 128104447402121) (lf 1761475) (lf 3162439) (lf 128104447402121)) (node (lf 1387141674136125476) (lf 6913024067) (lf 92369177608216) (lf 1387141674136125476)))) (node (node (node (lf 110512261243017) (lf 104465886920854) (lf 1612349146651181094) (lf 125356405981236)) (node (lf 10404224882845128286226) (lf 860289795624386718) (lf 141303956185305) (lf 10404224882845128286226)) (node (lf 29139809902627) (lf 8560262138234951729288) (lf 3293455) (lf 29139809902627)) (node (lf 7315234859) (lf 1117012018962530504) (lf 3375457) (lf 7315234859))) (node (node (lf 3422740499) (lf 94902964506261946789871642) (lf 128108474212521) (lf 109963645616186)) (node (lf 270365) (lf 1663171) (lf 1711436586065690684) (lf 270365)) (node (lf 1026919682631073957) (lf 13758980293) (lf 3375401) (lf 1026919682631073957)) (node (lf 3288719399) (lf 1024085) (lf 3482023) (lf 3288719399))) (node (node (lf 954848893111279762) (lf 4094074925) (lf 68726792429613) (lf 1736788)) (node (lf 4228112407) (lf 1026932878649893058) (lf 140754602934462) (lf 4228112407)) (node (lf 127005338427555) (lf 14966972615) (lf 3473719) (lf 127005338427555)) (node (lf 1369121227842879528) (lf 140202699612375) (lf 3277179) (lf 1369121227842879528))) (node (node (lf 963870386419851410) (lf 4228341807) (lf 16040911023) (lf 1867876)) (node (lf 270365) (lf 127008023044291) (lf 3449251) (lf 270365)) (node (lf 8560081976655523119240) (lf 1744981) (lf 3457353) (lf 8560081976655523119240)) (node (lf 103366442524836) (lf 1603340847750594628) (lf 117657945423896) (lf 103366442524836)))) (node (node (node (lf 1679517) (lf 101717107875993) (lf 130857454854342) (lf 138550545711156)) (node (lf 120409073885339) (lf 175926021685280) (lf 140754200363192) (lf 120409073885339)) (node (lf 55528357437477) (lf 1486237360290627659) (lf 3277079) (lf 55528357437477)) (node (lf 7315234853) (lf 1794139) (lf 3309923) (lf 7315234853))) (node (node (lf 1220629) (lf 105016045559963) (lf 1049465172316979368) (lf 126456320278586)) (node (lf 10537361557) (lf 55531042054213) (lf 16980476092) (lf 10537361557)) (node (lf 56628003282983) (lf 15906480325) (lf 3162411) (lf 56628003282983)) (node (lf 7449468967) (lf 1826911) (lf 3539315) (lf 7449468967))) (node (node (lf 47830836387863) (lf 8389107741) (lf 15906676909) (lf 119861129461846)) (node (lf 12819112095) (lf 47833655337027) (lf 17249059064) (lf 12819112095)) (node (lf 1035923583082487970) (lf 5436465225) (lf 3350935) (lf 1035923583082487970)) (node (lf 3557187619) (lf 140202699579551) (lf 3441021) (lf 3557187619))) (node (node (lf 1261025489527668744) (lf 4228309023) (lf 140203773452463) (lf 1884262)) (node (lf 10805805208) (lf 1646665) (lf 3211529) (lf 10805805208)) (node (lf 1400875) (lf 1761367) (lf 3342673) (lf 1400875)) (node (lf 1499191) (lf 130307766132933) (lf 136349643374616) (lf 1499191))))))
set_option maxRecDepth 524288 in
private def p2301676 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x149e29386988b67092c2d9466b895e175a32fc66b07860f1c32f466b8cd60f0433a479d83c608021a7c34f06ae0c623bbc18d0f391a56169840a8bc707240e6811282af055c21345dd80560d4c22881a7031d175e2eb85d984f613222ebc70f0c45175614384c88ba70d6c24085d1804e0f8a2e4c4ab094e191a2e0c0e900e916f600285bc8b7f0fa42c9459d821e16722dec04d0b7707ec0fc81ad026916e621684a28b67077409081ee8b3f10cc25141a78896069c228459d834604ca2cac69505a61dda2afc11f0d9d00762af801c8007157c00140258b2a0092278c59509e114262d9850889e716cc27944ed8b6613b2275c5c109d514be2e0852e8a03170428045678baa159a2bcc5d50af114fe2e8853e8a3b174428e45178b92145a2c9c5dd0b750aae2ee82aa8b2317742c9455b8bba156a28ac5e30a2914362ce850c8ad316742c844b38bae12ca2b3c5d3096514b62ec84b2891316fc24445178b7a122228ac5b909110fce2cf83f28557159c155450d8ad20aaa06dc52d01b5009628b80248a131454012401d8a1a0072283c507003913ce284801c800713cc00144f189e2000a276c4ed000513ae27580028f4f136c25d4719895e1c62252c22b094916be21585ae8e6308ac3d3469f894e1a7a2c4c4a7098d154621a84a2884b018424885c30bc615442c4820702721cc421247b9864a112a3dbc32508ea112a2a5c5c90a951ed60c282408a1f143c01247b3838206fc10047b1879a13223d7c0b903e1142e00e85950a151eb61e783808f57129c25b47a987d2194a273c4e70005129621c839509491e9e00b839501151e9623984d88f47063412047a1886a127a3cfc43909451e761238241018214423cdc45b089915be2e8856e8f3311cc32a479782a6083a3b2c1e3050e08ea2dbc159042d16be17984228b5b0f5426445578b5a16bc2e485b70bce155c3b284c68f2b12142c14343878a0f9c1a1838084df007c010826e8f2703ac14c479183f607dc06380568f1f078c3c6c275040116ee2dd84888f1707740ed86228a9b04842a6875c8a1f1744287454d8a9a07ba3a6c4890e9a0e023c4c4e109a51e1e08e825703be07ba3c2c02500ce14542d9851e8f0707740f747818ef20e023bfc4db09a51cee253873a8b0b17242c2477d89b61daa2d2c5c90b49148e2e485228bd317a435d84148ef70b941c084150ef31aec2c747778652112a3bac273041d1dce21484208ee309ec263476f80c21d14140874f04051db610186bf0401144e28980248dc31b84246476b88e6134a2cdc59d0b351da60c682468ecf1c242cb4765890a08023b1c05301191d86111808a8ebf076c0f7475d82421b3a3adc38d0e2d1d6602181f28eaf0a0438782010eab179c2aac5c90aa91d4e2f387518b9216b23a7c5910b3a15623a6c58b0bba16ea3a5c47309a91d2624983830e8f1c242e1474580c20e0a3a1c1f10e12151a3a0c375014d03ce07983e68e7f1b0c1fc469789121a5c249473d82b2109a2b2c0f9053d13ee27d85648e770f1c2624739843a07da39bc2bb05be0c0239ac06104ea080a399c1410831139e2ea84e68a0b1414012473185ba0e12397c06107091cb60ed82028e57010c1bc472983ba092c0f747278862107a281c5030039139615f83f689c71394271472585ca0e022dac04303e111c601284710a2e16542da4723855e0cdc16d420b821a082c0fd472182a605ea38fc33d0676101238ec15304251c6e256870e8aef16dc2bb4719850e1be238bc22909411c56114849e8e270e342514711878e1c3e14084c88e1b0f1c37c870b8daa0e022c6c5c90b191c262f185888e0f0b9420a470584ca12fa29ec4fb0a791c0e23684c48a73172429c470181d6072c14c45878b0e1b4237fc2d108091bf61f484148df70fa420c46f9878e132237bc3dd08fa134a37ac1cb00591bce10e84a08ac315842a4c5dd0a911bc62d384c48b4717742d145258b3a14922e3c6f1091d13de27b85c68de3171c2e485628d6f10e435b46ef89920d2426345278baa149a362c381068e131229dc21d042113e627c853a88cf119c01145db8bba176a2f0c1670d8a1782376c38b09391bae35185468dd30f0c26445838d8207ba2a7c4fb0a9d13d61bc858309ea171424845a78dca12422c3c3790b4e16dc2c346e78bba160a35bc2270945153635b854c8dcb170c371c5e30bc11b8620a85ab8b56170a36fc3fb0d871b0c24946dd89de026236dc4e50a7e0602299c5c10a651b66214849c8daf0bac1c0834908291b562c685c90bcd15ce2e085728d83124c2a0c6c10a9113be29584ef0a820602369c21d042516ae2f185aa8da30afc1fd46cf87d20fe2366c409080e0cfc16a46c786b21b1a365c18d08a11b260a6842f08451b1e0e7802c8d8b178c29b46c38b461b062ee85c48d7f0194031869c8d7b155c35dc5b70b5d1ae615e83f68d6f13e42d346b580c2080a359c14104011ac627a854903e11abe2058405086a04ca27ec4fd0b120e02353c00302461a9a356c2690d411446226845103620ce401145058a2213a600e84e90a09138e27180028d570c9c22746a980061a9e00e84e30ba2140a352c2010b861a8e2f185508d43118c23080228d3f096c25b469d8286051434dc003004a139c2ea85108d33144401246978b72178c2e14695855e112a349c12903f5) (q (ReplayFast.packedGroup 6 0x12ac0cb411d89820472335c2330cd517761ad85dc8bab12bc2ea4765895e1d923fec1c50ff91aa608786a891a3088c2cf48cf856e0ca2466c28d041d232e036821b0425232602988c7844a07ea462c22b0945230e087813491830634226407786d60d9403b45898296083a081c3ed02060fe20dec46f0b1206f445c42d786fa0da416b48bf83b61ad245ec4ff002522ee09a81f691730fa420b48b7826e044a45ac3c3098922ce08681348aaf0a041f481410aae105a38dc3c30e351c462c685e70e21035e26480d7070522c614d8111048d200602f83d507050d261a488008d8b1c2437186c4915f0afc36f48ad83360a72455c21702da08422bec57d06c122a62d1858a8f7f1efc44148a78922229627e85c2907f0c6441f831a9147088424f487d84ca0902377c21310fa08422afc18d089d03560fd81f7018e0352131c1f704c30984131802281ab06c401140b3844e08a400c409787420354059809687cb157c350415182a210820dcc3e50b8d033e26386ef019e06e434c48a190f20794275489f809a0154054403d807a170244ec1db0401226e107821301ce01d21a6c31b069a0c5a44cc82b0402080c0a080610bf520ae331882b0c75224e1528380802b010c07c889300fe1fa427f801483b30cfc16b41ab8356076244bc0c1014d1aa60d1818e8b07076c2c146a783f207f411381348abf09b425e42c185820af435341f58dae0ba418f850c82331b3c2af8118823f047c08cc1190d5102ee1bc8121112a0af40f981f5090e078405d83f909d6068428348958236077c0f9485f88ee217a449c257024607d2448c2e5111f0f041c0488d80b6085a445c1d5023e0592195c3f706560c7a444c24b03ba1532039c073042d221e0e8829c910b0a142824883895a0f3c264488187820e0a068c47907b21362067c0cf01a2132243fc473084d070e0e181d890eb057c0e6887490fb072c0af407b81f2010c03d487b83c2164a0dbc1bd036e0a7243cc1e70b2521de13281fc8333066414e47af84b21eba412c825002121d60e2844c90e7073c14d487183160a3c123486f84b60a721e9c1db04fe0194101404584b20112170c3d305c20e02436c0dd00ed21ae21784a290d3062c123486787821d123a3c4910e8e0e123f9c06507050a8613c87f2816b0a8405a829c90cb02ec431c0b7053d2186091825703dd217e0c5844c90bb0a041004771895e1dc242dc1210e7d216607c85c78b8e0a7a42bc3eb07da138a42ac7bd07ed214e1c6885184561282427c42308ee05723a1c0430e861d12426c08d0112037407e484b885a0bea424c47b09a9211e22f845d004508160a083ef040a018c27548458452014c0fc4843870a1de63bc8418869b0ad41a682fc8d370ba4175869a908309ac1368022907f0ab417e46b184061ac42a9483d890e07ba41dc28d048120e61f681df0a2d1a9e08d86a6906f0fb40ef8592906b0874107483389d20d161a280d90d3120c602188068a8315040f8482f8b1a1c92416c12102cd119e2328466904f209c30d482b82821e7209dc3f10276105a414c3b70cb9209e08e868a904b140428348238a9607c22cfc3950b3d17a61b283670cbd0b8e23682e30bd21c0a36dc4290945047630486db023a208632b881f875619c208ec39f103e179c2f285ed0ab613ec08e45b9872a16e23b0c06d071a1d82129c2a905dd04762a584af03ba195c13d824b0fe60a743c1823b047204740e98252903f12bc13d86f910370db433246db86ce0ddc40d881f0bce17942f6854b09f6156c25781dd04f6092c14f829d03e21e0c11d8239023a03dc0e980330db5207e257827b09920d9432f481b9032206a40ec31b080a0c5c19e834d06c5206e13d84af0b62132236dc1170db520662f684fb102f09ec40ac24b0ac9204e0bf8238902316441d0432d865a0f9a407c15b084d20360aa820e9017116c25f45d9866613a22b0c24b047512de0ee856084ab12bc2ec419784aa12dc0cb82388fb7078c3ed46a582821a942474809875e19c2328c3af076e194201ac0d3006a02620ddc1bb0301201e36081f0900b0e4c250480380620e0a277c0350705094e129811709dd094e0ee825303e2010404c46c587a61b12400c34707011ffe1e383828ffb04440c74561849615823fdc45b080d1fde1ca87f68ff31fa434c47c787161f1a3fbc43309391fd61ca87c68ac3010c2b2856103e11fce12580f5053d1fc603085ee84a707741298045808a07c23f7c45f08151fb61b3865c8fd7116c20547e987720ed4274411d83ba0472375c6eb0b6516c61e1867088b3116400e85b080fb003c07c807c827f04fc09d869a8adf102420281af026509460368210823b094408e81ee8ad715bc2b547e78cb60eac33947e58012043436647e3875619523f0c6f90aca1f7e27d85ec8fbb116c25d47db850e080a024c51900911f661ac82fa8faf1d1431747d58852107a3e9c39106211b6e02486db0a311f4636085b28a370124276851a8f9f0e4c3e6c22309411f2e04a86a88c6b09d431a47c9871e1f1e216849c8f8b088c1ca84a08cdb0fa4239863e8adb12c433842c58cda194a001c2c5000615b23ccc3e90f311f0e24886668a4f07742c940978a4e025a336c3ab0cd91f062ea87bf8b2617923dec453097512260ee84890a9e16ca3ddc3b50a05185630a83c10c25) (ReplayFast.packedGroup 6 0x12542e186e30be209ec0c8c645076e18e207dc4170dae051401240d181f603420b0c02d061e002a068c17308020c2c068816108960e8c26c4161860600b207dc1730aba0db41b38375097e100418582b907b6002c26c87a501f60b54220882b04de113c1d480a10d0e12442e1870902c2231c01f84f50cad058633285fd0c5e24c439740fb86da009c1b384bf0492100418582b9086e0b3c4208183089e044c1d381610d0e032c24a85c30b9a1c242cd823d00d603b407780fb0cca008c0c883430c82195c3fc82770b8d08f624a85c50dce0d720ddc23d037608ea0c1c44903060ea404e80228abb15741ed830b08f9178e31d862704ea181a2aec30b01a200b423d88dd11fd0c3e0aa82168607178c47f4287876e193a112c82b12a600b20b9c2870976137c4ab8027050e0d9c391844f0d520dd4005811102fe0b6c16c830f097e0924181836d06160f6c2fd83a9087a09bc0d5808f014205cc112895f0c86199c2ff863103c609d411b86b50aaa15724afc64112ba078c317495d891a17142ad823712b709d4317495984ea18924abc36705b6008400f872306ea112c22780a711f125560168157001524e60a2892d80c61a6a143c30b06ce0dd416d82d90e46007c010844b089e254c47c8111014e00a4143848107b611f2143c46b06da0d9c239843112820a1c01e80a107510a1e41485c912aa190c346892d0c620a1c49c49558b9212342e186e312661312053c0a703120d6c1d44953889607242274951804e12022fdc7a50f6e1d2c1ed84cf10fe11340e2802c829f00b40a7820f042e087c2fd494f8b8a156c11b494d8502188a46ec1890899028607180a1042e0444005486d807207f23a9c78b11b900f610b820f043600f2266c7530999023604685bd10da02224a5c8ed030a2526226844f064a12024a3c21b03f5250e2168480927f20ac49f82d486170c2c47f45418c8e188424681dd0a8124fe01088f890570cdc15782d48c0f189c41586068ac307742b048e980560a5a352c3f70c550ab615682fa8bf700ec03a4039807224fa186c01f004209c2181c303055a0b62185c367061600241868949080217bc2fd802d014603ac1d48323031a0b54226842b090117ee0e58187022517be147829100590c36185894706060c3c18682b9129210042158437059e10cc4a188ed005a03ac476802d01ce0e242f7827309be12ec41485c90be2179c27b84950d0d17262e484af0c8917c649984c88bdf23b401680df01ce09cc47281610226060c224802309a6138425f88410492031c30d808511d21b9c2a485ef0cb21cac2ff45ef8f1612540f885cf09f617ec2f780430c4a1a9430245ef8bde1a942f8494986161c8c4a2802d039e112a4a3c00905b20b5420083371287250c4a2c0eb01ca0ea24a1c02d0dea071c089430b86ce0c2a4a0c8270c8124fe05f80a686170c9418540598112022c06180588bf718fc30c88150bf524be320861b096e17f21aec6570c361cac2fe430b925e00a40158299125e00a4004800507b224ec053801f05aa0c0c185847906b924f61db865292770f641d449398992179c27b848d10930edc32c482990521a42341c8490d0524861138920926f1a441e38668926b0f1c33049338d160f1c33249318cfe0b94326492f864a157a496c3c70ccd24ae26f84ba925307dc0fe822500ad23a62a985c5091a18c42ff88bf0ccd21be13480228f970984474469f81ce038c12345df83960a6a2d5c5ab091d0f760f58514812302443e543878e460c5210ac3df07ba00b20adc06b046101c60ad821700e20e1c0ab41d5852a00b2067c21f019d01be14a806f042d033e14a806b042901ce0a9887e80e301cc03880cf03aa002a039c29500e50bde10f801b01090a2e144828b0059075617b842682d306640ea81688bb30c9c47c447d89c2135a067c47d08fe00b205bc25b094e158c2ef85e710de0a7c34f819b019e02dc2ec47b586ea002a133c2670f69249e21c838f0442128a492c89b0296002a491c12b0811248609481f68fb310843ec8422862700641894189831200b2360c6c10e511a56490826b04da1a52490c91d08ce12fa48fc24501ca02a248ec05503f9246e1b286649233102c1698917897e245613482670045244e25e84bb04d2119a34ac02308ce1a52488c2810c4d06c6365844d0d5a06c419c8468921f1314139846b0eed22b60c68112834306844564199833a0662486c6a1097d1b9637287709217048c36781a103dd24261ec83db00591e1e273878709d1241e140868a920b1a84226490384d2099c11f802306460ea246cc2130846236421048a1890a2282480c281099523fe1ba876f86e6002a33ac485078e1dba339c6730d2212a433a4673894e12b433948fd8d12129c34548fb89061cfa47cc44f089607240c748f784ea1db247ac1c7031d15b62b6864087cb0f9425d48f386a20acc194407180e2085a478c00700e923be23f84d891db073c0e3844c91d710ac21048e9813e091219ac335067a112a473c3ab0c21239614a82930059238e00b839a91c30b7443f45ab8b5622e246fc32705f5237630681e30c15236e073829690930edc32a434b87d20fda19dc34b066a0d8a18cc29310910c5e18b831906760b6a46cc0e70d8d235e0bf845091ab0734016474383b61d0a450c4871141234e2608826832f))) (q (ReplayFast.packedGroup 6 0x19b4306802d008a22e42c98139002a1e2c06785f28163120c24785c30e121a8c2e586bb020a185c30c860b0c2622e420a827504060ba40584105891e17142a485cf09f6170c38486a30b961aec2ad895b030102c636b86be806707bc4038105006602c4066c29d053e06d406686dc815b02fc2e3836706e60dd426984d9015a0324350800b0252012a064c12d10d902b624685c50ab609cc0b1818f0ea602b429f812508a61a8425c80c8824b12fc2268249102502b624685c504e60db425a84c1073e011405684530d4212e409240ad873e130425a848d0b8a01143a9855b04e612fc22688ed03120924137817f034a23d40658237004604040568127891a17142a485c30e121a8c2e586bb112e186c24685cf09f6066424185c50b46201c01980990a5214ac29784f3024e0cbe1978862831f12342e285a304e612d414982950312114c35084b9015a063c2a280c9815a12342e784fb0b8a168c2e180c9090e07a40ee86170c220fe41fb83b503320af41ee40c98ab6164c064862b8c2e0fa430c45458c7a18fc31c860d07d21c0c0f08696831f12342e2816309820e7c0228125890a12342e280ad0b9e13ec2ad85a306ea0dcc06486170c22002c47d83b502020664283852f02490326125829f100e03bc01f80c9011e0e9c46b8236831312fc22687b9031206940c741258c2e186409286ce83af14fc13a862d03ae18aa29fc63d0c7e075e1f48696830312141258457030206d411b4181890a120c44b81990302186430886130c160ed436b88650d0a080a0c0c199090a115c1258237020a060429f854503ad225e24284830e52185c30c86110c26182c36f86d7057a1db2442c4530e0512ce125861a808b15242d184850c7a18fc31c860d09660ed4485804509e51ee623c87b886270e6c189487582561ed2437c445013a0ea23f7c325034d04c609887ee8a2b0fa428a482985d60ba435f47ed83c623da3e5c02d00d622aa3d5c511034a09c2399c0df01ce022a347c68f0c5d1af606886bd0e6519ee31c867b0f3a189239fc8ed089a1aa4205468f83c6164a342c0650a0919f6032869a8c8f0a3c2a0c777001506761eb84d2825b0c8c22540bf817e04b4347819d09be19f434283e907ca188424685c50b4612ec22986a10e821cfc1a580ad0c8e092c2a087ed0583010416040bf817e04b433b470387d21c0a3a0c6ad09791c0e36782c107ed17262578526817f02fc34342d9878e240205fc5c9017e067426f84bb0d5a0b622e4c5c90339111e1f4873e85b319fc30d864107d2123425781dd0b2617120b6c36d037902fe16c819c80970dcc00f886d04da07dc0fe816d009602fc00583a9088e044a1dec04f0d410b6626f83e4833b06743a041bd86e60dd4492419d86ce04b416c86870d06195c34484a7091a17142e181bd0dc61c0c2ed83e9098a13242378689033a0ef2061c0c3018a07e21eec3dd0a0507d60fa84e287bb0f74271410f826a043c1dd474186ce20a22ecc7410751115e125829c833b115c39f819d0f5515fe199845888ab00242ec43bb86c20c8c22743618f96008a079c01d09d215fc079425d88da0bac20a40f38d320d8407941b9849e06e20dec5c50b96170c2ed84550d761b8c12e81bd07752126424826710dd21261218241013e21221dec455077921b642084be84bb115c12e87aa87770f2c1e683bb0d31218e19983f690930614011425f8b9e13ec12f886288ab168c22a832f06951e9e2378283098d0eee1dd84e88347068c46143bd877a2212372c6e5101504b6096845b12551b960d6845b025e210419188f88b93137c25e412d8d161a1c3d3812d091a17241b685c30dc61b9412a84c30be11e9e096864087df0fbc20a478f90ea1e3c0aa89488f1f044443a420587e208123b8c3ff014104b60968453108e027c3b882490d0e125434585c50bb61eac344477186ea0dcc122818d00151cbe16d84c884ef0c8c13b412d91fe157c0c686b506460c94226812d0046120404f88ed0ed11c1e205812f11fd1ad62af818d02260c9422681cd09011a3613d823c8cf718140a086248c8b0fa43834643876e18922fdc6570cca18bc3a185fc8803225c43640a186e602820b8c14b041e05c4089430b86ae0d6c21342db920e18ba050c37500160284185855f074e1da216cc93d0cf509de1ba80a78abe002a050c277080212fc050826f06ce0b6a050c367080209dc05084bf04da210419b826b0bf6029c16c440186ce10022e8c02b0ba1100613b85fb01420b6421c84011281029e4a9844b11f2113c1ba89430052029a200c0a104ee0b6421c872308020b6a31ac7551139181e498866484ef0d9c0508433085209dc2fdc5c70f4e02822e3c36709e910060108375080204d4087844e850f0a1c334455d876e195a27ac657082f0edc3444401803e0c3402bc1fd03ee08a402b40d182821e3a050c0d1125602821d1c27b0c6d05861ba81608607234c320403b8076002a11ec6350c8d089613d863e82e703a407183a8814303440b980a1060610ac1b3882b089611ac41485c90d0e123c2e186e30ee2253426340a1860608f418583670f6e20ac49f8225089e16dc05080e907510c0e11e80d106ce09da11ec0d102e60b4411e427790560b5449f844b089e254c00f8005014e00a4240423d86da09dc11e882884ef2124346423d8b92) (q (ReplayFast.packedGroup 6 0xdcc189418b88f6062c1d3832708a1082e192847904150c4e3b4800a84171b2c47f41eb83d618420cac5550b1a0f4c44e820312720e020b8c90f099105b625381db05020c4a0a7c4af03c61f02093c1e30ed9038622d86e5069e14ba040c687010219fa067c3ed10ae13ac2818529049a00d43b240818c8202041f480cf02da038427a85c90ced03860a786210c2207ac413862b024e07a4070819482db053c1ec83db02da05c427a416d8c2218ac01683b70c3e136c0b640818c82033c32b859f029e16742e887930ba6162441388350a76057c00281110416170402780810de6241426e45898b3a053c2e887930442162447f45c9824e14ba2cfc0cf029e195c2ce83bf0d1612bc397868f0bc9167620b84db07ca186a2bdc13910690d3e050840a819f033c34342c188721272067c2c1019e0d3c33f451f8e9e22fa1a7c34f0c810e6622d87fb0d5211321a7c34f03da209c1f483990a3e038433b843503d1147e0f6843b832a1a2a1ccc1ed0906105c31c864f0cba209c21d827b01c20414324434f87b60f6427a84db005a05b411ac3e90ced05b622d847b11da1352067c67f019e1902074c22102d9033e16083bf019e08d434540e1872a005c21c834f07c603a40708730819f0b0432b855d077e0f641ed83990cca033c28f82230af5161e22d873e8af700b4149880d11fd147e34484db0fee1514317860912621af2067c0cf0d12136c3e286770c9a0afc392851f0b15033e34484db049607740f6862f0cee256c05880cf0772129432687250b16168c44284ba87330b042ae83bf0d12063c26d857b073219dc30487bd111115ee12585fa8a8b08ac3d0451b8ebe07c408d851a873308842a283990941151621c88a28a3f168c42a450d867a0d8a22ac4c10be10f7e25687be83af0db40eb4071852601c20cec473033a1d2c37b84d307be1bd4213802d038e1144476833911e501c623f8070836306340d8416186e6058217bc4ad0dd1021e17b8086874f11ec323434386fe246a18fc2330d190b060a7868683eb15a42868381078a0c7a00ec041076a242c08d82c1003a140c2bd81f485070a0c23784ca83d70edc30f414f86da15140a786410cfe12bc28f41e988b6101422a8406829f00cc2c383a7006613d42c3852f05fe15140a786410cfe195c33285fd126619dc25783e901f209542f385eb0b1a145c2cd83b5070207a40f583e706860ba4273857c8b0f053c0198587088225022c3c545032b06543204545829e1a2a297c45b0dca101a28fc6410cca193413d810489e719942fe89330fad12de32785f5063218920cac27b0311053e27a84db029e13d426d819481f703ec30944898a3e019a243c40508ab20ac0dac95303690e9e1ca83a688830e54462443b8c9e197430885f504f6205c3ef86f887f308a42cf43dd8456167a1d3c22909450c660f187348627145c05b426f904602da11ac2550b9217920ebc37506e6226c0928790837b0e3446241b58d52113a019c3670065063e26d87dc81f718ec32784b70bed00ce2e3803301f6136c0c7819589ae1dfc0e7829701ca136c3bf84bb088a0ea2058c6090c8219fc33b861b0dd602c20c7c0fb0b8e00cc26d814e831324bc32b418388f223920b8c4db07c903ee2e3803301f6049e21a89410ee2116c38340fb81f600cc09384390cee186c33f83e90c821a2c25781dd06da199449989310e99049e33f80fb0c821a2c33b861b0c1212bc08cc3e9091103ee07d80330c8219fc33b811907d210e41b681270c9903ee07d867e826320a41c141278d1612bc34786650b1624cc39240fb82320db40198227087219dc1f480330b8e195c32686651262049c07d884104da0c8c4a285d8823300cc1b686410d16195c30486771266199425783e904aa04c42f385a50b1a145c1da87ff070200dc1dc817105d2114c08c414f89ae134c18c8295029d0606014895081f714ec02d80fa82e31e3c369883501ce23b414c414f88f200b2098c6090c5e1a3c2a980d0825b0edc348408d80a608a41c9808c824f0afc0fc81f7007e04542c34125821a002a082c2e50e1903ee4218139041d00ce0198686819f018c02086b080f718e4306807b0be502fe33f80b18c5e034430440af8cae186c03d85fc815b00a4474404b85261362019c5c7006610f422d80bf0ee2102c372859d089e0c8c226847b0d5604543dc844106760d9c1b683a705fa202c25d8495062609240d684d10b8a008c2a4802d018a03b40358753008b07bc30d40338b8e00cc3b8845b0262102c22a8874806702fc056847b08f2171c25a839f06e60d9c1b68375091a17142e585c30d761c2401983e509a20114057800b0252012c350892910da092419183a9089e023c0bf895d090a121c34740af88d6130431e863f0cda00b431d800b0c4622e420a80cb0202051407d869b0a5a21e2022c36d04321f2c0de4033817e171c056847908f60d9c1b6848d0b9a14942e586bb0b8a0dd41b9843b05fe058c25a839f008a033c016800b006612fc43786a0806704040658753091a173c27d85c50ab61524235839f049202bc2c981d7047218ac41e823b032a00ca057c48d0b9e13ec0588235024e02bc14f40cf88f2033c350844507520274060814f09a212f2067c47b08f212ec25f84d104de00b4005818302e101162a4846b02c6130431e863f0c72) (ReplayFast.packedGroup 6 0x13a20b0c11711de072c343848f11c2229208bc909022e0edc0cb4117822e0d9c00181610e96136c344419786ce195a0b0c367000611ec1ed83d907ae072c0e3835910fe114421688de822f0d9c1eb8117050e0d9c1eb83ef014a02042488367077e0f5c05283ef0102045c1ec83db032e0a4c2e187090706016c0b04197850e064434183bb05d60ba424885c30d4606c2066c64f0cb618e4312824f0956256424881e304be17142e185cf0bb6156c351870909f6065c11c823b0f3a042427780cc83631fb408741278c9e0fdc31c4117822e0fbc1e9812707f60d9c1df80a507ae02040d8866503fe12342e784fb0b861c240d9838300b60c3c33f82eb080e186c25981dd054220c43c24407805e1dba1e9c36707ae0fbc09383bf014a020424685c30e1218ec1c1805b061e23fa093c407073e13041b383bf07ae06cc0528081096a12342e1870907a61a8c332867f0c5e256c17582e9024d101e1b383bf07ae029404081b1891a170c38481b087a718fc31d862307020e0c175806300ca1a6c34c83f103ca159c34b4117814a0f5c1b383ef010219541b383bf03660f5c32780a50c720fdc1fd848d0b8a170c2e783d30a921c2427d811687f70a4c1eb803d06ea0dcc0aa800a822f0b9432486110496077439481f105420454401869b0236045c3298605086e1fea1fbc62512b2078c24a85c30d461e74101814300c6019434d84fc87770eec24843ef8d0e12441eb847b014a0efc2e186a30e1219040d882dd10fe203c09c895b047d0f4e32783bf11490eee2e1870907020a1a1d4c6590c72194c30887d10c09007600e8806874b009c01583590f490c3e149830e86c311ec3c4434f886e248a0c2c42b030905462188150862b10f400c8314860f18dc31e86450c7506b62338023097e06b420342d5871e1ada160c76707cd0986366856f0266008416a424782a6088446c8796847f19043ce862e82ef000c04f817707b60a443d241eb801200b417d847f02ad073e11485b882ef027c0bb83d9014a00b20bbc09f000606ac0bb88fe8187030c07e41ab851e23ba0c3c5550e5905de0bb802c813f027c00181ab11fe00241b683a5030d06c61c08664830f06c40168187048e0d640e7842d05f6055a0d8c0eb0ed106ae04f8003061600ac01488ff074a0564458409f813e000c47f8177864a11d436540a386aa0d4439e409f8006027c2168429085e23fc0048005069e06341b683d3014609140d8841d022606b409b823f0775027e1a788ff013e000c1ac80a3004e0a2c139818d048a06ac4a2824909ba000c24e836d00120c8c1308177036211ac0f582dd05f60e541b083b7075107ae21181390d1623f426385e70aaa043c10081db03d505de24f849d0012001416087f7045a1b240a6812b060e05da1acc3590dea1b1c210409f869e23fc481818d097e091404f86a0875324dc33486330c021d0c30f434f869e000c1ba847506e615021a7c37500060d3c1b9800b07521dda1e9c2fb12aa0ea623b802c86c3193c32e862505b30f1c16c435d88c612fa16cc70b05b10d6621188d5083d0b0617d82c10d990c4e1aa8351083d0c06210835908450b060928422847f098411f8339075109de004856e84af10fc24e4185881206bc202413b84561542096c7550bad043e3218632817f02fc32040f384521c4a074c439037902ee110879e814f08843d0400386da000a050c1ad026d015e1c582c08087116c48b40038916020410580430916020400188ff09ea0634002826510fa2484122809f0d42015c4a5810e8087010c001848b010223fc097818d0d6a117c22e8360802b102c05084068007000c14380150916029c0404003802a000c24580810d06029e22d837306ea029c19189168007195c1db848b01020054001868908d6116c05d844b089a20ac0c2818d0d5d02ee22d80e88007005400180438086195a001c657000602ec2f3812d0e761a2205dc0030bce122c05d808081d310cc20282cf122d02ee34589330176132a057c2e907dd000e30d80f30b1a155400a82570cae16342c280f301d21d44291801507ea17f41ae80af1266182402e8725112604ec1da800281d3186c079801501d216342aa82578d1624cc39283810c9a0bac17488d107a618ba074c0f30b1a03a427940f38cae0054021c48b0102105c26d8912802b186c33b86650cae0c4c27a848b010219fc49983e9002a182409080430e4a22a4368404392660ee4345867f096a010c2b185e701761154265848501e606842bf40f382421d742a685a10b52095c384853d0a9e0e041da8759082613a445e882c817709cc424837308c209da021c12107d216942c285390a9615542c6875107f60ed405d87ff04ba0af4020804300b60f4c3c385fd0c5e13fc1118013042604e441640158626195c49983b90cfe0fa40b180150ac616642f380f3126219341c082bf076a162c2c785a30dce15dc1fb86d10e560c040cf882481e70c4c499867f0d160a0c27a848b01020bfc22084cb08da0c9c2fe80f90aca0cb412b80f2888310e413982db0442128c4248211072a0c8c0b9837500e900560b1858d0e4a193400a8439088217f21e9c1db05021db21d3c4db03171d0425d40158a46152c00a40a583160294438434f81461da447f4327872a10e4462431389160204105c20b0bde0dd40c5802d0146)))) (q (q (ReplayFast.packedGroup 6 0x24e448891a803b12c404980f104f20f4402f801d01b504ae3c0841a824f0d9c001412580c219d438887fe816f0a040ed80b681bf137425040c384521d8412880df0185045e42787d482270db4064410f848a0904072887281df08f418f894c81db0a0431440e18e1e0a040c385e681a304ac3fd40b58fbe2052009c01300c613ac289827d027a074c44580b50a0d033615282ec819319443f340c58612006a05bc25b04dd0296217849e810f021c04ec3af0d11021e11183c107ea029404c871709b61a2c25680b70bce163404e8087017b21140298841059a0df205bc4c904aa1314139864108d61ddc13382651175029604c80a4815f10bc12340a5864e1934111871710d6136c33f89310d1602941f484ad0b1e041435d82730af61062052c223064e1934448867f1102016c38e409d843a006c440805b0a76022c39980c281330e4c043c3ab0cad02161f0801107c5020633888810cc901ee097806f86d20dac005406b845621aa025c1f904c601540d78022804b0524298853509ce00941e282e7070101162aa80b68073133c26880ec806b1e94149804480230d9c00884f4805f0acc17d401186ce004400181170ef900762ad856080230db43438117003a004423c87888023045c008802f003a075423e402f86ce0074105839f005e0a1c3418039032212442e285c30b9e156c351870909f6043c040801303c609d43c688650406051401a40398cb6033431c8959037100be00e811708e61e22014c11102b90076017801d08b61ee200ec1170022082c017802908f213640568367007200cc02586650c8212342e285c30e12172c35d85490b4617340088029073e19fc33b861b09660fa40ee83b9003a1ca201cc1170022082c017802908f20c9426c82730072114431d861302fe24ec0ee84930496023c4a74029864a11e4014845106ea1aa4200893a809718e424685cf09f617142a482730c220ea4037804b03ba092c22b8115043e07c414f81d102ea05f401f80ef041a005c1cb808680730d9c0178479022e082c19284d9015a09cc01480110f6e1fbc22886a111ea1aa41ba893b0e7a100401c80bd05ba0bcc1cb848d0b861c241c2805b010e0622025c611102a17d2017c665022e082c008802f009601ac22d84bb09a20d9c02280e100661fec22d81e9080a0b3c1ba82c7024a202c0d6802d013a03143da80ed041e04ac0ad406f8c721b04308406b805e00440ea8117002200bc022848d0b8a173429285cb0d761524105804b006602141b982fd014a19dc23583670c8a22e409c806f042e083c005805b00d60e6c03d817306760c8c22484450e46044c18881150e5221b4307407b860e01ec18b82190031021608b8011008a19fa025c1170022075426c404583aa1e92017c1170416012c2398033005e03843fd8753022a12442e2854910160924022402f809611cc105802f08d613041cf862f096a123404285c30e12004c04c4085891a170c38480130d46172c35d85cd0b8a18fc31e8081015e22e4068869d03ce1db2017c367091a172c35d847308d618e431286550ca61e6420a82eb005d012e1058011022e0544025808500660e64317839f0982082c0088297019612d43208099826219fa042c04b02a200441058297128a0c8c1b982730c5e12442e186a3013210842128139113a1e74042860c813312442e187090d460e7c32081e30f1a080c09c8063084e0b7417d83810862026409e8608810b21042f98375024a12fc1de81fc8097045c0a8801104160a5c4a2831d01960dcc13983670c7218940f1808500660bf432a84950b8a170c351878d040619ec0a2814300c6049c34d83c5005e1afc20882ab0572161c0254085852e037c46d808508b61cfc3b88398810b0d9c312863903c612442e186a3096e1e3409c842708420bec1828309086202141d4804f0d4203220a8c11709b104c624685c30e1202042e286a30b9a03443ce802f028a104c0b4838081a309d413e86990a2600942bc80d08097194c02582bb0c910296008802c81030bac1e2838080230db408b83670022000c47781cb06e600ac1d2884b10fd012e391833b02c2238c18840118022206a01ac50f0a120ed42958503006a0542008c011022e0d82009c3c90fe50046008801306fe0d9c05280810366045c1cf848d0b861a8c384847b009619fc320862f03c61e340b48131070105a61e282750fda000404c40d18c7a188c29683e9076a14fc43c81e511421a6c15e81f480230d9c0528013022e00cc32c801106ce18e423d852f0ff6012c30881150c4a092c2c1402f892a172c2e186bb0d4602bc3f6401186ce196400980a50c72045c019802f078a06cc1e485130a0219541bf802b0ca612342e585c308f615dc351804b0c4a12dc4ac80d106321fb433d801105461cdc17e8649002e058426c81c708a1058619d8386805f029400983670caa19641bf81b3022e049c23d804a8027045c47781ab06e6065c0b08687078a0f24149827303660e7c009802f0c5e02661e283c9092217142e7855b09f62194284850f0a56026432081e30f760546126829d032608da009c02b06fe11fc0e5829304e610340d980270016109c08081eb05ba0bfc0a887470c5e12342e784fb0b861a8c2e584f900c2219401286990a2614d4280801303621e740a481690fd106c630183b502d2) (q (ReplayFast.packedGroup 6 0xce0298946805700fc05b400d864e00340e58609002619fc015862f0282003434582db006601041fc861a8083011444e403380560b6c006868b0c12004c33f862f028219dc2ab846f024e19c4019866506ca0ecc32b403387d2220c1ef85e703ca079c2aa8751040e19f437d402b801a12d41118013075e19c400880df000500360098689005619940748609001a186c3ad80f3009e136c32080c30d1612bc31781e300920efc1e180330ce10036344804109b61a2c015866501d218240f683950026049c33884ad078601a40ed862f00da088c468806706ca084410980590cee09cc09c800d0242178426440698d12010426d868b0026049c33883c3095a00ac33280e90c1219fc024806d04462344108867704e60fa42c985e509910126345867f0c5e0b6c39787550d650106015866501d207b400987c50fee02c40c5868880571a2400980410c3600ac023c003104101061bf8395002619fc1fc804f008219dc32084db07d21a2c49984af04aa179405e80030d1e021c3384041872a1c5a015c1ed06fe0e5400980410cee011c11187cf0176136c304868b12660484181806709b61a2c33f8369001601240c6845309720d9c36782410b4209cc371802a80cf001403486ee8093002c0c6817d089a1204145880c808f0dfc02081ed0026011c252818b0161011e31781db002619fc1bf80410cee0fa426d868b05b60f7c0694041872a004c33f813b11a20d9c0c886090c5e0b6c3458933028218d4015401380820384035839306ee06cc00985810e12022c33b80490c5e088c2dc801b0112016c1b38080808306cc042893300261604371868b0cae09540528640802701040098085022e125c023867709ba038430d81cf009e07a2023c013022e125c0d9804101c2195c04289330c36073c326868b0cca01e415f809906f219c41dc809f0c8212bc13d82550e1a179c16e858d083e108c3ff880308ea011c46a85190196147442b814f00cd045e02080e10cae186c0e7864d04521b6c435867700360afc1bc84f5007e213413681f881c3186c046c229039e06cc332839300d60d9c36d801b0ce219dc043808c808307b40208677011620842148013010a1a2c04f830307ba07a426e408b810a1a2c0d983930db6088c31781db0cca022c09c885d0aaa179c08b408b88521dcc211846b05ba0b62020c0850d1606cc33280410cae0e4c03580490c5e088c2dc801b0112016c034836901a612b4440858d0bce002c37c81590ee90226108808b01121ccc02880fc809306cc0428657126601ac30481210d16199403c81db120e052412c83670ce212b438d83df01c2179c1f583ed00c6152c271804903e50526090875f0a8e1b8c08bc71b01a70d9c338404180820afc326837703da021434583270606029604f881e808306cc332837703da0214345807906f202e40208933076a0eac338809f0c820c0c25781dd096609ec12a83270e1a179c2f2864d05be163441c85170ab61ffc276823b01a6033c2444013814a004c3e784f4814b0f9400980a50f9e195c042868b060606e440f4013810a06cc08b8677029208ac11487f50c9a1a2c31789070c36076c304866512660c0c0dc8671095a0f7c44181c107d60fb42f385ed0a72163427d82e100250526042868b100a195c0a48689014a0eac33881b907ca0c0a0a4c8050ab902160ea80110ce2021404c87cc810b06cc0ea80a508e61d2c3b580e5032e0a3c0a4808506a61b2a08bc6d90a8a10a43fb83930e2a045c3f2818683ab004433881d389b602720e8c4db0939072e0088808838f0db440f40eb81d60d6206fc38f01bd01ae1c9806a83831a2c31780e10c3506f6113869283730d9c0bb40a5845602920d9c36503630db4410411386ca044a0d7c47908f600b20d6c8e505f21cf2068c19d06da0d9426d80c8808710d4068845b0ff6101416482af0085015e02b84db0d15034621a837101a2002a072c74b08e61dac075808501ca17741ab873c83570b943bc8724816b03bc31d85f70c26189c05a870e80270eb4009419789aa03ac269410b87e2164c08584188327184c30a83c7002218820c8c4db0fed045e2b7849f045a1fd408b826105ea0ab2021c0430369062621781bc830f0c0421187d9055a09da061c22304a2232c38080c282fb11341aa844e82e711342288339065105be1b8836f001505a6144886882c30e4c11480530111009e10e86ef004e039c0af883482b70634122415186d60da400582d1069d0526016815d061504d60d78134821f11cc087887e828706bc234413d86fa0d941ce4131813a19c2087c7fd08a103c626281c10991039605684d506b6135a015c02b0991008e01180b382ee2082025c7e30cdd00ae256867080471c140a182650046119c2328055009621dc24d840306f9008e0a4870504ca00ac05980e501e2008c02a818d0d4d03c60a1804f067e0cf41b38131003204f424c831a81cb1c14350846100aa0b5a059c14304ca126c078402b82861c1426d826510fa03c412280e5043a02cc24c849b021e0a6c2ef802b0a1a0da41b28367084220fc44f81d906f9052623187048287099425e404f84ca08a40fc804f0d421c1209ec26503ee07e42de81a300aa247c43e413184ca089c078c461009503163ec82b50845030e079838d0186232c036816f018a0e2206dc3c304a9) (ReplayFast.packedGroup 6 0x1a2c38c85e70aaa039a02fc08d06fe0292015c05f0055002e2dd800b0ddd022e007894080db063c34440518cfe0044338800f0c8212c41d7868909b6182430d81190fba19da022c0030ca1010600786410c5e078c44c87db0fe2178a016c38f086605f2011c1db0a35003e059800f004600b4235836506ce19c403787a30ed203040478045074e1a8434585e90abe12b4020831d10221792022c0710d1100b60c8802384e6003c1b3802306ca0372011c3670ce2008c04e400f81660d9c338809d074e02cc03788090d1202cc0078045031a01b4016879a808b01440c3400f816620243448671008a249c0074045808a20243448023115a02841ae8136808b202434486710d1612b40598159022217a40228171016a179435685910f46056c1068209011e0e8418e845108d619fc06f8676808b0564059804500de063405a402d89020a2404c400f83fe0e9c011802d06ca1a2c256839f0cee16c430d864d00ce04ac33f82e3025e199408280cb0ef6003c2c581bf106e022c0b0412f9262246a016c0af0059048e24287ae823f120c1dc83b509ca22bc0cf8458820713a42be40d990f61a6a05cc3e903be225408d8103121602e436f833108b103561f4890b00ee048c0f084c30dbe139c15286fc819f078427540c78d4212e448e40ab87d6033a04cc1c9039a05a41208197042d01ae032820301b21d22028c2d100a20df4035815105a20614215840901aa026447584230dfe116c1c7846b05ba031c1b283670ce617a434584c50bce163427b83810f8501ae055842b02a203540358019023e0e3c118411f85a210ac40e406b80d601461bd815105a20614215840901aa02642d786ff023e0c6c0288018823f1c7c1b140ab8856021c05540d585a201bc0978408816b113c226818106aa235203fc3e90df602d40b0407d828a09f4100404b8006012a028c051108d01de0d08199088d01c61b38808805f0c4c017405f80e20852015c4730f4a06b40b74015800605dc015801480bb239c03b824b096208cc3a986570b6a151c28a82c4801f03e41e3800f09fa165c29b85210aea0cb403e807f0e6e017402f80b9027e047c0b3407980f21f6a063c01108e6108420f82f305e205cc014c1c50051001e00881430e7207ec06a80c7051a233429d815f000e1da20a1c1a3033a20d42688451089a0ce40a1419d821a057a06ac0110e7207ec063830d0f5609c406a8479034a233c22741978182001a0bdc04f0d1505e60bc81a902f500b6011802d00de118c0ac818d116d06463bb806e830f10a409d418385821c920b0c5130a66051a013c18302c1002e005802711e105f6168834c82db0d9416a860682c3060414c40a5814a01ba0a4c01b0cc9035e30d895b01ad050632088170bf904ee037836502b20312099c39106f9037e10982110272037a095c2350cfd04863d4865481e703cc33140df84e6133445c409f8426027c107409b893e12841c5843e81130a44121809b121900fe2178473011210840a68011007d022620f80df0111008601087fc822f2324094806e821f1fec22d8405036a0cdc43641058ce21eb433240f387d21982076c1150f0503ae177856b058501062628041098d039e2fe862f06321992020c04101d9039621986ec81c3230403740898efe03ac04440df86ae1dfa06dc81901b5022e04586d51001035e033867101ae199206ec0670ce2199430d80d78c5e147c43340cb8c9a19fc0d58664818710c439040bf8596102a05ec2730f4902ee09c887e805b217c037855f031a028c145802d0d3e16da05bc2850f6102d620c81bf082901e63aa871880770f5406b4007800e038c03c40078076038c00340ab91b2083a054c19d01c9029610e8159041e1b4c04fc0e700e9026608681328127120c19740158852121c00a407b80f61a52045c2850b59022626d84d4810f05640374085898202d2009c473002502061b381d6809b11cc225400b809a002a003c0070151001600280aa80f300140544075800a01d2036c06d02f901de1d585f480db116c344406b87220b441be406984aa1902033c00d0bf901261468776808b00ac22d813080830f3c488403f80de0322015c45b0b8d006e1bf83c1009e24ca009c1a7021d0036009804701a6006c020862f0726003432680130cfe024c2c685e70e361a2c0e9849c80370e4c01f868b0036074c428401b8056006c30d80410c5e003432680130cfe182421f83ff008a15642b48092808b19fc0a0839f03b6193444e827f04fa0d9433282e5078206ac095820508d6144c1a08594807f006c0208013095a18bc14084c10c36076c33f83650cca0f3c44180490bca182421a85bf0ced00ae0158689008a006c30d80410726003400980670aa6152401f40678c5e182433f8141017e227448384db1226095a01fc39300561a2400d861b008218bc0ed837d007e01440f88249121900ae0e5868b0036186c020862f072600ac1be40598d1212a447e804f802219c2022c22b008218bc00d861b03b6004c33f839306ca0d9c25085510cca19c433b83e9008a1a240e5816d0d15011626d868b05b60f7a00dc041001a014c00d836b06d206f4005401b8036058411483930ec6037403b404192360104006801306d61a2c33f837f0c9a24cc1b38671095a2244082858d04f6179c320817106d2002a020c1d50f9d))) (q (q (ReplayFast.packedGroup 6 0x246c24885c50b86164437187090d8a03c426484c500761eb41c186990a2600042738573006e0bbc2078592800300041538096800b0014345802501a612b4037891b092200742e186e30e1222d417b87ad08d60e8c16e82e50e7a0892002c68b004a034c25685e9000a01ba00ec3c3095a169c2eb4017805e062a003c21f002d00162d3817080070094001826b04da01ec002805300b2001c019821b003a016c48d84950b861c24440804e803b08441098295116603f40b58082800f000c13280410686199400180251082001402e8059092a09942e187090d46013c44782dd047e02ec498400586ca000c02a805904da03fc027884100f609940128007059a12542e1870907ca118400e806f123600f4002888f11020b7402d804300720cd2003c00300aa0164027884100f6009424a85c30e1200d40068461000e018448d4035843200d202ac00304ca0924012804110b217f2020c95b0c81000e020805300f6000c0fe81150722009425f837d08a60ae403186768083009425f890d1016114c230805500b201040fe81f906d2045410c81a3026a017c33f84470ced017e027847300bd010648680550081018e36183fc808301040374003921a202c25f805500060164027880b097e0f940128343092a170c384806f1236031c08b810d001a0314030c931111d0176029805c80bf11440518050807b086401e404183fa07e40948040800f013423980068007000c15881d8806b00d4037405d859a04ca02cc02f07c900f61b2806f022e00d60a5809e80570eb4048402181ee03d4282401d88e61134026804f0152007401582b700b2239401a8051004200f202cc04d064221b202bc02902ba1134228800908c20d4c0284005873e0012028c39f0651012e032892c808f0a94075404587ca016200bc0170862054c061817903861e5a001c0030279010e00183148083000c117403f800608c2017c00309bd009e0018630804b000c343401d8006138200dc0030ccd0066001861c802b000c2ff401180061a02007c0030cf1003600184428017000c21e4007805e107a001c00300221a2a001c00b0c5e003c32082750006009c00385e708a9001e0018665003a0054005862f001e1904125854b0f06046c2aa80070ea6217400681630036006200ac015001618bc00e800f0c82092c13a800d02c6000c0038753004e198449a81250e3201e43ab85f90bce17942f6806500c616342ad84fb047206dc08483270c9620bc0124015801618bc007864104ea010400a85d5007e179a00ac00309820034003800f0cbe0d9c00a832701f500fe005862f003a001c00787530aaa217409c854b008219041258275001a000c01385d5010a17b401f84fb110d0106005862f003a003c320824b04ea00340b180070ea6009c00d87190bca1d5c2ad82390212006638c85ed09f6092c0db85e70b1a01e4031806504ea006201fc435001e190411580ed02e9009e0078641096212bc0bd400d8022003200cc19500490046005800f0c82004400380d70007001c0078641000600fc413400380320d94013840d0006010c064403f80320d94013840d008a01b200cc027081a00640058007007e044c26d8041013610fc116838d03a10106089803f0082001c007800b0c820d94013840d00060174338404189b6214a01fc00f0c820d94013840d000619c4258800b000e1d4c34583c30bae179c0308516804f0d94025802701a20032013c00f000e0d9401f8189087500660138019002219c41d7868909b61f1c07280070016003c05840278032004433884c100ae027200cc365001e001c320882701d2003c003843a801706cc00c86570032002c007802703aa02a2013c027001e190434580af0239009e00380190c22009c016c011103d009e00381930c260064308800f0c821a2c12a88270bce16343ff805b0016088438e4019800e006430d401d800e186a00cc027003202bc493816303fe001c007864100ce12cc3268665029224c407c802d0d16004433881310ada007444884db0306162c2c780a706be1aec33b810b00fd00b6257827b0fc1009e00c80af0cfd006600c87cf03aa003200cc0070c36199400d80070032014400786410d1609543ef81408033003400886710032074c3e44019802219c400c81d30f9d006609d800f00de021c04f849901510036003808a8017000c40f400780be011c006805f001e01a416a838f00320d940168041043a1bcc005809f021a04440aa81fb0e72015428880270a7601d40c084db000d010602f8069001a0b541b28081001a01a416a836500be003c32083e509b61a2c07784af00821152040c68903960524007864109560202034c36500be023404c83e509b6003c34585e900d2179c2c683e509b61a2c0b68367020902660078641011a0f9426d868b095e003402f80990292020204cc07b043a10fc00584a306f6027c08681fa811b017c093813081031a2c00780ef010101063aa8040810304b40204039807206ba030c3ab0241017e02f83650362017e332805f1042003400880610d16006c0078641010219ac2f2855b0bce16342aa837f00be0044345839f0036003c320862f096e0edc1c18745076a0ee4344814f00c602ac2fc8429021d0186345800f0c820874317807900c2019a02fc36700be18bc007808d06fe190409883e509b6) (ReplayFast.packedGroup 5 0x195c33b84b50006071c3458657005e052433284c50996120c242804504e60b6c30d84910e920ee42e2805b0a92085c1da886102a6116442d86088007000432b81c708d6000432b840d0d1612d40a486650006123400385cb0b860ccc27c870907020ee416e8459084e067c0cd813902a60594304400788d6195c33b840d091a17142e585c30b4613e438483b507020d241dc82dd084e107c09c81530c12003417f888b09d215c417782530d71000e16d862f0992124445384850b860d1c3518002800b1a642bc851307d2168c41b859301b2001c15e832b0555000e03587b308e1000601280030c360004005800505a21fac08a848f0b8a15243948640800b000422d80050016000c30d864103ba092c24885c50b8615242ad870903de04543f580bf05a6003c1b28008801f013c2588473009a1134028817f06a602f411c40098c9a0024332400b8002244c00180050c36013c22d800b035e1344037891b123202240c6844f0ed212441e0811504920c7404785c50f2a2042005c45b01c1002602788910cfd001e0ef80ce800b000401787dc8003009433b80050006000430d804f091e17142e185490ab61c2400384b103ba092c005886103e20fb4004803111020d940794007800e1902005c5270c35001600180070002186c027840d000a18f425881dd04960d943308491078217142e185490b261c2439481f1020e223c40182a909e20fca002c0010006001c00283650c3612442e285c30a921c24005400987d612c427885430011002e02786410cca16cc447860905ba01ca002c007000212442e1870906d211cc027806f1236223c16e8013000a21fc39381570052015c48287a5003e02b40284009805606ea003c025000e0bfc03783650002246c24885c50b86168c2c886a30e12003c008818d0012000c146804910761da40d78479122a1ab407182fd059a157c10b82110676052c01f800b0fa50046000891b0922170c384804f111e000c0378001000e0bfc48d84910b8a168c2c885c30d461c2400781010c36013c33f862f1102012c0ed807c801f06340278377081a11cc48280490eee2304365826904e617bc229831d06a2056c1a08427011e04e41e0888f07420eb42418485008e08043524007804a01bc000891b091e170c384804f111e0b74498800590fe11cc0a6800d083d00063458017000a0bfc001837701a60d942f484ad0002006400786410036095413d824b03ba209c06d85e70bca0f7c00a854b0ab60ec41f483eb0ac2004404a8023000e009a000c0d3095a17a4037891b0002124441385c30dc61c2426485d7070609cc0a5888c8003034c256806f0202)) (q (ReplayFast.packedGroup 3 0x1b8c2e586bb0a92195c33b867f0c360fa42d5800506fe002437883b90506132c05c848501260a04485850b08b214d442d814680130fa437085490b460f2c00484850126047c091890b09d211642b880cd069500261f486e10a92168c41b84c70f4e0d1406a83b9076a20ca002c3e90cae123c2e186e30b961aec0a486650506097400240078d16000c0008657091e173c27d85c30dc600bc33b867f000e09540c58640800f11bc23683cd098601dc3fc40058756123c2e6859b0b861c2437185c50a92168c0a486650e4a0ee41da8005090a242c0818006800b02dc0024003805e1f74001400780420f9a001c5a70002) (ReplayFast.packedGroup 1 0x80710ab900063448001005a000a000c0010cad000e012802f0fba000c3458001096a0164003848f0b8a168c2e784fb0b86)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2301676 : (runProg 6 (evenMask 217) (s2301676,get4 s2301676 0) p2301676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h46 h48 h52 h56 h58 h59 h64 h105 h117 h120 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2301676 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1344 u28 28) u59 59),Z2583,Z4030⟩,⟨Z557,(R u32 Z1541 32),(R Z2857 u120 120),Z4155⟩,⟨Z792,(R (R Z1823 u44 44) u52 52),Z3353,Z792⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3707,(R (R Z1027 u5 5) u53 53)⟩⟩,⟨⟨(R u70 Z279 70),Z1410,(R (R Z2642 u113 113) u123 123),Z4062⟩,⟨Z619,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R (R Z3101 u122 122) u123 123),Z619⟩,⟨Z860,(R u117 Z1881 117),Z3432,Z860⟩,⟨(R u6 Z1077 6),(R Z2302 u41 41),Z3775,(R u6 Z1077 6)⟩⟩,⟨⟨Z431,(R (R Z1476 u89 89) u125 125),(R Z2698 u120 120),(R (R Z4086 u56 56) u120 120)⟩,⟨(R u70 Z667 70),Z1710,Z3211,(R u70 Z667 70)⟩,⟨Z907,Z1958,Z3522,Z907⟩,⟨(R u7 Z1130 7),(R u48 Z2383 48),Z3854,(R u7 Z1130 7)⟩⟩,⟨⟨Z484,Z1512,(R u117 Z2787 117),Z4125⟩,⟨(R u71 Z721 71),Z1751,(R (R (R Z3316 u96 96) u112 112) u120 120),(R u71 Z721 71)⟩,⟨(R Z949 u67 67),(R (R Z2034 u8 8) u56 56),Z3615,(R Z949 u67 67)⟩,⟨(R u57 Z1226 57),(R Z2430 u112 112),Z3880,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1353,(R (R Z2591 u113 113) u122 122),(R (R Z4044 u56 56) u120 120)⟩,⟨Z577,Z1571,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R (R Z4163 u56 56) u120 120)⟩,⟨(R u1 Z804 1),Z1835,Z3376,(R u1 Z804 1)⟩,⟨(R u117 Z1043 117),(R Z2221 u123 123),Z3716,(R u117 Z1043 117)⟩⟩,⟨⟨(R u71 Z312 71),Z1417,Z2675,Z4068⟩,⟨(R Z628 u69 69),(R u1 Z1656 1),(R u57 Z3111 57),(R Z628 u69 69)⟩,⟨Z873,(R Z1900 u69 69),Z3445,Z873⟩,⟨(R u70 Z1095 70),(R (R Z2326 u110 110) u125 125),Z3783,(R u70 Z1095 70)⟩⟩,⟨⟨(R Z443 u2 2),Z1481,(R u117 Z2742 117),Z4102⟩,⟨(R Z682 u110 110),Z1725,(R (R Z3234 u59 59) u64 64),(R Z682 u110 110)⟩,⟨(R Z921 u3 3),(R u7 Z1978 7),Z3564,(R Z921 u3 3)⟩,⟨(R u71 Z1152 71),(R u48 Z2389 48),Z3861,(R u71 Z1152 71)⟩⟩,⟨⟨Z503,Z1517,(R Z2805 u120 120),Z4130⟩,⟨(R u71 Z730 71),Z1760,Z3320,(R u71 Z730 71)⟩,⟨(R (R Z977 u28 28) u52 52),(R u121 (R u105 Z2098 105) 121),Z3629,(R (R Z977 u28 28) u52 52)⟩,⟨(R u57 Z1234 57),(R u57 Z2490 57),Z3884,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z1371 u89 89) u123 123),Z2607,Z4052⟩,⟨Z590,Z1576,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4167⟩,⟨(R u65 Z830 65),Z1846,Z3384,(R u65 Z830 65)⟩,⟨Z1057,Z2264,Z3722,Z1057⟩⟩,⟨⟨(R u1 Z370 1),(R Z1427 u96 96),Z2683,Z4074⟩,⟨(R u6 Z638 6),(R u105 (R u65 Z1675 65) 105),(R u57 Z3124 57),(R u6 Z638 6)⟩,⟨Z884,(R u6 Z1924 6),Z3500,Z884⟩,⟨(R u70 Z1103 70),(R u48 (R u46 Z2333 46) 48),Z3817,(R u70 Z1103 70)⟩⟩,⟨⟨Z460,Z1486,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4114⟩,⟨(R u7 Z695 7),Z1733,Z3246,(R u7 Z695 7)⟩,⟨Z931,(R u71 Z1997 71),Z3572,Z931⟩,⟨Z1163,Z2395,Z3866,Z1163⟩⟩,⟨⟨Z516,(R Z1531 u96 96),(R (R Z2829 u53 53) u56 56),(R (R Z4136 u56 56) u120 120)⟩,⟨(R u32 Z745 32),Z1775,Z3325,(R u32 Z745 32)⟩,⟨Z992,(R u121 (R u105 Z2106 105) 121),Z3644,Z992⟩,⟨(R (R Z1292 u28 28) u58 58),(R u57 Z2503 57),Z4017,(R (R Z1292 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1403,(R (R Z2618 u52 52) u59 59),Z4057⟩,⟨(R Z602 u5 5),(R Z1584 u96 96),Z3096,(R Z602 u5 5)⟩,⟨Z849,Z1850,Z3412,Z849⟩,⟨(R u6 Z1069 6),(R Z2271 u112 112),Z3760,(R u6 Z1069 6)⟩⟩,⟨⟨(R u65 Z399 65),Z1450,Z2693,Z4079⟩,⟨(R u46 (R u6 Z651 6) 46),Z1693,Z3199,(R u46 (R u6 Z651 6) 46)⟩,⟨Z898,(R u70 Z1941 70),Z3510,Z898⟩,⟨(R u7 Z1120 7),(R u48 (R u46 Z2342 46) 48),Z3833,(R u7 Z1120 7)⟩⟩,⟨⟨(R Z472 u66 66),(R u32 Z1493 32),(R (R Z2777 u53 53) u56 56),Z4120⟩,⟨(R u7 Z706 7),(R Z1743 u66 66),(R (R Z3263 u123 123) u125 125),(R u7 Z706 7)⟩,⟨Z939,(R u71 Z2003 71),Z3578,Z939⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),Z2422,Z3871,(R (R (R Z1213 u72 72) u96 96) u120 120)⟩⟩,⟨⟨Z527,(R u32 Z1537 32),(R u117 Z2846 117),Z4150⟩,⟨(R u48 (R u32 Z758 32) 48),Z1789,Z3335,(R u48 (R u32 Z758 32) 48)⟩,⟨Z1001,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3663,Z1001⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R Z2563 u52 52) u58 58),Z4025,(R (R Z1318 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1345 u28 28) u59 59),Z2586,Z4034⟩,⟨Z574,(R u32 Z1543 32),(R u57 Z2923 57),Z4156⟩,⟨(R u1 Z795 1),Z1828,Z3372,(R u1 Z795 1)⟩,⟨(R u117 Z1037 117),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3708,(R u117 Z1037 117)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1411,(R (R Z2644 u113 113) u123 123),Z4063⟩,⟨Z622,Z1640,(R (R Z3102 u122 122) u123 123),Z622⟩,⟨Z863,(R u117 Z1886 117),Z3434,Z863⟩,⟨(R u70 Z1089 70),(R u105 Z2313 105),Z3776,(R u70 Z1089 70)⟩⟩,⟨⟨Z437,(R (R Z1477 u89 89) u125 125),(R Z2699 u120 120),Z4087⟩,⟨(R u70 Z670 70),(R Z1715 u2 2),Z3231,(R u70 Z670 70)⟩,⟨Z913,(R u7 Z1965 7),Z3524,Z913⟩,⟨(R u71 Z1144 71),(R u48 Z2385 48),Z3858,(R u71 Z1144 71)⟩⟩,⟨⟨Z490,Z1513,(R u117 Z2788 117),Z4126⟩,⟨(R u71 Z723 71),Z1752,Z3317,(R u71 Z723 71)⟩,⟨Z951,(R (R (R Z2061 u72 72) u112 112) u120 120),Z3616,Z951⟩,⟨(R u57 Z1229 57),(R Z2433 u112 112),Z3881,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1356,(R (R Z2592 u113 113) u122 122),Z4048⟩,⟨Z578,Z1572,Z3052,(R (R Z4164 u56 56) u120 120)⟩,⟨(R u1 Z806 1),Z1837,Z3378,(R u1 Z806 1)⟩,⟨(R u117 Z1045 117),Z2257,Z3718,(R u117 Z1045 117)⟩⟩,⟨⟨(R u71 Z313 71),Z1421,Z2676,Z4070⟩,⟨(R Z631 u69 69),(R Z1661 u41 41),(R u57 Z3112 57),(R Z631 u69 69)⟩,⟨Z875,(R u6 Z1915 6),Z3446,Z875⟩,⟨(R u70 Z1097 70),(R u48 (R u46 Z2330 46) 48),Z3784,(R u70 Z1097 70)⟩⟩,⟨⟨Z453,(R u32 Z1482 32),(R (R u117 (R Z2747 u113 113) 117) u125 125),Z4106⟩,⟨Z686,Z1727,(R (R Z3236 u59 59) u64 64),Z686⟩,⟨Z926,(R u71 Z1988 71),Z3566,Z926⟩,⟨(R u71 Z1153 71),(R u48 Z2390 48),Z3862,(R u71 Z1153 71)⟩⟩,⟨⟨Z506,Z1525,Z2806,Z4131⟩,⟨(R u71 Z732 71),Z1763,Z3321,(R u71 Z732 71)⟩,⟨Z980,(R u121 (R u105 Z2100 105) 121),Z3632,Z980⟩,⟨(R u57 Z1235 57),(R u57 Z2496 57),Z3885,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z1372 u89 89) u123 123),Z2613,Z4053⟩,⟨Z596,Z1578,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z596⟩,⟨(R (R Z840 u89 89) u113 113),Z1847,Z3385,(R (R Z840 u89 89) u113 113)⟩,⟨(R u6 Z1060 6),Z2265,Z3735,(R u6 Z1060 6)⟩⟩,⟨⟨(R u1 Z373 1),Z1428,Z2687,Z4075⟩,⟨(R u46 (R u6 Z642 6) 46),(R u65 Z1679 65),(R Z3129 u53 53),(R u46 (R u6 Z642 6) 46)⟩,⟨(R Z892 u66 66),(R u46 (R u6 Z1925 6) 46),Z3501,(R Z892 u66 66)⟩,⟨Z1110,(R u46 Z2335 46),Z3823,Z1110⟩⟩,⟨⟨Z463,Z1487,Z2753,Z4116⟩,⟨(R u7 Z697 7),Z1736,(R (R Z3258 u123 123) u125 125),(R u7 Z697 7)⟩,⟨Z933,(R u71 Z1999 71),Z3574,Z933⟩,⟨(R u32 Z1168 32),Z2399,Z3867,(R u32 Z1168 32)⟩⟩,⟨⟨Z519,Z1534,(R u117 Z2843 117),Z4138⟩,⟨(R u48 Z746 48),Z1778,Z3327,(R u48 Z746 48)⟩,⟨Z998,(R u121 (R u105 Z2107 105) 121),Z3645,Z998⟩,⟨(R (R Z1293 u28 28) u58 58),(R Z2511 u53 53),Z4018,(R (R Z1293 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1404,(R (R Z2619 u52 52) u59 59),(R (R Z4059 u56 56) u120 120)⟩,⟨Z609,(R Z1585 u96 96),Z3097,Z609⟩,⟨Z854,Z1851,Z3417,Z854⟩,⟨(R u6 Z1073 6),(R Z2272 u112 112),Z3762,(R u6 Z1073 6)⟩⟩,⟨⟨(R u65 Z405 65),Z1451,(R Z2694 u120 120),Z4080⟩,⟨(R u46 (R u6 Z653 6) 46),Z1696,(R (R (R Z3205 u110 110) u122 122) u125 125),(R u46 (R u6 Z653 6) 46)⟩,⟨Z902,(R u70 Z1944 70),Z3512,Z902⟩,⟨(R u7 Z1124 7),(R u48 (R u46 Z2345 46) 48),Z3835,(R u7 Z1124 7)⟩⟩,⟨⟨Z474,(R u32 Z1494 32),(R u117 Z2784 117),Z4121⟩,⟨Z709,(R Z1744 u66 66),Z3291,Z709⟩,⟨Z942,(R u71 Z2004 71),Z3591,Z942⟩,⟨(R u57 Z1220 57),Z2424,Z3874,(R u57 Z1220 57)⟩⟩,⟨⟨(R (R Z550 u28 28) u44 44),(R u32 Z1538 32),(R u117 Z2847 117),Z4151⟩,⟨Z766,(R Z1794 u67 67),Z3339,Z766⟩,⟨Z1002,(R u105 Z2147 105),Z3670,Z1002⟩,⟨(R (R Z1319 u89 89) u122 122),(R (R Z2565 u52 52) u58 58),Z4026,(R (R Z1319 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1346 u28 28) u59 59),(R (R Z2588 u113 113) u122 122),Z4037⟩,⟨Z575,(R u32 Z1544 32),(R u57 Z2925 57),Z4157⟩,⟨(R u1 Z798 1),Z1833,Z3373,(R u1 Z798 1)⟩,⟨(R u117 Z1039 117),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3710,(R u117 Z1039 117)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1415,(R Z2645 u123 123),Z4066⟩,⟨Z625,(R u1 Z1644 1),(R Z3103 u123 123),Z625⟩,⟨(R Z866 u2 2),(R u117 Z1892 117),Z3437,(R Z866 u2 2)⟩,⟨(R u70 Z1091 70),(R u105 Z2315 105),Z3778,(R u70 Z1091 70)⟩⟩,⟨⟨Z440,(R (R Z1479 u89 89) u125 125),(R u117 Z2729 117),Z4088⟩,⟨(R u70 Z673 70),(R Z1716 u2 2),(R (R Z3232 u59 59) u64 64),(R u70 Z673 70)⟩,⟨Z916,(R u7 Z1976 7),Z3545,Z916⟩,⟨(R u71 Z1148 71),(R u48 Z2387 48),Z3859,(R u71 Z1148 71)⟩⟩,⟨⟨Z493,Z1514,Z2796,(R (R Z4128 u56 56) u120 120)⟩,⟨(R u71 Z726 71),Z1754,Z3318,(R u71 Z726 71)⟩,⟨(R (R Z973 u28 28) u52 52),(R u121 (R u105 Z2093 105) 121),Z3619,(R (R Z973 u28 28) u52 52)⟩,⟨(R u57 Z1231 57),(R u48 (R u46 Z2439 46) 48),Z3882,(R u57 Z1231 57)⟩⟩⟩,⟨⟨⟨Z141,Z1365,Z2594,Z4049⟩,⟨Z579,Z1573,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4165⟩,⟨(R u65 Z821 65),Z1839,Z3380,(R u65 Z821 65)⟩,⟨(R u117 Z1048 117),Z2259,Z3719,(R u117 Z1048 117)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1422 u96 96),Z2681,Z4071⟩,⟨Z633,(R u65 Z1670 65),(R u57 Z3117 57),Z633⟩,⟨Z878,(R u46 (R u6 Z1920 6) 46),Z3462,Z878⟩,⟨(R u70 Z1100 70),(R u48 (R u46 Z2331 46) 48),Z3787,(R u70 Z1100 70)⟩⟩,⟨⟨Z457,(R u32 Z1483 32),(R (R u117 (R Z2748 u113 113) 117) u125 125),(R (R Z4109 u56 56) u120 120)⟩,⟨(R u7 Z688 7),Z1730,(R Z3237 u59 59),(R u7 Z688 7)⟩,⟨Z928,(R u71 Z1991 71),Z3568,Z928⟩,⟨(R u71 Z1155 71),(R u48 Z2392 48),Z3863,(R u71 Z1155 71)⟩⟩,⟨⟨Z510,Z1526,Z2823,Z4133⟩,⟨Z735,(R Z1768 u3 3),Z3323,Z735⟩,⟨Z986,(R u121 (R u105 Z2102 105) 121),Z3641,Z986⟩,⟨Z1269,(R u57 Z2497 57),Z3886,Z1269⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z1373 u123 123),(R (R Z2615 u52 52) u59 59),Z4054⟩,⟨Z599,Z1579,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z599⟩,⟨Z845,Z1848,Z3386,Z845⟩,⟨(R u6 Z1063 6),Z2269,Z3756,(R u6 Z1063 6)⟩⟩,⟨⟨(R u1 Z379 1),Z1444,Z2688,Z4076⟩,⟨(R u6 Z647 6),(R u105 (R u65 Z1681 65) 105),Z3158,(R u6 Z647 6)⟩,⟨(R Z894 u66 66),(R u70 Z1935 70),Z3505,(R Z894 u66 66)⟩,⟨(R u7 Z1113 7),(R u48 (R u46 Z2340 46) 48),Z3824,(R u7 Z1113 7)⟩⟩,⟨⟨Z466,Z1490,Z2770,Z4117⟩,⟨(R u7 Z700 7),(R Z1741 u66 66),(R (R Z3259 u123 123) u125 125),(R u7 Z700 7)⟩,⟨Z935,(R u71 Z2000 71),Z3575,Z935⟩,⟨(R u32 Z1174 32),Z2401,Z3868,(R u32 Z1174 32)⟩⟩,⟨⟨(R Z522 u67 67),(R u32 Z1535 32),(R u117 Z2844 117),Z4139⟩,⟨(R u48 (R u32 Z749 32) 48),Z1784,Z3331,(R u48 (R u32 Z749 32) 48)⟩,⟨Z999,(R u121 (R u105 Z2109 105) 121),Z3652,Z999⟩,⟨(R (R Z1295 u28 28) u58 58),Z2541,Z4021,(R (R Z1295 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1405,Z2627,Z4060⟩,⟨Z610,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R Z3099 u122 122) u123 123),Z610⟩,⟨Z856,Z1852,Z3422,Z856⟩,⟨(R u6 Z1074 6),(R Z2274 u112 112),Z3763,(R u6 Z1074 6)⟩⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z1453,(R Z2695 u120 120),Z4083⟩,⟨(R u70 Z661 70),Z1701,(R (R (R Z3207 u110 110) u122 122) u125 125),(R u70 Z661 70)⟩,⟨Z903,(R u70 Z1947 70),Z3515,Z903⟩,⟨(R u7 Z1127 7),(R u46 Z2348 46),Z3837,(R u7 Z1127 7)⟩⟩,⟨⟨Z478,(R u32 Z1496 32),(R u117 Z2785 117),Z4122⟩,⟨(R u71 Z717 71),Z1746,(R (R (R Z3314 u96 96) u112 112) u120 120),(R u71 Z717 71)⟩,⟨(R Z945 u67 67),Z2005,Z3593,(R Z945 u67 67)⟩,⟨(R u57 Z1223 57),Z2425,Z3875,(R u57 Z1223 57)⟩⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R u32 Z1539 32),Z2849,Z4152⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R Z1798 u67 67),Z3341,(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨Z1003,(R (R Z2169 u110 110) u122 122),Z3690,Z1003⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R Z2567 u52 52) u58 58),(R (R Z4028 u56 56) u120 120),(R (R Z1320 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z1347 u28 28) u59 59),(R (R Z2589 u113 113) u122 122),Z4038⟩,⟨Z576,Z1547,(R u57 Z2927 57),(R (R Z4162 u56 56) u120 120)⟩,⟨(R u1 Z802 1),Z1834,Z3375,(R u1 Z802 1)⟩,⟨Z1041,Z2214,Z3712,Z1041⟩⟩,⟨⟨(R u71 Z311 71),Z1416,(R (R Z2646 u113 113) u123 123),Z4067⟩,⟨(R Z627 u69 69),(R u1 Z1653 1),(R u57 Z3106 57),(R Z627 u69 69)⟩,⟨(R Z868 u2 2),(R u117 Z1895 117),Z3443,(R Z868 u2 2)⟩,⟨(R u70 Z1093 70),(R u105 Z2320 105),Z3780,(R u70 Z1093 70)⟩⟩,⟨⟨(R Z442 u2 2),(R (R Z1480 u89 89) u125 125),(R u117 Z2736 117),Z4089⟩,⟨(R u70 Z676 70),Z1722,(R (R Z3233 u59 59) u64 64),(R u70 Z676 70)⟩,⟨(R Z919 u3 3),(R u7 Z1977 7),Z3563,(R Z919 u3 3)⟩,⟨(R u71 Z1150 71),(R u48 Z2388 48),Z3860,(R u71 Z1150 71)⟩⟩,⟨⟨(R Z495 u3 3),Z1516,Z2797,Z4129⟩,⟨(R u71 Z729 71),Z1757,Z3319,(R u71 Z729 71)⟩,⟨(R (R Z975 u28 28) u52 52),(R u121 (R u105 Z2096 105) 121),Z3623,(R (R Z975 u28 28) u52 52)⟩,⟨(R u57 Z1232 57),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3883,(R u57 Z1232 57)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z1370 u89 89) u123 123),Z2606,Z4051⟩,⟨Z580,Z1575,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4166⟩,⟨(R u65 Z824 65),Z1841,Z3382,(R u65 Z824 65)⟩,⟨(R Z1051 u69 69),Z2263,Z3721,(R Z1051 u69 69)⟩⟩,⟨⟨Z368,(R Z1426 u96 96),Z2682,(R (R Z4073 u56 56) u120 120)⟩,⟨(R u6 Z635 6),(R u65 Z1673 65),(R u57 Z3118 57),(R u6 Z635 6)⟩,⟨Z880,(R u46 (R u6 Z1923 6) 46),Z3491,Z880⟩,⟨(R u70 Z1102 70),(R u48 (R u46 Z2332 46) 48),Z3789,(R u70 Z1102 70)⟩⟩,⟨⟨Z459,(R u32 Z1485 32),(R (R u117 (R Z2751 u113 113) 117) u125 125),Z4113⟩,⟨(R u7 Z694 7),Z1731,Z3245,(R u7 Z694 7)⟩,⟨Z929,(R u71 Z1993 71),Z3570,Z929⟩,⟨(R u71 Z1156 71),Z2394,Z3864,(R u71 Z1156 71)⟩⟩,⟨⟨Z512,(R Z1528 u96 96),Z2824,Z4134⟩,⟨Z739,(R Z1769 u3 3),Z3324,Z739⟩,⟨Z987,(R u121 (R u105 Z2104 105) 121),Z3642,Z987⟩,⟨(R (R Z1291 u28 28) u58 58),(R u57 Z2502 57),Z4015,(R (R Z1291 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1374 u89 89) u123 123),(R (R Z2616 u52 52) u59 59),Z4056⟩,⟨(R Z601 u5 5),(R Z1581 u96 96),Z3095,(R Z601 u5 5)⟩,⟨Z847,Z1849,Z3388,Z847⟩,⟨(R u6 Z1067 6),(R Z2270 u112 112),Z3758,(R u6 Z1067 6)⟩⟩,⟨⟨(R u1 Z382 1),Z1449,Z2689,Z4078⟩,⟨(R u46 (R u6 Z648 6) 46),(R u105 (R u65 Z1684 65) 105),(R (R Z3180 u58 58) u64 64),(R u46 (R u6 Z648 6) 46)⟩,⟨(R Z897 u66 66),(R u70 Z1938 70),Z3508,(R Z897 u66 66)⟩,⟨(R u7 Z1116 7),(R u48 (R u46 Z2341 46) 48),Z3830,(R u7 Z1116 7)⟩⟩,⟨⟨(R Z469 u66 66),(R u32 Z1492 32),Z2771,(R (R Z4119 u56 56) u120 120)⟩,⟨(R u7 Z703 7),(R Z1742 u66 66),(R (R Z3260 u123 123) u125 125),(R u7 Z703 7)⟩,⟨Z937,(R u71 Z2002 71),Z3577,Z937⟩,⟨(R (R Z1186 u8 8) u56 56),Z2420,Z3870,(R (R Z1186 u8 8) u56 56)⟩⟩,⟨⟨(R Z526 u67 67),(R u32 Z1536 32),(R u117 Z2845 117),(R (R Z4149 u56 56) u120 120)⟩,⟨(R u48 (R u32 Z755 32) 48),Z1786,Z3333,(R u48 (R u32 Z755 32) 48)⟩,⟨Z1000,Z2117,Z3656,Z1000⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R Z2562 u52 52) u58 58),Z4022,(R (R Z1317 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1409,(R (R Z2641 u113 113) u123 123),Z4061⟩,⟨Z616,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R Z3100 u122 122) u123 123),Z616⟩,⟨Z858,(R (R Z1876 u5 5) u53 53),Z3427,Z858⟩,⟨(R u6 Z1076 6),Z2276,Z3773,(R u6 Z1076 6)⟩⟩,⟨⟨Z421,Z1457,(R Z2696 u120 120),Z4084⟩,⟨(R u70 Z664 70),Z1707,(R (R (R Z3209 u110 110) u122 122) u125 125),(R u70 Z664 70)⟩,⟨Z905,(R u70 Z1950 70),Z3517,Z905⟩,⟨(R u7 Z1129 7),Z2382,Z3841,(R u7 Z1129 7)⟩⟩,⟨⟨Z481,(R u32 Z1497 32),(R u117 Z2786 117),Z4123⟩,⟨(R u71 Z720 71),Z1748,(R (R (R Z3315 u96 96) u112 112) u120 120),(R u71 Z720 71)⟩,⟨(R Z947 u67 67),(R u48 Z2016 48),Z3613,(R Z947 u67 67)⟩,⟨(R u57 Z1225 57),Z2427,Z3876,(R u57 Z1225 57)⟩⟩,⟨⟨(R (R Z553 u28 28) u44 44),(R u32 Z1540 32),Z2850,(R (R Z4154 u56 56) u120 120)⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1799,Z3352,(R (R (R Z791 u72 72) u96 96) u112 112)⟩,⟨Z1004,Z2170,Z3696,Z1004⟩,⟨Z1322,Z2579,Z4029,Z1322⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2301676 ok2301676)
