import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2477891 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8389501035) (lf 155653) (lf 155653)) (node (lf 88521357631641) (lf 3162463) (lf 88521357631641) (lf 88521357631641)) (node (lf 1116994424494424216) (lf 136354877866086) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 941365585509941392)) (node (node (lf 385041) (lf 1851570) (lf 385041) (lf 385041)) (node (lf 88859811084653856798556166) (lf 139269) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11732412989545260630046) (lf 9150562459341049888920)) (node (node (lf 6641530511650192507012) (lf 3293455) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288703013) (lf 16912539772) (lf 3288703013) (lf 3288703013)) (lf 8412670170696942895236) (lf 122610245099679)) (node (node (lf 50031738707987) (lf 3359035) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550856883) (lf 117659824472116) (lf 12550856883) (lf 12550856883)) (lf 12175328513094859710530) (lf 61029808365639))) (node (node (node (lf 873787397950718084) (lf 139104127639781) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476967587) (lf 3539303) (lf 11476967587) (lf 11476967587)) (lf 103916399583387) (lf 1531274456545771588)) (node (node (lf 1187857) (lf 1711436585126035516) (lf 1187857) (lf 1187857)) (node (lf 8486322024707295297670) (lf 14227767301) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4094042145) (lf 122060556427466)) (node (node (lf 84023517438318590189256710) (lf 3490073) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8707709976289488486564) (lf 14228267092) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118210990497987) (lf 1777873)) (node (node (lf 1286173) (lf 3391811) (lf 1286173) (lf 1286173)) (node (lf 103916265447603) (lf 136351656640566) (lf 103916265447603) (lf 103916265447603)) (lf 1679437) (lf 131407143297191))) (node (node (node (lf 1237127) (lf 7449927759) (lf 1237127) (lf 1237127)) (node (lf 55528357437477) (lf 3441009) (lf 55528357437477) (lf 55528357437477)) (lf 33539064504349) (lf 52232641372183)) (node (node (lf 3422773267) (lf 17047716088) (lf 3422773267) (lf 3422773267)) (node (lf 128105521160357) (lf 2080773) (lf 128105521160357) (lf 128105521160357)) (lf 13356277955) (lf 14832853197)) (node (node (lf 7896026205551422750854) (lf 3227941) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040468655) (lf 2080913) (lf 16040468655) (lf 16040468655)) (lf 44535120453641) (lf 15369789635)) (node (node (lf 14832378013) (lf 3490121) (lf 14832378013) (lf 14832378013)) (node (lf 11437260579116744491030) (lf 126457259802696) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15906480325) (lf 1117020816129425608))) (node (node (node (lf 368645) (lf 1144045712428351662) (lf 368645) (lf 368645)) (node (lf 125906229502117) (lf 3506553) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021021) (lf 14564384969)) (node (node (lf 29139004497941) (lf 3547567) (lf 29139004497941) (lf 29139004497941)) (node (lf 129204361732267) (lf 13422878792) (lf 129204361732267) (lf 129204361732267)) (lf 55531042086981) (lf 52232909938767)) (node (node (lf 101715631349909) (lf 3244331) (lf 101715631349909) (lf 101715631349909)) (node (lf 97318457409680) (lf 100066832859176) (lf 97318457409680) (lf 97318457409680)) (lf 128107668906181) (lf 13134568224772871192612)) (node (node (lf 86441664369572614550798358) (lf 3473749) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 855785096552431766) (lf 128657222615126) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448519) (lf 13355938164155175485482)))) (node (node (node (node (lf 548883) (lf 59930565189709) (lf 548883) (lf 548883)) (node (lf 725166411895472272) (lf 3342687) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 33539064422427) (lf 138554169589866) (lf 33539064422427) (lf 33539064422427)) (lf 5704933395)) (node (node (lf 647215) (lf 3080313) (lf 647215) (lf 647215)) (node (lf 127004935774371) (lf 10200743941) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866543) (lf 51133398278219)) (node (node (lf 7822230220957885309060) (lf 3490067) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7315234853) (lf 10201735192) (lf 7315234853) (lf 7315234853)) (lf 47833655337027) (lf 140202699579551)) (node (node (lf 102815008792731) (lf 3522875) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550824083) (lf 128654940913716) (lf 12550824083) (lf 12550824083)) (lf 129206509478091) (lf 1612349146651181126))) (node (node (node (lf 303109) (lf 139104127639725) (lf 303109) (lf 303109)) (node (lf 12013854883) (lf 3457387) (lf 12013854883) (lf 12013854883)) (lf 102816351084699) (lf 1531274456545656852)) (node (node (lf 663569) (lf 16980484285) (lf 663569) (lf 663569)) (node (lf 26940786663433) (lf 14630469637) (lf 26940786663433) (lf 26940786663433)) (lf 175926021586976) (lf 122060489179290)) (node (node (lf 118207768879251) (lf 3244315) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228259887) (lf 14630920282) (lf 4228259887) (lf 4228259887)) (lf 127008023060679) (lf 1859683)) (node (node (lf 4093911069) (lf 3227973) (lf 4093911069) (lf 4093911069)) (node (lf 103916265447573) (lf 116560715481146) (lf 103916265447573) (lf 103916265447573)) (lf 5436448837) (lf 1071984270166769830))) (node (node (node (lf 40134926082057) (lf 13503516619794991923246) (lf 40134926082057) (lf 40134926082057)) (node (lf 88255274378863047984037892) (lf 3359091) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4094074925) (lf 1540282755446259734)) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 8560081976655523119240) (lf 1187975) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235342531) (lf 139103053766869)) (node (node (lf 18143619768329) (lf 3211559) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819226791) (lf 102264782405656) (lf 12819226791) (lf 12819226791)) (lf 1477220814650114056) (lf 15504007331)) (node (node (lf 8117414157133615939732) (lf 3293515) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1396149973036613654) (lf 17047289928) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 5436465227) (lf 1117020815994978472))) (node (node (node (lf 9887797121271134814212) (lf 7315529777) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8412526040113556504708) (lf 3375485) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1135011022429913260) (lf 119311441666201)) (node (node (lf 83417800140907063963435012) (lf 3227913) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816082649251) (lf 14362402902) (lf 102816082649251) (lf 102816082649251)) (lf 112713432342723) (lf 1576312102153994270)) (node (node (lf 7969714099905612644488) (lf 3375413) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959857203) (lf 117659019165736) (lf 3959857203) (lf 3959857203)) (lf 7969930299079227113608) (lf 128108474425509)) (node (node (lf 10671579287) (lf 3408215) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297269) (lf 125358956118106) (lf 136901614297269) (lf 136901614297269)) (lf 16040714443) (lf 130307900137643)))) (node (node (node (node (lf 1335429) (lf 8389501029) (lf 1335429) (lf 1335429)) (node (lf 3422855203) (lf 3424613) (lf 3422855203) (lf 3422855203)) (node (lf 11584834534455804051482) (lf 17047715964) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6107586627)) (node (node (lf 1695889) (lf 16712016057) (lf 1695889) (lf 1695889)) (node (lf 100617059360931) (lf 12080021509) (lf 100617059360931) (lf 100617059360931)) (lf 860289795624386718) (lf 104575551798932480008470554)) (node (node (lf 30238650343447) (lf 3227925) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992683) (lf 12080783412) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 1827025)) (node (node (lf 120409073885339) (lf 3326271) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661834773) (lf 102266795671606) (lf 33538661834773) (lf 33538661834773)) (lf 120410416439491) (lf 13208364209366475784230))) (node (node (node (lf 1351813) (lf 1135037413930598572) (lf 1351813) (lf 1351813)) (node (lf 8338730055520019054755) (lf 3342701) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 846779546229620890) (lf 120960776315076)) (node (node (lf 1712273) (lf 17114718399) (lf 1712273) (lf 1712273)) (node (lf 10920688686960707141640) (lf 15435874309) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5033730115) (lf 51133398294557)) (node (node (lf 100615985488019) (lf 3522847) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449468971) (lf 15436226662) (lf 7449468971) (lf 7449468971)) (lf 127008023109831) (lf 6778806307)) (node (node (lf 6241624093) (lf 3211591) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163571348) (lf 126456320278586) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315497029) (lf 128108608659625))) (node (node (node (lf 110512261243017) (lf 140203773485263) (lf 110512261243017) (lf 110512261243017)) (node (lf 99517145063587) (lf 3506547) (lf 99517145063587) (lf 99517145063587)) (lf 8389107741) (lf 122060287959190)) (node (node (lf 12013756563) (lf 3293443) (lf 12013756563) (lf 12013756563)) (node (lf 1400875) (lf 11275395112) (lf 1400875) (lf 1400875)) (lf 46734143692867) (lf 14832804045)) (node (node (lf 1261025489527685128) (lf 3375401) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1450033) (lf 119856968712216) (lf 1450033) (lf 1450033)) (lf 128106595147973) (lf 1876069)) (node (node (lf 4228128799) (lf 3178833) (lf 4228128799) (lf 4228128799)) (node (lf 105015777091735) (lf 126458065109076) (lf 105015777091735) (lf 105015777091735)) (lf 5302214727) (lf 59930565173323))) (node (node (node (lf 1286277) (lf 1657385143260282928) (lf 1286277) (lf 1286277)) (node (lf 56627600613411) (lf 3473789) (lf 56627600613411) (lf 56627600613411)) (lf 1564735) (lf 14564368537)) (node (node (lf 117108257235091) (lf 3244301) (lf 117108257235091) (lf 117108257235091)) (node (lf 837765199746654370) (lf 15301927012) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840311491) (lf 14967070879)) (node (node (lf 7969822190145161560200) (lf 3506485) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3691405347) (lf 128654135607336) (lf 3691405347) (lf 3691405347)) (lf 8560262142083443753096) (lf 128108474179749)) (node (node (lf 14966579351) (lf 3539287) (lf 14966579351) (lf 14966579351)) (node (lf 101716973658265) (lf 138553095848026) (lf 101716973658265) (lf 101716973658265)) (lf 8781650092566125297862) (lf 129207851638955)))) (node (node (node (node (lf 1597575) (lf 8389500973) (lf 1597575) (lf 1597575)) (node (lf 6644097059) (lf 3359079) (lf 6644097059) (lf 6644097059)) (lf 105016045559987) (lf 51132995625029)) (node (node (lf 1433759) (lf 68726792364093) (lf 1433759) (lf 1433759)) (node (lf 6715398561535624495238) (lf 12482723845) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1144019320927797406) (lf 122610379350219)) (node (node (lf 47830836371475) (lf 3277079) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906250925) (lf 12483436602) (lf 15906250925) (lf 15906250925)) (lf 98530627489893313900199942) (lf 14832836769)) (node (node (lf 120409073868947) (lf 3440961) (lf 120409073868947) (lf 120409073868947)) (node (lf 1387141674136125476) (lf 119858981978166) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 981897982156300482) (lf 131407277777095))) (node (node (node (lf 188423) (lf 1957999) (lf 188423) (lf 188423)) (node (lf 29140078338083) (lf 3309935) (lf 29140078338083) (lf 29140078338083)) (lf 4094124077) (lf 120960574849172)) (node (node (lf 3422724115) (lf 17114833145) (lf 3422724115) (lf 3422724115)) (node (lf 101716168335525) (lf 16643981317) (lf 101716168335525) (lf 101716168335525)) (lf 5570617411) (lf 68725718556701)) (node (node (lf 6715326495144419672198) (lf 3277089) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 91277957943850287122169894) (lf 16644186232) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8486466157489704943750) (lf 7181459523)) (node (node (lf 12684861595) (lf 3375433) (lf 12684861595) (lf 12684861595)) (node (lf 1499191) (lf 17047175226) (lf 1499191) (lf 1499191)) (lf 15906480331) (lf 136904835899593))) (node (node (node (lf 237585) (lf 1144045712696983758) (lf 237585) (lf 237585)) (node (lf 125906229436579) (lf 3408249) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665325) (lf 14564384981)) (node (node (lf 46730922074131) (lf 3416479) (lf 46730922074131) (lf 46730922074131)) (node (lf 10994520702001000833058) (lf 12214919222) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 16980353181)) (node (node (lf 101715631349911) (lf 3506473) (lf 101715631349911) (lf 101715631349911)) (node (lf 3288703017) (lf 136349643374616) (lf 3288703017) (lf 3288703017)) (lf 119310502125705) (lf 59930162274341)) (node (node (lf 6375596059) (lf 3277139) (lf 6375596059) (lf 6375596059)) (node (lf 105015642742935) (lf 17047388244) (lf 105015642742935) (lf 105015642742935)) (lf 7449731143) (lf 13355938164705535475786))) (node (node (node (lf 1679517) (lf 811059) (lf 1679517) (lf 1679517)) (node (lf 56628003266595) (lf 57349) (lf 56628003266595) (lf 56628003266595)) (lf 4228309039) (lf 16711885001)) (node (node (lf 99516339658901) (lf 3162383) (lf 99516339658901) (lf 99516339658901)) (node (lf 1417261) (lf 15704580202) (lf 1417261) (lf 1417261)) (lf 125908377215173) (lf 17114587343)) (node (node (lf 50031738724379) (lf 3424567) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282405043) (lf 100067638165556) (lf 12282405043) (lf 12282405043)) (lf 50033081278531) (lf 1044961022799544484)) (node (node (lf 2214846493) (lf 3178845) (lf 2214846493) (lf 2214846493)) (node (lf 833265998702641304) (lf 136354743648356) (lf 833265998702641304) (lf 833265998702641304)) (lf 12396576851988690042896) (lf 1062978719843958954))))) (node (node (node (node (node (lf 286725) (lf 7315742797) (lf 286725) (lf 286725)) (node (lf 10805829789) (lf 3211615) (lf 10805829789) (lf 10805829789)) (node (lf 1531963) (lf 138553901154406) (lf 1531963) (lf 1531963)) (lf 5839167571)) (node (node (lf 647185) (lf 2039929) (lf 647185) (lf 647185)) (node (lf 88859811120685952352403462) (lf 1187845) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 105015911309487) (lf 1794139)) (node (node (lf 7822122132367603810436) (lf 3326223) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094042157) (lf 2080775) (lf 4094042157) (lf 4094042157)) (lf 8412670172895966150788) (lf 140202699612367)) (node (node (lf 10404224882845128286226) (lf 3391803) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12282388643) (lf 119858847760436) (lf 12282388643) (lf 12282388643)) (lf 12175328519692063703115) (lf 61029808365607))) (node (node (node (lf 1089541) (lf 130307900350669) (lf 1089541) (lf 1089541)) (node (lf 12013838499) (lf 3359083) (lf 12013838499) (lf 12013838499)) (lf 105015911276715) (lf 1531274456545771540)) (node (node (lf 139273) (lf 1711436585126035516) (lf 139273) (lf 139273)) (node (lf 1384489) (lf 14228168788) (lf 1384489) (lf 1384489)) (lf 175926021685296) (lf 122060556427418)) (node (node (lf 84023517546408279781031942) (lf 3522841) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1433647) (lf 14362001425) (lf 1433647) (lf 1433647)) (lf 127007083520195) (lf 1777825)) (node (node (lf 1946378261) (lf 3490115) (lf 1946378261) (lf 1946378261)) (node (lf 103915996995749) (lf 138550679928886) (lf 103915996995749) (lf 103915996995749)) (lf 5436448843) (lf 1071984270166999238))) (node (node (node (lf 1368199) (lf 7449927727) (lf 1368199) (lf 1368199)) (node (lf 55528894308389) (lf 3457393) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860085) (lf 1540282755446358086)) (node (node (lf 5570256915) (lf 3162371) (lf 5570256915) (lf 5570256915)) (node (lf 128105521225897) (lf 2080901) (lf 128105521225897) (lf 128105521225897)) (lf 13624713411) (lf 16980353243)) (node (node (lf 1253401) (lf 3309861) (lf 1253401) (lf 1253401)) (node (lf 11745452199) (lf 92369177608216) (lf 11745452199) (lf 11745452199)) (lf 44535120437257) (lf 15369789603)) (node (node (lf 12684861589) (lf 3162443) (lf 12684861589) (lf 12684861589)) (node (lf 1396149973036711974) (lf 128656283091016) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 15906611405) (lf 1117020816129425576))) (node (node (node (lf 368669) (lf 7449976913) (lf 368669) (lf 368669)) (node (lf 6641602578041397330052) (lf 3539321) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971885) (lf 16711885015)) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (node (lf 102815948431523) (lf 14227767303) (lf 102815948431523) (lf 102815948431523)) (lf 97926090784102505085681668) (lf 52232909938719)) (node (node (lf 101715094446217) (lf 3260715) (lf 101715094446217) (lf 101715094446217)) (node (lf 97318457376912) (lf 102265856147496) (lf 97318457376912) (lf 97318457376912)) (lf 119310502109321) (lf 1603340847750348836)) (node (node (lf 10805829787) (lf 3490133) (lf 10805829787) (lf 10805829787)) (node (lf 855784546461073558) (lf 136353804124246) (lf 855784546461073558) (lf 855784546461073558)) (lf 16040730831) (lf 131407546245323)))) (node (node (node (node (lf 548899) (lf 59930565189677) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 3514795) (lf 1335331) (lf 1335331)) (node (lf 32439015923739) (lf 17047568490) (lf 32439015923739) (lf 32439015923739)) (lf 6107619411)) (node (node (lf 9961593105864873607174) (lf 3080313) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 100617059377319) (lf 10201636888) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866527) (lf 51133398278171)) (node (node (lf 1237015) (lf 3522835) (lf 1237015) (lf 1237015)) (node (lf 7315365933) (lf 11274616849) (lf 7315365933) (lf 7315365933)) (lf 56629748359235) (lf 1827037)) (node (node (lf 120407194837147) (lf 3277117) (lf 120407194837147) (lf 120407194837147)) (node (lf 6863008549520194945170) (lf 136351522422836) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 120410282221763) (lf 1612349146651181094))) (node (node (node (lf 565253) (lf 139104127590605) (lf 565253) (lf 565253)) (node (lf 15235080355) (lf 3178861) (lf 15235080355) (lf 15235080355)) (lf 855787295844221098) (lf 121510599237829)) (node (node (lf 1187977) (lf 16980353213) (lf 1187977) (lf 1187977)) (node (lf 26940786647049) (lf 14630821978) (lf 26940786647049) (lf 26940786647049)) (lf 175925887369248) (lf 1810525)) (node (node (lf 100615985504407) (lf 3277083) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449485359) (lf 15301640209) (lf 7449485359) (lf 7449485359)) (lf 118211393151171) (lf 6913040483)) (node (node (lf 6241394717) (lf 3293509) (lf 6241394717) (lf 6241394717)) (node (lf 101716973625493) (lf 117660227125306) (lf 101716973625493) (lf 101716973625493)) (lf 6241787981) (lf 1071983720075411622))) (node (node (node (lf 79790579942186610048679940) (lf 140203773485287) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88255274414894044026257412) (lf 3391859) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4094074909) (lf 12617996332616565440534)) (node (node (lf 12013707411) (lf 3227907) (lf 12013707411) (lf 12013707411)) (node (lf 8560118005452542083208) (lf 10200743943) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15235375299) (lf 121510733455517)) (node (node (lf 18143619751945) (lf 3227943) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040452263) (lf 109961363914776) (lf 16040452263) (lf 16040452263)) (lf 1477224663142154248) (lf 15772442819)) (node (node (lf 1302559) (lf 3342667) (lf 1302559) (lf 1302559)) (node (lf 11437260579116744491030) (lf 117661971955796) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5436465223) (lf 1925227))) (node (node (node (lf 1286289) (lf 202317522370640) (lf 1286289) (lf 1286289)) (node (lf 1368103) (lf 3391869) (lf 1368103) (lf 1368103)) (lf 1135011022429913244) (lf 136903762043033)) (node (node (lf 83418980732527781374738436) (lf 3293449) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 129204361715875) (lf 14630469639) (lf 129204361715875) (lf 129204361715875)) (lf 117111478853827) (lf 14967070935)) (node (node (lf 7969822190145161576596) (lf 3391797) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3557187619) (lf 119858042454056) (lf 3557187619) (lf 3557187619)) (lf 8560226109437932765320) (lf 130307497681093)) (node (node (lf 12819095707) (lf 3424599) (lf 12819095707) (lf 12819095707)) (node (lf 101717107875993) (lf 126458467762266) (lf 101717107875993) (lf 101717107875993)) (lf 14966972615) (lf 131407411962059)))) (node (node (node (node (lf 1597573) (lf 7315693645) (lf 1597573) (lf 1597573)) (node (lf 6644080675) (lf 3457381) (lf 6644080675) (lf 6644080675)) (lf 11584834534455803985946) (lf 6107586579)) (node (node (lf 1302663) (lf 16711884985) (lf 1302663) (lf 1302663)) (node (lf 127005338427555) (lf 12080685108) (lf 127005338427555) (lf 127005338427555)) (lf 1144019321196298414) (lf 12765570287955625000986)) (node (node (lf 47830836387863) (lf 3277077) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906218155) (lf 12214255633) (lf 15906218155) (lf 15906218155)) (lf 47834057990211) (lf 1826977)) (node (node (lf 102815008776339) (lf 3350935) (lf 102815008776339) (lf 102815008776339)) (node (lf 29140480991253) (lf 109963377180726) (lf 29140480991253) (lf 29140480991253)) (lf 129206509461699) (lf 131407277777123))) (node (node (node (lf 1613957) (lf 1067481769849749676) (lf 1613957) (lf 1613957)) (node (lf 1351717) (lf 3162479) (lf 1351717) (lf 1351717)) (lf 855786745484361882) (lf 990910679573102740)) (node (node (lf 1204243) (lf 17114587327) (lf 1204243) (lf 1204243)) (node (lf 1333088032240467976) (lf 15436128358) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 5570601027) (lf 68725718605901)) (node (node (lf 118208171532435) (lf 3178785) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228243495) (lf 15704342545) (lf 4228243495) (lf 4228243495)) (lf 7896134315035445444742) (lf 7181492323)) (node (node (lf 85837127663781805736280084) (lf 3227975) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 828761849185206420) (lf 128655343566906) (lf 828761849185206420) (lf 828761849185206420)) (lf 7315628109) (lf 136904835915977))) (node (node (node (lf 6198790635083801870468) (lf 140203773485231) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125905424130211) (lf 3539315) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810925) (lf 118761685827734)) (node (node (lf 801725406134829203) (lf 3318163) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 58827831877675) (lf 12080021511) (lf 58827831877675) (lf 58827831877675)) (lf 55530236715075) (lf 16980353237)) (node (node (lf 1261025489527668744) (lf 3408169) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 3288719401) (lf 125354526933016) (lf 3288719401) (lf 3288719401)) (lf 110514274869385) (lf 59930162520133)) (node (node (lf 6375612447) (lf 3211601) (lf 6375612447) (lf 6375612447)) (node (lf 101717107859607) (lf 128657088397396) (lf 101717107859607) (lf 101717107859607)) (lf 6375989323) (lf 59930565173291))) (node (node (node (lf 1417349) (lf 202317522141232) (lf 1417349) (lf 1417349)) (node (lf 30239724216359) (lf 3506557) (lf 30239724216359) (lf 30239724216359)) (lf 4228341815) (lf 136903762026697)) (node (node (lf 99516339626131) (lf 3260685) (lf 99516339626131) (lf 99516339626131)) (node (lf 1053937981860438178) (lf 15435874311) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377182403) (lf 14967038159)) (node (node (lf 1269787) (lf 3522869) (lf 1269787) (lf 1269787)) (node (lf 3691405331) (lf 136350717116456) (lf 3691405331) (lf 3691405331)) (lf 1663051) (lf 130307497435301)) (node (node (lf 14966841503) (lf 3359067) (lf 14966841503) (lf 14966841503)) (node (lf 136901614280873) (lf 17047437402) (lf 136901614280873) (lf 136901614280873)) (lf 1712209) (lf 1071986469458690250)))) (node (node (node (node (lf 1335443) (lf 68726792429645) (lf 1335443) (lf 1335443)) (node (lf 3422904355) (lf 3408231) (lf 3422904355) (lf 3422904355)) (lf 105016045559963) (lf 51132995624981)) (node (node (lf 1695903) (lf 208915598770268) (lf 1695903) (lf 1695903)) (node (lf 8486285992611741450374) (lf 12483338298) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4228358193) (lf 122610379350171)) (node (node (lf 47832446984211) (lf 3375385) (lf 47832446984211) (lf 47832446984211)) (node (lf 12684992677) (lf 13422362641) (lf 12684992677) (lf 12684992677)) (lf 98531217785703672605851654) (lf 1810641)) (node (node (lf 837756402579759250) (lf 3473729) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1387141674136125460) (lf 125356540198966) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 1053955576194228418) (lf 131407277777063))) (node (node (node (lf 319495) (lf 7449960551) (lf 319495) (lf 319495)) (node (lf 55528357404707) (lf 3342703) (lf 55528357404707) (lf 55528357404707)) (lf 4094124061) (lf 990910679573102740)) (node (node (lf 5570207763) (lf 2089213) (lf 5570207763) (lf 5570207763)) (node (lf 128104447402149) (lf 16644087928) (lf 128104447402149) (lf 128104447402149)) (lf 6644359235) (lf 12839352759550854397980)) (node (node (lf 7895918115861830975622) (lf 3326241) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879702699) (lf 16912449553) (lf 11879702699) (lf 11879702699)) (lf 1646665) (lf 7181459491)) (node (node (lf 14832345243) (lf 3408201) (lf 14832345243) (lf 14832345243)) (node (lf 34638307680295) (lf 116561655005256) (lf 34638307680295) (lf 34638307680295)) (lf 14027432133) (lf 136904835899561))) (node (node (node (lf 368657) (lf 1144045712696983726) (lf 368657) (lf 368657)) (node (lf 99517413531813) (lf 3424633) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665309) (lf 119311441764553)) (node (node (lf 29139004465171) (lf 3449251) (lf 29139004465171) (lf 29139004465171)) (node (lf 10994736874783114616866) (lf 12482723847) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412161093) (lf 139103053717709)) (node (node (lf 101715094462601) (lf 3522857) (lf 101715094462601) (lf 101715094462601)) (node (lf 401453) (lf 138548666662936) (lf 401453) (lf 401453)) (lf 128106595147913) (lf 1603340847750594628)) (node (node (lf 4228112407) (lf 3375445) (lf 4228112407) (lf 4228112407)) (node (lf 855785096552530086) (lf 119861129461846) (lf 855785096552530086) (lf 855785096552530086)) (lf 7449862223) (lf 13355938164705535475754))) (node (node (node (lf 1679533) (lf 679987) (lf 1679533) (lf 1679533)) (node (lf 56628540137507) (lf 1105925) (lf 56628540137507) (lf 56628540137507)) (lf 4228309023) (lf 14564270233)) (node (node (lf 117108525703317) (lf 3211535) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288703019) (lf 16643981319) (lf 3288703019) (lf 3288703019)) (lf 125908377247941) (lf 17114587295)) (node (node (lf 32437673615379) (lf 3473719) (lf 32437673615379) (lf 32437673615379)) (node (lf 12550840499) (lf 102266661453876) (lf 12550840499) (lf 12550840499)) (lf 58829979639883) (lf 1062975421309026468)) (node (node (lf 2214846489) (lf 3195229) (lf 2214846489) (lf 2214846489)) (node (lf 1116994424628740264) (lf 138553766936676) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 14027448525) (lf 1071985919098699946))))) (node (node (node (node (node (lf 548869) (lf 7315742765) (lf 548869) (lf 548869)) (node (lf 10805829785) (lf 3277151) (lf 10805829785) (lf 10805829785)) (node (lf 33539064487979) (lf 17047535718) (lf 33539064487979) (lf 33539064487979)) (lf 6107603027)) (node (node (lf 385055) (lf 3080313) (lf 385055) (lf 385055)) (node (lf 96218610196643) (lf 1089553) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309471) (lf 52233044189259)) (node (node (lf 7822230218758660702340) (lf 3358995) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7315267629) (lf 2080903) (lf 7315267629) (lf 7315267629)) (lf 8412670172896167501956) (lf 140202699612319)) (node (node (lf 10404368998033204142098) (lf 3440955) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12282388627) (lf 125356405981236) (lf 12282388627) (lf 12282388627)) (lf 113813212455107) (lf 56631493189671))) (node (node (node (lf 73733) (lf 130307900350637) (lf 73733) (lf 73733)) (node (lf 15235063971) (lf 3391851) (lf 15235063971) (lf 15235063971)) (lf 105015911276699) (lf 1531270608053633044)) (node (node (lf 270353) (lf 1711436585126035516) (lf 270353) (lf 270353)) (node (lf 26940786663461) (lf 14362001413) (lf 26940786663461) (lf 26940786663461)) (lf 175926021685280) (lf 999920078253801626)) (node (node (lf 87421443301523) (lf 3162395) (lf 87421443301523) (lf 87421443301523)) (node (lf 3288719403) (lf 14362484822) (lf 3288719403) (lf 3288719403)) (lf 118211393167559) (lf 1712289)) (node (node (lf 6241361947) (lf 3178821) (lf 6241361947) (lf 6241361947)) (node (lf 103915996995733) (lf 17047142454) (lf 103915996995733) (lf 103915996995733)) (lf 5167996997) (lf 1071984270166999206))) (node (node (node (lf 1630343) (lf 61030076833871) (lf 1630343) (lf 1630343)) (node (lf 55528894341157) (lf 3482023) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860077) (lf 1540282755446358038)) (node (node (lf 82814444134824463330082835) (lf 3187075) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 6789194545579406164104) (lf 1187847) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15235326147) (lf 14832853149)) (node (node (lf 18143619768341) (lf 3326245) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226795) (lf 98966247473176) (lf 12819226795) (lf 12819226795)) (lf 1477224663142154308) (lf 15772475619)) (node (node (lf 14832345237) (lf 3195211) (lf 14832345237) (lf 14832345237)) (node (lf 1396149973036711958) (lf 136352864600136) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 8707854109071898132676) (lf 1049465172316979368))) (node (node (node (lf 630813) (lf 7449976881) (lf 630813) (lf 630813)) (node (lf 8412490009117514285188) (lf 3187075) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971869) (lf 14564384921)) (node (node (lf 46732801155093) (lf 3178761) (lf 46732801155093) (lf 46732801155093)) (node (lf 129204227498147) (lf 14228185172) (lf 129204227498147) (lf 129204227498147)) (lf 97926681079912863791333380) (lf 12913148743045081579550)) (node (node (lf 119309428007061) (lf 3309867) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466419) (lf 109962437656616) (lf 1466419) (lf 1466419)) (lf 128106595131529) (lf 130307766132963)) (node (node (lf 10805829783) (lf 3539285) (lf 10805829783) (lf 10805829783)) (node (lf 101717107974313) (lf 138552827412566) (lf 101717107974313) (lf 101717107974313)) (lf 13893198023) (lf 131407546245291)))) (node (node (node (node (lf 9518817198302440767492) (lf 68726792478797) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2617548835) (lf 3375461) (lf 2617548835) (lf 2617548835)) (node (lf 94902964506261946789871642) (lf 138555109113976) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 5839151171)) (node (node (lf 1302673) (lf 3080313) (lf 1302673) (lf 1302673)) (node (lf 127005338443943) (lf 11274616837) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833775) (lf 51133398212635)) (node (node (lf 30238247673875) (lf 3178773) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686315) (lf 11275477032) (lf 11879686315) (lf 11879686315)) (lf 47834058006599) (lf 14967087265)) (node (node (lf 102814874558611) (lf 3162431) (lf 102814874558611) (lf 102814874558611)) (node (lf 1482805) (lf 138550545711156) (lf 1482805) (lf 1482805)) (lf 129206375243971) (lf 1612345298024710182))) (node (node (node (lf 1122437) (lf 139104127590573) (lf 1122437) (lf 1122437)) (node (lf 12013887651) (lf 3195245) (lf 12013887651) (lf 12013887651)) (lf 855787295844221082) (lf 119311307415701)) (node (node (lf 1319057) (lf 139104060407996) (lf 1319057) (lf 1319057)) (node (lf 10920688686960707141640) (lf 15301640197) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1597507) (lf 51133398294605)) (node (node (lf 118208171548823) (lf 3522845) (lf 118208171548823) (lf 118208171548823)) (node (lf 3154468903) (lf 15302008932) (lf 3154468903) (lf 3154468903)) (lf 127007486173379) (lf 7181475939)) (node (node (lf 4093878293) (lf 3342661) (lf 4093878293) (lf 4093878293)) (node (lf 103915996881045) (lf 119859250413626) (lf 103915996881045) (lf 103915996881045)) (lf 7315529805) (lf 136904835916005))) (node (node (node (lf 79791760533807327459983364) (lf 131407411994831) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88255274414894044227608580) (lf 3424627) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 8389107765) (lf 122609976533143)) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (node (lf 8560118009301034123400) (lf 10201653272) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1017924579749298371) (lf 139103053766861)) (node (node (lf 1261025489527685140) (lf 3309863) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16040583343) (lf 116558433779736) (lf 16040583343) (lf 16040583343)) (lf 1477224663142137864) (lf 15772442787)) (node (node (lf 2214846491) (lf 3359055) (lf 2214846491) (lf 2214846491)) (node (lf 101717107957911) (lf 119860995244116) (lf 101717107957911) (lf 101717107957911)) (lf 6376005711) (lf 61030211084387))) (node (node (node (lf 1417361) (lf 202317522370608) (lf 1417361) (lf 1417361)) (node (lf 25841275035683) (lf 3416479) (lf 25841275035683) (lf 25841275035683)) (lf 1135011022429847708) (lf 14564368585)) (node (node (lf 83418980840616371454885892) (lf 3178765) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 129205167055019) (lf 14630838362) (lf 129205167055019) (lf 129205167055019)) (lf 125907571876035) (lf 14967070927)) (node (node (lf 7969822186296669536392) (lf 3424565) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187603) (lf 125355600674856) (lf 3557187603) (lf 3557187603)) (lf 8560262138234951729288) (lf 125909316706469)) (node (node (lf 14966579355) (lf 3473751) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297257) (lf 128657491050586) (lf 136901614297257) (lf 136901614297257)) (lf 16040714439) (lf 131407411962027)))) (node (node (node (node (lf 1204359) (lf 7315693613) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 3506533) (lf 2886000675) (lf 2886000675)) (lf 11584825526706189451290) (lf 102157552558725185994768402)) (node (node (lf 1433735) (lf 136904768684216) (lf 1433735) (lf 1433735)) (node (lf 127005875298467) (lf 12214255621) (lf 127005875298467) (lf 127005875298467)) (lf 1144019321196298398) (lf 12765561280206010400794)) (node (node (lf 47832447000599) (lf 3162391) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879686309) (lf 12215001142) (lf 11879686309) (lf 11879686309)) (lf 56630687883331) (lf 14832836817)) (node (node (lf 120407194820755) (lf 3375425) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538661720085) (lf 116560447045686) (lf 33538661720085) (lf 33538661720085)) (lf 129207314800843) (lf 128108608643271))) (node (node (node (lf 1105927) (lf 1135037413930401964) (lf 1105927) (lf 1105927)) (node (lf 29139809902627) (lf 3211631) (lf 29139809902627) (lf 29139809902627)) (lf 1548349) (lf 120960776315028)) (node (node (lf 1543675923) (lf 140203773386943) (lf 1543675923) (lf 1543675923)) (node (lf 1333091880732508168) (lf 15704342533) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 6644342851) (lf 68725718605853)) (node (node (lf 118209782145171) (lf 3211553) (lf 118209782145171) (lf 118209782145171)) (node (lf 7449468967) (lf 15704662122) (lf 7449468967) (lf 7449468967)) (lf 8486430125394151096454) (lf 6913024067)) (node (node (lf 10805813403) (lf 3293511) (lf 10805813403) (lf 10805813403)) (node (lf 846776247694688404) (lf 136351925076026) (lf 846776247694688404) (lf 846776247694688404)) (lf 13758980293) (lf 136904835915945))) (node (node (node (lf 7379382255801213173892) (lf 140203773452495) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 99517413499043) (lf 3252619) (lf 99517413499043) (lf 99517413499043)) (lf 68723570810909) (lf 999917878962077846)) (node (node (lf 1220629) (lf 3326211) (lf 1220629) (lf 1220629)) (node (lf 58827831894059) (lf 12080701492) (lf 58827831894059) (lf 58827831894059)) (lf 46734412128323) (lf 14832803997)) (node (node (lf 101715094462613) (lf 3424553) (lf 101715094462613) (lf 101715094462613)) (node (lf 401455) (lf 126454038577176) (lf 401455) (lf 401455)) (lf 114912455614601) (lf 59930162520101)) (node (node (lf 2080595991) (lf 3244369) (lf 2080595991) (lf 2080595991)) (node (lf 105015642841255) (lf 136353669906516) (lf 105015642841255) (lf 105015642841255)) (lf 7449731147) (lf 61030076801099))) (node (node (node (lf 1679493) (lf 202317387923504) (lf 1679493) (lf 1679493)) (node (lf 56628003282983) (lf 3539325) (lf 56628003282983) (lf 56628003282983)) (lf 4228341807) (lf 119311307448473)) (node (node (lf 117108525670547) (lf 3293453) (lf 117108525670547) (lf 117108525670547)) (node (lf 1053944579064430763) (lf 15436144742) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111747322053) (lf 17114587351)) (node (node (lf 32437673631771) (lf 3359031) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959840803) (lf 138549740404776) (lf 3959840803) (lf 3959840803)) (lf 50033081294923) (lf 1062977070778040516)) (node (node (lf 8191210140627843104918) (lf 3391835) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614280857) (lf 126459138850916) (lf 136901614280857) (lf 136901614280857)) (lf 5436465225) (lf 1071986469458690218)))) (node (node (node (node (lf 1597587) (lf 68726792429613) (lf 1597587) (lf 1597587)) (node (lf 6644129827) (lf 3424615) (lf 6644129827) (lf 6644129827)) (lf 103916399648939) (lf 46734814781461)) (node (node (lf 1695919) (lf 208915598770236) (lf 1695919) (lf 1695919)) (node (lf 8486322021408760414342) (lf 13422362629) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 4228358177) (lf 121510733373595)) (node (node (lf 47832447049751) (lf 3408153) (lf 47832447049751) (lf 47832447049751)) (node (lf 15906218149) (lf 13422960712) (lf 15906218149) (lf 15906218149)) (lf 98531217821735768159698950) (lf 14832771233)) (node (node (lf 981871590655615122) (lf 3522881) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1387137825643986964) (lf 126456051843126) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1053962173398221003) (lf 131407143526599))) (node (node (node (lf 581639) (lf 7449960527) (lf 581639) (lf 581639)) (node (lf 55528894275619) (lf 3375473) (lf 55528894275619) (lf 55528894275619)) (lf 8389107771) (lf 1761367)) (node (node (lf 1812127763) (lf 2089209) (lf 1812127763) (lf 1812127763)) (node (lf 101716168335497) (lf 16912449541) (lf 101716168335497) (lf 101716168335497)) (lf 6644392003) (lf 12839492372788972978204)) (node (node (lf 7896026202252887867526) (lf 3178789) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11879702695) (lf 16912621692) (lf 11879702695) (lf 11879702695)) (lf 44535120453701) (lf 15504023779)) (node (node (lf 10805813397) (lf 3424585) (lf 10805813397) (lf 10805813397)) (node (lf 30239992635415) (lf 117661166649416) (lf 30239992635415) (lf 30239992635415)) (lf 15906513101) (lf 128108474212521))) (node (node (node (lf 630801) (lf 1076488969238724782) (lf 630801) (lf 630801)) (node (lf 125905692598437) (lf 3449251) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021045) (lf 136903762043093)) (node (node (lf 46731190509587) (lf 3482023) (lf 46731190509587) (lf 46731190509587)) (node (lf 96218878664867) (lf 12483354682) (lf 96218878664867) (lf 96218878664867)) (lf 55530505183301) (lf 139103053717661)) (node (node (lf 119309428007063) (lf 3162411) (lf 119309428007063) (lf 119309428007063)) (node (lf 401449) (lf 17046896664) (lf 401449) (lf 401449)) (lf 128107132035269) (lf 1603340847750594596)) (node (node (lf 6375596055) (lf 3391829) (lf 6375596055) (lf 6375596055)) (node (lf 855785096552530070) (lf 125358687682646) (lf 855785096552530070) (lf 855785096552530070)) (lf 100949364644900102929465414) (lf 13355938164705535279146))) (node (node (node (lf 918828892453732484) (lf 203416228479026) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 56628540203047) (lf 1089543) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148527) (lf 16711884953)) (node (node (lf 117110136316053) (lf 3244303) (lf 117110136316053) (lf 117110136316053)) (node (lf 3020251173) (lf 16644104312) (lf 3020251173) (lf 3020251173)) (lf 7822338331541218279556) (lf 122610245099727)) (node (node (lf 50029859659795) (lf 3506487) (lf 50029859659795) (lf 50029859659795)) (node (lf 12148170915) (lf 109963242962996) (lf 12148170915) (lf 12148170915)) (lf 58829979607107) (lf 1062977070777794724)) (node (node (lf 2214830105) (lf 3277149) (lf 2214830105) (lf 2214830105)) (node (lf 1116994424628740248) (lf 17047519332) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 14027448521) (lf 1941613))))) (node (node (node (node (node (lf 286739) (lf 68726792478821) (lf 286739) (lf 286739)) (node (lf 10805813401) (lf 3318163) (lf 10805813401) (lf 10805813401)) (node (lf 33539064487963) (lf 136355146301546) (lf 33539064487963) (lf 33539064487963)) (lf 5704933443)) (node (node (lf 647199) (lf 3080313) (lf 647199) (lf 647199)) (node (lf 100616656707747) (lf 1187973) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866551) (lf 52233044189211)) (node (node (lf 7822230220957683957892) (lf 3391763) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094009381) (lf 10200743953) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 140202699579599)) (node (node (lf 87421711769747) (lf 3506491) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550824099) (lf 126455917625396) (lf 12550824099) (lf 12550824099)) (lf 120410416455883) (lf 61029808136231))) (node (node (node (lf 172037) (lf 139104127639757) (lf 172037) (lf 172037)) (node (lf 11476983971) (lf 3441003) (lf 11476983971) (lf 11476983971)) (lf 105015911211163) (lf 12544200348022960848916)) (node (node (lf 401425) (lf 16980484317) (lf 401425) (lf 401425)) (node (lf 22542605918217) (lf 14362386518) (lf 22542605918217) (lf 22542605918217)) (lf 1441185969645944864) (lf 120960977551514)) (node (node (lf 100615582834835) (lf 3195163) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719399) (lf 14630469649) (lf 3288719399) (lf 3288719399)) (lf 127007486189767) (lf 999920078052524192)) (node (node (lf 2214830101) (lf 3195205) (lf 2214830101) (lf 2214830101)) (node (lf 103916265447589) (lf 109963645616186) (lf 103916265447589) (lf 103916265447589)) (lf 7315497035) (lf 1044962122311188646))) (node (node (node (lf 1122313) (lf 61030076833839) (lf 1122313) (lf 1122313)) (node (lf 88253503491431971867082756) (lf 3539313) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570860061) (lf 1540278906820018198)) (node (node (lf 10134659219) (lf 3195139) (lf 10134659219) (lf 10134659219)) (node (lf 8560118009301034123428) (lf 1105937) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624729795) (lf 121510733455565)) (node (node (lf 13745439023113) (lf 3162407) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040452267) (lf 100065759117336) (lf 16040452267) (lf 16040452267)) (lf 12101424440460528091144) (lf 15504007363)) (node (node (lf 14832607389) (lf 3244363) (lf 14832607389) (lf 14832607389)) (node (lf 1396146124410372118) (lf 138551887888456) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 1695823) (lf 1117020816129196200))) (node (node (node (lf 630829) (lf 7449747505) (lf 630829) (lf 630829)) (node (lf 8412526037914533249156) (lf 3219847) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 851282596235411612) (lf 136903762043081)) (node (node (lf 46732801187861) (lf 3211529) (lf 46732801187861) (lf 46732801187861)) (node (lf 129205167038635) (lf 14362001415) (lf 129205167038635) (lf 129205167038635)) (lf 97926681115943859833552900) (lf 1576312102422429726)) (node (node (lf 6789122479188201341064) (lf 3440943) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691421747) (lf 116559507521576) (lf 3691421747) (lf 3691421747)) (lf 8560262142083443769540) (lf 128108474425541)) (node (node (lf 12819112095) (lf 3359063) (lf 12819112095) (lf 12819112095)) (node (lf 101717107974297) (lf 17047404630) (lf 101717107974297) (lf 101717107974297)) (lf 14966972619) (lf 130307900334251)))) (node (node (node (node (lf 1204357) (lf 68726792478765) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 3391845) (lf 2885984291) (lf 2885984291)) (node (lf 11584834534455804051498) (lf 17047683192) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 5839151123)) (node (node (lf 1433745) (lf 16712016089) (lf 1433745) (lf 1433745)) (node (lf 127005875314855) (lf 11275378728) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833759) (lf 12765570287955625001034)) (node (node (lf 47830433718291) (lf 3195157) (lf 47830433718291) (lf 47830433718291)) (node (lf 11611234469) (lf 12080021521) (lf 11611234469) (lf 11611234469)) (lf 56630151028807) (lf 1827033)) (node (node (lf 120407060603027) (lf 3309887) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834789) (lf 17047126068) (lf 33538661834789) (lf 33538661834789)) (lf 129207314784459) (lf 1612349146650951718))) (node (node (node (lf 1220741) (lf 1135037413930598604) (lf 1220741) (lf 1220741)) (node (lf 15235113123) (lf 3309933) (lf 15235113123) (lf 15235113123)) (lf 855787295844155546) (lf 121510330671253)) (node (node (lf 1450129) (lf 17114718431) (lf 1450129) (lf 1450129)) (node (lf 1333091880732508196) (lf 15301910628) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 4765294659) (lf 68725718605909)) (node (node (lf 118209782161559) (lf 3408159) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228243499) (lf 15435874321) (lf 4228243499) (lf 4228243499)) (lf 127008023044291) (lf 6778806339)) (node (node (lf 6241361941) (lf 3162439) (lf 6241361941) (lf 6241361941)) (node (lf 846777897163571364) (lf 125356808634426) (lf 846777897163571364) (lf 846777897163571364)) (lf 6241755205) (lf 128108608659657))) (node (node (node (lf 79791760605864921497911300) (lf 131407411994799) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95119098552483) (lf 3473779) (lf 95119098552483) (lf 95119098552483)) (lf 8389107757) (lf 122060287959238)) (node (node (lf 12013723795) (lf 3260675) (lf 12013723795) (lf 12013723795)) (node (lf 8560118009301034107016) (lf 11274616839) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1613893) (lf 139103053766813)) (node (node (lf 1261021641035644936) (lf 3326247) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8781505959783715651750) (lf 117657945423896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 114912455614661) (lf 8634112179769926238370)) (node (node (lf 2214846487) (lf 3440975) (lf 2214846487) (lf 2214846487)) (node (lf 105015777091751) (lf 125358553464916) (lf 105015777091751) (lf 105015777091751)) (lf 7449747535) (lf 61030211084363))) (node (node (node (lf 1679505) (lf 1657385143260282928) (lf 1679505) (lf 1679505)) (node (lf 30239321546787) (lf 3441021) (lf 30239321546787) (lf 30239321546787)) (lf 1135011022027194524) (lf 16711885013)) (node (node (lf 99516071190675) (lf 3195149) (lf 99516071190675) (lf 99516071190675)) (node (lf 129205167022243) (lf 15301640199) (lf 129205167022243) (lf 129205167022243)) (lf 117111747289283) (lf 17114587355)) (node (node (lf 7969822190145161576584) (lf 3473717) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959873587) (lf 126455112319016) (lf 3959873587) (lf 3959873587)) (lf 8560262142083443769480) (lf 130307766132933)) (node (node (lf 12819095703) (lf 3490135) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297241) (lf 136354072559706) (lf 136901614297241) (lf 136901614297241)) (lf 16040845519) (lf 131407411765419)))) (node (node (node (node (lf 1335431) (lf 8389501005) (lf 1335431) (lf 1335431)) (node (lf 3422871587) (lf 3539301) (lf 3422871587) (lf 3422871587)) (lf 11584834533905444192282) (lf 1744981)) (node (node (lf 1695879) (lf 2072701) (lf 1695879) (lf 1695879)) (node (lf 127005875364007) (lf 12214902838) (lf 127005875364007) (lf 127005875364007)) (lf 1144019321196232862) (lf 12765570287405265141786)) (node (node (lf 30238650327059) (lf 3211543) (lf 30238650327059) (lf 30238650327059)) (node (lf 12685025453) (lf 12482723857) (lf 12685025453) (lf 12685025453)) (lf 56630687948871) (lf 1810649)) (node (node (lf 120409073901723) (lf 3408193) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464594523139899412) (lf 117659958689846) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314768067) (lf 128108608643239))) (node (node (node (lf 73735) (lf 1135037413527748780) (lf 73735) (lf 73735)) (node (lf 55528088969251) (lf 3285391) (lf 55528088969251) (lf 55528088969251)) (lf 4094124085) (lf 118761551593620)) (node (node (lf 1812111379) (lf 140203706269886) (lf 1812111379) (lf 1812111379)) (node (lf 1333091880732491784) (lf 15704563818) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 5033746499) (lf 68725718556749)) (node (node (lf 118209782210711) (lf 3244321) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449600047) (lf 16643981329) (lf 7449600047) (lf 7449600047)) (lf 8486466157489772093574) (lf 6913024035)) (node (node (lf 10537361557) (lf 3342663) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163456660) (lf 138550948364346) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 128108608430249))) (node (node (node (lf 7379454313395251101828) (lf 140203773452463) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125905692565667) (lf 3375481) (lf 125905692565667) (lf 125905692565667)) (lf 95509714816837451367415836) (lf 122060220711062)) (node (node (lf 29138736029715) (lf 3350935) (lf 29138736029715) (lf 29138736029715)) (node (lf 58827831861283) (lf 12214255623) (lf 58827831861283) (lf 58827831861283)) (lf 55530505150531) (lf 16980353229)) (node (node (lf 119307280507029) (lf 3457321) (lf 119307280507029) (lf 119307280507029)) (node (lf 3288703017) (lf 128653061865496) (lf 3288703017) (lf 3288703017)) (lf 128107668906183) (lf 55531981545509)) (node (node (lf 4228112411) (lf 3342673) (lf 4228112411) (lf 4228112411)) (node (lf 105015642841239) (lf 138552693194836) (lf 105015642841239) (lf 105015642841239)) (lf 6375989319) (lf 61030076801067))) (node (node (node (lf 1417373) (lf 811091) (lf 1417373) (lf 1417373)) (node (lf 56628540153895) (lf 3383707) (lf 56628540153895) (lf 56628540153895)) (lf 4228341791) (lf 136903762026649)) (node (node (lf 117110136283283) (lf 3326221) (lf 117110136283283) (lf 117110136283283)) (node (lf 1053944579064422562) (lf 15704342535) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125907840344261) (lf 14967038111)) (node (node (lf 32437539397651) (lf 3408183) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959840787) (lf 17047027752) (lf 3959840787) (lf 3959840787)) (lf 58829979623499) (lf 1062977070778040484)) (node (node (lf 1318945) (lf 3490139) (lf 1318945) (lf 1318945)) (node (lf 136901614182553) (lf 128658162139236) (lf 136901614182553) (lf 136901614182553)) (lf 5436448841) (lf 1071986469458493610)))) (node (node (node (node (lf 1597603) (lf 110016824868412175078228012) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 3457383) (lf 11208532131) (lf 11208532131)) (lf 103916399648923) (lf 51132995510293)) (node (node (lf 927837191354318982) (lf 208915598639164) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8486322024707362447494) (lf 13422862408) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 4228259873) (lf 122610245001371)) (node (node (lf 84022336846697872777953286) (lf 3424537) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15906349229) (lf 14227767313) (lf 15906349229) (lf 15906349229)) (lf 113812943986883) (lf 1810593)) (node (node (lf 981886983952621714) (lf 3547567) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1387141674136010772) (lf 128655075131446) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 1053962173398212802) (lf 131407143526567))) (node (node (node (lf 1122439) (lf 7449960495) (lf 1122439) (lf 1122439)) (node (lf 29140078370853) (lf 3408241) (lf 29140078370853) (lf 29140078370853)) (lf 33539064504365) (lf 47834326425623)) (node (node (lf 3422740499) (lf 2072825) (lf 3422740499) (lf 3422740499)) (node (lf 128105521160359) (lf 16912523388) (lf 128105521160359) (lf 128105521160359)) (lf 97322144410151951708749891) (lf 14832853205)) (node (node (lf 7896026205551489900678) (lf 3195173) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819243183) (lf 2080785) (lf 12819243183) (lf 12819243183)) (lf 40136939708425) (lf 15772459235)) (node (node (lf 12684894365) (lf 3457353) (lf 12684894365) (lf 12684894365)) (node (lf 34638307581975) (lf 119860189937736) (lf 34638307581975) (lf 34638307581975)) (lf 14832738501) (lf 136904835670185))) (node (node (node (lf 237573) (lf 1144045712696787118) (lf 237573) (lf 237573)) (node (lf 125906229469349) (lf 3473785) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021037) (lf 119311441764505)) (node (node (lf 46732801122323) (lf 3514795) (lf 46732801122323) (lf 46732801122323)) (node (lf 102816082665643) (lf 13422362631) (lf 102816082665643) (lf 102816082665643)) (lf 55531042054213) (lf 1826911)) (node (node (lf 88520954912905) (lf 3195179) (lf 88520954912905) (lf 88520954912905)) (node (lf 97318524526761) (lf 98967321215016) (lf 97318524526761) (lf 97318524526761)) (lf 114912455598217) (lf 1603336999258325028)) (node (node (lf 6375858207) (lf 3424597) (lf 6375858207) (lf 6375858207)) (node (lf 828762948696850582) (lf 126458199326806) (lf 828762948696850582) (lf 828762948696850582)) (lf 14027448523) (lf 13355929156955920744490))) (node (node (node (lf 253969) (lf 1859763) (lf 253969) (lf 253969)) (node (lf 88858040197222780681601030) (lf 1106053) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34638576148511) (lf 136903761928345)) (node (node (lf 117110136348821) (lf 3260687) (lf 117110136348821) (lf 117110136348821)) (node (lf 7315234859) (lf 16912449543) (lf 7315234859) (lf 7315234859)) (lf 8412634141899923931268) (lf 140202699612375)) (node (node (lf 50031738740763) (lf 3522871) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148170899) (lf 116560312827956) (lf 12148170899) (lf 12148170899)) (lf 12175256455500821782594) (lf 1892455)) (node (node (lf 10625473221738958618640) (lf 3342685) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1116994424628641944) (lf 128658296356966) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 14027432137) (lf 7315742821))))))
set_option maxRecDepth 524288 in
private def p2477891 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xfa41ee4d33887a227a698c8dd12ad34be69788bd157134be01480271176222455e8a5914b6236446d896b133234bc54c838107ba10b421a839f09462a441ae83e5151934be014843d1976128c548835d14f30de453c8a8c9a5b1bf4695c5950d5134a637586a29a3313bc3184123905a01f2000cce102462a9455c800303aa042c0004c91913e309e52c8a8194da29aa000c47103ee00a40138025093e12744448a5914be236446e896b12ae0e7c1568a91151a000454a837914f30f941ee400182e6017c540800114f211cc23c8ac11532060c1bd8c91124e171c61341238246344a667c02b004e333a67bcc4912d1233646c8a1a82472a9400181d50216017c0008a791a322a5409189171192249c0c1818519ee2ac44668d019a4e2a32466c28f1a2a2a441b488cc99ff196467f48cd8052009c14788cc99ef2a944468a571a02238c43b860514322a8467b878c9a4f00a40128d2388160aca671cce312ad347e38086569a33313443d88891a0300ac0138a5911b227743128aa10cb23402621cc4312e9252e41c87a4800b332c1cc4003821607540028cfd022a000a466cd151a3d000e54a8a8d04d600a40138d1915720fb466283df07c22a441b2838108e22a6421b839f12d623644dd88cd00062ac2466ccdf005600943da8c390a0e148c2a48a9c8007017c5408029004e000c0008a79073e25a4471898113ce103c196827f1292252c46488cd124e23f40c28cd10115346654a8a8d04d6348c68c4d258d7e1a8a691c3651a2a0f8c548836919ba2a624b9c8e112e5346668c8d151521348668e89dc9a3f345c5484d1d91b2346e52c88889a3300a40138d1791162964536896b073934561bc83e507bd33f60858cfd1a27338455c4d1191be278a687c6251427284c52289e09a1b278c685ca0b12e134264dd8d0794da2772682c3f31129340e63d896e99fb2a946818a9d0056009467e4c91950629ec37a8c91086607d445b8347013d340e55286611a032b0467fc6f50ca133f64468ac114be1bd446e89bf0a9233ee283865699f320445564cf78a0e19643294cf58f1233ce65c8a5699e31d7c677cc8d111533b652d8a5d148133ae37f865699d3143c3c44ce78e561d7a672c9bf19c7291452f4ce1917a2b0266fca7b004633261c283830041330652a894a872f10dc2074005872e09ac0ea810b005200940028115152a331c55c8cc1056e254c46c896b19922a641c083e319bb121c5604cc9998a33645484cc184d62a5424f8327198a2a4402f8a81000229e4660808b11f62324493818306d21284664840f19b7238c4c04cc18b8e336c6608a9899b70e041f18a8314f61214241809e99ab0d9443e4005872e09ac0ea810b00be00a4012800114f2001454a8123122e23244938183198e2ae46628a9119b225ac46c895319aa0ada66cc36919af00a4013839c99ab09ac660ccc515220da42508cc911c6127c6604ccd8a523332663c029004a0d7415b840b8816255a002c1d5021609dc139835d000933064c084a1081d32f64df840b91ba102652f888c872f09ac196835d198209dc54a81d5197a1024205810b072d330e28b86430bb61e22660c35d03aa0cb465e8409081609ac0858cc1152a0e5e0148027004a0adc4a9895711b223744b58a5f072d330608581150009270629487a6800b2a945588a81005600a4012800514f20adc4ab895911ba237c52f89c119822a7466185490116147447e89b394aa26ca660ccc1198d334e288854899a3182c37085170c853326014802712d2295c1cbc39719922a42667c6050c49333632d86529997222c645cc8b12d5330e0158025198533266628cc7911a2ae2662c37907d20f7a661c5490b961532660c5290cce194a65fc5170e6621143c44cbd80c2017c001800103060b644b1c92b146e258a65dc36908860e6265cca77143132de26f875e996b1cac3ae4cb381ee18d2658c60510f932be32e8650995b0c9416c4cab8ef21ddc2e084fc993717b464d4ca990ae17b404f4ca785de1fea652c72d0ffe1f6a651c2890f6a1e9a650c9dd141e18943af80d504660ed264fc72d100e1f6264eca69144729dc5114c9b869a027a64cc5b9062601f264bc5b90d4d32561578a1914ee2542649c41f0d4532462458489013d323e3a18880991b283c645ca6d14b1322608e811b185925ee4bd8a1f948a287a643c0d50c4532161cc8c8384661dea640c48b0e1222da63fc1990d4531f628385f098f723745094c79822a0f1263bc277078531d63a2888098e7232406f88c7001931c646c89dd0c4531be3bd87750f76098a636c00d048a314a635c6cd00f931a6230882698cf1fd43fd831f0b7201f2632c8fb18c701a446488ee98c320ec3c54c5f918a037c62ec8c30019316e3a585970ff1316606f8c5781ce31560068c5380d231464618c4f94ca23b2626c88b0786312e52b8c4994ee25d2623c08b0bf230fe61f88f8988b279c621c8e31883295c4424c3f94ca2742413c829104e01f261ec59518771c0c3504c3990fe306261bc811186b113444e4c338a52193a618c51f185f16442664c2d84f609f4615c00d1853022c4638a6711f5309e4648c2591f6022a611c89b1843236c5374c1f898a130c3f94c1d87d605ba60dc12f0ca5306614787a6982f03f431b4c1584be1de2609c02f019206dc0cd808d00f9) (ReplayFast.packedGroup 6 0x295c52d8a61047a091459088e311b6237c4f38999124219645928dff1c0201a447688c51186003430780d70c8e380e29f814e9c0307f4070814c9bff2b1454180a10216043c00688c3118a23b403481fd01c2112c1cd84a506ca11c41f14dfd801a25246fdca67118d3196632808a9bf30c1c6fac301094537c6283864691a7221453088df1242296c46d8a4114ae238c4f389750eb22cc41518a25141e1cb45628a831be21edc58e8dc709ba134c59086710cb22c24592811511a60f1c43d83670c8e37d429e830110e9234e08a8ac51506028410688d30c8e14f429f887510d6053c0a883010656069c1408c4f80d2313c4a348d3958a2a0c43d860f078a003419988d10502234c4a64df1899e08cc05880af01560b241358df109be2c7433d86610ad62c2459285070c0637de08a86469beb08441b78373048e24f446288c312ba003425887d91b87370c3ef4df3860e0c042554df196422b14541866d0ce2196458e8b09164a134c08a83c710f608441b983670c8e003429f88c3029e378e0a888c503fa243407649b1822a0f1a477cb350e5a1ffc41d82a3141e08cc5628a83015e02ac050875b13622ce44428a5714b6298447188db11be286452089210f161e24435886d04d6083425785a90a7a172c18082c511de2c4412383f107ca24f449f894316122c5446288c911a6378c46188e71356003402784e301b2053a4d8c4cf0efe26c458e8de189be19bc59049b1816202bc0558091011e2b2433387bf05920b3c2b583ed1bc123be15189dd12d62b1454180a1110a295c52d88e311b625d450c8a410f161e24435886d095e16a429e85cb1362232446388ef134e003403484e306da0374304839b0362188a4d8c327158a028447d89491362022c13f85191bdf11ec08e8ded86ce0f126f5c7e10fb6169c2bf4de981c20e6a69bc0e51a6d379e21b84a49bcb042c32b4de3958a2a0c050810d022230b26f0c2a1003e14e26efc369086e0e626eecb1d1bb71ffc6e34dd98f6e1e8a6ebc28f07c5375647680689ba711346e8cdb1113d373e6118a5a9b9b23645358db89b97180c6e4c0e50c45371e26f875a9b8b33bc3ad4dc386620b626e0c471085536fe687875a98bb231462e4dbd8a22190a6ddcdbb14c129ce5398dbb9a22188a6dcc44d113d36de072839a9b6b20046d9c89b1b6334745354c5198a200324e1ca65138511ae26185b50a0511a6235807708d136be06781389b5b0a3c1664dab8b7a16ec3ba4da98b7e13f26d3c5bf0a05369639e87789b4701240a94c6b8d9e31aa6d0c5270f45367e32f86529a030a1c1ef4cdd9b362a8266cca45137d2a3665e85488e1b2a34689870d1522340454a810b0052009c4448a5911b225ac1ce8cd906ca2a6466e83dc951b344c3868a911a022a540008a8907d62a326cec7fd0ee9366e6908d269aa3141c3d5470d8e1a344c0008a891aa2222452c88d913ba349c3388aa09aa3000454486651549331e6838a588e1b331c68980011512042c5418a7b0046222452c88d913ba29ac3868d27154203f40b6816b1aa2015c31b86350d5616fc0e0807d04b60edc21a8463113e2af26a8ccc700022a240858d131112296446c89dd0e1a349c55080fd02da0144546470d82162a946a880011512042c07e816b0c6a1c343284cc79a26000454483f1151b331c5464d998e5209ac3d24d9789f218da6cac7450f45364e13583de9b23238c4f386429b1f05bc6c6c7130ca1254668b89509b0f23644b58cba93d729744f54d1794ee279a67ec35d056d338665c8a0c930326045584a0183ee05ba4c0cd6f1559000667e8115152a338455c800102162b0401480271112295c52c88e311b226044b58a6b1b0e280468b8a909b0f121c6c38a989b171ccc6c4c5110f11361e23888bb11622af421e889d1022104c3fe8801155a0b4455a873f0fe93616394888094030de45004d838e7e220268bc39f1176113455e4d018052009c1b38d1694030f8c1ee826b07ca3402481ca651401235e04588d7120535466a88aa09b03110c2084d7f90fe1fd26bec87b0c4935ee26085349af30d9c1ce4d7787d222526bac1990865256e470895a92ab29744aa4d739ad6227a6b8cd0f196d35be015802919cd35b627c87749ad730844b64d699842277a6b3c72b0f1135962888d638e561e326b0c28f0f49357e1c08487085935766a689529ab714a43d14d59851e34526abc349013d35564cb8d5394da25aa6a8cccf1552353e37586509a9b29b45074d4b94c2352650589209a8f14a432a4d4589ea18c24cac97514ee26526a1c8871a83236c52d492594ca2492697ca5b14ba2662493c7bf1a0900060008027004a249c0a94a9d83e61262493c92111be2984697449d86f610b2156ca67124d000e4088cb48003000408a8a950006042c54e849f093a0ab269fc45d08590ab61568d2f9112344a53cc38107b90ab62388029004e009452c8a5f11b223744b58957073e0ab453c8a90953b2a746894d278056009c69b4a9d9a5e000408a8a95000600a40138ac1090e2a6445d8abd087a222452c8a5b14be236446d88dd12d629ac4cc89bf073e22742518a910ffa00ac01288011a4e21a44088ab5151a1534556873f153a34f612f87bd0eed34ee52f8a1f0f1534e627d807c9a5f00040858173022a2a546978ac09a6f180c3124d3586f2)) (q (ReplayFast.packedGroup 6 0x1d6a712ccb913b5387e072839c9c2709dc3c548cd84ee21f43c588cd149525e652e8978943b297450e4e0f84860e646818cb69c1b03946ddcdbb111538263a287f29c0f10dc2084d918a0e3642702c01b003a1d3a6f1c9e914da292a6f0c889198e26fa6eec2771a3b0d7415a4cd59a2e295a628c1150c89283e507839a98430d744364a5b8c061882507cd1712d1277636486a0933b0fb41ef48ef99de32da1d0c0d502ae23bc4ce83a1167126fe301862287432cd439681570741267659a872d12af2234646875c92430a543d543a18cc60e8459248ef8ffe2cd2470c59b0d512376665839e918f1d3c440476191c226721d0c6790cde2c74590860309be343c3b04157966a1cb411983a111b224744bb8a1b118e2ce44ab88dd161a090c588815706f60ecc06a8663164a19f458489210216045458a83dd11c7121c5a041578e5a08cc46e8b0d04862c44036806b163226fc06a8663164a277458486770cfe055c5908b1d0c06137c31289db11c629247038cd5162a0ebc1ee88ef08d927765868b19137e03543318b250466023c046806d00d62484712810b022a0ebc58a846d1c0a0f724dfc233015a02ac1d9836506f22c5423983c50216059c5848e250cc62c924abc8c711262ce2490c14f0092383247dc36f0789237605780ab058a0b3c13587b518c22cc246dcc211421234e1f48379075d231e68e83a0918b14443c6480990721e2a1d0cb35149629ac4698b0d1bc22ce46ee89dd118e23141d08b0904862c4421a888b14be23744df8a5b11b6266411b8241141e1cb470e8b3d08ba2c6470788ed0e5a2b1454180a103fa19b458e8049101123b61ae84aa874310d44458a5b11b6266452b88e312ea090c588872d1c3e0f9c58a83a1086a08cc704845d10f62c6423983c311bf0a9425148c59bc22ce46ee88d3161a231c4458a5f11ba26fc52b88e312ea27741218b11046e09045358a4b141e08cc59a872d158a2a0c05088c5161203f41f38675076a2c5458e836506f6335458c860f0c1611cc6288b29078a0f0c59e863f054e1b247108548918b378459c8ddd11a62c344458a6111be248452b88e312ea277430b8243162208dc5258233166a1cb45628a83118a0ed41b2837919aa2c54306860f022a0f1c0068957054e378c46148c59bc22ce46ee88d3161a222c53088df1242297c46e89bf13ba08dc1208a0f166a1cb45628a83014203544ab810f11f6054c0fe866d163a2026629800d1186231447680691012328626e875a98a7134c284854898a31cb4403875b1c3a134c6288c5291f7234c58688fb13b9314e396880708a21d6c44d85af00d1255e0a788fb809223263368b1c918f27746f08b391bba18f44698b0d04862c441198e131612222c52b8a6111c6237c4ba8921118e0ebc1db836506f2035458a8115078e0a9c0a748c793ba37746f08b3911a62c345358a4b166a10d465088c7167a201c45148c78466090c588863d1c262c244458a6111be248452f88dd137e255c52b88e312ea08dc3968ac5150602840468ac908ba2c64707866d163a012471283b301aa03dc0a9814f0276073c08a8b1518a61424286800d118e0f7c464826b11f60ad41a9808a98a701242a4854b0b52314a712c36506f22c54711c1151c2311cc1e24ca1886a234c5868243162237744ee8de1167229ac5258a0f166a1cb4650845d1632222c53088df1242383c7088dfe9c2702b4055808d159203f41d9816706fe0de40a04e118d56090c58884cf0b5e18e406a80fd18a62c22707c60f1c45328670f8b3498a708dc1208ac5150602843368b1d0092134c0a9800d03fa314a4eecde1167237744698b0d04862c445258a0f13ba08cc59a872d00d62a1c59086031c2a33546508e0f07660ebc26f80d5086a2c74311867b1612040c059888b14b6298446d88df133224847094ca1966a27745258a6b11a62c34120823704862c446ee8a0f16423854396860319aa08cc5628a8301420244037806b150e389459e8e09161238443558e27076a328408184d9003a02cc064800d0b36230c46288ed00d21ac43538b289c233854708862309b2382a713cb35046627745078a6b11a62c34120823704862c446f08b391bba1cb45258b210c06335470a8e25167a117458c887d06ee10d47048b091116298446f892114b6236c4cc8dff1c2708dc1208ac51506028426c861f001a230c46288ed00d207f47094e2596423854301872d158a2a0c050806b150e201c3ad8dc709b22c7433d8b091c16188c35c806911da2314461800d0166040c1da84351c39388e1bb887c9c1305941f383b51c122c526eecddd1649388626786389c3f2cf470ec8071139386e13b878c9c33312c1e24ddd941e2cd432c872d164219846ee4e1786fa0dfc0104e158e5a2024270875a9c2712ac15581529c231cb43ad86290c4220247084de1941e2cd43968de112d538463038e0a9c1f1cb43018cd50c4a03541d94de19bc2383633c8b1c9c172b1454180a101b2038c62a4e0988ba2c64703c36f10f923be047808d11dd381645c849691df22e422e849691a708cc05780ab11de2cc44698b390f6a224c16748d391a62cd45078dff8e5a25ae3ff875a91a723bc5988a0f12d608cc59a872d158a2a0c05780ab01421d644698b15051e0b2416287b707ca0fac58e888d16222c246e384dd09a6) (ReplayFast.packedGroup 6 0x932124c0290491047e01c811e850300ec140427f807609fa141c03b0505146601e85188a3b00f428e451b807a146a272c02b09c9138e01584e289cf00ac27345f9815217e2651c74919450136012804c80970094025404f804a013a074c02701d13cee1878f3a9e7b02bc7ca4d7b808a35ea6d4c0331b51369e0198da69b5f01046d74539808a14e2299c0450a6514de02285368a6b011429a45018066140202bc03f00ad18060588600820300bc0804105805e0412081c02f0205041e017810686c702bc1b14209815a0822029c03f00a5015601f8054995b0bec6564c9b808a326a09cc041027104ee020813a827f010409f413d808204f214fc043053d0a660218298828301040a044fd806613f2084c02f02110d860578360853b010c14e42a180860a8214dc0430535140e019850289ff00cc27f450580661412134c03104d10996018826484cf00c413342638062098a76ec02f1e7937c62da8edc88d700cc23549e78f7622524bac1151112295c53b897513ce0f241e2826b10f637c43d448c38e561cd439b800d0492230c532893c9f2f21e41b882470eb93e5618683609f2701ec2374f918b2a1a827c7c5950ff13e3629887aa9f1716543f94f898b2a1d1442687f2948b16542f84a29948a28a27c3c5290cc2159a7c2c6df0e4d3e0e6d88e1c9f0319843274f7f80a205c27bec26b0a0e1e9a7bdc197085925b652e896c9ef320047b94a2594da28927bbc4f70ef93dd641187f30b6a1dd27b9c88914d629627b8c1ed08593dbe3058bca9edb0b9c21548f991f2022a7b5c5890fe53da618982f29ecf0c241cc4f6588aa227a7b1c337066a0f0a7b0c0e108aa0e6a7afc1af07353d76628887b078d23d60348a0711e93d6e30586429eb321b47abcd4314813d563fe877a9ea7200444e4f51899e15127a7c5070c9d3d36135810b078d37966f283c69e971cac5e74dfb9bf600324d5ca0713553d2635586a09aff35fc21549a994aa26a27a3c5291b293d16194832707853d0e176842a9e8303541cd4f3f93a6269e53389a69e7b03240db81069e7708841344f3980a2059a79bc6ab11593cd6114822708553cce179842a94d729b4535889c9e630c3c2154f2f907222da796c27b0e6e1e2a61fcc3f01153cae177842a9e5313b43ba4f2790022f4a792c5210c9d3c8e37f88b69e4333cc4424f199e321e2278fc43511393906408889c9433390450c4f1d8b26133278dc60b17993c6643b86469e2f21b444e8f15950228fa789c4f70ee93c4608583e09e1f10cc21581b918cd20c63fe8874905f20bc03d8830935f29944d74f0d8eba1d8c39784e29e170a3c1ed4f09852a0f8a24ac07900ee20ca249c4950132124a783c511110a33543244f05890a326a781c34705e53c0636e86db00f93bfe36b86d900f93bf62e586429df701e403d84669df307cc24b4ef7910e33cc3c64ef587660ebc0e181029de710f45d94cab995600cc3bc4ef186de3bbe23983c29ddb0d944404a4b949621f2775c2530eed3ba668485489aaf010c6ab4ee7805e00cc31b4ee586d20d9c5c84ee38cba18d2658c4df19621d6c63d8a4e9a07090c6818e289dc307bc32b4edf8e561cb45ff48f994ca23e2681cd0307313b76261859a99c31e24670875a9bc721f46f186429db700bc01986389467299451949198116047c47f8a3712313b6623888b69daf0da41cc4ed5890e0f8a769ce990c853b461b38c789d9f201c44d4ecd8ffa226a611c35d10e928463ad8c231421396605880ab0a0e144472c4ecb886a228a4efca5d13be1882763c8111d8d3b2652e89de9d8f137c762c6211846277a72ac86b1caa28fa761c38111013b0652e8a10923f297448f4ebf8fe21aa275ec35d09513ade1b38eb71b7126f652e89bc9d77196c6194eb998860f2275bca6f12f20f124bfc99f12fd3ad600e80cd11c13ace3f884329d6302340358eaf81a2066a664c881150e2b246644ead8e7a3aa2755c01d0a5e04e432b4ea986f22202753c72b1022371a752cb2d1022226a751c8390fe9385e5438ac91c2e2202750c4df16593a7e23884a89d3b144474dc6430f123a6650f89ec9d2f290c4cd4e9596723a4e45e8b409d230a243d24e858d5639f47428b3c992310d46484e8f88e20f6a746c3811d171cf44404e898f5a1e92743c3c916293a165a088bd11b22ce458c8e839b6234ca740c889167139fe62286429cfb22ec5a04e7b8a5e193a521ca45148539e62678e77910a331c3104e758a860ada739c37f1101342e39e825f0f621de24f1c9e31a160e6a738c84b166a055c737c7ff1cdb1cb43ae4e6b8f621dd2734c3bf0f1d399e3c68879078539961e28c89078523f647e808a9cc714443234c29801a09cc61448d98d562cf445e8b391c8e2cb44448a5911b229ac72e8db9166a2c44730c73f1cbf0dec4404e5d9002226a72dc01d0332238272cc5691639395e64e87da9b9f1aac6e74e5591b229ac44d4e538eea1e642664e518c1631426b9cd730731393e3fe87769c9b110c44f4e4b8762392621a889e9c8f221c4088dce9c8b32e45344e4394ea25cc1cc4e4194ee28f271fc8610fe538f607e81709c7710f458c4e3992b60ada71bc3ef02dd38d641d87330f1138ce1b383989c6303dc1da4d9f825e367a717c3fb01fa0ffa716c4cf0c6d38ae70288809c53090c65a4e278ffa))) (q (q (ReplayFast.packedGroup 6 0x39c06f8dd511e231744748271009a0aca836c60317cd41ae2398ba4a0d324b4506875ca0cf0e0c1c28a4ca0cb19a42948652a0c70a542989040a0c3028c05382b6a0bf05cc351505d89be188443b8cb6a0b70cac19a82aea0b312d44e65057911229646838dbb0c52409c2708dd4a0ab182406f8dba89ab181c26a8620a0a718843949051899e1dea4b1c18512c60b6a827c72d17c141363038739125d412e3a682e50fe941263018644a08f180c497504586d21104821c0e70735410600c8015008540fe02482b4a07b1f6c2d387e0a01b1de43ba821f201940ee05b8184a0731cfc412877aa06f01242a650358486332c76b503384861d8a818c5e71be140be39a902d8e6e30aa815c6ad1fc540a62678624887f0da421f461d873a21dc30e875ea04f181c3048c5ca04b184c4655023965e2bcc63250218cbe407e0978650a03b1ce480dc6111399406613a82711855405e21b839aa02b197c31850138466377a808c2330eed403e3bc8775201b0c74131500b9ff22dca804c12f07b910fe21f9007847e0e62802c2b7056a083414150038c2618440bf8c2aa0030d744394fff938637526c8c8891b22295a7fec625073a3fee26782331b493fe61ae84a29fef17b42994ff58e7a1eb43d14ff389e613327f8c73d0ee93fbe46789129fdb060462a4b299652006400a801713e929de1ae8a769fd7139400689ac9fd31cac3968beb10962fb27efcfdf03053f9e13582b49fcb0e0c14d49b7807a174428d800d136d3f8e27086209fc3232c4e34fdf855a30927eec60b0c892b2621b8ac89fb70dbc1e14fd985c21fda7ebc7070e1200627eac473087a128a7e9c2ef1e1d3f465d9847308213f3e08a86489f9b2e7c4038b9a9f97012415b4fc9868e0d2c1184fc785261eaa7e2c09d0bce3f0e3fd8a7f05e13f0602280410ca53efe0f8813e9f7b179c2cf4fb59f6a302c4038bfc9f77302c6028fb990761f627dbc1ed03353ed66058faf17f90e861d08b2c9f673b7c403875a9f63292c5038faf8e5a1d6a7d6c031005e0eca7d5c74d1f530df44404fa78e9622027d2c1f102753e8e27585689f431d1c3d14f9f86fa220411283ae80af02ac02b4f9d900220445fb4f9b83361a9a7cccb51022a2e627cbc01f045a16643fd4f3d8c6e07143184f3b826a0f72582c4c309de2ba256ec01b06fe2b72580ce4d113620445c24afd8f4a1eac2ab87c895f335ac44e4af580f2066a578c04500861eaa576c72b04ee18fe4e6878d0c7e0f1a574c7f314fe20da572c77b14f7088453d4ae1848632ea56ec0f715b30ecc1d8831b04c92b566ea81cf11f12b463398acd8f662252564c36904860e62563c47309452afe2cb84cc955719cc543c7b9112929fe3f983130ff529ee187826294ef0dbc2398277078626564ca84a294db307c39f84fb0b321fca533c241196929961b38f9680432a9c0104a5595462952529ca9714a5294655f8a50949f2aec5274a4d95862932525cab71495292654f8a48946f2a4c51b4a2d951628b2505cab31415281e5578a0693f72a3c4fd49f7953627da4facaab13e9027e543809e93e72a1c4f949ef950a27ba01fc02d007d00d653e80349327008c4c94a5d80623cea19dc33b1e79015e016805680a700b40294055805a0152026c0a30099012e051804a809f028c027404d806e0132025c0370095013e01b804e813f29fc04f40198032027a00bc017013d005600a809e80432ba40104a5595ca0082529cad9004129465808020949f2bf40104a4d960a0082525caf9004129265708020946f2b540104a2d959a0082505caf50041281e578802093f72b4401049f795ba00824facaed004127ce564802093df2b1c0104095812a0082049c0930041011602280208087010c010403f807e008201ac0350041264e53d8020812f025c010404180820082034c99300d100364c9800c9323264c4c8493b932624ea4a2c9931289253e4c9894e8117281c04548d1940e23424e4ca07139126d650389b491d7281c47548f3946e23ca46aca3711a9233e51b88ce91972954465494194aa2502488ca55122123a652a88e893b3299c51649cf94ce27ea4e2ca671389257e533895e927f299c49f490f94ce243a4c6ca6513192576532895c928f29944a3491594ca2452497ca5d125d27365368a4a897f29b425f40c594da03124d1ca6d13e9260e5368982925b29dc49645dd94ee177247bca7711ed267e53b89f283c3267c0f041b3933e06ca480c99f120126264cf89889247267c49149079416241a47fca0b11fd268650589f692cf282c4f7487d94a621f2498ca5110f924be526887c925b292443e490b949e21f230ac9d90c2917764e685dc9213273c2ee44bf934212fa483c9a3097d0ce64b3833883c324c40f04905925e07820d9c92d0365031648380c49203242c06248ff9212031247bc9050189022e480808a91e723fc045406991ee01a2478c8f100d123564798068801b235400648d191a20032467c8cf0019232e465800c994f1d346534ce18e563382729c7471ca5322601c8c88985b00ec6164e2b81a238aa755c0191d55230e01488c29def1cac77b4f758e7e3dd27cac83b1b153c160228f049e130e0c7844d3f86f634fa654c0451951048601c812083ff02940ff40eb804e03aa076c02701d9092e014824a848f00a4123424d8052) (ReplayFast.packedGroup 6 0x48c2920d239247f10f444e523d88863dca91dc0df073548e643f91ff806600c48ff5237848a11241cc523585da1fd2919c6c90c711d4e540889b1a0e27343a98620a463004c008800f241a48be4448a4ea45b090c4ab522b83ee059a914d049154d489e45f846ca44b1cbc3988c5ca44722fc528522180e600b4018921f85960b3c19e8360a2b3137c65b839d10ee456290ec9e30c51486e1ae82aea43309dc15751c5a38a27ea90bc6631129485643b8624a4271cbc3988c54a423144402480e50c0625bc4b4897119b2345c6888d490a9636f43118da30be61b7c35581f7241f223c3934af995f20e6a906c8bd15852b1e1ae8ac6a41719bc773520992ce37da507c60301ca283c628520784860d748da8999094522e645c8a50a40b1efc44a520389c2480626c8c54a3ff1ff4408877b155d47f64968a68a3f7179c35351f983d612428fbc65d1dcd47d640e844f114947ce32c86349cdb091473651f1904a208c03e51ef84ee1cd41e3811b119547b61fa91eb81fa0ec28f4c4350769479e3238e990f1927b613b81150a2201246fb89ed13e234c4491897f056a054424f83c8a3cb145428b8c2aa3c7118c232807ca3b70c6c8ed51e18c0603944f18624a3bf130429c51dd8c1624ba8edc1b908dd47661898430a3af090c5bb51d5885a0c4421951d386ce113468151d1887a29da8e7cf5710d547360f18726a3970cb410a82d8a393127421883451ed1471e12f8776a38b113412191b4a3871ca48c0875aa38330848dfcd4d147d44862fc912113a546f622881fd095546ee1e29191237311ec47c51b7913a226c228844f0b5644fa8dacec112da46ce3ae91b190f20e628d7c487085546b62d284e2a2a7454c3ad51ab84be209441183af0766070c03e51a98e620dac4974c6d847a31b28d3c453103a22728d2c73106d627328d1c3e907b5465601e9194a34316a42fc519598c646528cfc6590c61467650c886c9a1b110c357839b1a1a188a8cdc70710aa22da8ccc1e90271465e3a38749149546562eb919383be30928c8c3c506660f1a8c7c60d0a12191a8c6c28f07da0b2a8c5c0d706da0e6a69cc6350c6e071c69c51898f7a01442b64c618e6631827e1c87f1f85461e00b80190081461601780330c75460e32985eb1af546062678630a2ff02a4051854d163545f63028692a2f7031c0805179a2ea103a8bbc0e52159322e645839aa2eb083c17e82daa2e7084c12451718c0631143224e4f8466393a8b7c81110e9413639a892e98e7413439d8c72a2db2044435512d8c06037c896516b94d2267c3475169931229d28b3c88719c60ad28b2c18102f203aa8b1c355094545862a8915f898213fa8aec6bf0c69456e26385e50a6544de50e89eb226d39be1218e6ea2b33434312515793a217e28aac6f70de641028a9cc7b1215454605480a710e5048e4158122a29f41841218b2aa29b136c2a2514b8e7e208401880330ef54526017803315461b4c31d51478da618d28a2c03d0072191a8a1c8e50099450639989cca27f17e403489d698bf317c6ea50c38e7a430a372c8f3184a2814372860518c6136c3568620a27b163c300513b8da6427289cc66d0d7e4272619c661186544de28891358f1221dc32150c987064322899c4452263206444e512f927e01247e5810d0a92092c2698dfa86570cac19a82b4a25b047c322512b86ee1042894c2771fb5449e39b82710f15449626191238b6a13fa890c9a718c60904786511fa18e18e288ec6731b2d446e23a8477185541461199050a233133c88bc6050c41445639c88caa227142487f511189f24432887c0d50c71443632d8630a2171cf43e351098cbe18d2194c3290569441e3648634a1a343440ff50a3843a428a882c67f150d440e5408976a2031ddc3bd87b909f935ae6b58e4ca1ff183432150fd86b2206443649b99a2e26e287dc7ad112943e640e8c62a1ef141c87ac6030c852b3633f8acc9c6f04bc3358e36a1e712ec28d50f18cce30ca500c10b140143be21b8ff89f6f3edc35350ed8ce64272875c5e50b35434e86986a0a1d329ec3fc50e7870a2202872c95d05b5438e603872d17f143862fb880310d5437e1c190dd8e9a220286dc383191d43662c08696a1af047c3254d5184d6354286ac0490a91434e0f686a6a1a323cc49c50cf852e1eaa866c10b029d432e25d8642a1930a441ed4d9597ea36545fb50c7836e032408050c584ee221c6258fda9ebf0da47af50c38f5e356a860c7310e5e16cc62a50bf904222b27afc4411ebd405e44480e514b2354c80b50bd90421dea6f4c369088237a285dc2d10fe942e6222889d05fe103a85bc81d14cd42d626d854ca1672c4400a8019002e28da858c1d5017a061235dc6bb11aa27f2857c1af215b332c1cd50ab802e27ea854c017149d429e46d889ca14b02d43078644a1471f4c16d50a1804e0094000814ea13f13e43be509d89f218c284dced7087e426611a8c54a12f183c05e8644a12b13cc3184615800e002c30a5093924a3752848c66b203d423e30480df0c45423650f890aa1171764321507f91f241fc612508989c23192843c72d171142160718152a107137c2a4508181c6036483fcdd509aa37ea83ec7310e5e37ea83dc9bf0b5e189283cc6070c1237ea83bc4cf0ef141d639f8776a0e71cf47fa852f195541c611382f0a0df)) (q (ReplayFast.packedGroup 6 0x28dc226888714a2297c8a58a4324c94b2614d83e2a58708e491883db07c604bc20048df94c61d8452c8d53047211c45618487153610dc46f8ddea4cb2adc81ec83b10d9313e009800f002249945059231005e00c44448a5914be289450f8c4f086a0ed451b844d0892112c21b8a5122962adc399883b0f16004c007801114162adc39989f704722a1453e807100461e2496492c30016085481e87e11baa17444e188f90afe072c341819d1abe2b0a961c2a304720ee496192cb929209fa964c239246201cc008832305e646bc56152c3950a008c4af8c63239640f2627c88914c61d8452f8a1f14b2354c009800f0022499450582a30ea208e41dc8a7d0066008c01892c30ffa1dec3be87290e7e1ef455b8a9f1e3e200c402883b14a21e243c5850b0a1e313c4fb92af146e4b14963827f129224fc6fd824906da0e62963c33325954b1610b820d0731313e531876114b2260c151823907722a1401192c725924b349628c4f04fd4b3623a92cb864e128a964c26b1306354c11c923106ea08342078ddf08e22a4c1f283daa58b08e41dc8a8514fa008c13f8949258a2532963c23907722a1453e802305ae0cb413f8949129a318c962cdfb011605dc1bb847708214b0e4448a5f143e290c52c8a251aa6004c007801124ca282c151823907722a14016802300623dcc528914b156e20ec39991cf10da1f643ed878b06a20d541ad821504d609fc1628cc10b460fac1f2896111e228b451b8de923954996019803124c942f639f90bca5830dcc95fc60913994af654992bba46200bc01891e8a573493c1da52b79022485295ac6ef0d454ace2688c54a42b137c90a8dc69e3f004c008800f1e3d21a643484aaa563045482452afa46200bc01892ad88ba0ed28ffc115079108e6561800f0026004445d8a510026004400782391e3f200440891ff14961cfc557423980260044007920d149e222452c8a8104722a4c918802f00623c7c1da52ab950a29f4011878d0f1617646128c6309c2339c3ad82370b6641e431052a98d5e227a953c6050d5e188a803c449200d4a96244842aa54737f41404df5889237d41cc52a1851a1ea294fc0df12014a6e32f8636a52736e4528528385da10ca54bc941049108e60398071071a492c2378ac3001e004c008823900421bd49418a8b253e4a6c54b923100e6004c008800f08e211cc4fb842b252622da94fc665005e00b4102812d02d14a6e54b8367001e0044009924b14a24a0c545823900422b0c94d810b078a25fc531929d917a48ba94dc44d0cca00bc01680130022003c0b48cff1a9e07dc55189f5094a1abc6e6cdcd132d4a660858650a52f0d0c3fa5291869a126211cd20d04714a3e1768489086542d6179843084734a3c5518a9725062a2c1b380130022003c52792910cf62a7c561888b14b2295c5318d5318921d848218def047211e47a284a903fe24d449b88e9216908e69478aa3002600440078a4f25062a2c948867b1116295c68b8a5f19b22a7c301838d150a29f4017802d0472239c612850d0c86191c2e6810b0a96012c15183fb0e46059a84cc23f213108e654b8367251e2a8c0098011001e293c9418a8b252219ec561888b14b2354c8218a571a2e297c66c8a9f0c062a1453e8023216a239447488f90a1a190c32385cd0236151426d84d111e237ec22482390731410e2259042a16b222c52c8d070026004400790b5089a49de45d8a50a16b222c52c8a5f1aa633641cd839901be2a1453e802324ee37ec11a8239009642d293bca85004613442848a5b0a8a15242d5927700954a564448d2f094942d6631924721694a460098011001e293c92592909bcf11cc6f35293868e027c42882f2a5232224531876114ae31249418a8b071a01cc038802f005a004c008800f14a211bc2269293252205a2949ca970c7a0d9c91880130022003c085814103d20f140f78473085a27da948d28315162a5c918807300e2004c008800f03ee0814252847108e627dc561842d0856067437788b7068e1c7c1798f91013d43065428a7d0046296c3b190c10ebd4a3e9418a8b0ce23b9a946c1e502814a2e3da8894a5072a5c941800f002600441b3920d149e492c528928514aa4a263558edaa50f00cc01786590c65420e3758d4f0cae19842839083153d4a162269176a5072b0c00780130022483452788bb1ba629424f1c0e513c6372a940c0130022003c2269222a4ff0e6c4b68a6f1b7149f640888a4a2b3090c8ac527b85321e9293cc2990f5549de11f8c62934b2694472804d01ca138a93ac5e50f5549ce05b8182a4e30d0c179526f88a644c2936c111078949ae4448cd50c8d49a63fe8db2a46700cc0179232931723544c552679a0e18143128757139945260078013002229543389148a4cb1ec46d252638d6e226a67bccf7073549862ea925f896215fa92ec97f078d49563029254a4b731241e352598cae196c29a52578e0a1a8292ac0e51a19494e4439251925a295a927c4351ee534ee13b8d3b110d233641d8733119948a6085812f245149363028622835312a40d484a2a49722ec56152498a8618a2923c5a90b56296a922d243094a06ac0d389bea48706c40d689bea48319a43285231958622ec918523986aa3d8c4365231801e004c0088a51248227dc1bd8a37246229645409239186949069208a6f1a82) (q (ReplayFast.packedGroup 6 0x28b403a8aaf110a01cc5518a5f143e336403886ff07a2198454f8049210604dc0cd906f8e2e1a8a707ca9b00ea2abc5648d5314b2223455d8013001e00441b4872b1dce47dc5518e0f1492199c04f896f143e2b0c1e8c23900ea2abc39586ff0c9e194428383d11e5e1e222bcd223153615e4773c437257915e60098011001e27ec4fa922315364a2403a8aaf0e564aec54988150026004400789fb13ea488c7738a9b251201d4557877f013e08e45428a7d006600b401183e907ce293c516888514b2297c5308a631a9a341c66c876119ce08dc0398aa30c0a189473b80e301b216cc6318dd518ba3ce452486610af2141c3e1856c8af301d4557872b150a29f477b890704ea0a942bc8c2508ee128a79cc04920dd01ce918807300e200cc0178031252d3b9e54d928900ea2abc395809f0472004c008800f0eb24aec54983e92502293c1ba8271110a296452f89cd1a62181479c8a551dce292295dc075155e004c008800f15920da481a8969125a2aec30291f714a94a0654d823900ea2abc395809f246201cc0388033005e004c008800f00620fa41f38a4f145a221452b8a632502295494bc639076a22ac236528980ea2abc395809f0472004c008800f1a062a4c1f48a4f110a29646a68cb514ce1d6c11b92bb00ea2abc0098011001e027c11c83e9149e22145318a5707ce28b43959231006600bc0188f7314a20ed49408a55115618e2940c075155e2a1453e80230c0a138426c892d06ee232c47886b102f206ce0fe80e30365340e21b83691a05488e11c9223090e2b0a915c0e525020e7a911c00f00e21dfc915819d002600444fa809f04724a2451b929712e2354c6888a59111a2aec1f791f7145a2a8c07292a724454a260078013002227d404f823924620fa49578a4f14a2221452c8a81251210b294bc0130022003c4fd809f00ea2abc11c9231071a090c94b83ef23ee28b455180e5073e10d421652c380ea2abc54280230b6213645458dd4a52f1dfc918801125860a6c1a18432a51310d444f86ab0d5e4a1c52a522b847248c40088099026e4b22914c13707c53b9e32d8ee6a443044c08791e4a41b0a6c1a59296a2b31abc73b4fad8486456443c8cb69e733bdc29f82b2951f134c397875e951729f4011836d06d6317204fd231005e00c404f8a9f15164b9204fc0130022003c9068a4f013e223452b8d171f5a2a8c11c923115863ce455386032442141c323922902162acc1ee8527151d4886019802d0ad61c842b64f39806600b479c86610ad93ce603a8aaf047248c40098011001e141c2928529151e282c1ed826b1ded2a3e91082389517027c0098011001e48345278fad154601d45578239005a00c426f888d14b2298c6a68d071aa61d8479c8a8f05960a3c1678a0b06a21cac6e38cb7047a091482e80e5072a2a2c91592f0a45301d455782392462191c77b810b1b25027e918802f0062027c972506f8a16152282ecd531a0e2a1453e80230c4a18a443d90270b66410c6ea49a580ea2abc26c84e104862a1453e802301ca26948378305056d3e9603a8aaf04862a1453e8023073a401c072906e9e7301d45578243150a29f401184df196e4174819887710f21cc439785b30c4a410c8038c5e813f004c008800f241a293c4468a571a2e297c6988a591aa6353403a8aaf1f5a2a8c11c92311e7227ec3e1824306ba39bc56482af149627dc135874507b61214241809f109a4baa79cc0130022003c9068a4f111a295c68b8a5f143e3eb45518075047248c49448a0b0f823ce497683db00ea2abc3958239001e09ac145878b10722b0c45b86df03e248a404f87071f493ce65318761047201cc017802d006211c496e82c507b22b0c2438a9b06d210dc8bb84a5151607dc79c5289847248c4039802d00624b9a8e2d2ef23893eb69068013001e00449258a51002600440078a4f111229645408011001e004c7d68a37251236e297ac48713ed4bce22692c4a5e301d4557872b047248c41ee83db021604bc1358aa70c0614448f34fada4623eb2977c239005a00c48c6c7b523194bb611c923107b948ae11c802f005a11c41ec922b094d4bae11c923107be1eac08585070a622a9c974c6030c8d4b9e1478f0b25ba0b12972c3b315254b8e35085ef0fe54b864288703116d4b7e1cf836b0546092296ec33f06c14b6e07292a6a5b3134431252d3825e19946a752d19b6230d2910c48d091e027a46fc349053501d603a88df117e2aea55bca1910e501d6009800f0022237c55d80750f5a282c91089fb14a23c7c9698a37006600c4968877b0e7e2adc96bc83b25ab0d742268f16a5a708e4918802f00620fa41d952d180ea48c43b2888080eb01cc019807500621df43bc873f1069488611c83ed0f764882967c35d09464b3644e92659502265a8a5c88d189f297c5218c2091bf237c559873d24622202623c26b07c5237e0098011001e313c4fd8883047248c4019802f005a00c43bf835d110e297c5318a43143e1d848a587fd0ef61df4394873f0f8e2adc29d883b100621cc3c4878b0be6172c283826b04ea15a46238435076a28dc46f83db07c605742004c47950a29f425584a303a2311a8a5c0130022003c62789fb110e297c5218a5915020d74932886d1076292c8a5889d14a149960098011001e313c4fd835d246200bc0188435076a) (ReplayFast.packedGroup 6 0x17348c949c5917629324d2c74510961eaa45cc7450f5515e622688a48663138426c8c6c8473191c2eb8644813f090411b8c5480eb003c021804106ca0d9c1b48a531daa27da038c23d06d60e72018c115029900be6638624805b03940164023826e0f72009cd6b197500463a2884f2469003e56188bb00e22a4c918802f006247a40118ab3002600440078a51013e08e40388a9307d2293c03a8aaf111a29645408e1d0662292a1e8c81d089e2272198d23118e90aae0f4813a80e3003c009801100e2492c52840719e3e01c45378c3480e3008c5598f1f002600440078d41245e01d455780130022003c8e2402d89be343c7d64023813e01d4557823900260044007802d05460fb41f583e5149e28b451b888514b229846838d531a9201c455180e5054e0aac1ce800f0026004411c809f005a0f9451b83ed149e0fac5168071154601d455782a3110a29646838a611a92354c07282a70556410c9428d4d0e562a1453e8023047a415c198905d0eb50cc603a8aaf150a008c27088d513fa499c35e42ab81ca01d45578a85004621ec31284e109be136454588e51baa013c0fe8152854f1124122839e80e714d432b407180ea2abc0098011001e08e404f802d07da293c4428a571a2e297c50f8a591aa62a041f28a3707d628b4151872b07722a1453e802300e24a1c8c28aa70cda2a7c2888ef70f120cd403989f524662944226918b258a09fc4a4894d1bf618348c78cc31b7a077404540738022003c0098a3704720ee45428a7d0c1633446de86e3158623f445d8cc114a24bcc13f40718026004400786ab0da64a4a019c10b07c500b604f80130022003c1e889f5005a29549058a4f110a29645408033146e10048a4867114a246143558db88067004c008800f246200cc0178031076a18e421a86ab0da6227c528402d80ea2abc0098011001e27ec04f823900e200b450b8c7b12e6297c4468abb07d20fbc51b8a2d048648aa038c09f0472004c008800f12a634c452f888d15760fa41f78a37145a0394039402d80ea2abc0388aa70c16004c008800f13f61cac04f8239150a29f40118579145a00b41218241046e2a4c1f48a4f110a296452f8a5714c2298c6838983143e345c6a4876119861f3c1538ef70f16145415589bf254e1ac43568a5118c637549578c2518ba2a6c19b83311dce0ddc20742ab950a29f401180d923ca0d4c19b82b5029612a2153c075155e08dc1208a8514fa008c13a82a7184a23e462780e321021ab4631402d8026003c0088579145a01d45578071154e182c4fd872b013e08e45428a7d0046339c65b84d914920aac55d83e90cf228dc01680e50be601cc4f48a1b147e0d7466187cf055e21cc80c8787021e191a155c075155e004c008800f13f6339c26c84e10e5632dc2bc8a2d00e22a9c3058a8514fa008c4428a5914be295c6838a1f1a2e330c3e788b90f163e94155905b137e30943588c62917301c45538075155e221452b8d170f9e182c0098011001e27ec3958a5f143e330c5218a8514fa008c13a901911f2043c4e886470bf21e1c80047cf82261f3a0f0c17f08ee0782155c0d901c60acc157814705561f3e37190488af301d455780130022003c4fd872b013e08e41f783e7149e28dc442922d048629646738cb71aa615e21e8c075155e004c008800f13f61cac04f8239134a2a8c3e783ef07ce293c51b8885245a090c52c8a5f1a9a354c0398d3119ce32dc1e847cf80e22a9c03a8aaf0d06004c008800f13f61cac04f8239145a22e41f48a4f110a297c6988a1f0f9e273c3c58e0f1086271411b921a9c1f01d455780130022003c4fd809f047222e41f48a4f110a297c6988683145a273c7d28071154e1cac50f878b10721f3c3018a571a2e330c531876114c2352452c8d071a9a41247078edb03fa210c9554fa586ae09041574edb80e22a9c03a8aaf0026004400789fb150a29f4011814d02a2038c06c82ab09520abc19b823723c90aae03a8aaf150a29f4011835706a60aac84490c09c1f1b7c11c80130022003c0fd81df1586129445b8ee725e9273e3e78071154e180c03a8aaf0026004400789fb0e56221452f8a1f14ae345c6618a630ec229846a48d3114b2341c6a6827504e2271482489cf03f6077c154c151055212a24e7c27504e227143018075155e2a1453e8023184a47944e780d9137e1894627814d09c20a9c0fe86bd21f232d24e2ca8514fa008c91047cf80e22a9c3018075155e004c008800f13f61cac4428a5f143e295c68b8cc314b235345308a8514fa008c3238ef70f12044c08782752032309426c8907138a1d6c2d387cf0b05313e03a8aaf0c06189426c872b150a29f4011814f02a6044c08781fd20320acc15a824106a64aaa45cc013001e00445168071154e27ec04f8075155e28dc20080e500e626ec6278a490cf222e2627c51109be435245cc0130022003c4fd8a37145a03940398a3f013e100403a8aaf06ba00b42f98875102222e4561402d806600b44488570934b1afc76d407180e22b0a2bcc07307a316c426c89a515163e92039c075155e090c6a68d531c52339c1cf839d0616112c96140718af201c411c80130022003c4fd84870dfe22dc41c8075155e004c008800f117a22ec5278a51110a204462740719586004c008800f013e08e44fd85791c1e2a4c1f48a4f07ce))))) (q (q (q (ReplayFast.packedGroup 6 0x382c119825f161a01241598219042e24b2993c6f516814c963fe8e7d1ee62cf2991c7fd1cfa2cf40ab8f73087a113458c93219cbe2c4298fc44f09454c762e685db10d54c6e0ab8ea8a633165c35053178f62306298ac5730d414c4e3fe8c20a623055c440530f8ffe255a986c3b3018e31b26bed17701ca35f2985c4c90a694c2643284a6a60f132429c5305860a128a900c3e3057e0f72752cf211f29055e0ab8e7d167937160fd84a482af3a140ab48e3950234ca1d0c1990861055e1d080ad0162055c39348c9900e1d720abc08d011e02441d0806f02ae1cfc3a0859b0d422ca44718b250c163a4c59c873d16621d0c4f9806d05e62cd444b887f00d622244648a5914be2c848a08a1f1b8a18e406480f721660da458c846f0861371639e8b310e7e2cd427c8f951639238e046808f01220e8403781570e7e1d042cd86a11652232432c8b2091931abc39f8b351d2636d459c415787423a4c59c808f011a024459681570e8a1d343a58b3113e622140598a591a0e354c75290b311922c844718b251b8a2c2407292a7165231fc58c836908860e6a6e2c669025201ca471ce931672221452c8d071aa62a048d388e301ce2b140508a831b8a0cc49824dc59a9a1ca498348e38c062b140508a8300e226fc31286b90d6e4802464c091011e023475290b302ae1d346e28e9316721d14598888514b2297c50f874b13e60e8439486390192031c3518b2911c62c9430589cd06d2232458c52598d66226a471c74b0e8a4962464c87f0e52182c4e68367162a23243c6826b11c60f8a464c51111914c1e408875a9d4b3a4c59c8157110a2964683874b0e9a27cc0378ea5260e18e433692f6a60f1d2c3a689f3165a1d145988b211d262ce44428a591a0e3a9454083a1112e21fc047808d00da01ac048930504660ed421a846d18fe4aa459453059d262ce44428a591a9a000a752c3a1011e023404880d5019203dc3518b21254e2ca274ec1350cad055e5968e9316721ca459a8157100e255a740ce931d010e865a08e9d1d262ce41d0863116423a947a6c08f011a024435786ef16510e8636f8e931672023c04680911e9a2c7498286f5164a221452b8d170dde2ca430586af1b7a2c8459886390e8a1cf41d053059d262ce4752cdb11cba2cd439f8ea49e9b3a4c59c808f011a02447a68b2d0e7e2cd444286ef0cda29645948b2115021abc72e4f4d9d262ce4047808d012220444428a591502226c377866d1e9a2ca274ec6f51d394c0e3028e76942320445084e9d9d3a37165968e931672133c39488111b893a767498b39164a133c36f8729011e0234048873d0e7e2cc459a883b0dde2ca43058e9d163a13e48ac8b209d8b200476253018d5e226a97fcc7b14e230da97ec4c50a054bee0cc86a6a5f329c444d52f7898a13fa97acd4d13d14bce2628aae91b320e4425886d10022cd2057cb4111762cf446c88830c7a0ee497880af07f62d0405880ad011e0234048888714b22a0474287270dde2ca4972889f1e9b1abc59048d9910618f41dc92f1015e0fec5a08435016202b445d8b3d087a2c647a688d90e4d3d361bd80ad0156023403588b30dde10b40ce80ef019a05a2057c63d07724bc45a0808f011a02441f890b3015e113445d8b3c815f221c52b8c4914b2354c1b380af015a02ac002839b046603541648f4d02d14bc605680ab011a4b9a977c0af01560a3c1f582cca5db1b0c46052eb984a113c63152e782e205bc0638140a5cb03f431a52c98ebe21e41ce51df8ade477c2b852c3904613c43f985ed09994af61bd8379257710f45c852af88ba0dec21552ab8ffe1f62891cc1f22454a5e1ef88df07b94a4e00e8102a5130bbc3fc524b87660ebc0e1924aa50f0dec1d7928188b2116c03e526786fa1d0c1d983af0eee1de40e185c124970c7c03e523591ae28ea919c3870712294a918c489245f214c45b522b8f6a3412911c89b113e205c2238dd4a26b32e468b9134a4430fcc1fa8052a417134430f839f07360c24108836d18a93ef62658fbca3f71d0c3bd51f78cba18c28f8c5c3038e01f2812c6112049478e39381e50ca93f7e34b868f03ae06947ef51c58c0a494a8d5c6590c9d464e14687a4a30f206c6505185962a005c00a801914a545563a0874314a5452635f91f2a1ff2edc7778ba29f870dfc3a2837d15e20de41bd8fc30b72130c26387ab0532342c41b50f9805600a43b150c1a5820dc44655089916e195c0f78138a10703dc07f819ca10347ec35150639612005c00c8015145941761b383c2a0af070c080504190762e227e9cbdf22522eaa7e0c5611b513eb61ad8c649e3f3e9c4f94f0f895e43fa007c00f23c53c0600791549dff003c8c34123801e048a77ac00f23e13b9e00791aa9a73003c69c4edb801e418a707c00f208135ae0078fd2812b003c04a4093801e024a020c00f0081025e00780968087003c0214d0f801e3f02022c00f00892bc60078af0998f003c7804c99801e3bfa637c00f1e1d31b60078ef498d7003c6354c69801e3262633c00f18dd01f6007807c989f003c6334827801e209a561c00f18d12aee41c87d89567071c0dd842e955f170427f4aa799de37fa551c1bd0e4d2a7e336909c95371cb49294a938b6a1662545c31706c12a166a1899894fb06e40cd49fd85ee0c824fac30f05e100161b38004939f) (ReplayFast.packedGroup 6 0x3a8673e8b3d01422a0c4998dd503fe113c2534ac5958a02845418e5986aa3eb271dc471023a073c58a8487163210f4984889c9c2f01b45988e7d167a0aa499988bd167202b405786ab01623d34393867b163a2214531876114ae345c52f8cd9148629646a686af0d6e1ae4301814302ae02845418a791baa23c446a890311d224e470b86430a0e143471d811d03b6073c58a8e5906ba2c3497787b1051e2cb473887aa9cb321b444c84a69c7739f459e8ac5014207fc47c835511b221b445b889908e2129a70bc1dd0c821b9c2fa854b2002012a53cc81906b621b2036ce7d167a0aa499988bd167202b405786ab01623d34393867b163a221452b8d1714be287c66c8a591a0e1abc3018ac5150614446de864703ba29e43c4806d0e6e1cd43128545016a17340068e1680db14444428a5f143e295c68b86030c8e042c52c877f14c61d845218d530d6e1ae456280a1150613440368b1502363cb462e8c13a65a375253ccac50142422c4218eb080db023404780910d5e2ca47a686b70d721aac56280a1150601b4586835d182622dc53c883907ce21b485988992415304e2388e3a94f30f747f283e080db02b405583eb02ce01b42438a7880db01b40378c130d4502be15493330c0622f459c8e7d167a4cc42679323015e396459840af815e2c549788b0d25de1edc3d88ea116394bc60578b150c0602b4055835d110a36ec52c8a5f14ae03545408a431a2e05a40b88e5d11b2042c1e98b350c8e141c45c40af8c0618f405680ab011e02341dc8889015e4bc452c8a571b762a0468b80d51cba05a459a810b0282212c323801b0a0e22e415f8298a6470aa49999331099e180c45e8b39028639f459e80a115061c3c33d8b1d1b6a136c26f8885166a2cb452c8a5714c6341c5408c491a2e1d844df8d3326462c64598884b116e11c42438b15248a4cd4586835d094612a4226844f11e22354488893901d207fc0e990a4a66b055c047808d01221ec468587a5216609ac82e5333964a19949955331917a2ce4997c6031ced4c8e45e8b390552133c991932b1cb33964442532b816202b45928e8526531bd43934e5994ae345c52c8d07015a02ac72c89bf0c8e03540858168a64722f459c82a91cfa2cf456280ad0156028454186650cf622145928b1d14b2297c52b851109b613446838a1f1a2e190c32386230216077405a80d502ce4c8c661878d203230b458683eb16294c8e4428a591a0e2b140508a830e6e227c9968c5d2486375298dc7750ef60b043e34e0b8d1e226c2b987fd0fe53066113843285530aa474a42b38466255415b42a99cfa2cf470586b70d5e1ae4159860316122b140508a831112296452b8a6114c6312468b8d490ec2306458a811518a2191c11c931b089e01a46ea88f1141246ec43c90c10a2a0aa404286e6855302845628a831baa46ec1b888f5129a318c8ca8c25079207ec1548280a637222452b8d17022a08e46288e7d167a3dcc4448a630ec20284541931b060a01a450486e703f611ec94a531b958a0284251847908f63ac646b8e1794121b9a60cc2b31cfa2cf4584888914c61d8452b8d1714be287c441808d011e024470586af16521adc35c86ab0c0618f430b80b1015a02845418eb106ca21e49948087011208e4845810b16821bbc393932d0d0201a447a8c6311e226b44c788e718324c6c7b984a3100211c49918b3507ba385c200531b94ae345c11c810b2116297c521844d11322c44438931b0b9a190a991c365077211c424083dd06d20f945884c198a7621e41b2888914be287c0ab835d161a013c9958f7310224cbc59693230a0e1ef460c532b89361284995532f82ae20444008b2d166a1e243de8b3110963582995c88914c235240a9929501ca10f45888b1907ca121c1ee5329856639f459e8b091112298c3b08a611a92295c68b8a5f1486220c046808f0122382c3578b290d6e1ae435586030c7a185c05880ad01422a0c99486ef0e4e1a0429d932d18c6239c995811303f619140a881df1d7a013a996c44f10323dca995c08d011e024459486ef1cfa2cf456280a113a630942fc8355265621ca60ccc1916614cae41c8337116e38ee25184871c754ca673e888311814c9e072839ea64721e452f8a1f14b2341c3018ac515061e243c58515042e139446580b90c494c6e28b85cb166240046ac8b0ca117176c84552b784b20ed2758ce7d167a2c24942931b1621385e31e8157011a22dc41c884b16621e2c13583e30276007470b4e8188e2121c63c8b149c17382c7404cfd809233f2705c2b30c062c2473e8b3d02ae02845418a5914be295c6838a811a62345c31186211b96227c44d80e3099e16c4588830b0ffa20440348b2d135a1dec119825f161a0d747e582b709ca051c257864685670acc74a4d9d899e36726b4cd69254d0ace58482b3165a2c949938e85164a39f459e80b1015a1c9c3308b1d111a29646a68d071502204495b8dc7113a226c3978731089e1adc70542b39d0a2c9405880ad05661984993872685672c74584808d011e02449918b25264e0acc5948e851cfa2cf49948b1102ae1a8c440837b1d614ca64448a591aa62a046838ac501422a0c2268d7d1b7230d426d86b924150ace73e8b3d0c0a1abc0ab88891b76296452f8a5701ca341c5408d3116221884954889b099e136c268830b0ef6)) (q (ReplayFast.packedGroup 6 0x10f45bd539f8f5e1e929cec1eb0d454e6e0c88430a73314943275397887a4aa27f7cfef01d14e564a3893ca72718144e65391889e0d6c251538f94c61d8452c8a8108a22a0c452538d8bee13742a2538b9baa23c447c894114ca48e29c4c24721cb23444a141a594c61d8452b8c4914b2260c540843d06de34cc91f91331fb6104420785b3034a20046ea92c7042a4392939c6950d1e076493952518c060dbc92853878266024a9c2ca6f1d92296a9c1c1ef01a54e060928092a6ff290c43640c18182060a9bec2d10fb54dee14482caa6f3198c3274ce189be33829bbc2970f494dd618d842aa6e7086c16d53718a2233829b7cb7b06de2de29b6c5b70b354dae8fe889aa6d307bc24853678d521a840dd819aa6cb20445d7536381ca44c29b0c0cd03354d7e5bf8b871d4e2df29aec06b002a3bfa9adc72b0eb541068208b86a6b30ba42155357a11a38d29aac28b07b54d4e0e1846ea6a32194251534f869a217267bccf718f14d36035801700320054528534b8ada15bc2dd8502a6931ff43f98f9ca68f0cfc166534583de326a9a1c34b1c1d4d0609b86509c1f01ac707533f80d61c247eb8017002a4614021804107c544be000912ea3a720448e94d0d8c0a3432961c74b2585283e1b38a0ea0e71eb48394fb38f963eca736c80b1cd93cee1c28f3a90b701ac0db807c90b3216404e885aa25f00e4897512181524482860c879218144b6072912ca5e7204478b409f8052027a198c0290661479601e91e49a1b0da4686501980764062961c585258549561b49254a55719d484e5073a18641ca582c4c516093e5e43f8f96a0472ac481149b78e5a4aaa25bc4b7136d3f162f78fc49bb71cb46ed49cf8152273a7e3c7491f8d4a263a69288a35f19648a351ad896246b2851c381235d0bfe17f90a29fe71d047f95071868641c2036c5e500d91dae3b592f293eb08844fa5199819a46628cbc745232d4cf62b685e10ae14cee0358017002a00645054da19b424ce2155c0cd05554ce603580150032005c578533796e60a3c6004d5780d6355a707c0171c1d2796131877a9247248c4f2533587de4412999c0d507614cc60198646a657006c12c8c6ca64b11347195323886a0012990c38711014c4606b839ca61f19ac1fa8894a6130e0424383daa5e30de409783e707bd497600d8100a46b0de4636930d00364a5a898c44315f13e8e21e8ac69e9b13cc31c4e938f763a4a78fc0fd1d430fc41d94e43889a390a74ac44311393a4e33b8e8787ee2252181c30706060aba742c88514b22a0491f4e818702360a73ec2290531252e135894a9c7749745104dfd8c063b1a6c8c43d247e49945634cc9844209924c5c45d1159115e4c58456992319d431a4b4185de1fd259ec11b078d2ce607e83b4966b042c6754b31850e0f6a596c47311f52c961f8867501fa3dfa590c367078d2c76398820d0eb92c6691a8848962b37f413f4b11939a27a2584c72d261d055e6488884816335343ad40ad803a0402055cd53073d02862a181528123239c026408f8e561e2a046c8070e5a38743ae843504660eba037c8151ba901b6263853480d73a545a080ad1d0a02c40368b2100d62c7433687270dbe023c04680911e9a1bbc594860b1b2202b474280b100da2c840358b1d0cda1c9c37788af1cfa055c055809100de15a47d184cf09f216645968ae9154e2cd2035ce7d167a01ac58c843d1d262ce444493251ee629646a980a0950706ac25240a181422c5473e8b3d00d62c6421e806d1642055c4008811166a2cb4541877b04663b5c5888e7306f2096478f4a8382ae13cc66440a19d262ce473e8b3d00d62c640508a851fa902860358b1906de11cc7498b391cfa2cf421e80a115062c245928f7311120c1452c8a571502260c6248d33082231e42d981a511aa24e494a81cd03fd2c260368b210c7a19649958b4093e70454738406b80da2c84743867116121c3c5a088bd16723d344428a571a2e312452f8a1f14b235347508e8502ae01ac440836507020dec1c383891d022c544f98101116e045431c8e7109e638ec5984e87968222f459c8e8502ae02c40568727226222bc3778e8716694bbe226920b86ce0e6a750cea11d2944c60568e8501621c9c73e8b3d02ae02340358b4111661bbc400888514b22a0461a889d162210d41bd8e7322613a8673e8b3d1d422cd40ab888914b22a044008c35264144c60ce842c9d4320e45a088bd167222149888a591aa63a827a6c06d16422c9432c932a9d4339f459e8e8500da2c840ab808f011a02441b2837b070e0e2485989f3089a2c14887839a9d0f2204742806d164239f40ab809100de3e5c1c4863113e62c162798b049ce3144478c4e1790c21fd2586c1db0c892b1622888d98d72227a154c6b709b61882036c06d168102be1f7889480db0aa40a18e7d167a055c05880ad117a2ce49998603015e1aac35c86af0d6e3d34393888514b2297c52b8a631a9a290c6248d170ec201b45988e172092191c11c850711b2077c0e984a906ba2c3456287a70f561ec471dce7116592b16135828f1d0d236673e8b3d158a1b9c46c8903116e11c47504e179cfa2cf41549333117a2ce40578f4d110a298c3b08a571a2e296454086b70d72180c0a180a11506385c41c908b116e11c471d8ac51f5a235449c8fe583fe12a27d6c44f2261) (ReplayFast.packedGroup 6 0x1ec41298caaa9d70dfc1be949ca9d3197c97254e78cbe536c07e86350b7e331c00794e584b60edaa71c64f0ca214c4096935ca9c31a3c4cf8a56931f263c24054df8f561ea439e87c8a9bb1cf43d887a49fdb05e47f654db81fa4a6aa6cc3490531534e38494d2a9af3aec66687090e0e4d72a6acd070c41534e3838e0ea8371cf4a0d54d1824e1002a67c38507062712a66c1d121a1532e24786fb116d532640092d4a98f1cf43d793b8a38339bc3ff91c0a8f307b41c0843312e60c44179533fa8f21c2438388b3115e531499f887f267153163848707298a0a5ca63887f070652743d554c7852e0f8ca4b864d1f8d53161c28015052e4ecaa3cd47900363a74a62848d091e51eaa62ce9d070a22dc3d093b2a8f351e445b949b1e12527432b54c380860f8aa3cc48d091e22c4a3c947b2986025c3a38fd707b21eaaa61ceff28e953065388c34a97f110c74a94bda2d21042a5dc383012552e606a91f2a96f110c7a954b58cb64e62a59c28b07c552c6246848f003152be31b8f3d020152b614583e0a9571c3ca544c398f6e148c61c549f87d6527aa54c70b0c61529e3db9402a9333a743849498a94b1c5c3504fd7803214ac7eb54a3870a123414593b2a943123c09883e2a8072154a01549f891e04ac1f0549d8a5e0112a4dc13728ad526674e87070029525e91483e32766515ca329491008148a62479228a91f11342525489a912523aa4ad3430f4d4c5e39e9316a9271ec43d354918a5e1eaaa47c1f30bde0d34a46c0152917006452654898bde07cc1a68016a10b07f48425487909e21349ae5485928223c2a41c709026e1e8432b54818b2e4f0aa3fc37907ca3c2aa3ec35d1e2d51ee2978531002a0112a3cc2950e92005c42a8f8ca8ef006400a8017004151d6a0093390f2a195a9bfca5f10024dfaa39c2971db6195aa38cd330822417e355905ea8df0b34165831506c151b642888b6a8d70de41f29354a8d301f427d8630a8cf01e40de86010e4d51963a487470081352e024888d1a96053aa31c0491a4551863878634a8bf19c4a2ed3c70c69516e12c83b2a8b30a5c24683daa8af215442b935ca8ab290c43a545384c2492c3bd4fd79fae195aa28c5250ca9513e6028b77171e342c5fe544d890e22da9dac6f127694e56106832d05fa4e52a25c22904460b22a24c37f06fa29328a6d2472299511e301926aa88b0a3c1ef54438d5e1a52a20c09d013601f40ce859506c620bc190543f9dc647dc0e185c100f950f635186a10322163c03e543b86ce11344cc896d073603544cb8a811a821d846dc86ab10fa186ca1d888917f150ee5e7866f0c694e561409395049150e63fd8a7f20e135562518d55073150de32e864e9edb117c7b654358f7e19cc1f68894a8670f941bc924aa86310d421b8d5f17610bd618882f4a85f094c3bc542d84a20eba7fbc7a51fee1e9aa15c4a306aa0d74432827f05b61e2c43c840ea8530bac00b5427910e29646a98ddea84b1ccc92954238f561e943d78532a8431ccc9ff541f852a0a1c3e3541d824622b2a0dc7af1b415066456941788c2505622f807ca82715dc6325411875e38bc1da540f8e5a38744038e56a60b0c2c982540d85c610aa8f8c427277532460788c9080d701ac8f8522180d64882925c06b24954a1e0359286a4cf01ac933400f80d6003a780c06b1e013bfe0358efe824701ac0914ef580d63bd2773c06b1dcd34e60358d389db701ac76d4d6b80d635aa00bc06b002d00560358014803301ac00c4fd780d63f5a663c06b198d3c160358f04993301ac64c4c6f80d631ba635c06b18d532a60358ca898d301ac634405380d6014a02ac06b00a9326e0358c9a80fb01ac03e4c4f80d6313a413c06b104d2b0e0358ac2a817180c92954098c0e1824616540784ee3132a02c245196a0c2c1cc54038a4e1ea2a00c06b1c1e005400c8017008a1ea2365c06b0d961b1c03e41c181fa070431a53ff86d2494a9f3c3e701fa4f9a464c72d11914ff618d8268a7f70e0467f86f50cb204d409b88b70c9e17b49ae8f71068e10cc0dc819ca7f30fac80453f78e921d1c52753f58e821d0c52753f3863a0ed2854c06b003242a29f8c06b198e20d29f7c06b04be471c3bc85c124954fb63268fbea7d732e46248e1b27d321e41e3528180d64a029f3d1eb07664f9618d81c708d94f8e18f831d076d4f86932923ea7bf243c49a40dd93a2274c4ea88f918c609e406e88caa7bb22249edc47303494f6603588270fe94f5e32786570cd204e2855c06b003242aa9a2c06b07be1e9c9a287a4a7ab17a49e9c6a919d61a849e8c1bb26c14f3e32893cd818e04e27b8c48908560d1c45b497383e63dc24adc2770e56090c3af8a0d142e31244ad897307860abc24d8398a7970d2c14c53c98c6a18e433684fea78f01ac36886d500f94f161c2801b198a0fa40638ad8a7871fe43f9834705e14f060358017002a00644fb53bd8fe64ef43fb53bf88e639929dec74d27770d1417853b980d613e484e87750ef23cf42e1831d00f93a662888f951d3219229dbc5e5098e16629dac06b0b1e01f4362818b0d4524063da87a482ef318c6fd80dd02ee24024e0c7b713814ece09a83e2a763094c7e453af87120e1c51b53ad803a04ea9d5c857116d4d860f49360a75306f410453a790022e229d2c1f327394e8e26f8544a743))) (q (q (ReplayFast.packedGroup 6 0x1a8421293a52b8a571cad58498ab8f1bbc35055c58906121c376950cab8737c42618096ab830de41d955bf8cb256eaaded371180956ee32895b98c9e4d74adbc1350a560112ab7c5512b4d54d6a9a93a52ade125cad8870f2a1250ec8ae55b1813a56b66f886a0ab4f1304299559f819a04eaab7c8b32add481e2269206ab172ecc5d78aa7176955ee1f883b0aadf54d4a8481eb28761a842da84c32ad213faa9ad56f08d655ecad6956f08d655ac7cd95b12b1654d4ad3959f2b6b1bb400c52798f6a49e2acfc4cf2b3e1402ad3d58b0702569c28087b30e9e3b0aad9c4251101562eac595b188d655ac26784871876461400c8015269a14045258a07100e3ec45068c7b1972297c44290a90f661efc855933b2b5f09dc63055adaade11ac7cd86a703321094ad5c0952b4f1314440559d981656645f38c051792283465c8f94aadf11acab5959d092e11acab58c3b2ade2bd600c801515ea140aacec46b0d4e567404c95972b4e1ecc71595a994fa22b2ad3c46b0d4222ccad155a583724d82ad1c4cf2af956865fe8dff1815567e3d987bf1f6d50ee064943aab3b11ac35386a111660264acb88c10f661efcab948cd8c0623324b5cbfb12d63022acdcf9d113956667da8c10ab2f1404282801d15e9564e2ae85bb0a0954de03c807b08d942062a884c10a013e6e84093a5002e3e6cacb95372b25565e3a187712b09564e7cd9081274a005c2449509083622b426795931f3e4bfe97f8c10ab2b11345c252ff97fa2e3c97f8fb49f3f22447cf55939f36542420d88ad21024e9400b84892b17133caa25589870e54ba7cdd0811f364e9400b8345069a56243a187f52b1637c438786a09d3330045e28c0717422f8c5ac81151d3156465e38c0918063a945f25589aa6e3e6c04c95890ac2562e00d958aab1f31ecac6ca71247d562e31a943b2a11562604c801f003613fc03c819b2a1156067ce958117f5561e76088c8aa6f1d34abc4f9ba102007c7cd95370e861dc4abf9585002e065c0f986a51be2163c17784fd0fea1ebc4305585870e0d24ac1c2e9046155fe244848b002d54de7cd9081003e133c235850125121a840f980171aae122424195372afe1efcabd8fb6ab031ffc604557f83e6005c244957b2ad955f6abb8c0eaaf722b420d86a6aaef2ff45538c0aaadb4a24aa2553785d20e1c3d98749046208cc5fe8c0b2a6e303a7dbcb77182230146058ba51f6a09dc5068cb918c13e6e00f801b1f361d9c281846b00f23edc3504f9ba10255b47cd87710f5e1ef43dc95771be255e400b81f32af24e7400b5579869a0d143fa557788e21a840f980171aae0d14118836507061bbc5bb8c05181e501c5d24f9b803e140c23580791f3555d621e8f52aae72ddc6088bfd180a2ee4605835d107610f49795571910e303aab7c8b30d4955b600f84fd00f216d47cdcf9b2ad707cc0f586a49f37006c7cd55618136027424b543b836e066a840c09b287602748408496aa972f9c60288c517914206aa5943b013a026c00d87030d4242042c3819b036e5584ab4c5610c695596ab28bfaaacf0da46c055659bfe3022ab0c01f2ac213faab1cb8717022e247ca8b7caa9750ec04e809b2a9655863a1849107062202aafcc0116e6301c606955d86ba20ec4008f16805f00bc442555b82da05bc0de8106aab31ccc3c5555797a61ccc5e85555981a30245ba8ba31806554e41d87331a7555465d586031751553e2b0954d8aa2193aaa5d43b013a026c00f801b0a0611ac03c819b092e552638186a4aa8f3b7c3af8fb31712090c5b85545981e30444428c8d1f69550e37686a0a8770e1c64786ed287550b61f9942caa7f0fcc1d7543b870e50ec840841b0322109c00f86a10b0e13fc03e87bf2a7e0894440495b97f6300c5ba8ba3171a0d9c4ad554196ee2ff46028b8f23a62e92a9fc09d06c60c82a9ec78f178614445f05533853e08c276fcedf17ee1ccc5fa543b8dda50eca9988c0aa7730245848bfaaa730ebc1da83f1020554de3968cf0a8832f746ff8be0a8770e1c64787032a6650ec1c3801b2102109c20d81910d4222042c3822525ee1efca20553588d61a82a99d5330b0e5062a99c6a52a63106c456552f8e922202a1dd52b287554b65c38b8117162e247528b7caa571d0c990552986ce501aa1dd43b08364202a93d529171550ee38186a10e06121c1c3809b003e11c426785870b2a177c23584ff210219b48ae842711021c9c9d4885b01fa1d2411281f706420d44a939529287630245538bfaa8773e7439494c118f6470c5cd943b095154a65c48aa71709549e5c58c01180e2fe4606844d10764bcaa92c191038610c2a91cc2d07854e6e940939aaa4307bc0f48432aa3f07a40668140aa3b1ffc3969152aa37300c3578beaaa3305c44f38056aa2f3c84047551588fa11fc6125513944a286aa88c275108e1e2aa87c6f70de6543600b948ca6af1ccc9ab550b9022255a956c37b255954268408df10d4d541ea2483b4aa0b303c21a8d431332379c4438a5914ae354c624839b1c2203540a2915d0ce22d72a81c63901aa42b2a80ca5b0c4218145ed54ff84a24deaa7ecdb1186d531e33694c6a9f70ddc49654f9909622daa7bc88106fa0dfc02254f590fe0ecaa49c73d0512524aa79c73d0f461eac3d88298a9e322ec5d154ef8e8a212c6ad54ed8e7a) (ReplayFast.packedGroup 6 0x2f72b19c38704cd419e57a86bf20cd58c65f28b8d17463b445ad4a458e06214452248b589120d8c45a562f8dfe193a8e1c37b2385419e57a906725d958b6abc82e70fea1fe42ca8860ac5707bc9ae55cd90022e7a894cdb92c31419e57a8da71b521ef43b88767092612241b185bf0d8a01f445ac8b511013f160109629149d3e6e6038b7318022e2c7c7c80125ad22d621184190641124e57a8f9b0ece5734abc88b51f1e124c7e0d06711013e3e00f8f911f8a07cc00c46998d321fcc2f788608c5718ac7e048b5ab9a3e6c3b3877115ea16fc45a8f911f1e1afc88048b58d3222d43f94f8fab9a3e6c3b38af50d56133c7c78f910d7e1b0c6d48fc10aca1ebc3de957908e258b4b15962f03de079c1fd816f225257e290ecbb51c9a2e2a894d12914de48746999606ac5f55e4248562baaf258aab16cea92c4e1242b15c48f110257641c1838528ee42a4b14d32f14a9589e4408fab06fe024a7c7d5cd1f361d9cabc8af511023e44aa6862b0d9619440f780cf1f1e01027c8c01d0b2e3e42aa6cda91f825532b12cb8f2c4736dc5ae55cdab9a1c2c57a56218d8a01f2b0dd61b2ba6226ab0fcbd70c062f92af8c37d06fe343aae6caf52be25732b0ec6031d89586e72696199cba2e22b0bcd570f5548765da8b8b08862f545da8b59171603941b4921cac2b0da48bb561397ae4cbc5f25611838a071c1da55cd95ea1afcae6560f87ca5702b06cbab022a2d22b05cc09178e2f947ca8c02ac133abc35455cd9f361dc43b38af50b7e36a488087af0f7a573497656079752554473b560584620252ae6c6c30b7e44042df86c500fa1aacae694892aaa12442388345067e0c8421a889f225229baae6c48d2b99580e5b994c9171558061f395c0ab9b5734aec8880abff17bc00c55fd97f2300439593bc9f1f0b9400b874d1f1d57ee2218e4d22d345a420755f9976e2e8c6018c0d218a2dd2afbcd33175d44a64bc8d41110e2ed45b98c0122522e827cdcaf50d7e3e6aafad3610d5157ce00c8017002a292c503880719de3ebaaf8c01d09863e42715ce2b033557661c18385012d25aeac0896aab9b52246f880151f21522604d81eb1be21aa29decbf91422303294ecbcf265e2fe250aca1518f6344452f888517aa296c5f14f9b95ea1c2c7cd50a197ae2f949978c0c9f3711ac57a8da7003a3e467c886a892d73534540889b12d53e460dd81eb03352bd67cd90a115ea3e443b39579253a13cc9d2948d291257bc04b93bca91b522445a87f52917108c44054898d4610946c1529da1423e443b3957915ea3e6c94e948903e657bca4584ed1499522ea4481f315ea42847c887672af24a747cd95dd2b9a17bca465489a53a428457a8f9b263231fc526529d9f221d9c57a90a1253a22d43fa84231b054a7657a848b090e42847c887672af21dc47cd8471099e4c6463f86a114aa025c0218041008a294c2c795dd134a33ac88087bd2676008485489fb0c06501c017836500ea035485991c3a5020ed27c8d29d29164e9457a91c31f2257bc8508f9b291213ac5265489a24a5224ae6529d9166470a7c8d48b15ea42847cd84cf069a12241a284832af200447c895cd10fe06642c7912508621584940863501ea01f422f88c10f7e55044ad51c3a9162bd48508f9b263231fc3508a07224a29347cd90a115ea31fc98c8095012e4e94351841b115a4d342b0943d05ce57648e18c7b14be4a728e1c8112385576645887f4a9172bd48508f9b08d655ac97d86a11f22573445a85ef291557563d98860ab9b1fdc21386a69f230d3460f809495eb2bd49d290a10ece55e47c88496a77b00545264f91a74a428457a87671f3622ccabc86a31f22066c03b93bb0fea22c424b4f919f220052648d5dd2baa13f257acc91274a125c7cd90a115ea4e9445991238d421a8c892943b2ad132467cd90a115ea4e941a68345067e55e4ae68c1f224621fc2c780950ac2324431a943b01ee1a8c45993bd0f7e099c45f95d8a77b18d407b80d5277a22b421a95ed981e322e5dc8b8f110e0da464553bd8926031c07b833f068a0d241ef95d90582100257ac46b2ad6573457a86a11f8a17bc97e807b27792bd62358af50d4d575603d93c2ab9b0d347ec93bcaa6b56bc8cec35d107620048ce50a19f3654d43b890a12baa57acae695ed0931575604e8345067e37c497d86a7012a106c0c884f12ba957be00a85e725f557b63b38ec2abd71bbcaf4cc7f2b861a82a5bcbb5180e3034a5b8b8aabcf302c5e48c051d4a2f9a718c37f1c61575e30195d6abcb3d4c5e955e386d252faaf0c6570c9e19ac8cc55df90be4ce2aeec5b5098613f2adbc6512b6e193aaedc88519e63182ad5d35d1af6195a7e9cb971fa62da2850d5cd2a6a1d9cad58493092e02746f890a1115a1a9c0dc90e703354286ae695ab092e3e6c24995350ece428427990e70129576607b80f508d25756190807ca143428436f95ab2a6a57543d687b90dd63a6e74d8bd8abaf20045f04e9b98162f245f38c050a22180c399883b1d355756ad588c0ab630de498683dea1435734ad595b1092d2a268508a88aba720045d955d19002302aad5c8b32b55573e21e8410ab9b026c6f8956a9c0f0da470355cb86d21ccca0555c9971a0da480b55c5813a1242ad5d5350ece3e6c44086a30d420344ae15535aa6a3e6ca8481992b86)) (q (ReplayFast.packedGroup 6 0x3c627c2c435099e15842a8855d09f21ebc3de84f7001e5ac4607888714c61d8452b8d1714b2354c5ec8b3f15822ee46028b7717ce41b45c790ef005e3b5c1ae847708ea037c11a84ab23ca07dc7c28642adb30f6c0aa83e2adaf19c497256d5835612aab69c5eb0a695b466729036ad9f200443656cd886a5b2e06a83b4ad93303cb63cc0b180a2ddcaa98ba4ad8b2a24b5a56c3819a0102aafd55f176a10f460656c1a0d62ee2b5dc1f12d755afe5dc8c112ba248fab5ed5e7181d5aee0f486a4a0db41b45ec56b981f618d2b2bc0fb28bd4b8e2ca92e2a85350a4b024c919f12577464896990ff20e0c784965703e21a92b5bc37907ca0ebab5acf5f0d75569637586592b495a3eaee84fd19221fcc3fc968d00f2006cb47809b10c15ace0dc8eaead631bacad256ad86fa0dfcb1396acad5f517c1ff56ad812a5a82ad2c6a32b4a1952b3cd5430de259e435155438b2a550ab02c7f52686581443056ab918227ce45d89f2ad53105420781d703095a7e49e969792ba337aad6c05507fa0b1292bd0a501d10c16439830510d534264768b6e99bf1054208832f05b5312e684854493e7337c38286a30316495c2da807d05f2106457a95ad2ca61fbc41c81e903c653e404d87710ece133c34188812c4e0d94a5d96970c2e13e429a860119d61c9c234867106420d444f98bb7181a2f945d18b5b110e11cc62549f393e62ed45f18ba116b210f4239899518f127ce4428a5914be295c5308a811aa6336450f8d171a9245fcb4f8ba717622eac5c889f316915a7eb4f843d1ee6227c40b86bb1ebe06bc0d58b8116f200c45a25697abba15842ae8726ab5b1c1404d95ac99bf2bd43b384192d2e1bbc66f96a6ad0700540c782e100f9337e61e86a30c2e1a0c44088b71d5e034442981a12d0642a400b93c1269a337c44289ef087a29647b9932d1502205c35d889ead4f1bbcb3556a5943e1134ab156a397262e745cf8ea5172d5a0eb4196a1a152005c9e0934d230a264c4f793dcad3f335c5484fd1887a3d4c7e84fd397562e5c2398fd2ad2f1bbc57a87670d421a8caee85610aba1c9c0da9696834b2c7c5508ba9172a5a240d2569d81ca00bab4dcbb516e630048e88ba0ad335774648968d002d5a5e7578880ad2b33c43ad88152d175214123568988e62e52b38c02f035e39dab22c35d16d951061b78ba0a39b4ce47e38af095eb5a2ca208af521a644942b0855d0de2473435155ed8236479257ad68b28822bd4b449645115a448c21a870f22ba0354b2a858f001e57b2b22caf52d125a2ca2084190a061404235967100f215842b286a10d4e59543e18eaf26c21b7c37686eb1dfe1c4c0b48c41981e310468b8be717b22e949588b5ca51b031c0204af5ad16510420c96450dda37c435396552c92140c9468af4ac931c3cb24528d8a06140403c807b0ac215943db8eaf03364d8400d88ad251a1c4c233816907fe2b62b49ca0f16b15a465e78aa717a55a3e0cd94290bde1a92b46c7f3068e1fe2b45c8c12d1358cc377963f0d421a8c2b0855d08d61c9c0f19122ad0f33bcb3f5685850a08c2b3fc0152cfd5a0e4299681acb60252b3fd34d2676005c503881126b559f65f28bd7171a34dc5ad567b849e08c2b3cc09910c2594ab3bc09910c10b8642982e10fe952ee1c294baaceb204474a5673a9f21d147c48705115e26943fa8343267159c63a28f891b4e140c235807b0ff2434ca1493c29dff567c77f566f91b63a52acfc28b07b60f8c1f5959eacdb215c14687aaacd722dcb3186a0acd3096c1d756678dd6193ab32c3b105820ed2715ce2b2a12591c31a56638bd237c2b30cbb9181e2e94442836f08e629644c1840cacbf110c20a565d8ca6031c687565b8e9a50a43fa56598de21a8ab29c18b032a594c03e565783d206541f18227012553461f183db29a20102b2ac6a12c8e1a9ab29d04b01255946a1d83b4ac9f282c4fd89f7149e294c2399406ac9b2f946018dbd178d4dbe2398ba29dcb3b949b7564b84862d82b24d509220e591e0f6943aa51b22043cb83e29dff005477f8e0f07c52b760b88add251a05b2acccbfd18163044acc88db1d9d312e6258c789f9b2e6c5cf8fcd1f5d59163508e2b08d5590e32c8d4eac7f449427f85bf0d4158e61218b8ca8831b246d3529d802a066a7dbcbb7174611ccafc4e2b8d42448c04d8df095eb01e471548b58f2e2202249d5f7113e3b3c779441995ea16fc24988b50986131494e94891f6e1dc420c5067aac63914b0c4fb795ea1afc24988b5253a522426284c320ce2bd42df84cf0a0a1efc3d9801f288258e4761963f1f6d590637685f0ac7f3b0c22f84992bfe56d4440563998d601f40c881c7216a3eda45acaf50b7e419c24996390ece1dc43dd91010d9622d4440963d87120e1c526563995ea58ce2df86bf0a05587676f8a6f14e23b04514875b17ee3ee45fa55b586f658ca20cc6c500fa220421284190d5256d4affc345067e0c82ad9cbd5180e2f8cb0e8c0ca88358e4ad950b589060e0485a529d898a130c3fc9579183e109c35481f32bfd285650a929d179e37fc5e9529d942a510494e932f1bfe301a833c49320ce2bd426284c30e1656ca9decbf9180e1cb49de563bab022854a20875b253958e62448703003156cead986a8ac6f0b9c3fc548983e65222b1ac88107120e1c687504fa09e) (q (ReplayFast.packedGroup 6 0x39c41df84a2ad270b847da943d05ce1d9c3fa87712d260c841a08362ad273ed417096919926360ab39cbfd18165be460855479806551c5fa559384565b627dad7172d260b84b3984192b2640c48698fb5115a0b8420c869b2a125c5cb3996932b2640c435381910f82434c7da845f00fa13d421084350aca158442c87c3070e133c00d81070dbe1bb437580171dfe0a14a8f834f0586556c10496909f6b0e1c2678c111f6a566c21a842b05d21bb400b4fb594de3b047da5593870e564cb89569388325a9ab48d51f2a4e05a4b488bd517425a4c5f15691910e296468396911afa2d5c5538b52ae33301c60696f917f15876b0e959aae2f0b843b393212ce55c560c8846eae271a8435185b5032201f2b88cb8f18163cc4608567385c257a481892fb0dde2932a84c2e1083254247c480112ce60e1c17780172e1f065c219570d85c250f4b85c45f11595c2697d8a4cace75424b3982e10e8a5c1e52696ed87122202b39cf89083259cc42585511e4614caab7c38914995426b7682e1083254240cb81992ade5624526566b8bd617bc3d5559385c610ac22f88c0aadf133cb3586ff0e0655bcac98749002e215c8e65705870e5c0e3a495830526005aac9ca4f2b26281ab76c2e108321d9ca8481992d4e5bb2b7fc2e304615bb64409639870e5512b08cc0516ee2f245f38ba513da2d72712d60b1c4a59f272bc8011cae3d4aaf5c2bb069d564e5538a4aaadb58e45ba5545812a025c04995dea22b445447e4f31889a3d4a476c8ed16e124ee17784328d370b8420c837b0d3624ec2df862f0d964a0479891c29f8b29c4acd493b85c21a6c49d837b0cde457445e80f71f8a54bc5264fc58d3624ec337915d01ee03fc20c88bd05c25bac2678fc5224a5984526898b251256727e2c37b09ea4a0403e940d149924ee34d893b0ac20b843168fc50e1e58fa7e2c7711b4f13ec8e1493b88320b8434d898b127618d4b7580f71b4e44943e4963f21a61bbc3768a4d06f61d2412882892b05369e31a96eb01fe0dec26784f5250201f421582e705c657a43779544927718d4b7580f701fe0dec3e084f5250201f421582e705c657ac526469b85c20dec20c84cf12761aac2df862b1b4e36a494087710aa21ee4215849d076a0ebcb0881990d36216c081815505c619547e25081876a05941d7493b85c2106449d96ed0a02564c840956d0f7e1eccb7f570190763082b7fd2fb13160dec45e96f7149a4a2442c96412a1a0ba421596fd886a5bcab7dca812b355be67d988db1c39571e5278095012e024cb43556d85c2106449d96ed13164bec26795c72ada2932b7bc1970de21a92b7ac0d5005d39167228f52ade73044b78cc0516ee302cae896ef907651f2ac1d583002d5bb617096eb86f65ab2b74d289012e59e63f9968d10c15956b518ba092770dec2da846b25021dc4215849d2386066442d82e705c6570a170c2e1117e24eab09d6550c6924ee170893b1f8258cc337915d2c261eccb3c56e5852e0f6ab09c2e1127619bc8ae8fc12c66584cb3cd1252ca9584eb098fc105c21efcb3c96e4adcf4a3494b56e597fa2ee46088c051a072ddc6818b8eacf30b8449d866f22ba03dc7e0963309ea584cb7096792a863eac04a950c92770b847e085010f66140c03c846b1b4e584c20c84cf2dca224449d83dd26c21a9ab72cbfd177230446028ba50e5620441b7966120da454a7e0c2e1117e3f02b71cbb9180a2ddc53b8ba49f830b843dd87ad2c263f04b6e56e1acaa54246f896df813650ea7e0d6130ece3f02b6ed6b118215b6e5cf8bff14ee2dc271fd68d25c638fab58cbb9180a2ddc8e88ba4ad5b1d9c44048cd98062dd46048be517ae23345d156ab84462202b4cc8db0eb536464088d90ad1f0de41f495c11102089456c5613917a0b82681c8111a052bd61da83af07ea040a49dc6a721a63aba170c93b0d862bd4170893b0f5e584ab24cdb51495584e35f8da885c30b8446056079d06581ab04c2771de1569644f843d1b722deaaa6c43d089a2deaa82cf852c150b8649d8af50ee21d9c20c84cf0d7e1bbc6d4954d0aa215743de82e10d7e2f545f18c0d176a1aac9c2d3851a6527ce095935c85c316fc362807d099e27cc35586bf2c261b1437782e11b623e1644f889b10023bca170c6ab05c229141b1832105ca48347c2888714ae3124a828fb7034a4cbc7e95505916e53443f794bb2c113e167548c912c4e0052648c0932d4127ce21a86ab08d227cc7548dd12aa927ce5228ea92d5a220249dcaf5192227ccb5588ad1f0a225c3b395050f6210d426795dd09fa168460786830efe598449d49f99ff22d8249dcbb917b22ddc5e48be720da0d74442932f2ce2297c53186bd1a621d844fc89ff1ff22b1c2558947127611dc23a9005009207fa648c9f3181e27cc6488af52d5622b47c28435099e5a3c27d9649001e1a846f885e52b4a5ac2b47d5dd2bce598637586a099235a3c57a89f32d5622b47c28767083222b421a8c912a0b13ec0079504a99f533c440550597722e3c1b495051f822e92648cf892bba3244b4c87f90de20b4435281732cc15a3e57a89f32d5622b47c28767099e5a3c27d8c0f115a4b8c29a95a5001e10d4b58cbb9180a2f245f38b8f0a220da44438d43215a297c52b899901aa336450f8d17220e15242a2867116ba052c0a384ab10ce) (ReplayFast.packedGroup 6 0x59e414d82f706c60c8421a8469198a5b8a2b0c2e10d861582833c88514b2260c5dc96c1082115862a88fc10982130c4ad8e2b05c21aac2b093d3099e3e6e850960717aa2ed49c28be28d372da45ef8be1172e09dcaac462bac0e42822b0c5511f82130c71586a9003a0b840dd819b013613b426087672cf25af40dd93610e2e19522a8c62b117a154436182e08aa318ac3b3895b1c560b842df8419099e419c2b085510aba13b43de962f0d363e6c52292310d561b1403e96370d3a0d7c8ea83892c513e6e3558f9aa0cf18ac3b8876712b638ac17085bf0d56133caee84fd0f8e007426086a9037601f4b1b87152d224a041bd95389c4b58145f047158e2e58ba315c7710ece256c71582e10b7e1064267862b0f761ee488095dd003a130476186a90376065c03e96370e3a1b0c38a48cda0da584238ac1bb00fa4de4a8f87148e3b4a041bd8af48e2b216400f829d003a1aac08387150be2006416f834f062e10ac1b2906711991c5602b86ab0e2a1c740b48e2520cf419c22696f28c570b84361895b1c560b842df86ab0832133cb39807d0322071c559842d070e0e2435495c30b2e1654176862b1a1e58a60499628ace7106417087672ce613b420e869b0f7a256c71586ab099e553c7cdcf9b214158a685480172c5251da7cdd6871f355a46ad990a12d0f36c4894567385c2256caee87672c6e5bac3558c11225229bcab8cd412ae158765b3827717295816603932f17a557ce12d83b2a5af470c1bd830f25ad57ae3958d88a6df4dbc5db55d5abe642a220ed63705ce1a742ca835f23aa107421755b5808a010432a55a98d520d7c8ea83892b854d663d687b30a09415e18887f892f730145bb8c0b174a2ee4ad7897b2c112d965d38b65178258245c94fcd868e3f32715c70b05c129f646d88c892b71afc170435f870e0b8c21942e185c2007426184c512b60d7c350495b915a1a9c8698881083e29f21afd057117a0d7c17084c3098a0efc82b8e2b25fe130c267895b2b521ecc9ac55a98132565c353495b9c5613b437586df12b538ae279866f1c55568e2f7885ea5ff1bb4378801886bf0b8426190d30dda006426283bf0832415c45e86a703220d7c45e86eb0dbe131426795a311020dec97f5547aa8e3ebc5c455a389da256e3d68e9a86bf131426084cf09e613ac277807d2b461ed41af885912b610d4b3955a385be1f14440841f2b6a0c84ab7c341067a1eaaaa3cfaf20662dc282bc2e10986415c350553394fa594282bc2e10986007482b96870d4e434cad45509886a566aa60cb9513622d329accbb9182210f4b395057a0ae0b8426284c30d4e4d644565415915a13bca0a50578dde415aa14c11516414d6620f8880a5c710d4190505785c2130c26283bf20ad4b5e940842aa0af568cb758c0f171e3044ae892d09f9b0d0c3d54eb38c0636f24adc2df2bd60c821dfd0d325c65a3400c42e1877e0b8434d8419099e3acc9ac84351f9a31fc35086a32bd25c4c64985731be21084a97845f0636027496b963f08d656042b087bf0c6a503482b822b2db258744ad52d78ece1eeca064fcd877e22fc17093591d6640c43538421083e064486992fb086a0efc34d841925ae54bca148703002e5ab4440822b1f9a3e4c2814fcd9dbe560421a84cf298215843df84f50c6a01f482b83172db20d3c4ad88392b3629bc7608a1d0eb6551c7e68e1316d953067c984fea8530b841df93591d6640c4353841f0d3610d496b952f099e5ab4b39540d9d8654ca96bd03125f6133c5258a3714a24b5cacd880111b63ec29acceb3077e0b8434d8419115a4d64af49713070e50329acc4cf20624bec86994290e0653041c39359002d53065258a3714a2200496b8fb118f6530296bca4b10021eb43dd8a0b25ae27eaa14d42920625c22a14c38708563ed611788809d670b8420c8fb51d6631fc35086a3287a324c0cb831b285222dc3f58880a85316541708a4d0e9a5c0ca144eb39f6a0efc45e841905c25a9cb84950908320b84b5383bf0bce3acc89287b3083a2202a84c41905c25a9c1df87670f5a4b8c20e8d829f6b0efc17084191e563ed463f86a1287a025404b82e71afe22f443095d50f5a44927dac3bf117a10641708f2b2e121a7cab7842c877f3ed4a8482e108320efcb4996a72df2581475992fb0d4e025404b84210fee22bc4305605899e5a442da94172d4e5814ad595c6adf35424b49841905c23ed41df96a7099e5be475988ad25f6571ab7cd5091f6a0efc97196f92cf222bc3f956f99f6a5424b49841905c20efcb5384cf0d3e22b421683892b8d5a9e944869f12753ace43f869f1d653cae1c38f2aac0b5a4434f893b25c6107421982e705da01f40e18a4d2c0a57ba20ec389083a385e04a8e16ad273ed43b392e3077e542417084190dde59e434f893b2e0d5a4635384210ff15a1e37788c092770e1c49d560583e2034aad5c7050712066494795ee877f3ed4a8482e10832133c63f86a10d4650f4b868595032e0b9c1df95ab08560e1c52780952d0d56ae173819718fe324c18d95ab2c0a1d3452655ab832e48c4b4390a8877f1a6c7da970d05c250f417386a3032e1a842ca8c7f2a1210643b387710fea20e4b4987bd2d2210ac190838707024ebc1a8835f2b56293c5058a511492294c0108887089a144452f8a5714c6287c68b87610f1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50f2ba9c2e11c4d34b60cc83892c0e34b4219870105da00526b5c74d070e35aaba8c3892c0d5d3e047826b07b55d36365943cad0f1d2c2cb9686aad31b2cb4880ff2ad15be61bd92812df15d2e1bb91e4ae93029405384a8a157005485557478b961e22ba2c00f11595be6216842b03225be2ba0c1d309512afe3a58abea1432f5c27090a12e7f16cc3ad56f985ce01f2af3c6c10b892a0e531876114b22a042288a83113d54a601e803b0f194c7e2c785c486af0d5c98f48d988aa2362713c66d2a51140e2678e270a0533261878cc8a8a71ae4921889ea0cf138440d875a811b3534540808c9a53090c4644c3f910e320c52c46cf826a148402246cd9d2a558a25cc07b28a51076a1995372d6d037660788c12dd6037439f8821083a1dec5dc82332e86509c5c740dd981e301446096eb181620ec39980dd0f7a30fc12f84b90d9a1ff409186cf2bce5d04b3046cd981e5be43bd8435001e1b34af38d292cc21bac03692309eb303dc31c4d2997722e941b795e70dd6419c35144b981ba1ef460784b92bcd30fe06e87bd17920a8c6028c0b0e66303c5818ac1167e2e3c44495e714b2297c52b8a631aa6260c50f8c490ec238d4630850b0a1e12e45dc8ddf27fe0da421b820d215a4b1c05d8dfb1292309413f847f2e7d12e6460841d02461b3c0c88d2881bb3014605883b181e2ddc1ae80dd0972301441d8b7706ba3d645dc87c70a761ccc6078b03167e2304b7c8435001e16844428a5f14c6290c50f87612002544471a8ff90b9617e423b8c3e9eb3303c20e84b98ffa3d6206ecb7706ba303c3e3853b180a302c399883b16062b0459f88c1171e222452f8a631486287c3b0900110da38d463085ad0b961ff4402841d2df22ee421a93ff06d243bc89c84b9215a11dc2fc80dd17b15d0eba1826118d642faba1c31b10421cfc12c800f0b1e4f0aba0c88d0ae657beaf78a58ae7f0dbc7038e1103aa02f4616506782e6419ab9ecc0b2ba220eca3e573b9a86289ab9cc6b90d6e3752b9bc73f0b2e5a9c98c97358d5206ec77a547d887a51f2b99c12700815b9e1bc877b07661d043a196e6ae6303e41db572f8e6a1e22b96c6570aae1942641cd5315023a5465d87fd190539a62888e691ce15a4e443969314b15cae39f8ea8ad2303fcb48571d83ba5c72b94c10b288d5c9e2218369081d5c9622690acae4723f4b90c73723dd5c7e2d996c4865309d4194571d83a60542b8dc1df20315c5e35f96d6ae1b48c475456eb8ede140ab64cd4b16913ffe3ee87db097a1ccc2bf8b2f1ffd57be51287d8a6b31b2c3514eb79d6e2e82991d5ef18fd30ee9ac8c3aa4e32f1c2888be4883b0b8446092710e7e1decb53841d18d642fc230807d0b1e4becb74441d8e7e0c6cb16841d217d49c646082e126461d043a18a4d24e21ef43618c7f0dbe1baca558e9aa4e34c8c3a18741149a066443f88c10d86262c4568c7f08be1bb437896c92dd649c2991cc0f11820b843bd82332dc62e3cb86825d18d63b0c456932317495c3676196c8ae0f12142418016ae073fe45b856f98d8622b2938c43324e25342b75c4832a190d3e1c38433069e065c00b43a187120e82b71c98b04c231aab53c597099a1fcc2f69678ad272a0479849c993922592b48c6cb0c713f061bd81991f8231fab43c521099958a63a187410832025c5058a4b008a024c04a8a490cae58a2b39d3150fb158ee35186a10322162c03e56299d4a51dab10ce3518114c563559314ac0f066463f91d52b8530c66188096ac0b1dec2b0ca7b0ac2098a854c015215157563018e62a4670e049194f43aaf23d0aae1c6c12c414dd69ba8262ab6701b432b407380324d7403955298d7e18c29dec261238548c674e9230a70b330480253598b22025a976c591003148c620c86569f831aa42db92811f371274218834505e538ae46589609b5310644404a15863611ba4feca3714a6282c527952913f5256e354819905c60b7c022852b1a3d18ae38b864e8ac30c6c21744198e821d0c02042e18a06106417085bf0d7e4d6220cc5031c560b842df86ab0832133c4ad94f90ac21b2431585052a9e2852315c95b1c561064281856105c222ac3648c6b29f222dcb31885527561dc43d787b11b520d8c00f8d1f13f9158620c85031c56256ca7c88b72cc621543cc93ab05c21aac2b08f9b27a61afc267862b27793e6e2df84cf1cb61aa40cb95d52699347e00c81970d51256e97682e08ac30b8435f85030f5e1d9c71582e10b7e1aac20c84cf2bba13f400e84c10d5206ec2b093610336347c7cd456180fa1aa47619637032e154485095b3110a29646838a812252226c96b80d50c523c9a2a8c64f0cca3aaa281c2e10d86158445e923112b60b842df85510a06007497e846b1c561aac26786a90d8a3f02918c95b05c216fc2a892fd08d61aac26786c500fa58dcacc456192b6154417085bf22c21aac26785610e2a48c485096072bf948c617085bf12b615448b085610e2a1b1403e846b25fa1aac26796371dbe58ea2b0c2e10b7e256c2a885031c561b1423586a9003a4bf435584cf0ac23f060cd809b2cf256624b5c44d1715158617085bf12b6154497e846b0d8a01f4b1b8edf0d56133c607896b1a35154617086c30ac222f417085bf1c561dc42a88fc1098615843dd801f003a1d9c35481bb26c2066c03e809b0132) (ReplayFast.packedGroup 6 0x156c7c084931072221452c8a5f14ae35345128a1f18fa300c5fd8c09160255946308ca5064e42844db83b924be085413f894f139531f628f964089271f042fe851f2b023b7c2498c0317f63024442883b14b2297c5128a1f136e38d42b98c7cac83560476f849389261a842b9888514b22a04af1889d087a2ec2af1ca81144a22747dc8ef289271aac6d884929f0314947c04b01976e2f5c5f28ba30c060dbc496455b8a3e20bc170809b0f821afc692866d0aaf50ec319451f81ba1654428809b16025f5457486a902e622dc2388837063a0c7c3fe97d3013a1f043e185fd148a155c2ad85250a3e1244b2096b718062e1caf18bb0afab170c3505641813a026c24895d908e21654394874d187a1aa402286ab2b861b1438f9361287602cc18f831d02d20ed44428a5914be341c5408a1f2f1a54a4beb97d896035f4c2ca80dd10a2027404d87c10fe61fdc43f874d0e9627d41788311116e30f4354809700ee11c4355871b26c250ec05996410e2e1c7cb9683b50ab605a44428a591a9a341c540978d2fb22c049b297592bee2b6cbea57d997ae2f946e58b8cafaf29645408d4d16024d94afb97d5962e2dec5d4938f2f695f4e06e86bf18795f1ebe38c00afa3122cba88092af7b2ec45ce843d2f795f3e2c3807caca31da4b2886a2a7cf0de49f357cd8d4618e40f5943aad235a4435157cb8e7e55e4be4c7f513ea1dea403cd4d15022894403579b8b2a5e6abe3d609174142ee21e8a81130648fc20787fd21755f1624690a8a4a32f4c5f08885176649445cf57c386ea5e2231fca571892297c50f8a5904ee0dbc31f576d965e5db458d57958b5e0c1c0d886bb0c325e52930c11d18c93ece00b8019140d201e7678fb31c3a201c464802b0b5e10d40d883070856375416889c30fb649843ef57c18f1a0ef4496529d97622eac5d395511b79238694e801911c15efe7798b9f2f7b0dbc20857b7a47e2ebabcfc6ff03de07acad986a88c3f187c3af55b3ae5a56cabcec4891ad6025295fc01500324afab48d43b0c7155f61739568877f1d2c2cb83be9d7f066475f83a0aad31fd443f8432a63f01dcb4852bfaeae29428f8c7052739322e0948040988310d444f934c8d7b22cc8f886a8864f287c5218843011e0c9c436457f90263754038839d204e1d64312433185ce5ebc62d8a4c857f037c19840dd81ba2ff4602872b181e2c0c59f88c10f8214ec3e182a3057e302c3ff883b191615fc5c7888912ae2a9ca8b91cf14be295c11e85a91486287c624886d1c6a0d5425792be8aff302c5fe8c0f0afe389c2678aa68aff3014605883b0d862ff43958c0f0d0631045dc857f0d7a59822bfcbd917fa302c3ff8c050e56303c5818ac117ce41b4abe888509c2136452c8a5f14ae2c2451289cd143e345c7dd821106ee330c7f0857e988312545fe8c0b0ffe11741bd895704663102645cc0b10761ffc3958b03167e14ec1708e2717b2322c5c7888912ae2a9ca8b91cf14be295c11e84e109b2290c50f8c4910da38d41aa92bf8b9617e44e88947135e23e413f8def0a31322e605883b0d865d142ff85c50d7b15ccb9d89b6857f03745fe8c050e56303c5818b3f11821f0435e87fd104e068415f8b8f111229646a685031c4e2f64bda836d257d0afe46080dd0f82303c35e8829104e1ff43618bfd180a1cac3e1979f2ad2222c4ab8a590466353415f85032f391af636182e11c4e4c7c5ec9745171e1af45ae97b701ca27fe5dc843719151af660286c305c24c7cba28b8f1112298c3b08a57189229646a98d4d1c4e2f645fe8b0315822cfc44b868302865edc5dc8369086e377c82294051916037cbda83311026318c034893513fe1af49978be725a62e946f38e112f77073c0ff57b98bfe15a2bdbc6c305c24c7ca0c57b58e5632d4198875aaf6711ec73257b196ae2f4cb0a8bb2af5f0b9c1d057ad8686089c15057ab8332025abd4c28705895e9e18d831705895e963958956af4703ec8ae57a1904e22b2bcfcf7f2f3d3106a9c801b0332472215fc4652d6e310436f9319057e0dfc1be89c4857f4c6403c974508ca0ebc1da82bf01e606dc4e286a50e9a1fa4118579f8d86209c170979f11593dfe33d83f101f2081c7bf579f8d86003c454931f8bfe4c7abcec6610dd63c9436186a32cc25a1c2c7800f2e8a20a4413885b031e0ed412895b4af3729fcba6579998a22e92bcbcdd518c6240c47386e7009e5c72bcaca81113a2b144e6844f11e208444a0824687270e4c3af579380d227fc35e579185de08c2bc7c74d046106f60de81bf07613c9679295f0af1b2d246998b5aaf1754e4a9283b4af133754a7dd02729f63172bc3c26b2a2d5bfe1c396fead53001c1ba820f2d515e161c38430af070d14216578186d224b2bbfc0d5137d5df63018b948c3b35346a9861d13995dee00d8102aef33814b76577792ba472abbad1cb1bd55d76473975caee70e4c0175771886e128a598c38316615dbe35f9661224a1afc8cf576d8152028c59185110a955dae1f88b58aed317642e793a2a30f461c43b82a8aecf116412d837b075d5d96b1d8a4aaec7025c2cd57618d964d64350858f10b618e2a40c01f0e965202bafc24f05ca0c82baec04b0a995d6e3a5859714fd5d666998bb0aeaf34cc4fb56078b1e4a229c1c3892c0e4e0c00a539b86f64e6c03e5755ab86)) (q (ReplayFast.packedGroup 6 0x48042f48eb4abdb4f5475a930b0cad01ce24987bd187e03740398c03181220ec3998bc7176e22dc2388ea5110a2f9452c8a5f1306287c3c485070cae58bc38b86650d4605cc06691991c0e58a49cecea917194a764428a5914be287c641956285ef1afcb48407389261ef406e88b7253a4e7417b8072a5c729bc91f42f783d6026406e84932dd611c43de8c3f11025e7c35194990d56570ca52825d06fa1dec17b831925c55766129823080e7124c3de80dd253a4e74b758471187e2204039848d068a0cfcad985372932529412f837d06fe1deca96c095099a162c41a80771d5e54b435155b3ab661b1438b8eaf2c5e01b435455b38d421a8c03695b301a258bcadbc665027101ce6ab847109224d749e080731a2a52929cec49308e230fc3a0962926163ad432b9499294a56dc0f5939d0d521b042cd55b78e8221fc23880dd002a1234b2a836f2b6e573e2cd86c12a6e5942adbd7e90d5229a40b98cdb2b9d4a7606e849308e21ef461f809b013a124494e809b013a124423888811d5257641eb8fd7294a526294ec09d0136037424987bd187e5bac3a187692c520bdc94e9499294a5adcb079537151650ec0e186a300fa54b635592e2a94b350ca96843d130a29bc44f905f2acd52665d88ba717563a945d9529d813a5264adb806d294947be35f97cca14324d40ff4c3f8926428406e873f253a1f1cbfb8853187e4d34afb96eb0ef627d462d88392bf257b45f24c3f81ba4284429883909261cfc94e87c72fee5fb4b7595f923de30faafbcef50fc61b14bf851ef8e7e2204bfa836505f2209481c830f0446098462d80932976065444386a314b21aacbec888714be290c52c8a8122a2226c40b889f2eb210f48f74c3fa78230fcafb90b2aff711c47fc55f7802a006475496a0a1430374249873f253a5fdc85088b72bee3edab27d5c30d45428606e84930e7e4a74b7588b708e25f2c85087fd0d8a5fec98c88810d460d940688fab06f2593abfdc8892ff329645318a810ec248fc5b18b7b089a3fe2bfbc8510b2a5fcea0295c30d415fbe38b8d4e9f1721447c5529d89261ef4bf6873f2dd6037434196952b864c64aa185352fde4a746018bc717ae2f9444285110c06297c52b94471486312468b964d03ba5fcc429934d2feb570c9da86a0afe72edc59d8aff116e57dc23897cb17461ff47ed827d263a3ac2bf8c18b0d494a7606e84930e7e5bacb4a87bd2b864c64bf695430a6a5fbc35086a30b1e4ed403e81a1031e4a7442987e3268622c49ae96a126360f8294ec7bd116e221452f8cd92eda298c3b08a571a2e290c52c8a811a0e11c4be587fd247e2a6456d8bb1174e2ea45d5955127824a7415495d50646077498e939118c95fbeae193192cc2195cb1793b51102033c0208665070604e2bf6d6eb22725aec3e357eb8e665e029eac5ed27a93ad60668eb50d5216dc35157e990fe1da435486a128761aac44f8435076a586abedc6ab1f094b8e12e888514b22a04b20889f0eca4b8aa82ca5914be2a0450f9504a3df33744428a571892297c50f8a591a0e2b6c5b18ba91722449ca05924323de23c2afcc73f2d0e5cb4440935d03d204cc02086a904461f8c3bd55ed83962dd45db8c0316762af444083652976221c5d195f914be295c13b8d3b08fa287c624878f078e1cdcaf657d99756320c5c057c9ae6a209481c9761861e316ab9ac59726325cd4a4056bbaec25a5612e9038ad0715cc7dc56738a4a58bab20c89b0ffa1dec12f961aab931cfcbe4554facb65a0c04a4fb98e663ee2a02c59514fd428677a97ca9ccb59cc44d4d6f8b2a2ba22adc5151911124e4428d6f18062fec39580dd0ab62f5c5db84930f861f0452c8a5f14ae298c6a68d071aa6287c6248d170ec2140caa78be52142180c661860318061cac5db8b3b15fe2af415186831cca20e445887890f16141c28a826b277e2e8ca02885d27fe51ac5c6540590a62afca02934ca77f0dbc9df5405a93e52ec5ad83db07ca5722732c72b16762bfc55e88b708e257dc5d1836f1cca491400584d9265e5a54a029792abef532c246934caa9f295c6248a5f143e300c330962f0ca2141c0858789107222dc238979f269a123447d8ba29adf553c6b79640aa9f2fd45d888111d0935be06e855b09261f043e197db11622214429883905461a0c52c8a5f14ae35345408a1f1a2e553c6b796bb155a2cac5d78bdd179e57dc8998603158a1adc355806926322824bec81cb2976480408597e7a0925f9611c86e6ad77214c41c872b011e140c3c4826b0a0e2afcbec94bb07b64804a5082c100821d3411887ef05ca570cb5d554f94be287c52c8a812a9e1984b43972d2c5e5f6409b85071ace5f82bf1cc4f062211b26b7d7e11ade2962bf0caad16562ebc9ee8b9a9adf2a046a68d6eafb7037424987c305465f6c44257df83ce07bc0b757db916e296454097db155a2cac5d795f727ba1aac5cd931929961234bec57db950235343418d6f9ade5f7454097d3186e5f6abeec811247d5f6e3958a811a9a2c5c9b28003113a5e549ad57d9a7825d4c91f57d78d461c9c9b0820723315f4e44d889f087a4d92ba9c015002e2044503512390ba22da2adc7c10d7e3494336855a98fb1afc35087e32ea5156e2ad81e30e4e1574713455b8d7e147e891969089271f0c15187c10d06171c28f8edf2b02) (ReplayFast.packedGroup 6 0x2d92061c36f0e56180c485887d22a6287c27084d90f121e2c796851704fa32240bb8c2480e701cc06180dd176a301cae783d70f7a2f1453b8c07181a2004600883b0e662ed491f8a7114521f642b98c6bacc22514bf74a77981a2004600883b0e662f8c6c5851114362a0451287d90fb615cc53b86bf0d4129de6068bd50c063d4c2029356928b1a849e886a88a0710f46108f1511410f5e03980dd2b9e557a06ec0c32dd601cc5da8c0101ba1cfc1eb88211f161decba18b8b086e31ac5b98a7b14ee316c3fa8ba110a6251485443d781865bac03980dd0a06214442990a907ae4c6435186a1032a062c2c78a4f00fa095c81c43d781ba01cc06196eb181a140c4288853215231f45ea8839176a10f439f8c01166e2bec55c86ab113e29bc5388a6912da28745218a7923de2f8c30183d72d362dcc754947d224e2e2c40b8369208a0e6c49688f101be1cd446551ef80e6303406180dd0e2a1c5c6a7813703d25a6c35487bd00d931f639f96bb2f925a6c4a2d4bb1101140e0398c0d01861cfc5da80dd0a064c6461e86a30d4223ec0b9858f174238ac3fe91ee8a07030cb7583d700e63034061873f01ba5a6cbfb88fa87af5a54ae140c38f860a8c0398bb501ba1a0c4a295cf00e60f5c3e58c0117f21cac3e087c3176a3034408923f087a29bc53497e91d82336c001875b018631f406e885310a242a42478c0117f21cac7608503143a20e45da97f500ee54449c483e506f25d3a9c4cbd518022fe43958b8b06d2220475b968729750afe07382be87af03740398bb50d061f0c15183d7128b22ec4a24a3d944628f24a2cbf9180e1ffc600883b0e562cdc57d8ab9181a48fc21e92f314de29c4b8c8e572fd20d6c7608a4314520b5c001886b1f7216a425885c924be272c4a2806911ae0034123847702ea0db4a5f51efaca6553c854504792ba45d21ebd5cf07ad3e0647d9441125d0f5e0398bf9181a20445da80dd07ae30f4351817311f62e84715c36f087a48fc23994bc91f7532cbe288b687af01cc5fc8c0d10222ed4355889b2bfa29bc5348cdb07ae30345fc8c011d82000c5da87cb0e5610f4bf488fb1d52030e57d8ab917420dbc2398411081e24bc10791750966030c71548fb871a30345fc8c011d82000c4bc84cf176a1cac3e182a30f822bec55c80dd0e9a1d2c45b8a4f08e247bc05995c317aa0be426c88fb1d6e0dd49c448fb949e03747c0972d2a5a528c08588fb17410f5e6068bf918022044355889b14de3b040018a6919b6133c39587c101ba2e2c1b4823d1c4e2f5426c8eb71f02586c85483232fb20f5a75bd04717c50f5e06e8f232e5a2204238810b07ae3adabf4c35510864bcabecc7cb15f62ae43a6874b116e293c23880b32e4e232c4b09174af8720b412b877aaf7f09843bd57bd98422d8abd8d43b0d515e7e6ef8b88af1317a42cd573f97fe2e7cb048b70ae07048c456877b0636119ab6dcbe118f22d5ab28c25f2c1d59064ae893cac5f2c245d74e1988e63862ae2c09b2b8958a624688b6ac375e7c79155f9813600742c8819b0d5157d618d81b900f957b68598ddf278131ae410873f2d2a1dec635825f217e119c0dc86a280e701ccae7c8bb01b9424e84990b0aa5b5cb4a96813326b9258e25184a5064a07344b1552dad0e0104b96551190fe1facafa9200a69f16bcb9f4fd1970a1cac5c34c3f88e64612366c4d92f850bde12d96b680e730fc03987c70a760bdc55e8aff1676300c5db8b75181220ec399835d110e297c5318a43143e1d84800886d1c6a54442d688050b9617e44e889d311f2318c23b81a8892740045b842f7892601cc61f82f71fa21b3282fc3e702753f4682f952d1a860de475488850e8229645408f852fd21aac2f496511d5f54dc2cd46cd85ee124c0398c3f2dd61b346a1888914b22a044c1961b247e1aac3fe86a10d4617a40b9934f26863abc91f8ee51fa25732757d5cf11021dec1c18eaf00ee098aae7c87f0e821d0ca68552d910a29645409575294b3bccb6d42f781ba30fc039905f116e11c417b888514b22a044c18f850d561a84351857302e65ef4bdf87331002578a17bc0dd092630fc03982f7116e11c4a6583791d52221452c8a6315021d847c286ab2ca210d444e88012e05417e5d88b63176620ec6c0c88506ba4dfa17bc6cd116e11c421e888914b22a0417b8f5317111b365d88b6317663e3c5bd42f786d22a044c1961b20be3602039c0dd09265bac61f80731a860bdc41c87bd0d9a2af457f8b3b18062edc5e38c0917ae3a94399888517ca296452f8a57144a290c50f90e11c6a141c285865727a61c542b986a31f721f849b0880505ae0684bc4529d8bd22172366c4932dd630fc0398d430f7a1b3444094a529324a7412f837d06fe1decad9885d0a6e0d1c1a0952cab6717b42f484cd012d529606e8c3f00e6350c366888109265bac17b87bd2b663aa4969888514b22a0451296410d561a842b994a5087a3d4cbd88b88a94b2ec45d9925190023ee26a1c09b01322172366cc3f09261ef406e80732c5257b4a4c874110fe1ca4b7582f71a86494436694a50bd2573aa52cdb12fd11b364428a5914be2a0450f88010d99350e2498c3f0f7a58a43b4887f00e6350cb0783e5018e50ec1ee86a90bd24d3a6a1c0dd092630fc3de80732c5257b4a4c887f1a86529453784712fd2))) (q (q (ReplayFast.packedGroup 6 0x318c6ea8c2504f23172b96c0a5014e12aab8cc82120e909e642182790f155bae42192c70f155b9e4208c24ad631cac9294847908e09f4aac561b816e337aaf9c73f10421dd4aafd5f30eed4d8e21b8e32871722fc1c54f7788323aa26d4c8a91eee003a681ced1173d29de2dc88328d9f199c32886cf0c9d037606e8b8e87170084aaf8663117a22541c583e907e65b721c5d55f1a06008433188950ca20e2c1e681351b510e2eaaf86630ca2340c0108895117a4de49b1873f14ee2204067838b04461de43bb854f104a570cbeb5363a6c60fdcb6e536398223b945ec8b8f17722d74ae89362abeb097cb5b526784b2499aa24c25f27de1de4276944899ef039467b555faabe0084b0d95f507d20de405788952423484483755f5917a57d45dc56778bf221caafac0211a06586c45e96772bea5b72b53c515172d57d6afa96878cf2249ab3bd06d180a58965d28c0b2d7e0dbcafe561b917a586c5dc507781ca3b244b68d3720ee0e7ab0dc43d117a0084681961b17ce58945c7873f015e589e1b48bd91b3a2d72057c67d015d58965c7906d2c4a3012b0dc8bd1a06586c5dc962717cd58ce3bb82331c65589e5c78bd9087a1cfc77280211b3a573eb5895cf16b9586e45e96dd17ce0084ae7961aac4b5afc60597eb14d1586eb0d8c04a1d31dd43bb95dd21d1586e7728bb9087a2f645d2860316ba388c4bb8d53228236dc5c455f58e7e57d26cec0e523c2367489855fd8e6647f2afcc259195557d612f91c719562094b9a55f3abba52feb4689f50ff1528e1fa9104a0ef08cc83b525bab8a22da681d55f117a54445fe952d2946198c328810b004222f46818811174a48fc1b7925b14dd528ea5f94a32a2322f45dc54a3aa5a544445e94a2ab9f19f474353578e364d5c2b85511aa2254b645e8c049c470dbc71155118cf20084a8888bd1a0722541f683e91a055446a8888bd17cd5446395867927c6008445e95111a0a5b72a88c6031dca53264978a6f2fb94f8e45e8bd8a6bf079410453578ade1304b19531fa3fa30da92dc9791c21484608183b1076654dcafa51bf863601f2081c0c9036e040a8d1c66b1d0d321e1b2887b190e0ec2846cb850ffe2e227d4cc2116bd01ce1f49234804301cc45f80209f3f04d494b4f2798161ffc61091bf19693abe74b8fa2804354440108c049c8b39147ca402180e622f40104a01a9922f824cacf2726ad147e4ca905c80430084039851f0f7229da010c0730a3e5bacace8c1100e6147c3dd96dd004201cc28f96eb17b22f9c5c78f9f1772180c3dd87b900ae110c75796f317922ddc33e83ef0e7e14441ae8c83132e27a42558a010c8d3e7e1b48bb89d5f110cb128bc916ee48445ae4d71a11a362228fc0731ae2147c757455d94de30da28fc6bf1c4e15749078d2503c6147a757cd7100e61afcace851f224a434a6b8d5111ae138c600a8a069c0b52945ec8ce1179135c66b880211a0730445dc8d0317f936bea968bfc9ae301cc3df8bfd29463042470c67d0e3e05aa3b4c09b2ced1a6e9af8b848acb170c41b40dd97b22f9c4f18b5c804301cc6d780212dd61da403988911b5e1b2c01096eb00e6098481c86c70f7235c4516931f0f76381447080f70aca1d04afc877b0a6e1ff47f9857301ba3e7c60440dd8e663ee441d8a27143a037434d4a2d8e863ea2470c26129ea4f8c3bd4021aa2200822b2c093012e0254470402180e600846d795cf00e60fcc3df8565224a58fc17086a109de20dc31793e28acb01cc3df8d7107e64c7c2b291a31eb20dfc07b95f30d95159655f95f90a6d00867028daf00e61f1475795cf1f56567426782e109ea13ac2b287fd106e0c7c18e8add1c62008450389fb145a27dc529872b0eb604541b7827724b62832a52c83b1815468e7d58a4c9c0b36bc03983e906f23814b7587bb0eca12e43658769911e18c23b2c7690eca5b9a702c37900e60fa46d794a51d5e2204afe882f1c0a0b8498f961b0e9e08ac1128cc52346570424780fd0275586e1bc88812bf2132ca5889451a6957f61bc8fab18fa3e9c3df963f111e18dc07b928d00863312a52d4a52b9f20bcae4c2e12b3b1afc3378630a94b0de41f48fab18fa3e9c3df963f149a3d6407b86cb04b657028f7d59d1de936bea888dae9f3f52945d94daf982236bc0398f9f0f762ee4b9e8b769b5f01cc7cf87b92dd65cac8f7873f07ae5cdcb1388810cd653dc6d78656a3df01cc7cf972b0f761ee4b7591ef1dea5674466532b86fa4caaacec3f50cfa03e41039518a3df1cfc3bd96a704c209649e1859523de39cc04a51ef90c257227cfd1ef1d5f01cc75787bf111e0f5a757c0730f8a199cb96864f1e4a2514292852111022244ac7874d1d5e3e7aac7d28d15b155ce26f8bc8a3df01cc8f7955f917a30428f7d51123de2ff2a88c8bd00e547be8f780732a221efca96cbd91792137cace5511aae647be03991ef297f22f45fe51ef80e622f48f754bd86b64bca8f7c07323de1efca51cbb91e2b20445ec8f1517914f462c793898d821a828f7c073117a47ba9abd47d16cd47be0398c7d2db93ece00a8fb29e2b563c7534d8b84660354ae04add81fa0fd433b8adc9ae319741eb4c9d89be0ec41d780d5046635c263ec3e91f560de4b478881252e1d2c9464a778cc60f5e6a7864f00da25120bbcc9d247d03764bc8a1d1b12) (ReplayFast.packedGroup 6 0xe1c86e536d8c9e1944c10852526d960be3df91a2b05b383ca37582b87da48129b6d19923831aa49b686a29e4f30245c691c116e901ce6028bfd16ee302ca5291c11e4e2e3c1198072a69715b4262934aa6ab0e042419354b0531ffc6105827915a1714a0b582597361ffc5cf582383860422c10c64f0ca2131c8cc86a8b03f120c242950cb03b193c03686a0b0370d041665819863e11ba64bc31f192d34060978d00ae0f170428250918702424409783ef20121bf4b839296b02f355c1ef58158082010c1ef4e3f8e7e38fc353981383223bd2c08cc0930222e8ab77cbf516da2fecb778bf6b02320eca568b74b01f121c598576598fe5d92c06c37311954b0e9618c04b0170eb421857d183323afca9a86a8824b03bc09280d2af8747bc00b957f2f8554d62c79280992f20dc2b28c96a2ab1c14be84a0b907628624fdc7430e8245545258a5113f654d4505580980f201dc41a58078e7e0dec12c97909f7f0dec7e081991f7e3e6c1d480d2a58730446058ba516ee5744a528a19ab5e286461046998e7e208c2c7968d2cf238fc34c92c30d520664b7458058f760fcc9f7528786f64a0494383b104c203e403e56e38e7e2084b7192338ef60b843bb4ed59c1e00649ae918524663b5235ec6bd0ff5600e8ea82f2b0030d745bb57ff88f20d5425457fd97924cd45d2572f8a2a5cbabfbc11b16415fc623c91e4afdf064421957ed86ce24babf5ca810af126761c0899cafb30d5443657d7a69a5f2624597c2af8b38c4be18fb323df47bc1c48199251d5f0e0cb893b2e9d38c6244957f09160064718574f81321c14b7997d08cff19fc743c7bf1d0d5bce2cb8d1ea3df214c176974f0e96165c3fd4f1587161bbc5dc838b0dde5f0c78a88bf23de3012b12c7bb238d51263dd8d04a3df0e2c37796250e521ccc605972b2dba0fcc3dd9799238e51248f78054ac4b0e2c3778bd920da2f9c36f962507d258ccb958e9aac6719e45435625ac4a2e94b6e873f06de0fcc3dd94492c653c5678a838b0dde301278ad7c3117e0e2c3778be707161bbc78a872b17f93c56be2860307161bbcbe4838b0dde30445fe843d1e2a19e44938c7d2de55f266088bfd174a10f4408836f23fa2272be2c38b0dde2f62be1c38b0dde2e3abccc25f24ce589e16782cb067a0a82724c37d0129321e6838a81139a392464351d1a3a22da2a56cc211432384a3c8c2ad0f221bbc607523b87d652b2156c7910dde48ec1568bb8ab9f16cc43e42ad917e0ab26cecbfd1042302a156c6ef180a1a0c36f86ef1b3a2f645f38b0315822cfc6088bc91d660ab44f48a811589367639586ef17b221e43948be718222ff421b87b92c4e367499a95cea4771e443778c050f221bbc5dc88bf247558ce301893112ce3acc5e4523b8f221bbc36f8bd917ce180c1b48c11088624c4496896714d225a4759923f0ffa2f24ae888111b6e2ff45ae93350f721cfcb198ba4a11f372c5ae4de3af322d7262bc0150032315a524c0150032005c5244c57802e2952501c83b17a5262635595c30c46423c17c8c56921728a448547918f220e2c45d8c0e8f230e2c3c88c0d071630045da8be317aa180c57d8b3715721a0c15680e70d7229cc56242ad8e6e1cd43998603131220641ad913314de29c453489eb1486336c6f186470c860ab42ed85cd10e10ab60ee86e71406282415688d7216211d47034de38f0229e24c4cde30d6e26226f1c43706d2180c6dc8a6f14d23b244f58cdb211e232c494896119be42c40c281d90c89262621b83690c0621f446a8dd512d225b4495895d18ba336c68b8a6f19be42c484b82392f8521f66ea923b18b91e461c58bd5176a30341b48be30c0627344f4890b143e21f44c4892d14d210dc6008afb166e2ae4341889d1a662b142d98f31186e49bc63188d51baa23c448b892b12ba26a46f197c30a2e176c11c87912162597c10a8cde9bc70da430189cd13d236f46f157c3886e227469985b306d25f0c0ec912d88ee381a6f1c3690c0627344f4887d131224b44ed8de32092145485884e51c0e189423b847322595f0e3738a031412318c46b8475217159fe0738622ac7320541228cb4a81b0e1ca065223a266488a67bc36719ed3e7e00d8f9e8ecb1d9c3b2551987125462a3cc48d28f1519e0f99466a9cf0fc4a7354438c0a510a94fc36d253d52861c294a0a87f01aca1f53b3870a4ecaa91c3c5023a046ca91542ba60a50aa9c5d0f9271515fe40a857ea24343e4890540daa5e50328dbc0a9236d57ee00c967ea70706649c1548d8e7e5232786d0f91e19567e1b495fa94cb43e453253578e2e4d5a7cfc3851f3d1d9639e87648aa314bc2a8551990fe58e27cdc37b1f35531604c959ea8f3215ca625475a6ba51d2a33c09928f107160e29466a20b4414a8c53eb84ee4faa8e4c37b239109e639b8278aea70064ba955f78de257da96bc07b25ad5b8631796e0ab070e1cac154ed803e53b29e9c6ff27a54fee24393faa2630da489857a386ce384294fc609253d5e7633897a2ae9f214cbce55abab5631fab2fc3692cbd5cf632c96669f233e4498c542d86fa50b2a1fc31f287d24863a48920a73f1cf49cf53f18b864fc29d8c74327613b6e14b8edaae6f1d0cbe1550f8dea543aa2dc37d28b5497e2d2925ead67107cb5953af86f64eba549c4c3152501ae18f806aae6b)) (q (ReplayFast.packedGroup 6 0x56046028c11171e2ddc29bd4a525a9049e29b8127117e233409385370212285445f8ba517b214ec34182a3180a2f9c5608b3f17fa30445c78b5d102211341b391e113c61a6c50784e10d7225bc4b88c7b14863524b1c931d2f2d1c9633c87bf00a20fdc8ef872525cd284e3958a130eb528560938537021222fc33f88cdaa823042093c537021219e4c1588cd024e01cc1c082ed1f4e10cc0cc90dd0129049e1c083ef117e0f6c1ee90c90686049c526842b1f4e5bf2466c67930560e0450a98372a1a1bb4ba8813b119a0f8a50ac67930560e041f783db119b0a6c10f82270456503229bc1090cf21ee445f88cd2c7a014c29b809d013255f48ef871b0e2231fc74d956a8a6f58f446688bf02121ee429b97ef053e530ca8686ed2ea22852bf7d8371c2e5d443768014ac7b233445f81090f7219e4c15963d013204fcbf783890332034cc119534afdf5fbcc09c7410e860252bf7c099013a5fbc04a828504a6560abf7c4ed027a570cb1d86df2efb304478acb8f089a3c52b74cb871e622ffab2ccd75012958f608486793056233445f87b90a6e530ca8686ed2ea256a4618955b04a66024a8987791e6a13dcb7f807cab531d043a18096aab73bac6185513b0126062618cc3109da025aa61c6f1308114dea61950d0dda14daa61c6f13085233645f81090f724cd4aad88cd29860274abe956b003a0e240cc953523aa10cc23780792b86166ca89556b93f658f41c382e9085610ccab5819130321ddaabec09d0e7e0bb4abe834b2b5258f46bac3891ae956a6ad48f2aac7b403c2768094aafb0bb439f8c6f071255f2ad4c3872ad6560aabec2ed0e7e35ac3fd900f09860252a61d335053e1ee445f88cd2a1a1bb4ba88a150a6f165429b86c51cb6570a50ac9fb142a56a4a6184ed09ee1dccabe8096a9871de48078a7b298556a63ba877709da29ecb1e842a942b56a43bc877530122852ad4c4ed09ee58f404b956b0eee55f6b7f8834aad729ecbf78a14919b1bc40cb98432ea223344fd95c32b5204f2aadd3350f7219e402883f72ad6026497387132ea20504aad556ba8de0a841298f352ad32a2c167551388421a9aa61c387085552261bd849d085606440cc8cc915e91c7618e871ca5eb570cb1d4fbb803e403a78acbd917ce2e945c78a0f16b93afe63f82e905be58ec04a4e9baea2385a084c88302120ab61568f149c7f0deca9a41099c7e1c2c0844e5b8e7e0b9c77a87f89c7f042436f8e3f117e2f646088c0517ce41b45e48bfd1b7a4bd4753499d87020fb44ce8d5707b938fe08486df1d36360c86e8e3f0712165c5264daf827a1dd42dc807c8e335df45cb469daa261f6234dc3671b6d14de98c8c7f0e7e5ba4c0986a4821322fc084869d1b5e2e9460890dd0a6e0e240cc975118fe220423886ab1d7e5f4421a871901aa034c085889f14de3b044bc8ded0d3514de526874b0b2e4c64360850515d22afcad985368d3b109445f81091b5d10961c08fa721ba29340cc97510d521654c0f4109a9121b0434e810929863eec24c809d1cb6570c45f952b149a1d04440842525861aa43dd95dd02793eee45f869d2a563b0c3948741149a06643548573180a2f9c5e48c0b182257447dd95131f29530ea4495c30d561a7445f97512a56385c526874125861eec09e84cf17b241b46058ec51821522663f952b29123b0c3a08a4ca9131a74a9595e90d4606443508c7f0212050452687410b22162cb1d88810c0204f41bd87bb241e3b7402b82090cfa22440b64e17aa560e0476187410832530a34ec73f1c2e1b14ae18ef52c6e0b9cb16952b0b2a1a742cb95692ea202544304e17a63231fc39f95430d4650f4a958d830852209470b413d8ef20c743ba4109917e04f40848daea27b1aac35148cd832e5962084c09b013260f446698390d821b14ae190dd05ce29341d0938325020422466c8bf308660f409e8c11306e2e9404d80990cfa233435595c321ba0b9c52683a1270603bc21a80d50e3123360f3809b2ad644f43934719913e29bc760869b038b0d9c93f413db06e0714abe9847027a23340cb809b0f7660e436095c304ba522209ec1972ea204f40fa87190d45611ec1e90dd012661161c48d82b08760f40cb97511276024ac1ec09901365bcaabed837038a55f4c1e88ccb083065cba8813d03ea1c7c351583d832e026c3dd98390e3e1b04ae18e5b04ba04f40fa94898d5252242cd87410ef160e60cb86a2aafb026c04c8861032e1a64c1c820303ce3bd4abe807c838b026c33e8205307260ec02b983d2fbe07bc1fa8169038a041cc1fcc7f0d82396ac1ec67d307608140cb88bf2ea227ec33e983b00ae1a8c35488812a561b14aee837b020e403c4488170b0770fdc4f358398136026443081970e7e1a6430087270d8a570c77a82e72c5a55a2c1bc197070212148ea95c32cb15bbeac096eeb06b20445fe583380f201dc41b583186961feac0bcab515ee2ccc632580b955a2bbc5958c648b87170c41a5783808a010432b568f971a2e8c1b38b8d1c3e2d6a902c6672409578609783ef302e40229f6c37b1102437402281992fa21c049f6801501a60ea4a9ad78308614246328864f0252148420c93211a1d132e26584c92bc13e7ea9a87f6844b0dec440909107d23e7c91a8225302a1d04b478cc90206602ac10c13726b95786af086a8a1bb) (q (ReplayFast.packedGroup 6 0x4442782ed0ff61a7c2cb8c970e49324e37890b326724d3485588391f25238603981270f661eb472f8b8f18222384ac08c3488533044470889c84cf600c219412780e6397c1e780dd0dd61bc42128a1504ce10a43cb81271aea385c02284c1201e304436f870f30763c52214c84f05da1fec6ba85970089099e37892ff002a010a093c073079e03743788a15084a397caef87971aea01142608523098e0cf40938267105e560406e88e11822226cacd86ab086a1a9c190819100fa1c442e2412780e6037437883cf2bbe049c214433d86820cf43d248e194de3b045ec8c0b17fa376c5e4479786860d1c3d2442981ba397c37586df0e1e22541fb977c879f0374039809d2cd617ac2f787a30f6a22047618e7c81bb01cc06e87450e921d1c1e7983f14990f3e45f807301ba1d1439e87490e8e026c04e809703325d4463f86a908e212642f485e5079e1ed43cb93c508510f3e3d483cf0e2e225234ccbe7171e2e947688b5c885330445fe8b8f2b02481c5bb434f9e4e2fea06ec69901b90426298937881bb01cc06e8429117e04243d6882f05c226741a74109917e01cc06e8e5f013a026c1c584190d421aa436095c303323b7404b81090a5a13343d185e311c23b0c14c48e1899e1aac135828f02822204470836518220af4282825d0eee1ff444d8a6f1d9225e46498a5b17cd324ea608bca857b19e42b782bd112927ee6108b768a6f2f648478be68853165442697f281bb4c8406e4109a93a4de206ec8bf00e60424c1f954501ba1ed43d68e5f04ce20bcac087b3192622041c08c110a6e065c21495df1c821aac4fd889a9c8358ec3508321098e55ba29bd83f2a8a1ed43d68e5f04ce22fc41786a90d46131cae1853705be57fc2174c93917e01cc72f81090f5a56043d987b5086a220464986ab1822227c4fdca6f1d82390206ec109117e01cc3f48e5f307e527402289fb0982131c29186c52b86347c3548107013228547cf813d117e20bcac080730f4a0d04ae182df0d56397c74d842b06420d941c082672a3e238406e8c112b2a226c5378ec1089a2dfc5c48ddb16f923861fb88e09d37026474d4f9f85be026472f833d051a403c417826706423a6eb5988809c832ff4aa3957317b138165408e408a9f153c393410982121a661c3952f00e5042603986990f5a1ed445f81092eaa397c7028e9b18fe5ebc00a806b00213a6e74d8839109e42cc9a690ab1f275d4c96a4e9b95e2165c5744699917e01cc08497551c0a2854ba88699008620942cb8019109e2ba2702d83d2dda024a696c0791f2533862ca884d194d328e2f485e5124130be171843095eb3fe45bb4a15884a355c64d87a4941f0d3442f4043808601143d349fb8d421a8c0cb8425098e01124cec52d185d256e00c80172f05233604e809b25da1a8242ccb8506ce2e6a016cbd917922e3c5bb8b5d005a2ff234cd7513086004400c8017008a1a623f4c7a70f460d2c42f471d8f6a0a343d34699a92a473229bc85f24f1132e3d28293044e5c3ca0044258f4e4d0c3d1422f8f6a14cc651822e883317a42f287a287171e942f687a6869f546444042ad89ee505a117c53300861e9a039c8bd00e50896093935d1339049e1f69354821301ec360943c80e701cc375838b0cc64de445f810906f622042648127124e0894961837b11023eacbe88a4c824f1bac1c5837b26f2198cc0e806d0d821b14ae186a92502066457a82550089042603986eb071622fc331865126f204245ec8b8f024e149429082ad10b25de40228387110208bc115952126ba0d3c2418139305e23321a7c387069e10ac21983172e290ab608590dd084a29349468ba51a5a0e240cc812927060d9c2389535078a10d44bb8d532c45049e03986eb071622fc9bc85070212049cac08c051c0a2ff2093c0730dd60e2c9bc806d0d520664331981d2b86256c0848bd90a0e43742128a4d0996316c3fd87fd107230145e48ce117f9042637593790cc654ac08490910a421b3c9b6984500890426a9586eb117e4de43318651303a01b436295c31cb61aa40cc95b508321304761813d0f764b0a039c883055a01cc29b8a0f0212049c45f92c2824f22fc34c81270fd24a0441b80772f5e1c723f4c6c10b1e5bdc97d92910932329c1a28a4d0e961fea093c37b024e1d343a58a4d03325f4437686f12a1a4a441a28f9f2a691a6639f8699024e2094ae1939b05da1fa4b7b84988213283c29b807306f60424a44845d25024b0c3608ba50b1e4bec4fd87fd180a2ff45bb872b295a20e46b58fa7149927ee2c792fb2c0e0efc5264109941e14dc0398109142a27ea543c7330fb527ee1bd94a32c6627ec00d819923aa3efa4fdc8bf06f627ec4404a158d325be2507c53700e60dec0848679117e0fa45438c7d2b0230446028bfd16ee302ca528c21011a28fa29bc0732d0e0422093d5792c5a1264ae186f1287901ce039812708e222fc29b87bf9822147e6028ba5171e2ddc226835d04ee147a29bc8bf021201cc09384710a6e30445ec8be7174a2e3c5ae844d19ed1c96a9a83a1070e025229bc67900a20fdcbef8499013a1c92039c127021219e4242848330561efc29b950d0dda10940394537821222fc33c982b1d0230446028b8f16ee574429b49e38032005c00a8f3114951efe08486793056049c2418485266a22fca8686ed084a) (ReplayFast.packedGroup 6 0x12845ff8ab516662f845ab888514be295c50f8c491a2e432422c92f5253a595297ac511022a37dc8c78e7110ee21ec30788410f1a31e4973c47b185943260bb8bff2e2e22145308d4914ae345c52f8a1f16ae2f845998af7156a1bbc6928191032e22f435f86a12e2601f4bb286390b42161cabf801701aa51d41d492e721925952973c511022a37dc7e78031231e39c443b860f03a607f4420932d2e6912860bb86ef11763bfcb8b959106f61afc3508573117a185c34192e708b2128494ed44d1ee24a72250d655110e296452f8a61150228945218d4909423d4c72e88991f71128654482f9165e2f7c5aa88011b6a3d4c08a81b10d7617dc43a93210942096cb65814ca5cf05dc37788bb1dfe5c5cac88d250322065c0cc86bf0d42185c34192f500fa16842c3888714b2297c5308a8119b23524544976d1ea610d4227845128ea1aecb244eff917a1bbc35f8d250d42065c77f951902ee5954aa28bff156a2ccc5f08bc317122224226836714b2297c52b90ad1aa6287c6248d1701aa37bc8ae86712db62d5c7348115231621048c792e6aa8b54640bb95449dff0e04a2684870bd2598c9a183db1dfe0f8c20081550ce218caaa2c88714b2297c5408a1f1e62558aa98d693170d546645d81772b21542e5d097c71c465dac5b954c38e0a2e32a60c74304ae1ddaa4ac12300fa22b418d8776991b2214646935aa8eb0e1c00b82e92afe10aa9fbc3f127dd1bfe5588b2f27ba300a2abcb870886300a265c8852df629620bbc17709964fdc37f85570d7e53e43a28c3d0d465f340f58c931429155e26581770dfe53e49fb8f912c7e1afcb218d250cb207bc2ab53f790961d1437f879d2f363204a3a4ca38dfe0274298925b1d3a328a9a3cded17454bee5fd8b8d245a2dd2265c1770dfe590c692973d019a07a4298852f19520114a06957f1e4505de0bb86bf0dde349461e931929f207ac2998d57134905de37784cb02ee1afc45d86a125db1cf420c8df10eea60246d74eaf98422dca6bac7470e92024a265c6bf02ee324c39e88810f621bbc26588bd0d421a8c06897cd2d2218e431888b7031620e46ba80930b1601f445d867102023ab4130877b0ffa4bb46068b73176a2e847578c20a5db221452c8a5f1502290cbde923f24eb30845ba4d75803e088cbc485b90ef5324e3b782e082ef1afc45e86ef09961a842b991251176560464988391a3e29644428c0717f230345da8177136d347eac08a81144a347cacd8ef3193e5eda68fcc09136e2fea649d7cd116d31fe3ff91ce93bb2a044c18c350e0b381c5db44cba68e1bbc265873d2a561afc440837b071257a435186390c620644338810089971bbc265870505c244944ee882e8e0b132c45e87c905461bbc3ce86830d7e34943508c7f032e064497687052b021e4c394874927ee465c31c8631140e27bc4c98a510ce236d4442950b02023dcc52c838d2f2a2a9a3c9d2ed0ae61e4c6ba828910aa49d23c9cc3b14962bc441c94c28e0b1b1c44087490f265d8c45b85b92a611b1e1c389c48997530438184cb0d8d1c0e39e84f32a56525444046c78f3a58fc8928d1e8997530438187052062132cad384250e8e1cf436392fb012a324aa44c6a118fe5222235c74708d5530637794c10f3a22f435f8d250d4231fc0cb857325da52242659401149620e445d94c39f6642a49a6973b193d530639e952b0eea04f444093f12c7652561c48042a91310643a48c3aa87b0a34a6e540d928a166c8e0807926c14d1e63a884b0e8a43748f7838922aa2bc49a396f29a3f1d1c2358d1e8d8f1b1c36492f7105e0b8421253c586f6470c22c830f08614e0e2638fa0a4b7215492d536da47e3cc45bd534b870654ba651d36725da328cbb142ab85560f8a8efc3b9090e47bc86e92e123bd4d1e381870500314d1622681c4a643308c5b752e7985a2c8293cd5952ddd481e3558634a2ab1c0c42885952f361aa43a597aa9a57005400c803e946f47bc8aa8a372166066469551dfae9e3b528c9c4711e5d423e39f93b8987f30fc9e04fc7b05a4d0cc0d4fbfab8a12446ab93469f3f03c431b4f93887a29ac4bb4f278ce6249a78ad1250fee44943b587fa9dbb0fccbb34e3b9c7621ec4f64d2b8e0634aa71dc51104ee045471d8e1a9da30f3c20c86a89d37213c8c94d6f909a35ba131ccab201e098c03d84fc9cfb0a3c1f693451e150af61c585270bfa0af2720c419098e1092480c7b5051e0fb448080430f4e326c26383e1128a1c3c44a4e17909e1fea6bac01f002e14cc42b8fc6992f0fd456644cb8e920e1c00b957f10ae132a649c8af28011e7624493aa88d7215429687a2885322f4093c07301ba049c3a387490e8a10a40cb81f311c1056e39e85290cce4d2c329889502b6014a214c0dd0dda01cc23587b3024e21fc3ce8199002a54d403981270e7a1d1421a88bf2b0210a23cec7490e8e2932235c073024e1d143a4874701ba1bac376846b0a661e746ab8a0f0f511e763ce94010f5202541a18d748f3b568c1a3965888d701cc06e81270e221c2c376873d0e8a1d243a3887f0cf2225445f846b0f3a0114a00819925f654d4818859b0ae24884696446b8ade159c01f846b25f5238604c80930712099a282c5bf0a0917ae836802c879f17ac2f787a2824f22fc039958900e6049c3d687b51cbe0f3c06e88e11926))))) (q (q (q (ReplayFast.packedGroup 6 0x3fe2a99c0391231548e3a287b51d35542e91f8ba88ab7300c2ad8ba2aa0b136404f88c8960322145808a569f072f545e98bcf1f062f5a81ac437206952ee18384568ab7330c2ad8c60a5cf183c43d92e72a454a863db92a0a967136404f542f898a14029d2cbcb17763e545e8532181320274a7c874514294a96a858bb4a3f7583c0295139851e500a88fd11f0d51412e17990a29c4f122c45b4d25851a0144164455f891a0a441c183e2836b0fec0b5419b961e453c58541778dde05dc692866d033603248ae419b836a1bbc35f88bd02ee44e445d8d25263230f42af8e27099e50bc0cd4a37910e29646a6935b2965066e0cd92a48abf06d43778d2502ee44e445d86bf187a4c640cd88bd0cda47ec26792a501264e940f194f90e4e157c37788bb036a1afc61e97c902ee19b469281e308d21c9c2f988bd22724c840f497f50d42163c98c93c921be431c0b7888707f6296452f8d4d1502290c51b904b10721f8cbaf835110e54a967078017008a2694ae3419b8132214c0cd80950e9a4a92a59d7e117f5339e6738bfaa6432fe460688112965412e3a6904b0ffa4d6c5c28baf26422feaa59cb8b176a2fe46068c012cde4d6a9f9c06b27e552365fd8d67180550a65f28b5b171a50a45d1542f9f56024a0cdc09923de066a952c07900ee2ba441b85972d014a763de942e85c31234a5941b582ee1afc377866d1a4a44e445d86a1105e47ec6f882e1013617f42f287270ade06d4104815f22b947ee7138176a3a730247dc8c02a2ab52ec1f151498f5e1cf409e511f8bca131c8e04f599a8655127a8c25923f53afe75f92a49e33122c0cb91d49c9b4d344f190b29c935d1400793f29aff1d243d24d2b98121cb45fd4a37946e300a4fec7df17c115ae029856a8c67300c5fd883b18fd12863a3874901290c5e5c48f531719062e33a863282ef1afc0bb86ef13fa008418b84a1117a35fc0c586ef094227f435f8c3d1afe22f418b81772a0a2f8c45d8c0d178a30045da8bf91a56204441c958d143e57aa6bfc4a10dde27f49e886bf187a22f418b88bb181a34940b99319176a42a442988fb174234ac39f954f0ffa38aa695c8bd062e128435f8c3d0dde22ec47d8ba1181a34940b989fd176a2fe44088e2a83174c6435086a30b1e062c0ca807d1dea530452749fd862e128445e91ef22aa155ebe490a8862f128437786bf263234940bb83170aae27f40108d2b0d7e27f4250873f1d521bbc350858f263230f469296911c92214c6bf4e4989421afc61e86ef263222ec45e80152d4135fe39f954f1dea1dcc0c78e492a6527f625086ef0d42163cba696f9104a52322abc31709421bbc35f93191a4a05dc4fe80210aae34aebfa8195104a5304049455782ee1bbc4fe802109420c5c39f86bf0d4230f445d855710a61f8c9a693c121661ddc44482331b0e29622abc6ef0d7e1a844fe8d25287645743388317229205dc01088bb094230f42c793190c2e1a0c6958557110a296452f8a611502354c66c8d492eda35fc9e090b322663934b8f8e949aff221452b8d171892297c50f8a5915021cfcaa787fd1dea063c91f809515322e9c5d58b4921b64bd45c845578aae58a499d4d2b8e7e2edc5f28b5b269a2214aa78a571dea31240c78a511c46436c5d149fd917a1bbc25083170e7e1afc98c8c3d1a4a05dcba691ef2b56065cbe18ed505ce20949ae933b149227bc4c983b90fea33fc443883928ee297c52b851119b2287c68b91351e321e3cb978e69191227f42e68f512d750c5e25086bf0dde4c646928317032a024c7d58d2a9acb2f1c5f28d6517f534ae37784a10d7e30f4350858f0c02349418b81e30e4e19c498c963f223d28de5c38bb12cea2fd218bc6ef09421afc98c963f02ee5dbc61e83172e2e3d64ab5888523de5f0c76a8a5f14ae4cec524947720c627bc4c98a1f1892345c97a43178dde1afc18b956b09410c5e45e81770f825dbc25086ef0d7e4c6461e88bb2e9a47bc94e95ab2f8628dcbe28ed505ce383c99d8a491a5651dcba989ef132601d4395888523a6255c52c8a5f14ae42ac1198d4d143e312416495fb2bd60c5c18c84d3107221046bf84712a4555ae98c963f2d2155160f588b6a073098481c529d8dde1284ba691ef22aa4a74beb55318ffa471aa8cc73f027945564288595194e4552a82d3190d4614d40f48ceaa23f447c35153219d2a39343fe86ab0fe64c64351858f2ca5155e5c38bb11806155c5ce80051ee608cc3fe881120ea2fd237fcbb10dfe2e7294ec6c910525c2a91ed13324ca4e4277fc3e707b91a760e1949489431bbc0bb86bf0d4201b4b9e86ef0d7e1a842b988bb02ee22f42508bc5180e30046068be30e6620ec400869d1f29128645d8177117a185c34184a11dfe5c5cac89499247a2ffc55a8b3317c22f0c7798b57110a4f747b9932d14be298ca829655102e287c3b08ea90d761ca48de88651b1148f6ac89499219310f47bc4eff8dde22ec25086bf0d4215cc0bb86170d063bfc33890c9293256445998b8911124cb491e8a5914c2541440b8d531a925b12864d4992b2254c4399888514b2297c53095051aa6578c66c8d49274e2034407976d2d893bfe35f915d2dc218c2250c6ef0d7e1a842b988bb02ee56442508bc117861ccc41d88012bde2212250c1770dde22ec77f97172b220dec45e86bf0d42) (ReplayFast.packedGroup 6 0x1e445c548ed82ee23b45008bd3156a2bdc5998bb317c23bcc5ff8b890c06374c1b493ff1ee616cc35c90ad265a1cd439b8c5e940320044428a5915024db2476cbd717ca30245db8c032b962e32403c6ef2c520d2c2468099013a56d2319c6ef0ab658a41a583471072123493288bb01320e04ba890a307c610cc82f8435021605cca628633180e580c606463382ee18cc4038b8114022da2403c177100e0c8c301888924d6296452f8a5714c6341c5408a1f1a2e1d8469383172dd2412494f8b01166623b45b881d3224e4792580ca812b8d201e5e98bd116fe3e3c5b3463397ae2cec5f28abd1812300c5c68b7511121ccc52f8a5714c633d450f8d170ec24a7c28b85152db64124b8d8ff88ab749940bb88bb0ab62f546038be31742300460686030e6620043198bb506de47f491f4633a4ca156c6008c07107622ec60688010e662e840bb8bd50dde18ccae38f7114de29c475b8a2906ce1f645c5857327124a02319cc010e660d941bd8eb7171629bc798455ba4ca05dc45d855b2bf632fc58086ff0c662e44ae68e848c67180c4448a591a0e349c3198b3327ba2eca319c88914ae345c52f8a1f1486296454087331f2a200441d886b198646da2adc8bb0ab62f845f2888914b22a04ae38f3106f62e022add71f107222ec37784892ea249940bb8683197e156cc098e5f11122964540863316f22e8c7988b9e8c6705dc45d9265197e5c7c34186ef1072156c24497513026397c4448a571a2e4ba452c8d071a4e312452f8a1f1486354c5408603064618ccb74880716662e241b38def2e4a410cb978f2d14f2037c465965523ca23f440b931d2269201e4448a5915025ba4301880722823afc1b393a6900f0d941bd8889281629643998a812dd118ce45d86ef09125d44341817724ca5c7c41c8cbf0ab6604c1918b3b157a2bfc6048c0311121ccc67a8a5f14ae145c72f8a1f1892345c5c696db1bde3ac4206455b8c06122476f88852c7a296452b855b17462c4c5cf8b9b0c66201a2adc88514b2295c5408edf0c06156c31995091ee118ce1b2892c8ab7221452c8d071a4e295c68b8c4914be287c6a68edf0c062cec6048c0317f618cca468ddb2e5e330c70a855b0bf227444ea90c123755c7e24486ef116d58be301940b0e6a1cdcb2a80872f653afe4448a5915021bbc7b98ebf1135571e3778e5d1ea63afe35584351d7d55fe8db91ce997f2a845eb8bd317a220044438ea51076296452f91cf1502287c65f91b6a4cb05dc45d8099013a1bbc3ce8857275658a423883492afe508cac0926517aa301c5f18ba1176a30345fc860306de48fc39691fcab172a84a59cb1f17524f745ca5265ab8e57ecac0860324ca2e8c7428b90a4cb49941c695812e2e5c7c1b9836f06e22a6456d8b1717662ebcb1788891506391c996958b0d6e52ccb45571f9ee610f45d98a9b175d5c5e5db836f2d954996ac08ee52d9622247b98a59087a56545408c3716f535be3a296e10b2a3e24bea8d6e914310f47d19265114126564ca8bd6ae2b131c29943cb82160f2ab89c9670c8d5c3e4c18e06ae17520c9144ca3813614c4651858727a55bf6bcf8bb2adf74f54ae28f22a48304b492056f987e20b1a67accf511094cfe1dc933eadef07bc0f5911f19d5256e00a895aade744ccb9c9222acc7210cb3156b186de5ac2b77c22705314d8e1199362a84f2ec4a138b86adc353e44258745091e4ce255fd319157e1aac73c540584ee0ad2670c36f078a046c46796551256061417d46bda9f2212c3a2848b2672165467094050d795b6eaac8c0896032c04601554f8032553a6e7cdcf111159564788dd51196595408d9190ad9734ac92956c581de5942a58c48f29620054c0a56bb891e3bfaaefd5df2ca1424e3a48ad89ef72ea4b4490929c6338c47bd8fb2ad670644be7511b8e7a397a6f5d1b710d51016496837706ea446c1bb83751bf600344a489cb1bd60b542028ff904fd5a8612f8da92d6d5a4e18782f2ad23097cb40c3f1075d26d64da8942acdf0d6c402886cacd74544693886d10d6491c72c566384fa023a51ec7ff107e0b546108a3d19493bfe1bc8efe99534c5c1479659293e32a2b2cc28f29b93bfe0958efea5d300f401c92e915cd1b364448a591a0e298c3b092451a4e5d246a68a570e5a2c245538e15281637e436654a7851e529a1acc80506b221b2b2ac8f918ba046c11c5653899e59c2b24c4371bbe43bcb21d395081d58fe5d98473173d58f601e8039288e2b9ab1dc0d5255958ce3a48289071558b626f802eac0f0d9ca0549098a1a2422affcbc509be2fe29ebc01d27ad51c6540898328e157ee5528b2317ca2eac9ee8b96a8e310f4a38509395422c7c5eb8ba917a62e5421e888906de296452b8a831ee6260c624880d101e104484983c4abdf0274a06855f01292cd64468a5f14ae287c6248e35078a141c59a55e9974e376c5d753d78a424f5a580cc090e662c02aefd43b0d450ef693583bd0f19571e5eb8ba9172a10f4444836f1f0629643a290baab6b0de482f8eb507c5417e1bc83db20be0f8a9dfc88d14be295c50f8c492e5e4efa206c5150a2e4b9c644864485f710e425182fb081956aeba48e5918c610e425155898872318aabfc01d0e8e1eacabec4c726cd508e39e9422aadf42cc68a90aaaad7210c047554f802a005cb245545886a)) (q (ReplayFast.packedGroup 6 0x20e44ee888914b2297c5408a43138e33cc35187af0f621aac38f8bc3092638940fa853d2e51271e44b9581138e1aacae185791e320dec5c449dd911229645408988938f065c95a4989832e1bbc89e8e5c92eb2f4c4008f73086a113424e8b7e91db05dc62b9477002a006400b8ed5149622244008a59265a3dcc5128435089a4ebc4768839116210ac1688f6905e60c3c65287db1c621ca491948edaa9e1adc00c8015002e27bc4c986b911e225046a68a4b10020ee402280351c1e1eaca7987291f66502c9608fb12a0a2992202d5c30d425acc351435f8ab61bbc45d8c0906be300c399883b080a18ac7ac934d11da5bec67a850727a615cc4ee48ed8dde3d640cc88ed0e2b51342f485ed0e2a5982476c8ed0a0e18ca202cc09180620ec3998aff157a2cec0bb8bd70d062f94442860319ea296452f8a5714c6145c28a8a25143e1d843c58975176e4efc20249759812300c41d873302ee221452f8a1f0f1609ac521966f14b2341c5f28bd719ea1454301959115fe2af459d86ef0d06100c3668ba3090e51341c093092ea221746a183e30bc6417c09d8b8d07d619ec0ac8b7524ea1c9c893880313111b36399878b0a2a145c3018a25139a43044b089c72ee90d7e45d8c0902ee2f5c2ad86ef06be2edc366862b1866328c0b98bc7269a2214b7b81e9032a29646758d4d130652746ed8f0917f62e8c516847329851b3645d8bb702ee2f5c377868317ca25d4366883911623afc1b48b8d28fe2dd44438a5f1486308475695809d7f05dc5eb8be50c063024b658ebf16ea1cf457f8abd167605dc5eb88892816296452f87390e76354c5218c2106b2200c701939c9ee309643bb4ebf995251fc5ad90171719380e21b904510f91b3634186ef02ee2f5c5f28975176e302457f88b708e236643668bfa9b331bbc45b8471176e1cf4b2c8b75110e298c3b090ef273925d63018bb70efe302457f8abd16762e8c92d971706de11cc9a688890ea2502c0e58a5914ae298c39c873b1a0e354c4c18c491a2e1d847118e1121fe491408d964919c2317448680e920f50d7e45d855b12ea0d7c315819703324d34298863292eb22ec377944d070221549a681971e32593a1afc17711762f5c5f286031812156c5d1888914b2297c6a68a4312ea20e44588855269a065c1af8cf32b023084b378bfb1a9a559426c8d2b2b022bfc55e96cb258229941b890e499e71bbc45d8cbfa5da1aa21afc17711762f5c1af95811a5632fc93a435f8dde22ec9a681972ea235d43d88c930d4649d4ae187fd06be397cb024b0186ba09cc86884a892eb156c45d86ef116e122c9a6847102ee2f5c5f28ba31112295c6248a591a9a180c6048b0112ea2d6c6148367171a33cc3a48da122362f1c6ed8bfa99e711ac3778097291206640778fc10d824f12614c9cd1b320f0a580c55b11761bbc45b848b269a171c0bb8bd717ca2e8c4448a591a0e298c3b08471248a295c6248d4d0c06100c6048abd16762c045c68c2910f232fc5ba8ff922362feca9d8e15297532fe3d887b72b022fec6e38bc69853302457f8abd16762734b6583c507861ce439d87b1023a046c6148b749603222452c8d0714c61d849228a571a2e312452f8cd91aa6180c6048aff157a2cec1b3905d1bde37d44e696cb04d608643948739273e59543d58bc70a0e4532403c8010dde2a045128e5d262a3ee22adc0990dde22ec2ad8807180e3034400862b02e62c045da923f1c5629c45d08a29091a58a49d5834b18024ecc7dc857326cd2c062ad88bb100e303460388010dde12243ce8b011e4630045378a7110721ccc50e8a290fb215ccb3087150a0e38d2315c6ef0d46447c3154b35943a38d2580d5c71ea60dec4b548078ab622ec04c809d0dde201c2469629275620e41a593b3160257bc9b3957d0ae637c438a8ceb0d464d84c0489dd0dde00844428a591502354c5128d1f2e1a1df4b74823324a25bf24eec6ef19d6042c5db888514b2277468f84372e1a2e32580c8bb02ee156c40386ef091a4eacb148839068e428c21a834b26120e041f1810b13ba4ecc9698b0117a6221c52c8a5f1502354c5218a7916ae2b145998ab5113a566c4088817302623c47548941171210048bb80e525bd277696986ef02ee2f5c6048b5b1806221c3998a5914c233d46a68d071a92141c3278661178e376c5fd970d171a35f40728e02900f156c45d8807166a277465f8ab516662ecc9ee8b9e997f200437f87331a362a04af18f850ae6317e355966093bb2cd404c809d0dde05dc3418c332756154423891c1281a05cc6a78ceb0cca3dec4438a5914c2352454489dd16662ecc9ed8b9e93bb2a046a688011ea627749d08a01087a57a259acc09176e2e8c1b7847318be2cd46014c5f97462edc2398c0902ee2f5c04c809d0dde30cc2a88bc723825034442817319d629646a689831bb6530c5fd8a018e7a53da403c55b02ee22ec04c86ef09121e74ba88f23107218cc28388ed100e2f4c55a8af716662ffc4438a5914be33d45408d5314861ca443c87350e6e2b1453c8e5f171211346dc95cf1869201e37780990ab61224ba886330a0e201c45d86ef0f3a02642ad84892ea218cc28388ed100228041bd8b019b62571a500d2d1170d23b66048c03100f22246798e348c671bbc67595b70c9d156e0bb88bb24ca156c319880711da) (q (ReplayFast.packedGroup 6 0x25b421e8bd50ab642a43778cbf11f620e4757848f051e527ca3f8b5917160da46db4cbf86be22ec6068c07100205dc91f8a6919b629bc21e8bd517c6180c3778ba106de11cc715892f081e05cc39687d717f2389c65f498982ee0d7c5ea8be30c0626242ad835f2152122c377912293130d7c45d8c0d02ee156c8548c07131229c45148a6f0dde122c0cb880117aa22dc41c8e2719e62fe43968ca5125e0b441b284329c4f29c45218a6f1d8230845b987b10f6e347e5fc89dd9bb62f124bac6ef28e10ef64448a571a2e312452f8a1f14b22a046f583bc880b1bbc20244938dde39921afc35f112e156c37784930c5605cc4ba89dd17663bcc68f8f5912b64f54b7d83d71e461c5c44284712cc229647b985e513065604ab3970d1711347e5d98b33156a1bbc651895b27ba5bdc0f48195173e33ac784949c93bb05dc5e9862b0dde06640cb895b09aa1c545ff8633173e17b429585e50a4a01144438f232cc22f0c52c8a5708e21c5c6a68c490ca23a9c0858bf71bda28b45c4497589260d7c2ad89751a3e221452c8a81100248fc4ee43d78dde59cc1eb49dd93ba2ec268fc62b112e1bbc651895b2dee07a40ca8f231a9e33ac41c8717293a59842b98887100229647b98d1f089a28b49d0497589261bbc2ad862b032e256c0cc871512ea0d7a38ac6ef0e2925d631985e51e32598226ac5312336121c319449382ee0d7c2ad86ef0d0613544ba8bd3156a2ccc5d98be11de64f745cf84cb1c4e2ffc4428a5914be295c5318a811aa6260c5218d170ec234cc5628deb2de644cc35588f118c62494481894113a6393404d85c70dce17e47428b710926464c7fc4e858ea22ecc37786830546577cb7e96a90491393642e94cb1497006400a80171495389e5d98ab5166605dc5e993dd1de6225c377868311123dcc9968a5914c6560440888171502354c4c18761158a5bcc478892512ba250472696fd1c4e5aa442a82492ff622da726cead173d389e7798bb3112e3934b7e93a703965aa41b4839b2076337a4bac4d506be25d48648baa92eb156c1af84d51db2171c40086831d0a22247b98a5914be10f422693a114862a6456d8b171c4e2ebc7d88bb1107625d27d8c6ef0e7a3aa492d4e85900205dc7428ba89ef74f045bd8b492d762e4276cc17710023dcc444932d08a210f452c8a5f14ae2ea454c8adb162e4f04aa88a811486345c0e58deb1baa23b441e931d1dfa21aa476ce5911f21b3641f96ce89ab0d7c47684d50d9a2ffc0bb8bd317c2221452b8d171892297c50f8a4314b22a045998af7156a171c44b86ef0d062b149968deb1baa318c1de890313a62e7c243944d2ea220e44ba87fd2b0256a43738bc30bf2124c3de955a8dcf3acc37395d492eb221452c8a81158a295c68b8a5f1486341c4ba966b1d660774aea4deb902e498a1deca81158a180c478962f218221e428a83bc8d9b0d7c26a86cd17be2776442880714b123363a08e5e8dcf077437346cd86be20040bb88ed0b8e13544ee86ef0d0622249968f7314b210d4228844d1a0e2a045128d271cba1aac35b88cd275e1b3441c88b108560b447ff46cd82ee0d7c47685c709aa27744448a591a0e349c54088010dde513436696a3173a14ec41d957e8d9b1bbc76c855b11da026c1af8177111229645408e5d0d564c8c61d820b10023dcc22686ef119a4ebc2e384d513ba1adc52b8d1725d2341c6938a630ec2312452f8a1f1486114421a932d0806225c34197491c4e23c466086cd2b5237ac29d91b7239e21d4611883b107e3964140811d079137aeab1825919560ebc64987c726366024a9c46cd9a0e349c5fa883b0d9a38d24eecaa117a2200441d8ea512eb221452c8a5f1502290c6f544d591da215437788b708e251342e3809b02ee0d7c2ad897517a62ad457b8b33173e2f84301888914b2298c6838a810ec2491426a86ab1c621cf4a0d89dd05522f0a718c8972b02226a26ac88914b2341c42a86ef116e11c45318761248a295c6248a810c06171c04d93231876465c10589c7022a046c4ee88170d6e13546dd85791fdd27764448a630ec24e4452b8c4918c624d44ee49758dde23b442a944d0b8e026c1af88970ab61a0c4ba8e31154a2c8c444880114b2297c7b98a81148610d42268e5d1c4e2e043558bdd06f61e4c9918c3b04b22da41da83af18460ffc2f9908102c21c9a718c35f1c623c663558db48f27156c04d932318761d241c388550dde22dcb19828904a21ec43db82310f26109caa44e318ab623b41af89751112295c68b92e91c613afe4788dd51196240c37391129c63156c1af809b264630ec4ba888914b22a0472e86b71a0e3d4c9218d2714c61d8452b8c4914be290c3a4860310aa1bbc45b8471289a171c341932d2e923cc4631893513ba389c5bc8a2d1735389e5408f311cba3d4c4008d4d0e5a2c246ed8faf2f2a38968db8c2293bb5d244e3811d022a39647f249c7a4d635441e4497590aa1bbc45b8471013605dc3418aa1163e2004444938f265a296452f8d4d1502290c72e86ab0d764c8c61d85ab0b5e37fc5e7941b29da308c5b348ed82ee0d7c2ad86ef0d0623b442e8e270806315ca3b80150032005c76a933b132600d452588890e6620ec52c8a5f19ea4cb450f86cc91db156c1af88ed12ea27745f0497582ee0d7c2ad88ed0916065c4ba86ef116e) (ReplayFast.packedGroup 6 0xdbc52c8a5f14ae298c68389831486287c6248d170ec2491487f83c504fa09ec08e811b23ca43d4758908b263a5cbc67083638b6216cc99742fb832a22ec0bb835f0dde53e47c884710e8a212c1b18c3327a213f417d8405172210f44428a5914c62a0485d8761247e3b944fc88111a162e6a202c8bb06be1d1477682fb0dde53e423887451096101485d8d1a880b05dc3778c3305f60e84a7c8f9108e21d1454c8adb162e2e9c4448a5914ae298c6a68d07150231243b083c3078a4e44135810b134a353c332871716921a8c5629285021a47e45bd957914021ff45d78dc7230e484a1d0caa1163e4f745d442fb8dde30cca7c8f9108e21d1445d817717462f5c5db8bc706de221452c8a5f14ae298c6a6898319b231243b090ff1c2209ac08589a51a9e199438b8b5b0d4604340b991f905f655e43fe8507176e2bfc55e8b3b0822530c21d8a0117f6371c9c6921286c7065445d817706be1bbca7c8f9108e21d14425836307422e4421e888514b2298c54090bb0ec248fc77289f90ffa20441de8b9a874305dc0ca88bb06be1bbca7c84711f220e841b143bd8f62471a1d0c6ef29f211c43a2884b02ee0e8443d836f06ce0dcc1b88ee517522a6456d8b17175622249968a5914ae298c5418d07150231243b08deb138e318c6ea88f1023a045449a8c5d122207fc07484a90c4a0d7426784d916c6342c5d743a187420ef45528b2327ba2eaa1dec6ef29f23e4423887451096180c4448a5914be295c5318a431892345c3b089c7078631e408e826b21764514ba489a528464d949c787a50a0e14cc32187b7263a2c045b143a182ee562a1b1c74510962e8c5f28bd716762bfc5db860306de222452c8a5f14ae298c6838a431892345c3b08e2321fe3844922826b023a26943d285070a66190c3db8b751602422c2e6900086bf1bbc0bb91ef0d7a5f0cbe4934d18ae00649ae8015267646144f78993006a0114675947704374cb41de4195832a0d7c60388bb181a200410d83630e2a2ed4651923f18020f5c538871714525a0cb304363843618ac1af8c07117630340ca809b0dde5bec0cc863309aa141c6008807143638d210dc35f180e22ec606880106c6300441d83a11742086c5b9835d184251f478b8a3f176a10d451290a305a22a1a10dc35f07422e8455c817717aa301c0ca88bb181a2f8c1b18c0108d620ec40085c701362bec3778683080a29bc5388ec1143a28a47dc8a870ae6086c2498bb50f220ddc5c5850117f25ec4b28449386be05dc5ea8c07032a22ec6068be306c63004235880110760e845d0840514e228a4543821b05a229bc50e8f95178a3ee476083650b8e1bbc3418403090e5d442498bf927ea30c414395d88927290c9ad832714f2497c4e482d8880b0d7c45d8c0d180e20040ca809b0ab63cc472e923f17161aac5da83e52646603c61d43a186be301c1b18c01107622ec6068801074228645b943a186be2ae40bb8bd5180e065445d8c0d17c60d8c600846b06ce2e2c1b78bb506e20dcc1b2883b1002171c57d8683092629bc5388ec1143a28a47dc8a8705a214045fc825f0742116420243a182ee0e84bc5479392ca0b62280d35b2e5e3f8492f449386be2ae459b817717aa301c45d8c0d17c60d8c600846b06de0dc41b98afb1ea637ac562844f1baa257462e85151076200471a8a1b143a28945208a87195a5b3a235c83b0e66180c400892f144e29bc249436386be301c45d8c0d100205dc0ca8bd50dde215445b847106c6121c5da843d247e29bc53a8ec10ec2402c42a94a72cb2347a1b1c6ef032a215445b835f1176026c2ad81772b8a2e843c9846b10ba1d24b1987a31b421e9420c83630bc209ac10f822713ba0d9c5c5911b105e1404af3939b25020c824eec35f17421bbc0ca8855116e571423883c312ee2a0465f485d832a11ac3778855116e57141af88bb181a05dc6038bd50ab6293c2029489033201ec35587170e36447c7688e5d29e64bf45378bf90ace3b044ee479386be2e84377819510aa22dc238817717aa2f8c30188bb181a171c6038b3715f62ae4341879316e60d7442e836506ce0dcc1b88c4b14de29d47608ec913d61d841ab81a91c4e2fe43d78bc505523afc478811d231e232a713c8011c2a54147d74c4b86be2e2c5b9835d0dde065442a88b72b8a05dc5ea8603180e22ec60685c701362cdc57d8ab90ab639747a98deb158a1aac21a844f264623c461d88cb1c4e2fe43d78259178a0ebc1da850909a20ffc06a816502c2189439385f31895389e400875109b21f247d7853b1a9a46dc679ca3f10e921761af8ba116e61bbc0ca8855116e57142388c071176303440081770b8e2f5459b8afb157221743948cbf14de29d476489790ec20f141e18c79248a04745804cbf86be301c45d8c0d1e62397c5c549898be6308a42ec603125e27349b58999148225dc35c86b706ae0f1491c92608f270d7c5d086ef032a215445b95c502ee2f545f18603180e22ec60688010f621edc5fc95ff178a1cb46fe91530d560d9c3c98b8a832b156c1af90a9180e1bbc45d8c0d1002217431596f702e63d640f48195032e33ac5da949d1c563c245d0485d86be301c45d8c0d100205dc5ea855b0dde2f8c3018989176a48fc5378cbf180221743998f80997f0d7c45d8c0d180e20040bb8989176a48fc5388a4314de)))) (q (q (ReplayFast.packedGroup 6 0x1ec45e28bf91bfa1aac8f84493819a22ec2358bb517420dbc2398c0d02ee0654377809910a622dc4ba8d57067e25dc4cb89bb1f462dcc2498021097e10140858e10897f30045d08bb517aa2f8c3c88e2317162d6495296f91f7e097c02380512bfe334c5e24493819a22ec2358bb5181a06540bb836f08e6214c4ba89971f462dcc37788b70132355c191843d17aa2bec55c87cb0e8a4c84a6e95790f6e2fe4aff87fd1c5622740b98a6f14d21a8c7608ec919b61aac3b1875b081e084c43b872f22ea189c4b280b711a111ae066819523de155a163c2610eed03360ca80cd0b2a05ec163835f8dde31aa163c195019a0b1c1af888514b22a041ebcd330d5630f21afc3d7032a03340bd86ef11760b1c1af8021110a29646a68a8108d62dec61a87fd26ca1cfc7c5446b82ee05ec5d4809d01361bbc97084910b2a5cac9b28baf196a3a9c11986a10d522e9ca1d93572c0247ea1ebc195019a05ec37788bb058e0d7c04e809b25c212442ca8bb117be0f5c1b48b872e562fd47a48e4687af05dc5e88195019a05ec5d8885125c211c4444940b14b21ca485d435f813a05ec04d86ef10a24b8424884711ade3e24b2c87fd110a3ec4bfc42c7813a05ec04d92e10922165445d835f058e0f5c38b9660858f05ec45d809d01364b84248835f18062edc0bb8bd708e22f944428a5914be295c5318d07143e345c3b09245058e21e41b4846b2e562e32163c177117602740bd809b0dde4b84248835f18062214531876114ae345c52f8a1f14b2354c6838be500422edc5eb8471248a0b1c5c6972b17f61cac235c8bb15fe2af459d817717ae1bbc0bd85950b8e026c5fd93670d4202cc35595c30e364cbc17c8a4509c213642839735288e077487a42c795fe10dc6db8399073643bcbb88df516b608cc06f8b7506a2230c1f582cf058e014413588c5178d0d7e0bd8851013a1bbc6cc8d6e82f7165442886ef194e5d54354975b2f5503360ca80cd02f6085637782fb0266101409b895a82f71bbc0ca80cd1176477c0bb8683042a0d7c235849302f621e443d836906ea12fa26ad35d1c1e55ba25fd63d087a0ee43e5888714b2297c52b8a631502260c50f8d170ec248fc8998deb158a204425f8b812e562f7225fd72d2dd6366c66188f111ea3754660896511f211dca15417b892658f421e86ef05f61f2c341888714b2295c5318a811aa6260c68b87611a6648fc8998ac52e5a1aac4089319097e072c0bd8aa517ba5bcc492895d2e562e04856839901be5aa40c28cde82f72a048998d070c06349c0bd44bf950244ccb1e8015002e51dc4c9860302f705ecb79449382ee2c7c5508683110e29645408d531a6648fc89985b310221aec5e78f5f2e562dfa235c6ef05f604cc0bb8bd126762f7c301888914b211ac5408369247e2e1c408972b17e911ae0e58b2f156210f452c8a63150227343b0923f226637ac562881118c623c45fa893512825cac5c39427250a084c12481ff054634221afc68302ee1bbc45d91df042a0bec0998c0317ca2f5c9a688852996297c52b8a63143e345c3b0846b10f20d7a235d4cb1072123c0bb88bb17ae180c57f8b3b0dde1e2c67a849304d6141c23a835504ea528455f977116ea29445c683e516610d7e41c888514be287cb978a4314b2354c683835f08d5124ea658839091e072c30186ef0d06330c3c58cf51d6209ac2839049157e042c8aa446b90722bfc55e8b3b0e561cdc5fd972b171a10dc1cc8e0306c70d6c184886c86bf491c1b191ce842b0bec09983b917522a6456d8b17176e2eacaa88bb1278208540e594cb110a20e452c8a5f14ae298c6838a811486287c68b876114f249141af88791bd6330c6c48c631cb2274cb3b435f910a297c50f972f148629e4531876114b2341c922888514ae345c52c8a812782072c58b8adb153237ac9298dd50e6e240c62e97e7021e02d4b928f7a85f7214cb144215962e2a6423888b71072214c9e081cb110a297c5218a7914ae345c52c8a811bd62b146ea8c63131a240c4e9848101120d543739676826753e424696e0819b065417d88bb06be1bbc01081770d06085420289450b2e04cc5d18b9108d64d744298d1b150234cc91f86ab0ffa1a8cb2d80cd14a511ae37781e9110e1a8c52c86ab11c504ce34181770dde22ec1af8021042a1014085846b02660dbc2398e1112ea25da099c17711760d7c34186ef00420854202810b08d6562c54c8b171762221c52c8a5f14ae298c6a68a81143e31243b0813306ca0d9c1b88deb158a124c1e4939104ee5a2c0018d832fc1124e43c84710776202479141338dde25142cb810b078a0f1c238826b04ee3c8c5b188530fd61fbc9e093b5025a07a40998b490d465e0c94287172cf657c45bd446b976e221c1b78e18880b1bbc6a78ceb0cc21c5c98c8534842b1f2c2028215172e2e445ce8ad7152a2c4c5ca8719087a221452c8a5f14ae2a0450f8d17247e44ccb798deb158a1ff440889c317361cfc0bd887906ee0dd46618c5d0b0614543ba84cf097d05ee481895d124a260c4e687350e6e317466f90b1212e05ecbf24215ab1608541b7846a842b2224531876114ae312452c8983092610f4239923d1dde3844541840f0822085405e89628927562c235ca9915b62c5c5d5821b176110165d18c0317ca2f5c59d8abd15fe2edc301888508e6) (ReplayFast.packedGroup 6 0x5cc35986950b4e226a609c015002e006482b90a92a1a0084594888914b22a044f78993113e1ad43598c12a12f27bc4c98db900ea113461a86b50d660e641848dd4a103345c6248c79022a21ec1b9837123ca191a186c30d059141ee3578dd0a0e7005c00c8015008a4d74330950f0ca941be3948017003200540228e0f134a1e9c52587b10e5a281a836c73d0f4d41ae668860b1b7a144473186e31911415e45e950c920b05fc0fd84770dc6044cb87890491ff0da43058181021e035c8c588ff12e13b4e769878e9c770f1c1e4837306e25fc24f6ce3b10ee27b281dc47120b940b607d820702d11ea63d787a8a01719b489d4fff80ee0b9c9ec41778c1a05da7f7c5bf1dc532ce0f88cb302753f9636f86f52c99351e3308d469913046c644878f0f1a210c8164fe18ce242527eaca5d06760b127e0c37927dd3efe87f8bb706de2e8a7d8c64d03e210927cfd3e11fa93e5e39e8ff51f234f2c3d34f8b90f60e6a7c4d3170a5e0a3c3d8873d071659649d9804307063c249d898209f03035407e862317b13dee1f689e69e9315ec42287d8898701ac0e3874b0b7e130c82b807c9e4713cc31c806b0ef53c6e1df97089e332c9c0108b3e9ddf002405b944322fa343e2e9858083cf39cc5168e5f1a1e13cc0f390949927324cace4eed9fea14bc861873d0f5a41cc10f82b904c53b66337915c9da30b542074ebf8876562275bcbb91d5f10a45f94e858e8a397a732c37d2a5d35d63a48d750942025ca004e4da0da008468f49b99372152270cd2bb17453846218842b03d64a42701c47108565b0268fcd1f0fd62f2a6e6cfdb2c1a0f226cdcf9917b5366695386251b172f1c26f8bfa9adf1abcacc4d1f8fd63c6a684d06b1fb533de37b86630ca10806095820101f2059a675cb7d22622e9a670cc6b1af6026c9e6450f84ee143c420878e99a7113457c4cbfa3aa4d4c2164ca3971e2e949778c1098b3194c32781f118b1040603c807b0202006c13446c7a82e1b1c2164c2f870e30ba64ad66900f931ae32e9183195d31669e681390c6a007436d84fe818f18dca5780c7003a32bcb69865298af19dc7cf4c4ba3ba2fca61ecc3d2ae101be409806e987b14ec0668bd917fa3b247608b3f16062b0445f8c11230e20443ad876310ee1cc4397824518b2189261dca1d13d625e497a4c31a98201f2578c26b16412afe5d28c0504ee2c82558c26100f919fe33f8b5c8d8f0e243634a4f848620448da46cf92da3b240a18bd90d3636dc0728ba510f60da41cf8bb90466049c5f98679149e2ddc029824317fa1ee445f8c110d5e14dc31384cf0ae21de438887430d9d293e33c982a948b142c2878c2a8a3312bc28c4a19996a21b458e8301054a5a2a4eec6f328a127266a989cd234a0e7c1b68c5d089637524e3c73b139925d606a8ad892c71d143da8e7c92b7362c31249458832166a481d071306123ee5ec906d0c49238e03e81231e2523166008c61180d21765ec8c0f288e2f9a403c88518191fae302860317b51e465378ec92a011c66128828705951c5600e81408ddf0db498846e79a9a232411e8e6d15021cb47678e1d269e0e3c22a89cd11e2409435d46bd8e7a1ebc3ba46a997fa41b45ec80cd1b7d18ce05c81ad18a918ae07f80770cde51720e0c0ff07ea19dc0e081708b0709dc64a8e128ab718145f945018ca204b44ad4493838a4a2c03941c587da071409396c107e62e3c5d28bd907ee2d745dc843719ee124c5f341c587e62e3c5ec83ed174a0fdc5ae80e517e622fc608844d0d5e0712249cb8f174a0d9c5ae8bd9024e2ee421b8db712d23124bd1810b1a9d124639e87ad0716508a235c44d06ba37342514405845221fc1c587a5109e1f8c869801687af2ed48988b8a86bf193c32987070e12033c020935d10a63e5a10ac851109614d20f3c73f1dea1dec1308259278616dc03e4195aec252020bdc1d1039e0f120bbc739139904962e487d8819b2f64ab98bfc818757fc5ea4021917a1bbc0bb81950f96033455c8afb17aa008404d809d10a216540bd88bb116e2ed4606847106be12445f1843d07ae180c5378a691d82336c0618c010f222e2cb958bf90e562044bf480030eb624bc10895430d5213641bb95c302e6234417c841312ca4dca061c195019a00840bd8bb510a222ec60686ef013a0f5c53a8761116e026c24884711ade59645b990ef1f622e2a010c0cd117611ac5da8c0d02ee2f540ca86ef004223ec09982fb042a20e4854879103962e2cb958be3180210f459b8ab917f21cac40897e92b1a227463d8a1f14de000c3c48eb704225d2a010c0cd117630342358bb5032a2e84239836f024a00842028975021625dc7084021819a22ec2358c0d024a5a6c3778021092642a45da8ba106de11cc0bb8bd5032a2f8c3c88b8b018622dc4ba91f926d2079c4bb8e23254a2d6428086a28aaf070cbf1450197c622ec60686ab0e2e34cc0b58a6f01aa3b244df40c3839610f441c850117f252f40614501abee12fe39f91c68187300459b8afb15722fe440880c2824b124c23581950dde53e48fc9369024a41bc6a74125819a22ec2358bb5181a2e840ca836f08e6212c4ba89971f462dcc4bb84930dde53e48fc8f910e8a42a45f18e2316b212fc3d2826b051241745788b8b06fe049225fc0cd17c6065445d86ef29f230340bb8bd50f6e)) (q (ReplayFast.packedGroup 6 0x1d66f58c62806b54349ae80211652415c8548019002e00544458a59006a182ca3b860519fe295201ac019002e00541a98a0711764d346a680030032005c00a8353140e1cac0108b2911764d344e68d4d007e42ac85b8a811a0e27bc4c98035046e11fc03a8a5488ff1abc95390670c4213643ac863311450d4e00b8019002a49dc82b90a9002e006400a835314aa221452c8a8100422ca43579757002e006400a835314aa00845949057215200fc855888514b22a049548d07254e06b4357889b0616264c4f786051cee16c46ea89c3124a23c44d48a5f143e268c3a8803508063b5493984b1218213948a0850f0b010d4e45d934d00eb01d476a83b9007e415c00c8353086a11fc226823321664ebca08447f807e42ac13b90572152222452f8d3124350d4e01f90ab20ae42a403a8ed51112298c3b08a571a2e296454080211652006400b801513de264c01a935d1ba2227435986b519fe51dc668875310323fe442191b91ba901d682b90a91112298c3b08a571a2e29640108b29007e42ac00c8017002a27bc4c9803526ba383c4fb847f14a633fca3b860b19a218fc35986b5087a01d482f837908e252c425184a506ae0f9c1a98dd520c607ec47c40758032005400b89f7087a00fc85589831aa62a040108b2913de264c01a90b32bda01d484b843f046a45044e6895d0e6a3fb466f463f8032005400b90572152222452c8a812ead11fe00c8015002e27dc82b90a911120084594803f215627bc4c9803526ba294452b8c4904ee3f6c23e847f06de345c66897230c7d1d4e52b8c4904ee297c50f878b10f20f1c1e181db0e6a1e3c8938d171a6239a408a811b23ca31748a183288b4f341c82989cc807f005c00c8015008a383c4e28fb313c64cec01f85a72a1a006400b801500ea415c854888914c61d8452c8d531bea260c1c6802116520a8c01a87530c16292476a89f72bda10dc70389cd073602dc4614753802e006400a875314aa42c4a864a4994ae312401f85a720ba09f468b8a591aa62a04a868019002e00540108b2913de00d46f78cd111f2425c93b44d5988a398a01fc01700320054a8692771c1e005c00c8015008a27147d989e3267613548c290b304be1d4c52a950d20ae42a44f7899326ba225c4448a5f14ae287c6248d17007e1ef46488a49275e3c7c83192f514a333fca3b403f94c61d8452b8c4909aa46144e28fb32166097c00b8019002a1d4c52a85a72a1a27bc01f899326ba383c16582c907e20d4483184a903f633fca3b8115210209f41e449e38f6241b226ac2a309a927164e2950d20de1cac99d49c5aa1a0084594935d002e006400a875314aa27149a690572152222452c8a8113c633fca3b860b13263dcc22785a7150627bc44d86b311e2250491f89f71daa35341518a651399278e4e2881126990d8618c83608ea754340108b290032005c00a87530d5e49da3a9d50d00422ca430290572152169c1518019002e00544f78993006a4d7470785d30ea6294c76a89f709aa345403a84371b7622240738a5914c6341c6a989a3139a1d8431095ed1bea1a3c25a82130b4a21f23a9c019002a005c3a989f706de54340108b2920ae42a42e986050b4e27bc4c980351112296452b8d071502268c4e68c490c424afc349868f0e5241bc25a8fdb0ae6169499d82190e561ccc7f68fb314960be441093c28ea7415c85485d32a1a008459486050546006400b8015132600d4201875300ea0dcc1b88dbb1112035452c8a611a0e2a044d18d490c423104349868f140e068c25884df2182233c62e8929122623940c180e9009e07ec0ea81508ea700644f193af2166415c85485d32a1a00845948605002e00546dd888901aa296452b8d071502345c3108c41140e137c524875314a21174abd906318a241ca3a9c6050ea5310600c93af2166097c9568c410769278e82b90a913c6374c9a649e3a0ae42a4a8680211652181466588972a1a100c82b90a90ba6008459486050b4e006400b801513de264c01a89e32086222452c8a631cee268c4e687610d1e12d439b8df50b4a42ec43e45d3802e006400a85d31e6541ce8399476a17736ec0d6888914b2341c3108a57189227bc4c9803508ae375403a905d20aa273410c84b518b9174ea8680211652181482b90a90032005c00a89ef132600d44448a591a0e2a044d192a70c422b14bab8d331136227c76a830b0b6237544788925138649cc25885d3218216043e889cc8b4f54340108b2920ae42a400c8017002a27bc4c9803508e227149a6888914b2341c54089a30b4e295430286af25522b146e997571136188421a844f21663b542d8849d1baa11e423d817311f245f42e994428b4f54342d390b1a8ee4d7467f4f3394a2271600c8017002a2712665d33b20de494a4f1d057199642a22d3c019002e00542d389c514a1169ea8680211652182c23882a320ae42a400c8017002a00d49ae8e0f111229645408d530b4e27dc61f843d247e0f8468a84d507d657b403a9063061227348c5906f11864cea2d3d0572152222452c8a812a1a00842388ed508f211ec2d389e31827006400b801521664ebc133819d00ee116c79945a7a0ae42a4a86888914ae345c52c89a31aa62a040108b290c16005c00c8015008a27bc4c980351c1e269499d8cd111f2425c8598c13086a113c228849d1baa) (q (ReplayFast.packedGroup 6 0x4c65dc8369171d010609880408ab7156c5ec50f187e60ec2333c6670f6614a487885ef1f61499675f912b1bf5498e5be8ddb16fd487e0498015283613b4ad94f918e6e273410b878c9df33be424b87270136180271bcf910f450b3e02a873d07e6097c1de82cf0632487a6c6c66b1c6e04bc6c6521f84be487a930c01f0e8657e292dc4f10ef5494639e825f077a048c4549730a20f0df41bf80929f7703e41f383b09e830dfc07983b49d2703cc0494d9d905a0b1a37dc6f90df530c61fa867d21f52ac655883ae8ac71eecbcc89e70ef2158c02a46fb8df60052392c7252a6a08b41c4c389012529360f8801492df5c4c498469d803e1d247fb40f597720da43a887cb01ea1ff46ce88251822110c74a8a6f12da3d04a2e40f581ea1cfc1c6877509f625bc6088fbb0d92441c34e90be92df1cfc3bb8233177225bc5ae80130d5618d407d80f1149925be5dc84430e7e1ddc11980f516ee48f45e48369073225bc6988cfc81eb1cfc30b8e930eea1ddc27d84f304ba094c03e809301ea30c431a4e9397721d443e587fd1b3a20946088e951d2629ba91ec673211d3a4e4bc896d18223a4c91e866f13cd48f65dc844306d20e341f6839b2d82035434c93c71dc53eee39f87750eee52fc53d8a930bd21fd24e4c38d17fa27240a84e29871a0542524c44d0ffa3bd461a8a750ec22bd42388f2b037224ea4e4c38d17fa3a4c86e8d830712024c3378a4882a31cfc86e8d83201e0e24279809281db05440a980b501d91bbe1c587a71fee569c7dd42a784861cac6a68d531c521d7c153839d0b62136443d89c88aff222452c8d531a0e039440a86ef005e35f443d857e8ddf039403887590dde0e7c0d89202a2d745ac44d52138f6e0fb433c8894a3f72104ba3886a9fb31cac39882809f1b27ec5bb85cf184501d64cc8a6f27222b1403a48ed813623b226bcdfb09ae318a63ec37b086112663fa85e90ff1025e4268f8c806b0dec01a8c75012d00d61bd809d05da54d42158483069a466401a83b507624374440849904ca41bc3a5865d00f63f64214859891471fd43fd85b90b31126604e837b21ba2204329826520de1d2c9f6807b0b323f6201ac37b2a6a0bb421584832332122404c80c9036e040c01a86eb195d025e1bd8097075e0ec4664842b086207ac63e8014812f0dec1f4921319920bbc1da88810e96024c94680c9085a126400a81f31146025a24cc09b23f61262909c42b0862465c0f59199002a47ee38388930ca131f606481b70206067432e86fd18fa4f3a8fcc44d264d47c61358d1ca3df4a041d486350b7e18da8efc4832505477633b83f501fa05b28eac531079e50da618c6d517b12936318909509f63bd46188a4c80330d7461187fd0031473644981c4a383085c39586ad0d622864478920319821d7cb45838f23812866b1c88151431470610b968b06ce5bac13f46a997fa302c3ff86a8a37309ac0858cc4a16b42d42165197886210ac0f58498a30f38d45f651858916122400a51838e1200528aac66f216218d484a914381ea024a89fc3671c3d44f67d38092a27730145d28b772c122ee289ccd692601448e39e8da50eee1704925476586f20fa43b28880a23f181495386210552038c06c92b2a1ff0bbcbc2501b8e6a406a872d49917694346118842b04d640ea7e3d46f01323f1a186c4f92539093e127830d2cf53f263a482931f921e9285dc7470a5e42ce32786f31f63194c7d8864ea1634f1ca3450ab83ca1c9a854c63527e64fc284bc7770eea098427d807ca10303fc36a8634a0e71cf43d7906ca0df0c74132506d879e109204ac7b1012929563a2884b14aa2692831c89b1821417e87c8aaca0a70a241185051909a40de42780149fbf1abc5ed4fcbafbe355a7d9d49d0f56025c6ab4ee18f4a0e2c42f409783e63b8204ac73d27dd024e0498097012a00527c9c6af1b6534267c98d089efb2f647a2c6af1ba515fe0d8857e9e672f6476ac6af17e539a65ea86af17dd383e2d58c229c0f2ec45ce8e2316a937fe38387090a524a8400a4d8187ce402268ac36f10d621b42fa8f452a2a49b46124ccb86e20dcc465857d1fbd324610f8298988303f461fc671228d304e302936a965337ec83c84af0c492aae246848f2272005252ad0710ff5294e4cf8a6880870fc402887bd04be4fdc93397991b4a0dfc276804294a3008452887f50fe64eec03d93b694a300844118825276e4eec3fd4a4b80420d14abc87fb10464eda524c4f3295d281e01c803b16422b5a4fbc7bd1ad927be6988cd91a3a3df42a4471b8f722aac27c92210ae21c6c87649c590ca12aa4c9c48f002923b604e849891471944333930a8c7f0fa41d843538b8218c2022c6310c6a170442d403f8e82220201ac37b033a54d424c849c80333f2c8289036802f0bf4877977106aa45d44b2896111a225043978248802b005400b80192a1a49dc1a98fb3006a4cec00c950d002a005c022873d239a20e470789a5149600fc85590571b0242a223fce1d1d9e06c43ff8c21107a23b21a9c03f2156005c00c8015008a00d499d8e0f2a1a269452587ff0e5a415c854888b14b235343ae82411cde37fc531876114be290c4f7899306ba30846118839107a16a499c94df10fe14ec1a981a9227d0d4e00b8019002a011401a933b1c1e54344d2802126ba11c41f18c13187d) (ReplayFast.packedGroup 6 0x322439a97c0a313300c4428a571a2e312452f8d3117ae050c5f28b3b157a4124759964d0c86042c026867b0a0e103468e8b7500a246240b484cf2de944e6371811d209115e609f88210ffa1cfc2b1867323ba48f445e8c110f7644e40578b8f0e3a08cc3bc84cf17e62f6435785788e3b2fcc5d28bd90d5e0d9c38e51398f764f8c5ae9139254a1abc44d8b8f14de3b2429b52a59706113461a907714dd44e65c08bdb22722d3a91ec6730f7622f433191dd038a485a908d68f17ad477633987bb0ac6209477a86d50cde39fc31a8045117a070c87f80dca3a3272406e51bf8f7648f289cc0e5227138a606a92a68ce7208409f88bd0ac63bd40d087fd0ce6156c5ec8bf318221abc5c78c11113629d43b08a71148630145bb8b3f1606308c22692d506ba11ac2e7884314e6533425546738ce61dbc77a866f1e7919ce5c78e290cde037207ac13f17e620843fe87b9227a19cc71480f4a27b4cd45ae8c1117b21abc44d844d205f1b3c5374a49904204fc45e8563104a3bd43fe8c710f7e5b045c78c11149239fa638d02f18222e3c5f98b7718e22f62817d02f1821439e05a8b20a05f2c0c5608b3f180a2e3c5f98b77174a156c5ec86af06ce4d1423d92d508f24dac06f8841205d1e4631092bb055d15e63c88578a14f29d406a8761220a3ece0fb84aa9d6b36f45df4563917a158a73fc6d522a939ce5cb8be517be47445d54e4384b208c271ece732279224e44987269c2f19e499e45639cc2158a4f3c37b0e7e0bbc12c8f2b2b0a465a2b1c8210e7e385c1bc96dd07e6097c4f385629c2f208439f98051d525b726dfccfd16b935d6a8d8bd09a07439c86f80928e4b2ee45ec8b5d171e039489846cb9d36340a248d54d1ee510161299684831f194432b86610a6904fe410802101a62302082c6031cfd034e41295c301a63bd4410873f020a063c3518e731102032c38984690391041641295c30e7e041404993190b2e4bfc8aa80730f5a1e5c70b4105827e04141be8d82827f2094ae188230e7e216c76c80730f5a10144404105904a570c77a86a70d46550c9da87e30dd6005409f80732f3a041476c413f803e0a4c248410581a60084082866f1926037607a8b8e81a7034c365842881a7037436f8e611dea064401088250e7e1bacae186f10dda005417686a70b2e1f8c1c4872518de477ca9284351aae303c5c78be7174a36fc04980d3021604fc8b88d7517b136feac18233000935d6338915c8d973bd40c888250d961a9c2cb8d4f8712360a06ecef503220084410882526b203744604389870e0e22681c015109a36824eec66113b9186643b889b0c321d6a52ac74514fe2952675d49329e52b7627680928cd7297c52b8753143e312468b93eb1c36047443b88792e42422c7b188fc86ff10d4bd0414181fa0fd433b8057038238f48ee81e518ae19ac0a08add06fe13ec8f591bf0765315e8ee83f50cee38f40f28c5729b60502669c0fd2c0131568928b05155e1fca2bac57524e529f6349868f034612c462a49e78cfa279a50ac7451d8527063d99065045e04a609494648cd70fd433592e50e3e38f238ece431b7107ce1f7866b203e306c298871d03e6270443f95e08e3b3cec38e49c18cd6306c298901f03e6578464d8383070a3eca4ceca1507160f3c1ec94728e3b52743268f088213042445f882f2b9222fc084958100421c741f983ed171e2e941b38ed901aa24066698c108e3b042433788948ccf429c3b144a198162ff46088a7d1c39049e3da83ed024d0af633b83f72515042608483f700e619f4945422f8cce356a093d18d1b5a0c54134410980424c04084822f117e560490880730042049c2508b8f17fa2f645ae80e519d6137c07282bd22622eaa15ec0e50c0634dc6df89db0e521cb462482bd2c7e340a250d58117f634ac5eb8b5b2c3e2e346c580e51b7d042611780730cc61bac6a781091d690af63da83851cf908be010812700e608bc4e0801f12021ed415e84a11f4114167218c34857b0084039822f1382007c48081271aea0af438e84a18a464bf215ec0730f6a12846ba8021024e4bfc42f809b133a0af428295970d4924060398d750f6a008409389011ac2026c04c885e9383007c6ba87b5293a390438e87a7051e4a92117c0731aea1ed401080932c660a243d2885f068202640398093051235d43da822f0cc627046a7805502720fb4166422f80e61ed46ba80932c66008411793018cf2124a908d21107e601cc91587b50e1e19e438b805529fe024c35084a18042162c250521187e601cc9158021024e22fc1bf870f24214bf66058bb91c9a2e941b78bfd019a5472976c3ed25154ba619e82c89aeb1d1c3a48092928b01e424a9744894312849c18d75128939062978fa0894317a442f97890132128472052e183860c6c1d68466a5bf10c4a9a82f2a5a70d2414f455d98222f2461e855d17f9293e61b844d149e29ba529ca530d2531c6357846a923b42143588c71123929ce0728a731b7137266088bd916ba3b54ad28a6f1d9237245c752d18e5632c295fc85110a60052931d26317094aee6888958a56b2f445438bd2a5670a244e052a5a54a217c04d8eaaa54b534cad1529f8af6504a62cc64f0ca631640f893cd0c6d4a0e5cb860b173149de5f3860b17e549b60698092a10f421c5c24ab383762acc216822d05e5))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ce3728055013a026c135932b06f20f747eb86510cae51cc243850700da326c94b825f075e03cc447956881e70de412f83af086a4cac049965101e6035401088bb2a6e11b420e84fd06221fdc25c87291232221452c8a5f1502287c3c68c031ea62ffa48ccbef17aa30343c0cd6925511b961bc8d81025e4bc4247848d1fae534ca398a2d05365b1404945d38a4a19a432a45a5970e30045e88b55286258545d842158be607dc39340a18e7e292c45b4017904215e46068c03002e08543c0813f17e22f5c302863d16762bfc3fe888514be290c05086ad0c82216c73b8c2310ea21ac5e384cf16ea0d5441c8c1110821ef41af86f50b4a1b942e981cb11ae282437445d38e7e174c525864e8dcb17f429285668b4b221430286ad1cee1694a70435f8dca3042050c8210af23034601821517ae221452f8a43002e1e043fe8c11014221b41af84710dcb1bd4797435f9042300c52f8a430ffa21b442088431072298c3b08a5718923bd400b8b3b15fe2af40d084a909460d7c5d186e5171a112456a8dec8dcb20842bc813f17e208545eb86050e7e397c60186e51f6d0d7e410873f0dea51345db9771273902864108ef5034230346088b3b15fe2af41ad88f512ca02844208e591042221409f8bf10c0a1bd47a788211e5e11c41ae8b7506b60d5452f8a1f14b2260c09f8bf10f963e4416d835f176e05fc372841286bf20e452b8c4914be287c52c944d1746399c39f8783139a0d9c72f8b8c8143208459d8aff157a3bd40d087510ffa303409f8bf106b623c456e8e59110a297c521886b0be601a44eb89cb1822298c3b08a611a9229644d18d070c0a1f2c05086df03b217e448c835f040e1c9c3558e77183a1a521afc6df10420d745ba835b06aa0d7a050c82116762bfc55e8ef503421d443fe8c0d027e2fc41ad88f115ba221452f8a4310d617cc03489d713960d745ba8c1114c61d845308d490c0a208c3e585f90dea246445b84711a2a1aac39381f7040e02845ad4d15910a29644d186051cee1a3c60ec4d10b012b764428a5f148621ac4d48a59134618142fa931d0b92172c67a87370e6a1a5c27288cb016e00ba3c0c821182219844108c0d17ae221452f8a43027e2fc459d8aff157a3bd40d087fd178e216c48c86f50f01246641c885310a221ac43680150bea072c72c47819042303409f8bf1178e216c4428a630ec229846a48a5f1486181459d8aff157a3bd40d088230ffa22dc238866516b61e0460e91cf10da17d41ad8e5903f602862528919171a0394050969c92332af459d8c6314ae312452f8a4315fe1ff41c6825f2866115c68a8ba28f0320845ad847114c61d8448c81fb095212941ae878092332084420884316b611c4531876114be34c459d8aff157a3bd40d08c251cb2318c2518df919fa1e063c08b7490b7181435684db1ced1e0621a8a571892208441288230e7e1b942438c8109125bb45d181391fae024c1c4825321fe0bbc42d90d1076a2e32372ca571892297c50f8bb7086e2e3412f841d17463efc59687870f065f021afc82116b622dc238863d16762bfc55e8ef50342208c37281d303ba12940a6843501aa03945c6825f2ca2470c1da8f410f02422210ac0170cb2005c2bc813f1dea208c410873f1e7a13e427988c111020d7c6a78535042a1e04383946c8f0304fc411873f276e294411687fa8c83181435685a91ced005e4108be50af2303448c8b5b027e2fc43058c031dea1ff44038a5914be295c6838a431892345c66880171746314408a84d50dc6191c5e38b5b022a2cec57f8abd0342190471d8bd70f0e59aa00bc821180604fc5f88579181a2f9477a88071822297c5218a591a0e182c59d8aff157a06843fe8cd1002e191473186470dbe1b8c5e3864117ae59ac41c8843289a30943c08bb68c831b5454f401790422f9448c8b5b021e044c2bc8c0d027e2fc46018cd11dea201c531876114be287c5218a591306354c3058aff157a06843fe87cb0c8211c46088487176e3f9456e8b8d086e4ffc1b48ddf081e1cdc00b4fe59a0e182c59d8aff157a2f5cb358843184a56ac3c080670d5a3e4483f4add86f2208477a873f01fe38f4b28825916ea55141da4641904215e4606888510422f9448c8b5b021e044c085813f17e2300c668860b16762bfc55e87fd14b2297c4d18a43143e304456e886b10da5cbc1aa8c251bf61cdc6c487890c82235c4eb90a495bb300c668860b16762bfc4218f2f11ae1b7c37d8fe50e1e1c444eb8dbd0c86157c28390a518462dd43de82e10ace0e1456e50a58bf2168c2d5868e983b3d5c93a4919904204fc5f88579181a209477a820703421ff4b2b814317ca182c6018b3b15fe2af43a88bd7110a296452f8a5714c6341c5218a1f1a2e1d846688c1123122e8c8ee90491d665934321810b0cf6145460e8b7524ea308c42192470bf224644e981db039e429260ec05118394296631835b09512466824860b184a24644d390a5005e188c35684e4a3bb2e8c66889831a0e182c59d8aff157a1b7c371966b1072210c797944d184a11c45db87810c8e3e4448c8009030202d493286ad0c451e0628a878124a60dd41bb8dfaa3132f94601888514ae345c6688c4914be287c5218a591a0e2f5c3058b3b15fe2af489c966b108623f4474918923ba511c3c38e3aa3bb345c668860b0c82) (ReplayFast.packedGroup 6 0x1fda6c6cba52b023e7c6084d6f8a5e4c6238fc1f322c2130436885bb220e1c7c379879511011c7e3319081195e4d7c90741f38cc608941fa930f03e64b94a6d80fd0e3e1c2c368910522c250da0f9c2250cc622fc45e81f3307630c402b8d6f2dba0fd40978d3525e255847e54d6f9862198cc1d88bf117a363473092c283e7089445f88bd03e610a48818e8518222f640668d6f17e5440e0f98429117e22f45ec90e998222ff460280cd17e61cac7e4c6af142107ce112930f117e0fd445e951103e61f140398bd91b222e941b78c1117fa2f246028bf310224b426c8cd011e0107cea888225117e4c3c45e87b503e61efe6088bfd174a36445bb4225917e1efc0a888bd1b1e1ed45c790e9044a2e941b38c1117fa2f24602844d10223f2461a42258cc64d047ac86f3044943a645e8c1102a222f43df8d8f0f6a2e3caa6951106d22ff45e48c052fba20447e4c72b14de2be47608c3d01aa1d6c267929a9b1f22f40a88abf98222ff4524cb8f12c7293c5bb47bf917a22fc60888bd0cc6054445f80af23461efc5fe8b8f16ee55042268243094242ec480c7452c691efea8896c1182255343df9835247d1efe53a876115e9054633188bd30761efc45f80af02a21cf485990bb0a6236ac52489010d561c2c9e38651025a322c00a94c104ae0a4c3fe97051d12544441c896316ee5b042358c1092c72d7c2818b8c920322fc45e8663112a1cf485d90b30a623b8c4b180d501f603c437b90b1002a530412b87fd1f920d944808b8e94931efc331983b015e054439e90bb04c65aac65549638cc619440ac889282a3198c45f88bd2dba0544375981d0d7e01ca0a8c15118e21ff4961873f21d105460a892c28f7f198cc1d8057117a1eb445f88911b1e042c0978abf12c6324c524943f30121efc9b990b108e25b04189842e92c71eb433188bd18222afc5c796dd25862e9439f8d4f089a0d9c84a84f30d56258c3bd4abf917a1eb46088b8f117a01cc5bb8bf317b21134357889f22062afa9e1ca250d123ee28ced19d1f294f0642196e6a7772e643578b94a76b0d34b154dab9b5618029d9c8012e014e969d28bd2a23f1abc88f53b196a203945e644b7896e192a9d7c7b51ac14e8630586e3022619129cec6f329694d0637b9340a7371e3419a8788a3d70f9c8f551838e0e460a7b2c6b51ec94e263059252a2b3181426f9158a707248409a83d90e8e1eaa836c7010dfa00524e3c371138d04a6329864f025a04a48365373a6e607a400d5373ad8607a40ce536d8cb24d9e298864ea6c3375403782450ec54d662df84fea6af019c2d985ab23ba40ccbae535389be21dc6788dc70486091411e902711ca37542d985ad0c521534072804aa69b221461388d8a697199460d533d8e56353454089cd00060e3c44e4e7d889a4aa24b1c2331ae5049e3da8e7d12c602bc1c1837900aa049a99dc4f921da45268a493c69a071d1468143ab8cde0eac130877326734f1c31d52278eee425c13082591cfd3fbe23d81fb09512b461f495c106f20ec418d8ad1245643ec132801f198a3fbc27f41c187d22b441bc82bd19a647b402b831b0382489a662c3e906f20a54662532786f24d2c4408747012533161ed8cc5264707bc09d532186f231d298dcedb07c538e67d58092942f38e450b422f8f6608ba4b1c38512c54c66883888093df012439e8d3113de3fec67e5315856a35442a45311821e0364491c6251246053a985c5292ccd35b63dc8d6ca60303dc44052ff826a31aa0f3c73f03cd4bf67e0965124ce4b9e3a080928cef19dc44a52bb90f21e141e352a581ee360a30ec23d0c3a469293cc28f070a0f8a932d10707693c069788f5905163c0291ec6050d261a3c7778183010e1602918c25d1931487e37b812d1a8d47ee0718dbaa367205422482452365187643b887b0c39477e4a68280a3bb41f43ae875b047a135a8c4c7470e924a323cac7952615445677a9096a1a3196c9dc50a58fba1f7c41f883d22293b461b788cb1bf623f4a8a8ed0a113451c36980fb212a048c85894c101e13fa60f894869fcb19c47ebc635212a03c27ddc6010bc21bcc3274f779f721a1444d4f598cca407a4efc60513bd3d3e29e86209e9354a4b9a4a7d804e29f2644c11d191128660338a188c1b18349734f418e56604248ec0e312393cee07b94d09e3721e4b904e9d8e5647ea319c0270c65399e0108f1a9c87225c93c4e098e5652b2198c021066136060f68f589ad3441cac74a559096295268ac7331e91124e01084929a030e0c68048e18326238264dc37d1c8531b61bc8fba987300849fd4c1d8702477a56ec3791b012b564258e08870b30e407b410780423fa207bc383020d024e07b8092831b06340494187830e024a0c9c193012504d609a809281e303c404940ef81de024a0ccc1990125034606880928197032c04940cf819e024a064c0c90125041e1c28092816702cc049401d803a041a0cec01d0339067e00e819e8037006c0ce49958036067a09cc01b027104ee00d813a8e132dbc5aa8cfd17811b965e88ba914062652079c37901e61c243838d5715a903ce1bc80f30dca2b561ee8f3b1eed1b962478d5681e71b94995837901360274079852524623a7490f8c6d04be0a6a079c0f3026a56a47544a4b96ea33f45e34a0996d61abc5b349199f0a10f45d686af1751)) (q (ReplayFast.packedGroup 6 0x26ec45f89c116ba198c0e28b771792304459f8ac1160620f441f8bfd068217ac7e249c1917e0fd41fb8cc51382363a881c6052281056e0ad8d5a9fe3315c4404fe791023b6462bc7470e92024a4adcd4d1a0e256c3af41e1822607824bacbf510762fda250c8bf198a1eb44ba802109423f9a4bac8bd182233143d688bd17fa25d43da89bb2b02015c41e883f09422ddc1a08bf30f7e2e941ae8b8f17720dec62b8ecf1c3a1acc2278ff098af22f45d28bc914de29c476089eb1486376c7d78c2317b2133c29e810118ae2f9c93b90739bee2d727f8c8bd17922cfc5608b031d9e387435a86af086a23546318bd923da244c6128b5d03f601247f78999123e03b27e2c04906ba1cb45088ecf09ba137c5378a751d82247c3b088c9237a090446a8c63122630940fd80ec9a5352946024cc5aa5a22f4a524c9d8ece18da4bac975137722f460549758f6620eca9646a9980620ec60444a1a94a30143d68bfd0f661ed46088d290d5617ac27783ef06822e3c1bc86a923d6334c21a823309411aa6605872d17922f647268ddb193a31ec21a8fc48bd72f246088c0b02022f646ed86af18f62fcc53884292d7d13be6058bfd0e5a529460284ef0bd61aa41bc83e9198a25d2277cb5d17922ddc0248bfd294a30146088c0b107219bc1a0835d171e0de41f48cc50c62023456c8093099e13bc97b895313764c52694cc0b294a30143d68bfd0e5a1ed45bb87b318222004767959914de0334760875d1a5208cc5c783e9264e57027f3c8bf105e57240108109117e10a43df95109fab1eb47f8463f886a18fa142c09d050a560a622cc451b793f363db8dac8cbb431c65f42c58cba3f341629095251a18d27e6c65d0ca23f3427c84f318d61c2c31a80cb1d153f3632e94a90ca10b1616286371e7a02b494642c5912e13cc27c86ab117a4f1c38582c5286d3f2e1db82611a7218dc1d88c8f89e6441a1dbc3b3191e0eda003c0eb000e586a791c509096a463c0a385489d571b8437188fc9c771edc6b04d7b87123a2a31fc3790c7d338641c88671fce1eaa647c87f1e46441a36eccc708c61b7255dc74325cd1b7636e8cc70246098455d83b510fe441c59ac4f30ef52aee66382610dba048c317877b2e6e4b9a4f2c8150eb91b5629486d48f2b01ec41589e48dab1cf43d787a71c6e08a464743cda0ca19a409690730c9d0d5e45d8b8c867f2d7c19f8b8b06ae2e1c5bc8b45110e1b5452b8d1718922e2c13b8b0f15220f345c081150c1649ac9d08e3a879b0f3437a8b8e879b297c50f8a5718921e54088810d021609dc1e683c310f233ec3c643cd961e2a445698471171e11e445b88390f1e3cb42838a45079a19523cac27707920f1c2388b8f10f21bd47978e1286af2e3c5bc8b5f168a0cfc5c586d50f2a2cd45c6888719c22e0452c8a8106ae2decaa68b2d2552042c67f8b7e86af2d1419f8b8b0daa2cd45c68b7916be1e544438ce117021bd452f8a431576042c1ab4abb95762e24425874519023aac1c4888095771e745af8d7b19020054298865686af2e2c5c68ce117021bd43ce8a630ec2297c5218a59144a2a045878a9115a63f345c48fcb078a0f24541835710f209ac1398fd5002a072c640929f274e2aea7eac8550a621eac39e8b851d9e1abc9b68b7e9f9b1e74425874529f232042388015079209ac04b4fcb971211c45c6835d1b1a20e4b674d8d8dea22da670ca571a2e297c52181150c1649ac72893a10472141c36f8b8f19c211c4a7c88b7171235ee41c8d6f86ba5b3a670ce23022a298c3b08a59144a2c3c5488ad318f20f24541835710f209ac13989a5011630945c4896518c64a7c8e5880d0fbd2cd645d8b8e8f2b0cfc6218b8a8dab2e0c0108b8e879b19845be434f8d5e3b1a19fc8bd171d0cf61b28d8284af194486d81350e823b0a127c2570e86015409c809b1af61eb487d877707f20c64a258289049d0b162838055270e04d406782c518222e3c6028db91b0629bc59a8c0a858b1eb439e90fb28f60cf41fc828d04d30974164410183e6198c15081010e161b4436a8caf286e45ec8af863682030a8445f81f300aa22f48fb91f301aa431c13484c109fe01e403d81011a5a49749468c6b19ee51ec16287b52a460a34ac082c925ba0cec2179511067e3042162c2a1117e22f455f426983e60a848f991f7224a22fc33188bd26f2194c38f86f30dee01e403b81c3002a4f3441b84ff25ee007c13482c5112a0f3444043419822258c5fe42c581aa0154448834f26aa0a2c1628b8f2a223f541a087f72b0244c4608434fa18e03543e290cf1f9a20e44278a0f085e0d3cac0833f2a211c7e056925d2cb90cfe8988b8e8543198c84081f300aa0a849bc86530de61bdc38594ab002a47cc9e683e906f235dc19f87c5052e5b948c493b50f550cfe145946b067e0b1412d825100fa13bc09a42a1917e198c0f988bd054235dc682871f0f2a1b44b6e8ce1250200d2670c8bd0cc635dc45f8d0525851e568fb8ce123e51c7e33182a12176441c3ca871f23e51e5633190bb220e1b4427f86370e3f54bc04942a18cc607cc02a88910e3e52ac31b8631278e0a849a08795264e1f123cac3792cd25e9c14582872b7d0a86ace86d1276e198c9e388bf117a224402a93cf013602643ca8d6f0f8a14d476e825b003e544415082c506a2363443083610676) (ReplayFast.packedGroup 6 0x1fe42f4859882b71e9c1138e3682a310ac708919706921e92063c42b090a120c00a408d917e056c5c7808d14e2290c5378a1d1816011c6088801018e2f9c0a88bd9044a30f47ca8c050e7a1eb44fd844d239a43ec33e907716b908965e48151018e2f9c0ad8b8f1822023453a876114de25e44b68c0b089a1b3c5ae822516ee0d041ae97fd266a12ac65183671bde069c31790a0844b05440468a6f02b62e3c608844d0d9e19fa0a8c0c717ce056c5c78c11181620040468a6f0cde05445e4844d044a60ac5d2836715f2035476c911d18961cb45fe422598222ddc1a08f8f09f243b48a48c0482a3031c5f38c0b011a29bc50e8f95180a19bc0ad8b8f182220045388a4313d625e44b6804718422ddc9768ba506ce05445fe81090e5a312a0a8cb8f089a2e94719836716ee2f9c5608b0330762d7434c918b022a0f1c23c918f041a4a8a063cc0b182220040ad808d14e2290c537896d1d82011c0a883ab0202089402a80c713f61cf43d682c50512094c9748ee0818f056c0a88c0b011a29bc760896d075608945c780470202304422680550cc620045388a2912f230140638a8718d63c5cb7882d102160d443dd8f7b058a2e943a1825328962bc411843ab971e30443318801075660ac65180d51dc618dc88e870b099e2ff475d935b18090eae6088b7706823e3ca638c0482a3198c6058c111002056c5c7808d14de3b041d58bf302a22f2425084ef17fa60ec89e86d5258513be3318e6f1d0e2dda250cc11171e2d7422686ce82a30eac5f98bd9171e3b2429d8c3d02a24b6c5ae43ab97b2198c5c7896d00e610a4985951102622f242218c3d02a2588a150d7ed1749056e0238c0b011a29c4521815b16ee22fc6b78c1082b7302c0468a6f143a056ca2487bb0cf219f433182cf17922f9c7ca8c0482b70fcc0468a6f1d82302c5fe815b240a2f246ed810117b1056e605808d17fa29bc50e8ec102b648ac1508bc91bb619bc5ec42a18cf248aa0adcbe7180a3e54b438bc8811b12841d588bf1822302c5fe872d02b62f6433780472d7e0dec2778f2707e648ac5e482a1011a30145f38a1b1b1113be45f8c110756302c7a9844f17fa1ffc44d81b109425afc1bd872d02b62cfc5608b03008e2ddc4fd8a41147e3b04512808d11924d3c64f83e9046e375435d857d0d122e9462e8373125d128645f9710875722fc6058c1107563cc45c743ab98163044400815b17b219bc023862b0e362f24a248b77094230843d6873d21f630c45208a47212e35dc5ae89550ec20eac5d280491f46369468e951109e613ec135883523865bfc04944a182b62f6433792c30eca35da149c113021e30aa0adc9bb1816200444b861702b5011e45e8c0b1382225c400829317b2011c0adca0120c5011e45e829317b220e42508cc502b6302c41f883d138213bc33b8b8f14de3b040238b77245619f433c8bc9059e376c5fe404794ea1d8453789eb117a0a4c5ec815b1c9a20e42508cc5181620fc41e89c109de19dc5c78be71f4654442148bf30d5e25f43d187a50a0e09ac0238bfd186241ca023c35d14e2290c5378955100222f46fe872d14222f2443a8d1d099e19e42f980470ae125f645e829317b227042778a750ec23e8ca88842917e61abc1ae8a6f1d8220e42508cc502b6302c41f883d0cee2e3c5f38b3f16061cf43a4874717fa02cc6fe8bc91c4e325c8de8b5c852722f441c84a1198a056c605883f107a27042778677171e19bc44a829306de54444be873d0e921d1c8f78caf17fa024ca838a6f0466561a4beccc5107212840ad88bd181620fc41e89c109de19dc5c7829306de31cc43d8be70cde22541fa8b5d1a0a2ddc1ae8b3f15822c0c3d1850712fa29bc4f58df692fb04544008e5d113a1ad4359844f1362318c4f58c250dc6192a149c8bd10721284662815b181620fc41e89c109de19dc5c7866f112a0fd45ae8d0516ee2f9c1dc8aab133229bc7d18c730c1632bc3d187a50a0e09ac149920912f932be39e87490e8e2ff404992071d9d31cea88837b117a3f9c5f94aab917a19bc44a83f516ba2f9c4bc829304d61e9439487490e8e024c76c8c4a8cef22f45f38801167e2b045818f31089a0d9c5378af912f203546f78c250c5e3b6462587290e721cec3d28dfb04d65fda317cac1160639345ec8c73125d13be45e8ba51382225c605815b198a128441c8677171e02bc6bb8b5d0cde19e438b8bd9179201543178b7709de27bc5388e5d14035afc3578eae8cef22f45d288971e6211345378a710cee14ec90983412ffa4cec3678b5c8cef22f45e48a010cde19dc9768b5d068227bc5bb4a01917a2f2461e9659015e2ddc4f78b5c938322f44ddc8bf182126c64cc8a6f1fde4bac44e4893955651fa33bc3ef0ced18be8c693af051e0fb46d6887f07b60c5496e45eb8e7a471a1fcc09307610a4e5f389b11749093e43f87490e8e024c849415b8942056c90b4229a20e3a2a0adc8bd117e270466284a110723904608866302b617ac080873d1fea1e948ea8dab052632bc1e983f923e64f1c11482c5019e42a491342298c6e08a4a6090a9049d0fe61e9928d279a087c0f28da50c5e224a149c70b0dee543c8f98edb051a0a4c04983f88bd7356c6668ebb23121c2c8f9415b894233143318839038a056c2508cc5107239042f5873d1fea1e945008eec8bd7))) (q (q (ReplayFast.packedGroup 6 0x502131c3ab1b7d07e6046802d17fa22fc608803517922ddc3fe86731dea04fc3d68c310c562fcc5ae8bd90d5e27bc97c401d96ee0d74046802d17fa22fc608873f006a2e3c226801d0ffa19cc77a88250f5a39fc131900f1e2e130441c8fa0803b2ddc1ae808d005a2ff445f8c110e7e0d0400e81f906620c3c5f9842907d23b62198c08d005a2ff439f88bf16ee0d745c78341003a07e401a81f31822015c19880d5268a0fbe7618ba487d310a435f83bf01e10cc6226835d08d636e42388a750ec212ac0fb817102d222441f7951f0ac21dda0fccc11171e113409881f90eee48cc4488bf3061e36e4853927e861f1aac3578bd909e603c431a41f984661dc46aa80af2d81007601a802d17fa0d040f98be70286023445f8c11171e11345bb835d0e7e2f2402b900f1faa319c3bd8891180a01dc18d830f046614440fc951102625b7464180131aaa254c4cb86ab08e20abc255826b03ee0f6c0b880f7212a00720fccc05171e30445bb8ac116060cc43fa8bf31d8620e45d2851f0b0609dc23d81f90f1d0d06046802d17fa22fc6088b8f089a2ddc1ae873f006a2f245ae834118ce1dec18d830f046633f44a98d311aa6320c4cd83992a22128c1b28dc086832d74046802d17fa22fc6088b8f089a0d041a784f31a9d0d3e5ec842901ca1e045f94341899e22fc6088b8f089a00d4a88813106822f64aee80e523c2343493f8be718be2fca1a0c4cf16ee00d45e48049011a00b45fe88bf09e603743d68c9311223014b6e80f725fe4a5c5f39277021614444dc864683f3113450d8a21150225fc3b08db91e3612ac35a81c1926e07fa0bacb5d16ee39345f38bc917b2304460280730a222fcc3578a73171e0fa41bc932b246a4a5c119810b19fa2544323414197b230440398bf30d5e2f245f38c050a222e947268b77167e2b0458196dd02820dec1fa8175038225dc6838a811f02392a0e0c87904ee3c6c63b847b08f223f475588411da505d670d8c87143505065d28b7717b230440398bf30d5e30147268be7167e2b045818b8f18e24d146dc88171032039c53788f112f23c6c150402d937600d45e48b7710221d440468b3f15822c0c016951102822f64066817517ce39346fe86b90d5e1adc5f980730e8a07045ae872500923aa45d2836f22a64c44397873118ba027c6ea84450ccd07063a88897006a2f245bb8811005a05040ba8bd917ce37f43578bf300e602343a280cd2a220d043df843d28fa2e3c33388390466234c2ab960082eb00d40f98663006a0334a888897011a2f245bb8b5d0e4a01243df835d247e51f46bb8a6f10721f144aa89bd0e8a4c520a0c02d2a2200d45bb8811112e1d44046866f0282133c89283410f7e10f4a3e8b8f1aee0fa41bc866710721f1411981c115a20ebc07f953708da0c4492587f682835674337802d2a2200d45e48b771022225c3a8808d06821efc91f947d171e35dc1f4837914de29c441c87c512aa290c3a281c11b7e308c5ae8631046601249e386d1075e492c67093b706221fda016c03517921d44046802d02821d140ba8be7058a07e404688970ea25674524837b09de38f47d3807900ee0bbc41b82248283225c01a87c5069e56740809277157e19bc01a8d77028258421a7cbd9085243a20fcc745109a07e2162cbd908523b546fe41f9907202345bb8963171e0dec71e82ef06ba4bcc21a80c71c2105d63a88bc902022f64214855b069e2fca016c08d006a2f2444b8751224a05d45ec84290ab643a4a17970717e65a343f986af109a397c6fe8015005a2f9c0968cf682eb133c04680351792204444b87510cde04045f381f905ce0bbc9e3863502ea30149b88839160a024c55f417582ea02320fcc035011a1d440808be7099e2f2478a883926e230140bac7451cbe2afa07ac4cf0ea22f241768f151072213cade4035858a2ff445f8c1110222ddc29d8ac1006a31ec6a68a71147e3e34712403581ea301416288bf06822e3c5818ac1167e2ddc29d8bfd182202343e5817506f620443958679000642dc3ad8233099e07e444e8435075e22441fa92211c2e15b401a9307110107e65bb835d182220446028b3f15822c0c5388a7514861d8461088751f1a210c2d485f913a2274c47c8c6303f21144255417586ba20443959511087a48fca3e97e914de29c453488411d82290c66d8003216e1d6c43a82370b5217e44e889d312ba23e463182db08ee05d420944ef86f638f46b584a103d6006a250c37b1c7a0bbc62790fe858b1ee407a8c050cf22ddc45f8c11011a0d7439f86730eea35b43bb84cf00e62f641198bf30ab61abc1628ba504ee1e421d5d4d512a50b163dc8d77266a2e3c5ae844d205e36e207ac0f5058a22fc1a042c58cf21ecc45f808d0e8a2e3c6bb87bf1cbe544207acb7706ba02343a286790f6622fc60880f5171e35dc38d8ba5058a1ff44118f9f2a224a041bd89e702a21f943cb927a858b2f645d294a316ba1ecc35e8777099e09647cb85070a522f9c72681150c8e27a44f88d0712fe188471186af1d6d03d604687450f6622fc60882c5266a03d45ae86bd1ada1ddc2678bd9046647e44b88d11045e34dc5f342c58f6622fc608844d16ee0d740468745174a0b141b395112d823e7c7278d54858b02343a287b3117e30441a08751139210a438e82330ef213b46a742258fea) (ReplayFast.packedGroup 6 0x743a88109224a550cb0990d32cc2415c5f380f50ffa4a24733432fada2222a0d2d6c30cad059e0b3816b0cf6015a003cd5308863b5c27389831502110c29b814b1ea649bc44f8e950b66199c35a802911ea259419781810d16250c46a8913034a185c4088d5306d227342b08c0f16062ff484d839b110e12ec25980d5000e297c2ab8cd921aa2f22273c1a50c2e2a04221889f1d2a16cc93786671aa6361c01496b487571cfc91941a5834a052c5ec8d8700522a042218f530cce260c6a983692de624944ae832f07362a0446c8443113e3a544c183690c36037c4e6818503ae5c9cab3867705fd0696540844302964aa45ec414b8a6e199c4c18d531502110c1b4838d08063a5444f85b30d1a335c65d839b1ebe0c2446a88f51256244c4a1896502963d4c1978173016e0eac0c292a90d16459457189cd02861d542b08bcb110e426c0d28735267e16921d5c08508ee45d4b93414b9502110c44f8d531ebe199c1b48cd71d2a16cc65d830911ea25944c18f5302960cbe22183690822597c197917482972a0474a8d530d1a32ec1848443113e3d7c4c1836919ae16cc33388d5122623d44b2839b0c2e3d4c00388110d76250c03489ad0d1627342b0821302963fb427380370755052e2218d5315021a3474a8cbb0612227c7af898306d2335c2d9866711aa244c47a89650736185c7a98007128615844448a630ec2297c6988c6312921cd49ee835d21de12ac23a814b20091d562218d5315021a348c5889f1ebe3a542d9866706d2335c65d830911ea25944a189830c1622244e68a570ac2084c68b8cdf228a1a1c865909a8d1b2a0422188970a6e227c74a85b3157200845f786b50cce49bc631876508ee2bec23a8c250b8e39a44088bf9071a100ca5b873f11ea259479887fd1306354c1b48cbb0736320c8ba80d509f22a4c53684150eaa2f1456a88390d1a1a1c5f185f5180244dc48447659502225c29b80211d2a20445fc838d080652dc39f87fd13065c9c16887f50ff221445498c828eab1aac8f98e688e4b20445e7471b8e562f72377cafb157230aa36ad3c7221d14de45e85368cff0c24a4285608a6f14dc540967517f914de29b80210cfe354c22183690cde2f6433e96228a6f19fc45e8d0717e619bc331867d17b21abc29b467f9aa62a0422183690cfe3a5444f8cbb07361ff4355823301aa1ddc39e873f0c6a01cc40081f88cff1eec45e801c8cef02140c246678cce2cdc339c8bd167d199e05380a508862a14255463f90220fa2317cce52ed9049e3a281268b0740a43be45618eaa45ca2abc4f90cda18da1d5c44306d20e6c06a8db723162b846f4909b15c62bbc445803d14be33642a48adf09f219b41d58db8896712cc82c451f8d6a3742277c37925e2237c80444299f4e024a09fc0210d5604fc60786c308522e3c6e98c10827f1cf4010801d2b860974046813f246510a639e86ab0042570c3618261182248cc3fe813f011a36cc6074413802200521f4c88519da21d21d5c6ab0c750d063a080ee866303fc091430f8e620bae1ba892c85cb21fc1b28c8485671cb447a88f112ca232c2588dc3136d088e09783e3052e088c00a423fadca27cc1ee42238cca4d0210fc31b038601f20fccbed0d5e2f4a0f9c5ff09ee15c20cac73f2e322084a5f8775152613dc276809d13ea08920bacbc917ce30142888cb91a2e552c8dc8646828318d431880fb104e505206ec0fd1f9500d661e8a6e805b110c93f401d806a2f245bb808d005a2ff439f88bf18220074331866f0cfa1c3c38b888f1c9a2f645ae817513de278406e81f90eea133caee86210d5e1a845f940dd97ce2e3c3778d37099e403200ec08d005a2ff445f8c110e7e00d45bb801d003e05045c780dd032a1ff433988230f5a13f480692d510723a220cac0dd0282007400f808d005a2ff445f873f006a0654214838705de4a243fa82252bba17a46968fd51e8621820cac0dd011a00b45fe873f006a06543d6955f1fa906560a08131117e544406e8bd918222e3c2268b77003a082c01a8b3f15822c0c602807317e6156c35792a91b9211ac93f801314de07cc23a847701be039c11f8ec913d62f9c668907e81bb02340168bfd117e30440a08b8f089a2ddc00e835d0e7e098c3398195046629ec10f8223056604c4b6e80dd1aaa224474742b384464a243fa85e910c20d347a191db1275098e5c78bfd0f5a47420cac01d003e02340168bfd0e7e48cc3bd84fb032a0bbc1124195805a2ff4046873f0ef613ec3bb88910f5a48cc00e801f117e5b741c1822505d6089c1ed83df03de125a0a0c01d003e02340168bfd117e1cfc01a8bc916ee07e412c837d0eee1eb4448945b075e035421a81c3028203f46a790b116ba5b741728049193609ac68e89591a6235244cd8af508e2433469a41418e7e1dec00f91012bba4a24a9b401d811a00b45fe873f003a07e41318141085248cc0ca931884c718ac91390b1112209847e5877b09e6024a0a0cbf3011a00b45fe88bf003a2ddc1ae8c110e7e00d45e48bd90ab61abc13187ad112205045ae80491cbe5444b6e9397246a0acc537417582ea58420a0cc05117e304401a8bc903e605045f383790a224a5c085864713d2341c5408f810c7e227a131cbd903f202340168bfd117e1cfc01a8bc916ee35dc3ba8777099e08cc13181f31862)) (q (ReplayFast.packedGroup 6 0x35ea023c2a1011a0dec1bc8b1716260efc59b8047014e029423991511d2e12a21dfc2a106f22c4c1bd8b17014e02942398a8509510d3e2758630859f353467942a185420b3c59b42a1811a016c02e807f0102020c02c8e8b30160a84119805b01060174040805900fe605c05380a920c2255452080470ffe21ba167c34f05430a8458783bf166e016c041805d0102016403f808d302e0a8c05380a301520b3c1f6873d0f5e2c6c4438a5f148634c466c82b504d6152c8bf8507099e1dec3fe886f1072537a167c05b01060174040805900fe0234c0b82cf07db020c040807f00ba016402d980b229e357473742cf8e7a0b3a1dfc08d05422c3c02d808300ba020402c807f302e0efc5208ec11cde3a2c59543ab889a4b34b9642a1811a0a8459b83ab076a10d4b96899b14860efa1d5c2a1166e02341d583bf808e45421d5c3ab160e035405180a51482247c0a943ab811a0a8459b805b01060174040805900fe605c05380a907ea2b3407e8b1b163e011c4398a411d82376c59587ad22450a861508b3b00b6020c02e808100b201fc046981706a7029c054880107d10a8615080d500b6020c02e808100b201fc0469817014e028c052835330161cb44428a5f14c2298c6988d490ec20ad40a98b0701fa2c7c1d583af07ce2c4cba483bb238a3c621d5c4352e590d4e39e80d5014602944448a5f14c233646a48153160e03e4091877b0eee133c3d7917e81eb054c583408d811a1d143398b3701ea0b3c595434f846608ba167c0a7015208bc443823314be1ddc521883081eb19cc59b80f516760b1e05380a90c7d0b1605380a322cd08be4438ce320c10656b8c822f1b3a20843ba94bf032a16d4aee8cc72e8908beb71974281eb03d40468745014e028c4438a5f148634c48a8894b0569042626f8cbd22fd03d645f8b36811b042459b805b00ba01fc040808300b203d4c0580a7014602a4046826b056a255452088bf22de2cea046c109166e016c02e807f0102020c02c80f530161ecc04689bd148208bc15ec8bf167508be05380a922dd023658d80a3015245fc2a584df0a0e2c7c4d2808c8213221c52f8d310211066e09b9486821303d444182a3014e028c0cd82b520c209ac11981090f9208bc150c3b504c710d40e2422fa20e148c4d28b3e838b221c697972c82eb13ac31b41278e8a049a084d06101ea0a8c0cd805b00ba01fc040808300b2602c63a8109220d049e29787ab0c9e3fa4329410981aa028c052888b14b229846838d4902a62c1c07e8b1f02021ff43ac86290c4a1aac30283bf164d040605380a907d103d63d687af16362cdc3a280a7014602a44458a5f148634c466c90610a9a08cc26788310ef5034e39f82c6815f001c68d407380e61ad435988f480e7227c44d8451103623d201ac07d278e351200ec0350cf2023400e88bf182201cc2268bd909262fcc9548a6f0d9e3a1c5ae408d803a00d445f8c1100e611341c6867905462b045819435011a2e948df836717fa20447438b5d186a2be453780d501ae25e48ae80af180a1d141178be70d3204546258479078e41f44a48fd8815f01cc00e8035117e304404691bf17fa204461a8a6f1d8250d45d28367089a2be406a86791c5a4d6a039c01d006a19e44938b8e806b007401a87bb011a1cfc0398b8f2c4a158c61882ce80e700d4046873f01a600743dd91cd117e30440398b5d0cfa02bc249928b0e3a15e48084073806a22fc608844d071a034c00e87bb239a485c5f38bd901ca0d3c5dc813124aa44c48f08bf30ffa133c7ea8072806b034c5ec801d019a00d41f983f7038a0fb45c78b5d0cc62e941b38be723c211344dd4035917e00d40808b8e806b30440698bfd102200d402a801d01ea02340938ba52a461ed45e4922b0cc651bc5f3826b058a34245dc410181a6157201ac01d01ea034c5e4867d24562e3c01a8c3481eb034c0398bd9117e43a2069c8bf18220234337801d021234145c780d3186e47445fe40d3803a19bc084889507da2e946828b8f117e304404680f514de25b4992823320ea22fc608801d0cde042444a83f716ba34145c783ed174a0d9c537896d1ec211348c5932514e2290c4bc8ec101a60a8c5608b03167e2ff40808811048a47745f392772472252408a82a11fb22c82084c8bf1822034c5e4801d0f761ed45fe8101180a1cac4088be724ee098c5c7817514de04247608c4b16ba000c1b280fd04663a820bac811011a007444e97dd086a2ee4a16837b1f4e024c8784109803a1eec0808be71792034c45f8c1117fa204493b87b5180a098c5c7872b15822cfc5378a69187605d45d240f5821200745e480d301ea1d440808be724ee0af45c78c050e561ff41a98ba506f222fc6088175141a29a43ae889d046610d4a9f435381ea1cac28887510ffa19bc00e83ab06de2ee445f8edd0aca0d4c41b43aba2a624c426789671bee305c5ae42bd81ea30143fe82638e56144400e82a315822c0c45f8c11267a30d42268a1b14de5fa46b18ec1189646a43ad836706da134c58a410981ea1d440808be70ffa19bc00e82bd0f6a4bb491587451d3622fc5ae8055174a2e3c1b08c11022a0d9c61a850514de08cc4bc8af1059103d63378bfd011a3bd42bc862b04c5034e07a8bfd0212034c0464109803a1afc08483ab01190426129825d22a903d6ace86bf0cde) (q (ReplayFast.packedGroup 6 0xd941b78aef15b61cf43bd92ad09250fd61fa8ae702962bcc29484b315c6120456983ab007a00845758605058e2bec25d8aef0e7a1ebc71b82591cf2369225dcae3058e2bec01e8acf09662b5c2408ad3075600845758605007600dc01c888714b2295c6918d07189208cc3108623078e1d6406a836f15b64ab46d98afe89670fd457384b315be052c2058af2884b14a439e90c30f5e21543d39483084912ce2408ad306f22b8c1d5803d159e00845758605058e2bec0a58af3007600dc4458a591a46341c54082330c42188c26784df01aa2bbc39e877b1176124e1da87fd1d962bfa240c3f515ce052c57983f7267e281a1fbc2c718862bea01ec3f515ce2b8c1638afb02962bcc01b803d0dea30cc56f83f70f622bbc26f8a8c87ef2b8c1fa8ae707ee2b4c0a58af3090214bc37a8c3315be12cc2498aca89671bd4332865100ba322c42b828d1afd124e0108aeb0c0a052c579803700720394491814f09be246c5778c490e7a281c7c4848f133912060a58af30dea30cc56f802115d6181401b80390c9e199456580e51246053c26f891b15de312498b8a0687ef0fd4573814b15e60fdc205c6f5186504a63db85290cd204a21fbcae3075600845758605006e00f456f83f71dd218821d5c02115d61abc1d543f782962bcc26784df1a162bba1facae30c7a0b1cb1e8afa87e7008458143ed8de63d621e6c3eb1a01052e0a58ad3079a2b5c1bc82c715f6221c52f8a1f1b0a54a21e6c2c715f600ec01c888714be295c50f8c4927d254a21dfc65b1b2d052e58182c715f61dfc01d803d1dee221c5778a5914be295c50f8c492a521e3c50387290e6620e457b814b11010eae45d8afe8297354c1c080f715b6052c21b8017183e0b921a9cc43140d0b1e45e8b0282db427c12e8cc682a722f400e410981fa2c940e2805107e2081488383790e2a05b2080c88b19aa4512054c7af0e7a14a46ad85670bc63ec2053c371301902365ee8b531bee2e6a041c0990136031c8cb408187c60f741f5920c80ff1de42608caa80bb460ca71405b8d6e3f8a02cc047004a00dc6324047967e011c45e8b36808f016c02e807f0102020c02c82c7011a04240808047014e2ccc39f888714be290c8a888392f5a1fd2053c07f0102016c041805900ba011c811808d04d6029c054883b156e3182023c04716161cf408083bd02a50d0629483cc858b20ec8e741018ffa0402131c65b09f23cf2052c70b0c75028e37a879d29c502364468a630ec2297c521808d1646029c052915110722cfc37a8e9f116d02361318b1b0c7a029c0518083010201fc02e80590152016c162980b1112297c66c976d0a96141c04683e910721ffc3d5874516650b161318b1b014602a44448a5f19b2152c0238b0b0a0e14444f18b2e857b19c484442a18dba18e427d84f3001e4992131c0a70106020403f805d00b202a402d82bd10720b1404d80990542605c42f888914be290c438880104c50a8615e82a1165e212c59f42c5857a011c58582a1165e1edc162801528062cfa162c857167d0af60238b0b05422cbc3db80a70106020403f805d00b202a402d939f0f4a602c3a28887302e297c3ff94548543011c58580a701520a8459d888714be298c521876110e621d415e883b0ffa20441628b0e859f2aec31c42c596662cac3de84be84c722ec59d41098212054e587888914c61d8415e82c4808b0c4c0224109808e2c2c1f28109160e0de40238b0b07ca028c052888b14c235240a980d504c60ec2117c3e50f7a4bf20f9c7bd1f8104260238b0b1b220de40e2822f03e6042459582cf24c20d047e042cf808e2c2c3d8862f110907ce0238b0b06f2071411780d51b222c8c58f86030106020403f805d00b2016c33d8051005e133c0f982c7b0160b1c162cb3b054322ec59f41f38f7a07cc12f94330ef908be58f8047161636445918083010201fc02e805900b65944c058109045e5802084cb1f02122c6a117c25b04a219ec0288f7f02da01f408597330bfe13a42b48507288d071607e8f1f04b6517a07ac34f01ed02367ab9150808f2cfc03f808100b6020c02c805d008e408c3398b37014e02a40468b3b01ea2c3c15082c5015e0d4c4438b2b04d609dc58b8b3314be1cfc58984870702290c439887507c620e43fe87f50fe6513417685e7149903d61c68673166e023459d807f0102016c041805900ba011c81180a7014602940548887045e297c5318a431a621d8461182b52e5a12a4408827104ee10f41258481131a24f2046c89700fe020402d808300b201740239023014e028c04681c5056a03d416741c58ce6102c59b40f5961e418411983790ce62cdc05180a5110e071453084351a920ed41d780d507ce03d2046c673166e01fc040805b0106016402e80472046029c05280a91112297c531822f148634c43b0824310e6308c046972d095220ec21b881f0902264451842cf84ee2c4a15ec44d2e590a8603f808100b6020c02c805d008e408c05380a9048620441678002811b01fc040805b0106016402e80472046029c0519404808f0a8459b82bd011a011c587805b01060174040805900fe605c40083aa8543011c58782a110fe016c041805d0102016403f808d302e029c05180a907da22241178a5f14c608cc5218d310ec221d443982b52e5a1ff441c826b086e1dec3d58b170982) (ReplayFast.packedGroup 6 0xcd481f4bbd8926428259fc8630b9e2274274844f09012cee0ff84aa86072064181889c966f2d343578b50939f273ca7a4b339916195a597c36723212cae3fe8b299b662c9e3558a9e964b19b49e3909c9647505c85f92312e312c7e2bb86ad0d1d2c6e9828df92f49097612e909e9633035431a441988325c5258bc7490e8e03bc8494b15816a0f120b7c205025605ba14fcb8117ba293c5b4429d853a0a7c969834b1ad52c4e01580270c4d2c3e2e485d51ca92c2ea3c9182960f14c49c18656816f02dc0d181828acb15940c14b05815a2aba581c57d0aee0b4c05349db93b625a47fe4b018aba25820c9c19308592bfe27086ad14b52646143899095f7139c4eb4af78bf201a44eb4af58ed62202579c18d24d9228e010874510961e943d185270a46228c578c3432ddd1a062438d6a87570eac71b8eff0d012bbe00f852d29e52bae6068c0718021ccc41d8e5695cf0264245826686fb0df495b4ae38bee308a513c801144e29bc7bb4ae183724dca56fc0df01ce029a56dc56723bd2b5e9d188631b8d0c562958f1c859b078c0f4816e85970b2c18a82cc95a7054c4428bee95a320449674acf8e7e2fb2566ca7b26e92b2e02a8fc6957f298c3b0938f10ca06a255bc83f11e12aae2828cc104fd256643d8cb91a2e2562525d5592a7905a6102938102d128be04e8857284508261049329118125f64be90048bc30b5416988f08853292c5ad43839f5610a21a9c38306a515b627c856d0ae2178498393b884c712cc517881e82db1ef48888263024605b2549c70729692a3639f9114950b0de48f54a7d87e25392155c4870556357a539c0930c6929b61358ef0949b569c09e48a7914e5ae44134a498cbe0172523c4f3071129162978ff2876f03f41f8825f076d288635591f29433388c5de4269863209a234ec2890d39281e6458168932712344c94a018aba246a4fdc77b22161df24fac0ff15765efc03e49f384be1ef484f49f18e7e52fc3bd49efa5c21dea4f3c0fb0391046608c854a93c31d343fc49cf8e821d0c07749bb870226ec00a49c9860e27060d885789377121413349b982ba055431b49b1981e2ff4a8b8c04935b54ac6a788e0933b210cbec499185de5e3a4c6c14b12592036407880d090125fe141897d998214124b8cc8b0ca1259e43c8a5718921d4c3378f630a09258e52b8d1714be287c4acd7c10c8d25462ae850492973ad45f549319c0e2f7a2b2c5651255249e63b83f492473d2c5e8471b8e362f7a053c54b090101ce26f8cb70eb60c244304037806e029a023c04700e51bbe02386ee8cff011c33f42b3808e00dc159491f806e011c9a9491b806e011c7554909806e011c9ab4293806e011c14948fd808e4d8247cc037008e4f0247ac037008e3b42479c047006e4292478c047006e4a7a46fc047006e477246bc037008e29f2335c037008e19aa46ac0471431234e01b8b2891a3011c01b8cca919f011c75f48cb806e011c8e0457f806e011c2bf406f808e01ba26bc047006e135a03ac04700e9230e023803721310a9e01b8047054d22fe01b80471489225601b8047223d1d4e01b80470ea52246023803720d518ce01b80470c65223e02380371631220e0238037191121f601b804724051b9e02380370dcd11fe01b804708fd21be0238c3a90c3011cb45460d808e1832206c0470819217e01b80472ca920c601b95aa903700dc0238eb08f8b011c01b8b008f7f00dc02393be8f7700dcb35421b808e00dc10d47b9808e4bd23dac0472a651ece01b804710f91eb60238f488f2f00dc7f54791806e011c72c4781806e53ea15fc047006e0afa3b2c0472f251d5602380372f691c7601b80471fd91c5601b92248d9f011c9ee46cb808e4f6a35dc047006e4e2a346c0472811115e02384568cfb00dc8124679806e430233bc0472445027e01b8047013d19ce01b89ce8cdf00dc78d4667808e00dc8dd4663808e479232dc047232918fe01b90788c5f00dc813462b806e41f22d2c047006e426a2bcc0470d7515ae01b804720fd159e01b88d0801b00dc0064565806e233a2b1c0371bf5158601b80472005157601b88ca8a9700dc62e4537806e011c6124505806e011c47e44e9808e00dc47c44e7806e011c46b44bf806e011c479408b806e011c04544bb808e2352259c04711e901a60238068893b011c4784493808e318a240c0471ba90fde023901887eb00dc46143f3808e30b21d5c67b0ad50d4e1ef932307b50b1e02380370a2219ac4454175a78e47ca0a5d441176904ce3028a9a82031edc3a286ca807b025c81b403ba6e6194a01cd1070cea03f40ba4037858e2bec4438ce3006e00e41f98aea80730b1c57d8101159e00e41a98ad280730b1c57d8133188600f41638afb02022b5c0a58af3007600e41e3836518ea3a2c4408af715de1d1c3a480931c422a9a099c03d0d06040456b814b15e600ec01c86d1278e096c1fb83c9078e2cb4238836515b64a048e18881093a1d1c3a4819321050406581802115d604cc573860b058e040457d41339606052c579803d058e2bec37a8c3926da2b6c09988bb15ee432457f403d807a2c0a01bc03b006e347201ecae3058e2bec0a58af3007600dc01c802115d6181401e8acf09022b4c1d584b315ae0fd456f888b1a46296452b82331a0e2a0462486210c460f1c26784df01aa))))) (q (q (q (ReplayFast.packedGroup 6 0x746078ba506ce2b043d7877f0a762fcc2ad8c6713b6345c6358be7022a378c9d08b2f0472191c48d85371366146c004800b1a42234a635c7af298e2f641b380e518ce1cf486185290f4e09ac1a583c70216543c6a34c679892276a632c3872f212bce7728ba1172a2de45a3901717210c363a1830c948f25ac575498f84a61ec49bd48bd83e242aa434c6310c6a13d48a1807c82d301441648d25051200540788168803319b400c42ef8116263a00cc0210cb22e5c3388b47172600645cf8b99117a2e8445d96a3110a295c68b93a105dd1b36845883f0a6d0bbe45e8ba11746221452c8a811ea6297c5218021173236d435a86b3152a0bbc3878e19116e4cb43ce848b092600542e387910d9a14da177c801152a20e443596cf045b17d43c840198ce20062067c881116e1fd421187f50fe65f2c116806d09e6033c32b4225a20e38f200cc8bd17420064336865916c208945ce884b0e8a223452c870f29f20bbc3d887a30d3a10644408a5108461fea177c8bb17462a045cd97dd172230dc7428b78844b53c432c8b970cda2e4c2888b47117a2e8400c802125062e6444384d514b2297c52b8a630216044c5408d5319b2287c68b87611f22334457e8b9b0e7e21a45bc844d1b72001c61a86ab17221ff417282250ef608cc88788dc844b1cfc31684fb09e6089417382ef15e601f2172ca4705c921a639f88bd174219b45c9801916c2097c43492bd220e22742798f5490d3097c39f8c53238e1dec267862d0a8a1524b328149086a21a444e4c538ffa3bd47b980ff23d12bf63958d6327362aaa00ccafd17361cfc0108b99117a2e8454a866d1726314c3fe88211dea2e8c0d0888514b2297c52b8a81148634c466c8d1711361acc3388659168e2e5c02493a1003230841958b3e98a72bf45cd866d172622f45d0873f054619c432c8b47172e222452f8d3119b2314c5ce87c70a221dd4631c4cf21a9314e5c9873f0546008445e884b15aa1fd467e8af10466537c4fd84fb276d2bf645d88bd17421d44151802117322a545d18811110a296452f8a571a62336468b86710cda19645a38b93172e4a0c0248c5318c62e74425874523e22bf2631ca1f0a22334473183271f220a4a45ec8bd1749317e84a86350c6203c407d84fb0e86525262eca811346382a627cb6b00422dda625c27d08f20f0a621cc430d661abc550849298872aa45e68c3d8d6e124a618c24d185b054c7b98bee8bd7298c3b08a57189211ec0bd84a4849b054c5f7802516d62f3435c86b71552225c3fe889910022064408824d0bd607e42498be91aea1cfc4a4888714b2297c5318d07143e1d846158c2d1706097c3bd84cf18622e643678c3b9cc22eb2618c25f07ca594406a862510ee347c3c58d9104d656c2616c88714c61d8452f8a1f14b2354c002839923620dacb75827f0f1517ae126881117d220040fc873f0ffa054c5f7802516d61ec42f58b83000a4eec6b0884b17e509365e686b915521adc40c849d128220440a98bef004a093433f824906d6186eb92861b24a530ae43288f903a3128c0e884aa952f29e43c5849d041a2a5a60bca9709392cde5e68d5323f2054c5f78bcd01ca341c31186b915521adc540926f093a25043128b37001613640128248966f039468386230d721adc5408d5324de1204226839b231608442a542719fbe2f2a0e6c2771d710096443835d14be298c5218d310ec2009461285d904e2128c9c884a9039a10d444c844d087a124c9dd8c21184624d44e988390b9e17e460b81fb039e074c7998b3718562dfc5d4837907ce5134851848707b60d0c37d4c2b8d5e45c45d68bdb06531bd4a26427186ba221c53187610bb2297c5218c251a62009452b8d170d5609c487e90011842120424985f3113224d44e984ab03ee07440ff8c2d06523ccc3578c2b0b9617d487a8bbf17b61bd43308726985730ac2744c2d93a619cc2e68c2b866640fc2fc432986ba221c531876114be290c2ec82711842226425581d1184a34c401290fd092624d40ff81f72d9e07e4240900114ae345c44b8f330652347c5e586430c8a172c0a484e906663472194c5f308e21aac37a872729f219846ba8bbb0bea012419484e88bb31144b6a4271866e11c44438a5f148630941ae8d31004a298c3b08a571a2e296454085d9010e076c0e881df08f612ac79993bb1132113c2268c231c4a120424e8947128209c40248541166e192461586af17062b745ed4c2b96fe2b745e542719072221c52f8d3114b235341ae8d1d056e40141388f0704963a9c6c68bca984b205c7074025804a00a415b45d9866e11c44438a59150230942ec84e91f5a12022eccbcd112e176c42085d9107a35d4799810503f253e437a8bda984b221c52b8d1714be290c52c8a81112e1abc59f8c2310322004240849303f213a447c85db0bb235d479994f90dea347c3218bca839b221c531876114ae312452f8a4314b2268c540835d09464e440d484a91132308461185ab0b9e19e45508bcd1c4a1204249849d146624d460b8085039e074c0e6817b079221ec01b82770d2e15f44244679910e297c5218a630ec20d7425188991842308c2e785ab089a12a40d4939114ae312452c8a811a0e1abc5548e250926127449a8911182e07ec0bd887b06e619e407492d8982f221c52f8d3114b22a041ae81ff167e) (ReplayFast.packedGroup 6 0x8d45f5870f0e1622ec5f8888914b22a045128c6b175a0e042e48681183a0bb41e88c6f17d21d2c61680c90c6a2f322e4cbf102a62fbc5548bed10020b147528fb90b9246da1e8c2ed0e7e31ba11acbf3036a1bec37c815317de34245ed88af0dbe0a5c11a873d273e433c28395a7020a52ac5e64235916606d45f986fb052e1be40a98bef1a122f6c36f8be9110e296452b8a811a2e22ec5f897dd175a0e041f1810b1a021914176887b17da566c9968cd6836b2fcc0a98bef1a122f6c36f8aa9173206d45df888d14be295c50f83d1046a2fa42d7853f91762fc211acaa902a62fbc36f8d0917b62e640da8bbf111a295c52f8a1f07a22fac68b8c49115e1cf411a8b5119e635447e743d19a2e444c28891350c92210444142358dbe22bc6848bf30df62e640da82350ce2054c5f78aa911762fc43678bad2a561c2c7eb4235977e2f6c0a98bef111a295c68b911314be34c452c8d0706462aa45e68d1f256204148b8894b0a0e143408e811b0e7a50f428287ab16d624442ae826b06ba3474157853f046a04fa0dacb99192e2fc411d8be9036a19b4385909c836b2e6464b8bf102a62fbc5548ad30d962eb452b8d1714b22a046838d0917b61b7c5e68d1f256204148b88b510a0e042c33d87110e260f445b5802518ee39743118be917da035439f8e5f03690f4633d83d100a22fa43de856e9a1b51fc5c14d098dea2fca682cc7517d534061c080c715c32b8421948b391662fca457c8af17e5183e30789cc819701e427d8639015a431c065842c91b3115444e88d90ffa20445e68be905ca360a67bc963111533ce5ed8b9916a2366c7ae4cd5897624e2618cd1914e50aa626f881105521d8a4d3d50f1eb1010e3de825f139e3f04021423b82a62fbc5548811081216bc66a888718f6290c50f872b001609ec1b88a5914ae4d6c65a8f2d1ac62a04624823b078611ec47c89a719ee49f4618934f19e6185c29e84e299ef114424d84930b5221d2679c81102a62fbc2048a4310d620e46118b6b10ea31ec65a8211163a1cac6798b8304662fcc5698a5914ae2a0462497dd175a0dec67b8b99078e0f0c085849b18623c7c67f8d9a99ef0f94a2693550df510260a9840917dd33ce408823d12ad332e23d85368b5f054c5f7881115521b3c5d68beb1112297c52185af10da33cc8b68e470b56332a679c15317de222452b8c4914b22a046a6873119da1d74238849b047a2fcc70e8b8317da0dec672c7451096338e67194f88b5f2fac0a98bef111229646a68aa90d9e2eb440885af107a2fb43a28cd504161cc43ae823d17060dec71e4ce398de0bb437d4cd59552054c5f786cf111229645408d4d175a204461a8e4717060dec6658d85269d332e554815317de1b3c5d6888914b22a044088c3517060dec44e844f086a391c0d88a5f1486295c6248ccb247235341dc84931292338c65a8cd505020f0c24d847b10da2cfc43a4cd582a62fbc4448a5f148620446108c230b9e16ba665c15317de222452c8a811a9a204443c8e47113a1d740d88cd48b5f054c5f7888914b228945408d4d15521b3c5d68ccb089a11442278b8306f616bc6724ced963a0dc41e145af902239744648faf0e5a20fc2d7848112ba270c92f87df041e0b62672ce471112332c2278451089a10d452b8c4914be290c52c8d4d077220444a7887906e21d749a78ce390c208cc15194110049253e40892391092223c51a8a3b08f6124c4a783c3184a338658e828099af2a046a6881115523974396934f139a18644e04cd582a62fbc4438a591a9a0c1c4088aa910f208441b98e470eb621f4666d34f1381332e7028a58998b1ef48474cbd8e521cac5f487bd277132deb9783f50f161e2410686630ac637bc9654caf95c210aa651cad314b2001c64fcbf1192f22ec5f94c9390e621b418485ad0925322639b855c990f054c5f78db11bd5321635b932f111216c4bf58a58990713643ab803712590aa6408815317de353454086191a0e185c55482a9113a137c90a8dc7060e1884b3883950e6200944304c7782a62fbc30b8c76985b054c5f78617185a31de0128e46985b054c5f7881117b6221452c8a81247e2eb45b58c2d089a2e0c0a98bef110a295c68b8a5f143e31c45f943d182a62fbc5698a591a0e2a0463b88111a9a186402d8a571892297c52182a3155231cc1e884b30d76250c532851a98ef1ae4921927c98e7295c68b8a5f1486422c98e8efd239d0ece0a98bef0c2e097c1d983af01aa10d46188dba98e30dec010848707ca4d541ed8f0b07ba1bec13589db021622dcaea8839177e1e2c047872903e6156a635c02102a62fbc55486cf1732346c21e80211502001c7a997dd17062fb4b95855a98cf10f40a98bef15520d746e88887004a296452f8a630c2e2a045218761226630942ec857898a71cfc010815317de2aa41bd821b11122f3452f8a57143e312468b8b2f04be07145a887b918a627dc5df4b2f86f61cfc1dc877f053b0a74c038e3c93b730140108bea8ab72fa40108bfc8a3704741e281df22e104fe312967101d10026a6387af0a762f64004813f1c9a146a09fc13f0f5e1cf486185290f4e0d2c836865723321a8a28dcba516ba2f9c08a8b8f01ca007460783670efe276c6248d170d322cbc6f182390c8e077c28289b30a3612bc0174009971e531c5ec8b5d01ca)) (q (ReplayFast.packedGroup 6 0x1d7464c87fd131508b61168beb02a62fbc0da8bf1110e2964540824d17d208ecbee8b99175a2fcc1f2944d261220e4bc3424d82a62fbc5f8888714be287c52c8a81045a2fac019824d177e19843de8551247e2eb472f8033036a1cfc441864e8aa31ff44008acf238d093612f815317de02ac5f8888714b22a0468386170aa21ff412688011a662fb45d6873f06f61dec26786292d9a37422a8c15317de2fc44438a59150208b45f5923f0aa220ec61d8bec8aa302ac0a98bef17e2221c52c8a810aa208b45f58a5f148613f491f8bad06f6321c12f8a611a922aa44368791113a10d4b5b83af076a2e641f880d505522d422a8c6b908a2229227ec5f5108221aa154c1fb02220532116c03302a62fbc0558617036a2aa46198bbf110a296452f8a811486325c5f88c8705522fa412f873d1a161ec41de85c109fa1ff4a198e410aa220e40e5886d10d62b1411642a982a62fbc055888514b235341544679a9d6193a272c75d1b8e37e457b43c98a0a0ece1bb855c811342fc3558c99265e133c81c4033993e00cc0a98bef01562f6c3f586171552222452c8a5714c6341c6248761248a4e442728b9901122e0c6f68c85166e523c66a97ba8113054c5f780ab15522f6c44484e517321b2c5d68a630ec2297c6988a591502341c019837b01122dac1ae86791ff239744df843517da03541da8233055e09dc682408982a62fbc0558aa917b622242728b990d962eb41bd8a57189202245f480330fd60ecc1f88f99079249ac13585070436278c5f544e597e61394019815317de02ac5ed888914c61d849c88a591a0e49143f58617036a2aa46358bad289a4afc0e588691706321459b8bbd291d21a627281b518d62eb4a2692bf090e53e41c082fb02a62fbc0558bdb1112298c3b08a571a2e297c50f803318e23eac77f8b6b0536551415544e582a62fbc0558bdb1112295c68b8a5f143e2964540861717da39747988f5317e600945c1891918e22daa019c0ab192e2fc40198be9011330b411d8b9880671d440a98bef01562f6c4448a571a2e076c64b88c117e2297c50f8a4314b2341c3f58617036a31ac0198bad011211e41aa833706662e6443996cf10da51349238bed049a212c9978beb2e5e1e3c7a784e51e7e17e20edc1db03be4122019c033192e2fc40a988c118d602ac5f78bdb1112298c3b08a571a2e1fac30b8aa9049a1adc639853709d2206c177893318a21ae43c88c43089e2cea019c153192e2fc45f7888914b22a047668c9717e2054c4608c6b175a2fbc0558bdb11122964540932f099e39745f6873f1b722e0c1bd81b508e253e45f58a571a2e297c69887eb0ef608cc12f825916d648341ae82af04ee2e6417780330471172692383e88af30e4c017418588e610dc1b38a5914ae354c4c18c4920865e8c778839b258a104406f81d5030a273449486070ab902ae0558b8302a6325c2bc8bf0820f08ec6c18be881572fcc0558bad18d614fa055c0ab17d22b4c52c8a811a9a054c5f78bf3036a2aa445d8bf11022391c11d889d1732113ca268107199902ae5e68ad314be287c52c8a2515022fcc0da88bb17e231ac5d6837b10d22fac0558b990b922f6c32c864f1b06220e28391868b932fc462985c8815721a45f58bcd17e602ac5df88bb17e231ac5d6837b15a6297c50f8a59144a2a040da8c39289a2f6c41c85c90a221e3c39f8e3d04d6601a434cbf311762fc4635911b17590eb694084fb0ef60eb431c47138cb242c22bccbef110e29646a98a8119462eb4554844d24de3d4c6dc8c3517da205c46c857881bb19c41f380dc8dcf0d7481982431cea308a2d7c0790ce203ec31d814109fd10261da83b104be5aba055cbcd0b5e2fac055815317de2e64336888714ae31245f9840910721b9c5ed8713175a328c711960917062d440848b6a8e27054c5f7888714ae312441c883b17da1b9c5ed88431082298c3b0866d036a22dc2388713023a0454274893311762fc411d8abf17d207fc6628b2f291e2e0a389cbdb14ae31241e283c910f221ec3c389628dcf06d467f939d116e042c0f78b2d26ba12245d6440982a62fbc4438a5f143e19b40da8aa90dce32f45b582770ea61e3c28384088dcf054c5f7888714be287c7968a611a92295c68b8c4914b219b429d81b5155233d4709878b0a0e2dac13e84090c7a5cbc28b860d139a0d9c1b98b830cc6158c08488e716a2013cb8e8c508813193c5ed40ab8b5e2fac0558be90e56102464b86e717e110260a98bef17d22fac1dc81b5192e2fc4408840918f6290c50f832717e63a746358bad289a20e495f914b2a2e072c58e8aaa8c93311ca8b434f869e21a2055c5af179a02ac324882d063e0c4c5f88bf318d6428c5d64649964a2f32055cb2509f22fac336815304ba1c4c055877b10fe1d0c3a08c9d251a192494b40ab8cda054c5f7823304c22e0c8058d9711122fc406a8a59089a02aa389c25d16d613e484f951904c22fb48058b831f1e2fc212ec7bd04b91b9e0a98bef110e29645408d4d0ea22aa45f68e31119238749a789c88b5f16bc5e694c717d2054c5f781b515522fcc45d8bf118d620442048887175a290c52c944d090e20e44258c2117da2dac3738d0c8b5f2e645e694c717d21dfc2d78c9e8c9303c40498400846b0d3c53941b5836a2fcc37d815317de34245ed88b3115e) (q (ReplayFast.packedGroup 6 0x2a0468b889f0c8a09c20ebc15306460ee4010803303da5ccc1f390951c9a00946038b73171639a40f1880108d645ac58781d705dd00964448a591502009444f41ed82a60264085802100664eb42008a2f14e62bac4448a5914ae2a0468b889f1fba09c201fc381027600fcb614025804a28220f1c153004200cc603896b1cd2294c7a941c782a6580c60341bb84ce0bcc03b93728277121c1c0802102b20ba409d4159aa42041a09dca2d0df6513417183810042121c55f9309027604ac0ac815d03c6005209dc2d10df60ceca26822105c601ac0e38d43037630e409d41c782a60e040108487157e4c24200801f28ae2154b8589e30f620aac29982c9038e15542ac88bc8377054c41c8a47015700844448a59015607e46e98b88815728945408021006644a43578801256901ae2438381004201ac055944d0376041c17486fa8377054c1c0848703760f8c1358c0d181207b414b95db180507b605586fb289906ee243838100422b4c0a9810b0156513436f806b181a121c1c08021013a34041a182df261207b496f96c326e606ec37a8be5275a45c40ae909517ad07b60108487013a34041a1930905be042c055944d03e211bc1d481ec83e302ac0108487013a340416f944d0386042c0f6c1530dbe303438786f51a722f948b88bd6815701ac2438381015607b40f88267068e10ca0f8c02126e601dc0dc8f03214507b60a98839181a121c1c083e304d64d0c42a8c031e425b6a083c42b020e10ca0f1c5e3038e2acc00d8d5e81571d0c761406b890e0e04010809b013201ac0f881e91a0204ac09b944d137610b4597801f157e4c246a18a8b0156524c3d8947f059214cca8985530ef902ae0a98a2d080101ae243838107c601aca26946703da3062035c1530702121c1f1826b181a302441c806b11c23c246018f212ab101ae0a98381090e0f8c04c801f0e8202ac573818903c6350c3d0879b262e5c2c5ba8bad0eea3da4215806b063e01f4c0c85bd0b721c9c7f983aa975b00840198381090e0f8c135835d02a62f943058741095a303455e84cf09da13cc5e38bd7110a3aa442d9671005e297c5c680df1a62230c157408182560202058c4cf0161064e1c48192900f054c403464982a620e43248c0c97330e0424383d187a22ae637d88b6914b1beca7c465f8c42188c071887c8adb054c55c8bb5180e06040bc80a68993536c2df88a51e3e539c94093e486ff19d42b642bd96ba30442648ba518820dfc5fe865f057a1b4c84a863107125ab2264c3812042367c76184c9235e543c07884832b250dfe5c7875116ba30441b386d30cbe0074884863101aa03ec26790ad06fe55da460c15311812e0e010803296d71c5403745e18fb617843ec4b1790fe2c5a5a8c4f31b492d0639594c8966f5f745fa4b358e7a42ec9804b2f84425a4a592c4af006d12f64978695042612f42ae47e7910221fc3f345e38bde178c393403b85ce10ac217887f071258dc62d84c700752c463058b110c892c5695f929095a7099c9b98acf80ee06e482541c7838e11ba55fc22715c23cd2558c74d18c92aae1c08fa721ba04d220dc41b24d91f9e3a587e7031a10c2554c02700520e7a502c4cf0b892726a888bb4803b007460740a78afa15dc053434f998e0d3a2f4cf430ff21fd48cb85e9018d258e41f97d88ee7416c44742a18c720a8427d87732e89252e3a68b408c1f198c1b6860e923f02e458a491986f2003c6368c9492130f9c1bc800f18da2ac228ec72f0a391db655d876d1b4d0b3e36e84fb059d23769869200874721fc88383a324b5174e56e8993025e1c1c2e9475790ee1d5c01748d986f60f9c2438c6d1abe4dcc1ee48b3893a21f4488813e915f042c59648a581fa55ea441c4c729e521a63a08b34901f4aec32347f186da15723f6c1a70735025e3a2809704d631323f5c4bf14091f969eb8c8a834b1d343a587f10bce17940d28c7c8c53203c1838f728c37428ca2682ed230514fe52b8c4914be287c13b8e1b0a16152c1b98117078d06d60858f08820f06e400d40ab83da2b9a019c03317e602ac99f8033015614fc5a88bf3020e2e0c6518bad036a1e74332805c8157054c5f7810717062fcc019888714b22a040da86290a7e2d4433288bb17e23cc45f680ab116e4afc0968650815702ac0838b830c522e640a98bef110e29646a98a5718922fcc45d8bf125de037c992844d06ce2fac5318761150211c49c889270c36227a29fc10717062e641b3815317de2fcc05592850a7d18a65f9815317de02ac0838b83110e29646a980330c2e06d445d8bf1089a3d645a893b11f162cda2a8c88714c61d8452c8d5300c6112c82180e711ba21ec1b5836d005e36ec26f84d10356152c255893d06ba0922116c88714be336452c8d531a0e35348d984df123e5a740178e7701be24243b2410797e61f94314822d0aa2054c5f78b6b110e297c50f8b9917d656bc5f6837b1176041c5f847e5845a2dac5d68bf318ce14fa314c15317de02ac1168b6b110e296454086171d0a2fb45f988bb17e2009472e455182a62fbc055822d16d6221c52c8a810c2e0de464b8bf118ce00945d68e5d17da3a140a98bef01562dac4438a591502185c0128e5d17da319c5d68033036a2fcca2692bf2452055c24390a30fca3cac3f6920c845b325c116424d85ce326211dc23304b6) (ReplayFast.packedGroup 6 0x18603088d48b4b2aa42d24aef8cd242420f6c1ed0a652bae0148c92924f21e4493491d8c0a247246fd0f911bd15463578eee80bf017c2a842ab87020aaa0f0c6e303c12b9e304931094a31cfc5284ae1911211ba37fc6ff07512b7ea9d853295a74bec29948d9afc20e3a36ed57700390ba61748d12806b19b401a42a18dba0a82010c02111b12b3e3028b1e959b027457744ef804e2b7a084c67b02110a4e1f384ee8003000414940a190a6028255fd65919d5135e01584d6918700a44614ab387e2494243ec02b10f921860148860932301ec9e2479780561e5a383d50f2b7d09c6383827092330f9c48c4387870e264218ac74b0629224e3db8892832b1cfc0ca41f387ca07ca545c747292100f63a2803c8cff00a433f40c78702031a142c0990509093e39e824e8e330f9438c43cd879a3c02202c7430809294e1f28fc0949719c48164a478e864a72517c7451d35010e1f8804281a720940694a2d8e86326a504c74925650ef639e83bc8d4b337468942cb80a21edc16543858d4a00ca165c28f070a3f3416592dd1e150d160978f592696543c145923b14120d141a6887f01ee131c3fd4a09825e0fac1ef44098e821d0c09a415382a61022502c15315e526c60a989b093f7054c4fd498d82a626324ddc15315d508260a982088297054c0a546ef82a61bba4dcc15321c525ae0a990e487af054c1eb485d82a62172061c153018523860a9896a91b7054ca5b48c782a63eda462c1531d3120d60a995ac8f93054c90e47c782a65a6a3e1c15328211f060a996bc8f3f054ca6f479b82a6555232ec1532a4d19260a9941e8bdf054c99b45e382a638ba1ffc15307fd10060a984008abf054c5b9455982a6301a1fec15307f90fee0a983fa8aab054c5d0453382a6303226fc153178913260a98be288df054c5ea446b82a62e2a20cc15316b10eae0a987c68753054c60043a782a61f021c7c15317f10d2e0a987c88687054c3e143298c62133c9ad42f384a25a12174c02b15424cbc55240c18d1e1a540ec80c085c3461445b42dfa3ea236c85b429f81260a7a15cce9303910a7e53993590c6d09c629286690c9d08ae0a98c0d176e2fec81a8b74844f10643d142218c164daa0fcc4df1ced07c626494e883db300c5d196b117f5078e397871c83af1cbc398885e8377144467b41599902252c17680152306164c2f28b328277054c6068c0917f62f5c6c58aa681930e04b6c865c80d7054c50e8d41110e2312012c03f090e0e04010806b013200941f1855f06860a5c2158433118e06e40ce402580d6027424380211a020d1ca2686f502a601ac010809d090e34041a3944d05d20d0c168803f07021c2c388870f2b0220bc4408fbd004a30345f180c912d62e2c523889d23121d1c53786352e663b247348bd51b962d62064c153004200cc5f1860b26120e041f38cb3055607c45029280804b054c01f806b004202742438d01068e5134ac0870f0e161b7c1a1930902160e0401283e719660aac21a80c8804b054c035803f004202742438d01068e5134ac0870f0e161b7c0858381004a53142168cbf086a18d4064cf831ee645c45f2402582a60e040358881007e3614010809d090e3404ac0834326120ba416880331e76100497d88870e8e1314721829f14b204ec4dc89570c162734820838f004901ae1c08021090e01ac0648fb502b104ee76f888714b228943ed8b7117ee48b45c4410782a63034603940f17f1032613381bb195d01ae01f8487070200841f1806b051e0a1c1338d81118e2b3c0ce40ab97f61924601406b8702121c1f1888104560a6c3cf8ab8807f121c1c0803f07c6032479a90a3068601ac745829a80d7054c01f8381090e0f8c0648f3521460d0c7b48b2f05a2357c1ee826b00d60a3c1f292011b021df455c8a47002a20e42f785ed0cae02ac27c888904425a9452f40c98702121c01f83e30192089c1a1842104cd03261c08487007e0f741f181d7063e20d42e080c91e120a3c0f1813b1b4903260a980210702121c2198d81020e06e40ce80c903ae0c7c41a85c10b861ff421a803f07ba01ac31c9819113a0f9453880251486301c60093b316e5075e01f81ed03ae078e1c0848707c61e6c14b8ab883af054c01f8381090e07b490081d7086606e40b9843507c601ac0108d810f8e041c0ce829b013a0d2cb56859f289a1b7c38587110b8a2a7c94081e283db0e042438433037210d401f83dd07c609ac03581ed05c20a3c1f282b91b0211bc55c877d002a20e42f785ed099e195c0fc825d0443054c1108c0717c630047228bc48443222452c8a5f1502287c7a98a4b17fd07e60108e4d03e2222452c8a81113e3d4c0fc41f182a607c20f6c1530702121c21981b9086a00fc1f1806b004207b41108d81020e06749a180c9289a1c2c3878635004a301c5b9955d1801078e726802503c508861c08487007e0f74784873d02761dda0f8cc071cd23b145ea41ed890e0e04010809b013a041c14d88550e7a0f3ca2641d78702121c21983e3004207b408381d7013a466c14d41ed87023604b858c8083af0e0424383e326860ca209dc3a7159900fe2438381004200fc570842a807f054c1c08021090e04ec0dd8347068600fc21684352612513436f82df05a2042c03584030e161c3c37a81d728d650f465f8aeb1a7239344448a5914ae)))) (q (q (ReplayFast.packedGroup 6 0xd4441a41938ea200fc45d849116662e32005c3570166064c00544e388d6221452c8a81007e2e0c42588bb171a391cbee86af16f62dfc27184911702002c05944918dea265424844e388d6221452c8a81007e22ec5c697dd16f6212c1ab826b032626945c086f50a621246640879d00290d5e4088356832702cc08c82a31706182c235888514be290c52c8a811a9a30846398c23163a0cd40c98b892a8e2a6c2d48357062b2e0c5c48a25150211ac3a88a91112e391c59997dd0d6a0094159837316f1064e01f877f15222e0c3e588bb10922e340238a38823311ac996835681672e0c305846b110a295c68b8a5f14861d4454880b3171242345538b09153631cc4b182110232091c31483568233182c49e894109d2246c3228f0f023102ce5c1860b08d6221452b8d1714be290c52c89a3150200fc3bf8a910f96212c45d8b8d1c8e4cb4bee8811008e1acc35a8b7b18e628e40348493139602cc424853722da1b8c8db86452226075486c40b394ae312452f8a4314b2353419180850df61aeca268b7880172e0c305846b110a295c6248a5f1a62290c52c8d4d007e1dfc548835d1f4a486c15a831503261f2c42588bb171a002c7238811184a124443c86b510da31cc04f894f01661a045bc419397061d448438192862b2e0c39781939176002e305846b110a297c5218a59150235345488b8d1c8e204461286af0d6a31cc611875b0a86002a050c91f0ab901d65c58b82807f22ec01f8b85171a20442358b871fa22a445c188871c8e255c52c8a5f0d5e1acc35a8d4d1502290c50f832716fe1d6c44e8e9d2a9a113c2498481093a14dc00584d300ea19f4430854b24a614fc05f8b7909aa30e45c04075807e11ac5c38b85171a20447e889571706391c357888714b235345bf8b1d04223bdc9c4850717021bd48d5400b893a26a471284e300162182036c733108a33a201fcb8708d62a4403688bb171a02845bd8193171200fc9d3873300ea221c1628b791b6611442278a5914be16ac5128a43143e12cc3ed89631e5a1e4a0c9c0a116f622ec5c6806d08d62e1c5488b830f9614ac5bc888714b2297c6838a811346290c50f8a791e5a17645bf821b0d5e4aa45628deb170236cc21a84810dea1ff44e1952b062a22dc95f8193095a152c2a892a6862b46146a78851183e0c522eccb830bb22e04343c6f50cb2193c6a79095098e1a0c9e345d994ae345c52f8a1f15225cbc3a9889116be2df43368cc48a5702845bd848707022e6495f8fa71359028645d8b8d08d62e0c21e80a120f62dfa050c8bb171a10f403a8b89152211ac3678b7901420bec2958b810cb233fc86d8b728a572a4445d8b8d170611ac21e80751d061ad43598b87110e296454091330966259452f8a1f13061aac036860b153e2df45da85111b121a1c7c8887919bd028645d8b8d087a01d45c4846b170e2e0c36f86f50df21c3c3858711170242545da853916fa13e466285692556014a03acb8d1ef211aa036c8bb08d6221c52c8a81171a01b45c38843108211ac5488b8314c61d8403a8b810dc614dc0508db3113a1acc35a844f092502864328819102e124c22885d91ba101d65318761171a01b436f90410e7e2e1c4218841107222dc238807517322decaa69351247d01d641c86df116e11c453187611a822e345488b8316f21b2c5bd918501422dfc3578075113614dc43297408143196432788810a560e22036d0410e7e20e45c1806d15462e0437a8661116e22ec5c68b4514b22cac5bf8a930c9e33fc4c9918501424da25a2c88708d52cae357860518b92a8e0369041107211ac5c18aa30cf619b44428b4516fe296452b8a811a2e4ac45bc88bb17322e34aa692a8954701b4820883908d62e0c55187fd002e3e4c5958b7e95471cfc23587f515462dfc4428a591a0e2e0c57284cf14b61abc1ab4ae58eea1dec3de8a7a95471cfc27c8cc515c901b6820883908d62e1c5c18b7d175a2a8c5df873f0fe601b437a864e95472eb45be904108d62e1c5c187fd002e209477a8823176a2e0437a8aa31f262dfa551d3c702ea3eec5514bad970e210c8208841107211ac5488b83175a1ff400b8ef5110a068452c8a571502345c44d889d0d5e1acc2278b7f09261964338853717024e845a24bad96fa11ac5c18bad177f2e045dac60b18892eb639f87f50fe61bd432c88b72bba522cbe54ba194ae1cd468b8cb911212e2e302860b16fe33fc5c04967823a259a5b9d183026e56e25acc60523fa4aa2599d54d2b352c5e39e8b168b5b21b42d68872963f1984a87939900290d26978834915b9075e43b81d691a30dbc468406180c60182060c87b0181256643c89588cd714443354b0f8c0a36620f0c1fb03c12bce03d8e48959b21545664abfa87a2afa100c3e704012656379936c8d0701dc72d401b8d06006a353c68313290676341819c833f1a0c0cf459d8d0616722ccc6830b31167e341859e80671a9c01946a18d4200ca351c6a3006506660cc80328b231644019469f8d3e00ca0c8c1910065065e0cb80328d931b24019458b8b1600ca380c70100651bc637880328ddb1bb401946eb8dd600ca362c6c500651b0e36180328d831b0401946bf8d7e00ca2cac59500651bf637e80328b0f161c01945978b2e00ca2c7c58f00652a5e0148a9683af21e40eb48d58d5e48f2468c87b11a1) (ReplayFast.packedGroup 6 0x46c37745319a2613a437780db09010f3e42b943c879714c41c583cf04d60f2c32b4bbf8b2a1fca5d6c07d171b06443514b8b8d822e262ca8b878dda1a82594d0b101f605d24f9c66521751d062c786a08b870644019437fae5e000212ed00b153e170c1bf8c110b860dfc00e86ab278e49a412e45c38f7a13e44f98c1510fe2aec31c93f30b850dfe5c194c702da002c3a08b8916520dfc3058be10a7e221c52c93c31b652ca6a638b2917fd0dfe5c494c702da002c1bf8741171a2e2c0128b99170e50925ccc0af17652e361b3942517c22d5c443811514ae494c9358c4925752e2e00c95cd1b9e42725c4d4c702da002c1bf8741170615641d4841909921ccc3058b89004a15541b38115228224bc4f48a271fb92e26a63816d0992182c1d485590e662e1c8fe88da86ff1ef4a63805106fd2e1e1b489c9165320045944741970614cc5f28c091806182ca12836706d20c365d18025176d05b60b6830d077e1ef48688741251a13e488686ab170e33fc00e8db318212e1e27c910d0ffa09749e34b81aa1e14d430091e300292df6b2c8a0f1f112dee36186a0968b19845a24b798d5649343614b73adca60841ee4b5f84be0f94ad84b458f7a253c32984091e5204d259fd0db2cb91d1e0cc86a28d8b0f9c94342eb85d61e02266c7470a5e1332360c6c10d8a01f2599c1970de21a8a58bc739162d2cbe27885c496571b0c4c54b1d898e43aa58bc73b09dd2c1e375865095470464528c533147322ec00e421f8636087c99c4a2f87620ed412f83fe93f70f9c9338292862b14ac18a49ad851e3b824a7c7431dd51f9680f865124821f92458c367139200942aa4805900a200c24048a390d2024a441cc7d2a6a2cba42ac099165e020a3acc45d255e34fc08183b1076a0f94664470181ca410c70f807109021d6431786248dfb1c0437e8014908b1a84b238032906b40c46f896df0d451e4e3a4874701e11c46235920b0aa91b3e33a8d448c531d24b1a40ab8cfa127204dc09b1176560437a82fa813702cc00588bb013622ecac09183170602aca2694cb26ca1764408838f179e0a6e21e907a8157460c45d958106f2214495f88b1245204dc1ee83e50536007c0c7409ba30602cc00583792b022fec60180ab013617645eb85330e56437c440874b026a222c32b89dd14b2297c2838bc71a9a336450f8ad70f11176686f87068157460c4c98015116e04dc055453f97c220045f2426d84da092a295c99310aa2c2c58340b3917602ca1abc2f504610c5e35788992bc90a363a4874706f20f9cb999445162d02ce059828d0e7a560218acb0b233622dc9d5970b00290a36754800a823320042ac40b3a642002a03acbe50a6604145eb400b807e002c3a3828d016601d4a6581190ffa2b542638593219e005208cc075117602cc235888914b22a045c6803f247e227408c8b7b086a229417690a280eb01d42358b5f1112297c521835d062e0c54436431791762e3403a8b5f08d62224531876116f23e8c5bd80b3051a002c00f803f0ffa204456a801111062e1218ac075067e2de405987cb117611ac5af888914ae312452f8a4314b22a046a68b8d001612b401f877f15222e0c6d9889d18463e4c35586b30d6a113c2e78b7f093a3f8401b894f170902ce03a846b16be22ec4448a571892297c5218a5915022e34146800b095a00fc5488b83171202cc9d38db3107a20fc35786b30d6a2dfc18b8c232a9a113c59f8025092212742408b79170200dc08e8666851b01d401f883910962e2445d80b396be0d742358b8d26fe222203ac46b001600fc03a852316fa14bc5c08b830c16131c2608507051a215c42a80150396212c5c48839054602cc4468b8514b2297c52b8a811486345c87086430dc2394c54887fd10da1e440d08123171a114418b4075807e002c3a383150f4e0a3c235828d04d62de4444803f10ae215400a81cb1706212c5c48839001612b45488a5914ae2a045128c491de222ec5c68317274e5864228844f0d6612cc24e8965006e0f0c1e38479021623c403a87dd138e0b6218ac03f051a212c3d8908d210e2e14151846b110e255c11980b30a550a3601f800b0e8e12b42358a9117060a343d5966d157e09ac1478b8516f222ec4438357171a296452b8db31502312435986b5113a2ae42278471093a00dc1e1428d807e002c3a3846b152214b445d8b8d110a0c546b087a516f20a343658b7b230a2ae218ac00b007e14bc5c082a30f6202cc5c241939f3a48fa005c03f00162e1418a87b10326212c2718abf29ba0a246bd8a5083272d1452c8a8100162e1445d8b8d007e064c18b44e3945e229218ac31508d6002c5c2803f1706221c52c8a8109c6531c3d78b7f11762e349d393971096228c5cc8b7a89c722ec2358b5f110e298c3b083150ffa00fc0058b850e7a2e0c5c693a710962b543fa8a7b09c616642da89fa89c7212c37c946d0bca11c44d28ff915e22e64aa6431588d6221c613800b170a00fc45d8b8d113a064e6bd954c8233121c5bd88bb247e2e32005c46b110a297c5218a5915020d5c3a88a911706138c5c49087154e2c24119800b170214ac5af8fa90232308c11b88390b9e16a445d8193171a2dfc7128315196114ae5c086f51712297c5218a59150235341ab8751007e30cc9318cff0cb2193c0c9883910ae526c3d0886d00ba)) (q (ReplayFast.packedGroup 6 0x127e2e18191224a118ea5586a2859f00c417a888914ae0b3c1c186dc859f0b3c01882f50da622b4091842f032227ba217c6a30ed652aa167c03105ea221c52b8c49059e0ece1d283838da616d4a0b42cf8062221c52b8c4905ea1b4c45682cf07490bd636991af0dd60b6e86386a2859f2f2460585b510660c4c17c84950ffa0b6c1678471171e380c2178365218e540c603863485b7221c52c8d4d20be297c52182cf171e126c225886d10ea20f42fb8ba509262c0a167c88714ae312434c4031988222ec018846508c600d417a83b90062003c36d82cf0b42117421a8a39071a0e0c57a859107921f2c4468a611a922a245ae888d14c61d8452f8a1f148629644c18d4d14ae27e45fe8bb917922f9c23b84750c1613a40458505061e24f44b2849f09560d6c1ae8791048e0b6c0bc8a8f0766105224fc4e9093e07f4240806f10da223c2888a6715f916462dd8030870700c400786db059e0bd451c86590706164257ac031001e168421a8a39111a29845318d490ec22a242dd8b5d13f228f625184a503f630024fcc88d14ae345c5e48be70bcf14343708f5a8b77003c36d845d0b76179c422858b012639943e042f5917600c417a800f0db6117451c8c1313df223452b86dd98920e965ae83a51749179e00786db08ba163c42285ba8b47168c31a42f58062309417a43a59772388c5f342f58062003c36d82cf05ea1f0432c83578c62133c36e42f580620bd48d783a51fe10bd6018800f0db60b3c22e96c1086a28e44468a5714c631243b083c90b76168c42292e1074a315c17a870f0b1627e435180931b9a50ec135809906ad16ee36d8bf885eb003c36d845d25c2168c422870f0b161a8c049943b0b76026417a43c9911a29846a48a8914c62f245ae8bb917ce07841e440318da600c2150c5990ff500c615097a101fe179c01849ab99de1d8a150c8bb054125d63ae875b048e250c4d591ad0d1e184c3088566906b2db44ba8c20854300c415080fd0bcd1efe23892af2d810a8601882a10bcd1dae01990310d45179e369866d0c690a861508a390062402c36984cd899a4432171c2e3185e020c00d42a1806214ec51c86d30cda08d415085a32016179c616888d14b2297c52b8d4d1486345c6058bfd2b422d745f38b7717721ffc9d0860b18e628f461184e90b52455a2f3c03101fe00d401886d30cda08d400f910704aa1f0c51c82a10b4622b412a87fd062616ec4468a5914ae35346248d1720be24c45f38ba51a522ee466887be8b77007c8838c5720a5168e42288350c610a8651c86d313160a84018866d0b2318c4266c4cf2aed00c63698030854b1334297859d0bce193a018c8bb006242fc45697a101fe01e41528379076a0ec41f289ef20dd0a9601890bf115a3104bd080ff235e1ff403b81a100f228e41c68c190c6a18e49e487230e1e1dac89281c90d42397c0b984cf111a295c6248a5f148629644d18d4d2d82067c04c82f11e2a20e45fe8ba510da21ac3b18ced1b9a0c043ad82a510c221dc2d185ab0d2900c645d8030858b14f416244dd8b763eea1e4c60b1816223452f8a4314ae2ff4abb87ff15360c3c63984d312c60f22018c03106f222b426e8af5233d137601888ad05421ff41bc8a39111a29646a68c0b17fa1cb43e0875d04663fc41da4331803e47240ce80991ed2020a0a7c591170d00c661d8a39115a1ff41508c41111a2e945fe8b5d15822f2436e8c0b17ce295c530811509ba2c246248d49165a08cc5dc92ad01aa00c40a782a903fa150c8e783e9107a1e42150c331054130eea748c3b0cb22abe31888ad155e130462c4c3ba35e03fca0e4c3197fa3234602418b81fa062a1c1c379070646ba4f7c01f27910b3e007845d105613ec16789ef0c7130b612896b6984f30c403e4c2588c6119401a4c19803e441cbd080ff076a0ec412883fe982719647d58c30981f2b544258226981b3e9c71c83b486a718c42678fae831713d40c54287850e0d4a603d1250e1e1a82586c13115352b8e395884119d1196e5bb8a7b1d4640022eec01d0f9620f43e08c7f239e40045fe87fd17d62dda1f7c01d1792221452b8d170c7a1f0460584030c160fbc0ef865b107a15ec370850d0bea17720efc1df16190fbe39e847907dd196e305801d110a295c68b8c4914be290c52c8d531d4a2b04282853709d20bbc6608367138e40742b1811b078e19143238281200e196c22580db2159196e4028ae30cb530060fe87908b6b2fe486380330d4616d4a554bf98c6a18e438785b50d4103ae48f80ea960711e4665487f906621fa507c4372159215e75d94d710ae37fa43fc07d198e18d40e188ac8fb31f2c5518d130fb22c0c3ed46c9941e585a217c03318d210ba2f0c6c92f4242fc0db8595a24a18e22b6c5950d410a264e4855915461f6c16a87d91a2617842bd856d087644ac377426981fe0ef43d88d0b09f613cc03e8093051209a21fcc87f0e9a1d2c1fc4bf387623d348834bf18d5e304a5f7c7491d212fb6662825c833321fc3a5819908612fae39e8e6a90a70bb442987f497d319f4826855c95631994280425384a60a2455849f38cca543c4f9897097175a3400a86f10d411a0e2ca868317152efe3a2884d177d2f8e3f9858f00f91406a87850097b703c49364bd58eb61d8c398830710c1088611084c8979b1bcc9b34bc5823a) (q (ReplayFast.packedGroup 6 0x18c4075934100624ea4022900b212a137407b87271b06543c37980c70a6a2cfa063c73d052e2df420083df07b6193436440ad8a9e193a022c03101d600cc8d7865926824ea4022807981aa0d5c00e4045a35e431c36986590c624d041c080451d86137426292f70e4e01e4a87925d22f61c7c2418c1d26361d3a041c3eb059500ce00e803101d600cc022866d228e035416d40458da619b431884eb09ea451c80580f5282e22b405682f501f603c4041834f10fe0114171831d063217f437686a10e4e2c740b0815f0ade5ea41a140ad8c6213ac27a833f218e0d3a019c01d006603ac36980ad018e19c47f08c3f18be18c407b80f101f61dc43b384fb0c9242c411882dd2db2125c1028ef8818f02b4018888914b2297c52b8a631aa6336468b8761018e2e3c5608be717922d740988bb90c164e8421b8ddf13f2273447f90ad04263c8c2b1853706aa11d4bb840c781d600cc063873f0da602b41338597299d031e01980eb0f821b4c018873d299e13cc31c90c7085d02b601986d3015a19c41cf40ad81d600cc74686d300621f0441090bf08be505c23084fb216207d431c40998322048a019c0330ce21b4c0188c3f0c6203ec26780992aee209cbd08efb08ce0c4415e40998da600cc3388631224a30fc07580830f82229c0a0849881071e4c7614045915a01140634033829e020c018888514b2354c3698033086a3bec04c8639279212b40568839171e2b045e48bfd16ba04c45dc8399246e462c11e8de90aba152c0378591093902b64548c1e813300c40a780331df6070c05684ff059d00ce041814f0066221452f8a4314b2353436997a1115a01e40d080770ffa417c1c180d50c7218d49e48723003e07240cf809903960bc478a8839179227e48e7886d0bee1e421c1c14f06af00c416dc9ff171d0b3e0a786d300622e3c0988bb9086e540a019c6d300620b3c0198efb08ce209c18882bd0c7252ac16d4033838606e431c912500650b3e3698267224a17842314267908a5184350414f8062020c133840301d60ee43698a15059e22b421a94170b42053a0fac6d30e461c8438781f4829f221452c8d4d1302298c3b08a571a2e297c50f8be717fa2d7460289f927421cacb7582ef029d07d64568461282e431c316917b183a609c2c48015090a07d2167c08301d6285401886d30ffa209c56182cf218e18e42678c30859f0e0487f87e684cf1b4c1c1849f2f41020e4428a590da6020c8c082ce8107020c1e486d300621c3c2ca842e810700c44428a630ec2296407586d30702020c456872107060b3c01584cf04ce18e2167cd4d2b41099e45694170b42118421a8031218e18b4056925d304e167c04e85c704ce11c40a74083892a03ac36980311152020a0a7ca3d16b9020e1c0808300f6170431c90c724ba42d2041c38100fa0c4c21880c70106431c9e4819d029d03ae45d801d01d60b3c33880310da62e3c5d2836720160d5c3698c3f01aa03ecbd0843521590bd636788a7283103ae075801c857b449497b87f881d70b3c36980eb2212035401883b3059e03ac0a18897057903ae167867100621b4c17a80eb217e10d41cf8ee5099a2e3a075c2f5059e050c0188617110e295c5318c490ec22e3c5d283670b465b045dc8ded086e379c85681a72f764f7c07545a38ce21b4c2d797a1086a133658c90ac89334a2407842f5859e19c401886d305ea2e3c5608c0b174a2f9c442836714b2295c4c18c491bde0e7cb6085a317724e240bb8ded13f210dc39d811b11e90e7e3188c5f09f61dbca0c42f5859e19c43698356859f0074167866d00621b4c17a91af01aa0e7c19f83b39dca16ea1cfd11109990d3ea0b838910fe476445642f585ea0b3c33680310da6221c52b8c49074a18d419fd0c7067e070c22f925d069d0cfebd090ff00ee0d3a17ac2cf0cda00c419f900b05e90cfe3698631228e431c3b542cf803a1b4c16783b30b6a46bc32c8631067e42fc39f8821212a13ec0e1807d06221fe424c8598867f18c406a805500620ff44438a591aa62abc21a81c3015a497427f93fd1df624041d39627067e42b41cf83672c9621622dac3b3059e00c4369888914b2295c5308d531892345c6a48a890b6a42fc21a8b8f16ba2f245d28be70d32462c08a836713f20f1c8c78b03258a158a2dac031111229846a48a8914ae345c6248a591aa6353416785b5171e2ff45ae8ba517ce0e9434c91b3274227e408a8479282e13a470085a1090116d601883b30f960b3c36997a1115a06843fe888914c235245448a571a2e312452f8a1f1a62290c52c8d531a9a2e3c5fe8b5d17922e945f386990dce46cc3dc93a113f211e435d888f0b2317dc8e743b3859e00c436983b30b2246bc32c80d50c6213ec2da8435282e3b948568b8e8b6b0b3c1d98591006246bc86385b500623b941d982cf0b2246bc06a85bb971e283c5dc45b58da6196431884fb212a1b1c1c488ed1d1654d45c045918062222452b8c49171e2f9c1d283ef0d310ece16780310da6221c52c8d4d05ea46bc32c80d50c620ecc267865d115a10d4856836710b22e7cc128fae8767125458242f5971e2ff46058ba517ce1cb41b39388859f00c436982f51112295c62482cf0b220ecc85f459180620bd44448a5718920ecc2c845958d42431c2ca4591859e00c417a888914ae312436997a1074a) (ReplayFast.packedGroup 6 0x5e82039c87906ce0dc49a7807280db302c05e803105ea00745608bb917b22f244428a5f14ae29845318a43143e35243b08141047e59bc87081d504da3014399806d19ea5564283850b04d60b54238847708ea14dc249805f171e0de456e83e316ba042c07181fd02990b565ec8ac105aa2ddc1ae912703521e0424042d595824d2c5ae8b5f147a10dc5c7426d806202f417a8141047e07541dc8bc9003a2f644428a5f14864384b378a630ec234c452c8d0717722b043bf820516ee0d7480085f504da11dc23a85050a6e33044678493200a12ac0d381ab249107565e4801d17b2221452f8a4321c259bc531876114ae312450f8a591aa62ee456096c1174a0dbc778826f16ee0754602806d1e5a5094317868d090210ec2f5426f9de20dbc1ae9001158e09cc25485f5119e05ec29b41d586de0754119825f1bbe2e3a11fc1411792007405e82f500622f644428a630ec2295c6248a5f19b234c45dc88391a52529441e883f047e0ee41028b7706ba09b42388477097e141449c8cc1200a01245ae8add069909b600e888514c61d848778ead171d08fe39e8bb92d822e941b78ef1165a09ac3d594dd0a0e2ddc1ae8ac721de09bc25481a9087205ec3e2912f0a6d05065e4801d017a0bd40188bd9110a298c3b08a571a2e312452f8d31148629646a98bb915821d4472687c117ce1dfc0a0966f21c208fc1dc834f16ee0d7480085f504da076c23a85050a6e330424990050a8659c2136c88514be290c80085f518421ff41ae90e12cde298c3b08d3114b2341c6a0924521de3fe4249849d095210d449a894107060b3c29b81ff05aa0ce41368cfc87071b0c456434f8e7a4c5c3d88a5300fe0bc68098b8e847f341c00e8bb915825b045d2836f138e146c922817710bd050639e877f17ce00c4726801d17b22214531876114ae345c6248a5f1a6229645dc8839211620fc0a083b92cb203ec5bb835d05e211c40ed84bf0a0a24e4660900500922d7411f834d971e017c21b8b3a847f0de41f38909047e0f7436b882b0bf65ccc2c28b2e85e300744428a630ec243bc7548b8e859f1b8c14ac1cf22e105065f38d07003a2ee456096c1074a2e940a1836f138e4914778851b165a05dc3e28140840b1cf43d896591f120d344d641d58e7a1ec41e5807f0fd106d635891fa81f7007c14a89212846141cab081b5288d02f605e801c81f31bac5bd40bd981603e4018820505e22e3c5608bd91792017c4428a5914be290c50f82cf0c0a216c05e8ba5070203ecb37849d1d16301471a91410a16070a07dce8d1a5102f642d8605110a295c6248a5f1486296451289a31aa6341c02f8ac10ea218f41b389c7238a450480e8c05017a59bc277849d0f662de46bc8941086a092498988ac817b0d9c5608839107a20fc3ea87d70f9a03ec34b80bd1642199c135848129ba401c5bb40bd817a075447942cf8dd61b0c1a788ad0d421a8ca0b8461083e1084aee81970b0e162c74580150e8e1d0c20283ab1b5d0816201803106f60b3c1788bd91792221442d8a5914be341c5128a43143e0c444c58e8b158234a4602966f0e660814aac42f180620bc21abcadd0eb10b3e1bd845d01f200c437586c316561a8435185b9013220cc579831d02060ebc33282ce81f3007407c82f500622e3c5608c0b1c9a2f643e08bc917ce222402f8a5f14c6290c66c876107060d5c1f7885b073e2e941d986e322e204140e7850709524c5cc0043b39112298c3b08a571a2e297c5218a591a0e1e4425484a3086a112424989350d9a07fc3dd8e0d0ffa3cda1cfc88914c61d8452b8d17189229646a983672272271c80e8df510bd0d5e605888914be290c66c835707072f9c5e4850d0bea151426785dc86af2f9c5e487c117b239346058ac106ae3a345d243579112295c68b8c4914be290c52c805f06ce146c4e3817706ae4384b37885e86af20fc366881b0ac6046c8b8434f971a048a18cc53701be158a07cc01d05ea00c44428a5917b21f04683831113162f240188bd91c9a2f9c07c885b18163a944428a630ec2295c68b8c4914be34c45218ac114b21ff4091896303423a345d28c732272271c25f85370a0a1e4449c849319820fa418c88790e72158c08d8647078e150429e828115ce0adc0ff8df28633297c521896314c2494c18c8a571a2e2b045d28c7322720cfe01b8504863313442be8509120d03e6018888514be290c5e48bd91816117459580990ffa20b40918f9b12c6082ca76837d189e035407c8c73005e0c645ae409981322caa18cc4d10002352a188cc9916f20984b1d42f580620074178c0cd2aed0b6ebbd810323910b3e4a2845d115a00c416781610e4e16f430085df16f50b3e949977b0e8d0b2e3d8870317d50a5e1b484410fd90a465d88bb316c6554c5c842678e7e212c3fa8ad5181e456c3d889a514f62bc443480f7116908c62f294f2840b1ff409187db0342472c4ae848083eb1ec434e41c386d61fc20cfc17f2259057e23a9162829f084c1fa800d0ac60d7451888f910da16b440f414182362b6a07dc0f508f607746f640f58fd61ba2078c813194103ae19989b0818f193c328852f0c52322a03cc5431f5d01163a5858d0fe500ce1f58b30806322ec075803300621b4c32c86311836130407b934107da00548d780f105225b642418078806300cc8d786d30cb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ff44428a571582088c3c08b8f00be01ba196c88514b2353452f8cd9143e05cc5f387fd0e56298c3b08a571582219456b97710a162e3c111823f8c0a59c4175806e84471b0c07c858f2e8905ce39595eb0a222b5a09fc059177200c40668bfd17b22f244428a630ec229644c18d531a0e3534560806d0f961dfc09f822302e62e9406883390c0a59c49908b8f02625dc421b8ddf11fa0d54823840e82e72214531876114ae312452f8a4314b2341c560836f1de205cc19c860504de58b4b38830f24a6247c397871515b601bc91c4173910a295c6248b2d02163bc41b78a5f19b229644c18ac10d861bac35186570ca205cc28386650822105c9d1938d16ba233c19685f5022214da111c06d00b204fc3a28bb9006203345fe8bd917922214531876114ae312452f8cd914b2260c6838d4d15821f2cbb48223174a034419c86052ce24c845c79771033e1e42111d76910721dfc1b78ef1165a3d8c1358849111e1eac51a81170a0e18ac56b413f977200c40668bfd17b22f244428a630ec229644c18d071582225c7268be711f659c4111813f174a07e419c81d52ee2067c116c9f90f2104feb38888514c61d8452b8c4914be290c52c8d0706de388c48f851b027e0ce44fc8791061e1eecbb88815116504feb38888514b2341c1169253027e1c54486422397922ff45ec8e4d110a296468380cd11f659c45f3877f1772298c3b08a571a2e312452f8cd91a9a2b043e5976902422e940fc833908be0d54bb881d483f32ff45e48ac1112e08b40ead321171d04861b78f630a36223a02cc031019a2ff45ec8bc9110a2964683806d00b2118c3bf8745047e11c40ea84210672181409083811d0a088c5c78c6f2d3a0bb44d38b5c824300c45ec96712c5a18f44428a57189229646a68ac1174a397c23c847b171e0d9c47e969d01be24544a38715024223bc1e3820d04860a020eac23f00b200c40668bfd17b22f244428a630ec2295c68b8a5f148629646a98d071a9a2b047268be711f607e4b3881db0d56075419c83df174a4c845c791b31a6e23f406f89f909761c543c8893911de07fc1ca84aa87bf11e44fc83de847f00c40668bfd179210c411f446397fa2f244428a5f143e2b046028c310e56359c04787fd102a204c477850b085e1204119820d0c5e58b406a84ef255a2e3a218c03117b2221452c8d071a9a2b043a2842106721814b16967108623a145c788fd2d3a037c38a8b5d11de0d148eb443180622f64b38962d0c7a221452b8c4914b235345608ba5123e397c5c78ded06ce23f4b4e89150e2a048447783950bd5108637583b2847f01642018031019a2ff45ec8bc9110a297c50f8a591aa6341c6a68ac1112e39345f388fb03f259c4af586ab180a075419c823f174a4c845c791b31a6e23f406f84bb0e2a24e44778395252a0b3c0ff423f910a2964683833914c61d8452b8d171892297c52189f922721e443dd84a3102a115c0eb839511dd07561d2842080b300c40668bfd17b22f244428a571a2e312452f8cd914b2341c6a68ac10f965da402c8471066e0d3c11f8c0518621cac3fe881510262b5c283842f09262c0c5d2838126963db45ae875903aa2e3c302969c885f017cb388b8f0c0a2caa11fc83900622f6456087cb0efe1d142188e85109208fc5c78a330672017c47e434f866e2f645608e4d17ce59c40ed888f09d201ce037935a80b32f240188bd917fa221452f8cd92ed20334531876114b23534039842f069e301461888430e562054409886510c62b5c2a6850726962d740d484a903f601621a7c63d00622f644428a5f19b25da441c8a630ec229646838d4d15821dfc3a2823f06721814b1696711d0a2e3c47e80df135e1c541a788ef072a128a217c031019a2ff45ec8bc9110a297c66c8be7085e2f245fe803117b239344428a591a0e033447d967117ce01cc52f8cd92ed220e4531876114ae345c6a98d4d15821f2c3bf84210672117c042835526422e3c8d98d37177a12a222fc849111e28d451993a10dc6243c47e925680e700c45ec8bfd110a297c66c97690806298c3b08a57189229646838d4d1582225c5d2807308623014618872b1636204c4328ad7094606a43c3905d08ad10c65d2883900622f6456087cb0efe1d147ff8e5f03aa2e3c19c805f06ce23f47b18a33109101ce5fe8bd9110a297c66c8e4d17ce07e4b388073085f3014618851110c64e8a039c88514be3364bb488390806298c3b08a571a2e31246988a591a0e353456087cb112e1dfc210833922721e4444784a31ec60cd41b380731f4a115a210c7451ffe2b0444b83b3045a09b437886ed171e11840c88e3f0029107e1bc83e504be2372202c0f90b2e4a921f7c31113150f6e15183aa8447213c4268b73002a088c20081371bad034637586c301f21a8c86f8c750b2e03421d2c84f109a0f6c1d243df89d201bc3dd43db8de200521e5c7bb0f2220541e4caf710e50ece3618745074a3ffc0a643a5909e213400a8197070a163c3f19418869f219c43293a30a3a371a1a6c06f05e90ce6302902a85eb17e43c8887485ab2fd43e58d9511720a3c1a5426d904e2f8a11fcfff0702053437886ed002a0bb42418c6e83ab1bac0a6c6c316f6163c2cb941700fa1d1c0c890fe82831cfc41086830d860e0c5c5858f282d02f637586c301f21a8c2c78191282e) (ReplayFast.packedGroup 6 0x10ca09fc5190bf226cc4ea40f788ba0dec07b8495027e4ab41d782db02aa419209fc0f7092a11741bd8883063a215403e8a770bfe170407c8f8700361edc132412786f60d5a07bc98b0e1630ca063c031018e03dc60587ff17f903de00e8ac118162f645fe8e4d17ce2e3c3969577110e255c52c8a5f14ae298c6398245047a341c5218d170ec2258c54d80d189b20db40e1887d0a0a03360ed9244818f031c4c586ab003a00c46058bd917fa2f9c5848885046629649568d072efd031e00e8031092a031c3fe845d06f601646058bd917fa2f9c4428b0914b2297c52b82331a9a290c68b92ad075e3ebc16d816102ca058c26783f116ee308c2f987270ad21b7c87b40c788ba0dec64c86c327e60b8c19880ef05b5023e4e8834c80b3016400e408986f611744c5824d0bd101b653687a480bf1d1436183b3074a1bc43768fff04da0054230819105da54d43fd859707110166036803117b2221452c8d5300b2017c0448471011e034406380cd2be65b040e083ab0c0a0d145ae841f2d3a2e3a066c4350e7e20845ec814108ba505c3028b8f2d3a2d7406690bd0eea08cc1d58e33068a2e92066c6650e7e577427887f32d1a59e49448c8b2a1e17b432a40c780622f645e480d1110a29646a980c72be62ee4b6081c10f62181442d8b77005e59c47568b8f1d16377c06f80f7095a230a063c03117b20344410814100221174302950f171e5a745ae8665018d023e02f806d00b21cfc4108bc9110a297c6988a4314b2354c26790bd0eea08cc04782330e7e133c3ba87b116ee0d7467e82af056e2d7413585430cca049c114865a8113017c036805910421d440188bd917922214531876114ae312452f8a4314b2260c6a98ac10f96225c04480d1086a3fe45bb80cd180a04fc5dc81c10c0a00bc0ea8b8f0262377c0cf93ff01be406c6fa814e83ab035421a9651001e097c5d283a3165a3a84252814516b9070639f882100621b0c07c86eb04461a8caee81b92e0504fe0188bd9110a298c3b080d1086a3fe45bb882114ae31245608141085e1174302885b171e5a7425184a516ba0d6c1a284bb174a24e4bdd8dec819b2f644428a630ec2034421a8ff916ee03343d895f281a3208485f83830d564c0a066c82117b22214531876114b2341c0a080110c0a39dc35590bf131610d45c78ff91afa2ddc5ae94ed0f6227ca044c06d00b21cfc4108bc9110a29646a984cf217a1dd41198089011f0eac12f9695171e32646ef90bf177210d476180051749022626790bd046600c45ec84db10421d444428a630ec2297c6988a4314b2341c56087cb112e023c5f58bb916ee0d747fc82b7035210e42a1826310e9017e02c803117b22f244428a630ec2295c68b8a5f19b229646838ac100da39345f38089180a3accaea851103ba453402f80cd11f639dcb3885450a9202d40a386ab0bea42fc3c8843501a2047e4998b3a81a324542748479023d033602f847100622f645f38bc9110a295c68b806d00b2022460295d502161cfc4108a5f143e2b0426784d1217a1dd41d582c105760f84b608ba51122050202fcbe700622f645e4888514b2341c52f8cd900da01640448c050a22453452b8d172baa3acc0ee8e4d0e7e20845318761143e2b0402f84cf2bba23ec73b96710a8a15243f980b5028e1aac2fa8839217e1e446c4972f086a1cdc253855d0381017e5f3803117b22f244428a591a0e297c66c806d00b202246028511229a295c68b95d51d66077439f882114c61d846a98ac1217a1dd411983ab04be5a545c78c9900be377c85f8bb9086a050411684a281132f9c0188e4d17b22f244428a630ec2295c68b8a5f1a62290c52c8d530f961dfc04481db01a257cc5dc96c10f6211d45bb835d019a39dcb3886ab217e10d4255813f03aa27e42748537111e24cc5758cfd03fd075601895f30f622ddc5dc8ac1112e3ab43b2843f171d04fe2fb85b310e903360688bb901121cfc410888514b2354c26780cd217a1b0c11994bf1bbe163cba28b8e81a32f9c0188bd91792221452b8d170112076c726882114c61d8452f8a4314b2354c6838ac10282216c06688fb1cee59c435590bf131610d45c78d3701be27e43c884ab03fe24cc49a8937122a13a423c8337023e2bac8c781c3073103365f3803117b22f244428a571a2e076c3bf882114be34c452187cb099e42f45f5823316ee27e41ae82af056e0ccc2a1888f10e502265f3803117b222145318761019a57cc5dc87b116ee3fe4877843501122e3a066cbe7006239345ec8bc9110a298c3b08a5f1a62290c52c8d071582050442d808f1cee59c435590bf086a4a5425189f9059e1e42047c73f104200c45ec84cf217a2fac1198b7706ba3fe415b84350a8642fc188865a80b300c45ec8bc9110a297c50f8cd914b23534560806d17fa033402c8bb9011e11dc23a80d1180a30c457181730ffa13a45f3806f00be59c45c786050445034602c808f2d8200c40668bfd17b22f244428a591a0e3534560806d027e034419c86052c5a59c49908b8f026223f406f8715238904fe5dc847508ee5b0401880cd17fa2f644428a591a0e35345608e4d2ce207e419c81d511fa27e4274408f80b22ee401880cd17fa2f645e4888514be287c66c8a591a9a295c560806d027e3014618872b11de05cc5f3832d1ace023c285820d047e)) (q (ReplayFast.packedGroup 6 0x3d409085630d62136434981a30c4d00f65fe803117b22b0402c80c7008a221c52f8d31148629646a98d070a521d147428155171e2ddc121921b04d61eac41c803d1842487c0b08b5c80bf049c2428483163d013e29490cf0249011602f801d00622ff45f38bd9110a298c3b08a571a2e312452f8a1f148629646a98d071c9a031c02c8045009e021c6398239102a204c08580cd020a40045bb80f7180a1cac66141058b96173408240f7803a2b040418d5916ba05845c740cd9772007456096c1174a49141b781d72815013e0638bfd00be01145dc801d00622f9c5ec888514c61d845308d4914ae312452f8a1f148629646a98d071c9a2b0402c853b019a013c0e58477248a074c5bb8101180a1cacb978b1b03060f9407b895a83a7452c1ae81d4809f0074560853b00e24114b38924503ba2e3c267847108ea0d742828b7711d251fc0278c05210a359c5ae85070cf6246402897b8819b2ee400e8ac12d822e94922836f0a3601c61e588130f7501165dc801d00622f9c5ec888514c61d8452b8d171892297c5218a591a0e35347268ac10f96016429d908b00e203346028843008a2ddc1ae81dd024211dc25481d30529077621d84ab034e06ac6f0412189d20594033808e808b2ee40668c050e5600745f38bd9110a298c3b08a591a0e295c7268ac1008a11dc9228b1b0242060e098940a82431cac1f2895b09b203de27080d185d61202022c2a3019a3014421801d17ce2f644428a571a2e3934845883914c61d845308d4914be290c52c8d531a0e353456087cb0a7623e428284e911d20774027834f099e138404781a1208a42144138b8f16ba19ec48c80510dae17fc02285c50ad2162429c40cd803a2f9c5ec888514ae345c726908b1072298c3b08a591a0e2b043e588970efe1d1471d8b7706ba0334447884908ee074451a8a33248a233c03785c8819b00745f38bd9110a29646a98ac9171e0de41ae8a630ec2297c6988d0714ae39345608475066a0cac0af905b248a12a47d28435046608dc1d783b507ce03545ae88fb1bc2052426c84e110fa1d9438e837711ed01c65dc801d15825b045d2924506de048428d8f631636059202fc403003a00c45fe8be717b22214531876114ae345c52f8a1f148629646838d4d1c9a2b0406380590a7603dc0388ba500be30144d8872b198601840688b7706ba09d40e080cd0305034600e8be7110a297c5218a591a9a018452b8d17143e1cac7268cc3174a298c3b08ac10a7609fc5c780d1047f0d54963844b0381060e177924502c9017e00e803117b22214531876114ae345c52f8a4314b2341c56080590a76017c11f833903060f2c2e386e118e608e408287fd0216172c0089001002a2ddc2429278830700740e5826502026002038c03100b2031c5fe80f7003a2f9c5ec888514ae297c50f8a591c9a01c4602872b2cc60932038c403003a00c45ec888514ae345c6248a5f148629644d18d531a0e353456080590a761d1402f9139067208fc1e586e118e608e408287fd102a01bc08d85d10a2602240eb89250a962e3c0c1823d00e2187c348423f80be1d140188bd903421ac441389bf0112039c5c740f7880600745f38bd9110a298c3b08a571a2e297c6988a4314b2341c6a68e4d158214ec845823f174a09b4602872b10860aec5c780f704fe0ce45bb835d04ca13a41779245011d0aee421872b003a2f9c4428a571a2e39348458a591aa635348d980d1803a2f9c5ec888514c61d8452b8d1714b2341c6a68e4d1582502c8d280d1072623ea13fc45d04765ada136c8390806007456087cb112e1dfc3a2805f1c760ce45bb835d04ca223c19b833520b649147fc8fa50486115a132c1db059e12a211fcd171892341c6a68ac1047e30143958843049b345c00e8ac12816581c960837112b22e3c331913901ed08fe20187cb112e1dfc02f91390672223c1aa8479066a3d8c25181a920ba21e422b822d860e2792111c3552ffe06a4bdd41f9a48e308a0eec93f0c064914037883100ce13843ad86250ec61cc431580df048d075640a81c18b5a0f220b2c53709d2124c03784e126b5058e2d885b314b505362c785c4827f085c13f40f788ba0dec3618b2b2f4220a40c8814d2a6a25cc3768014818f016401880c701ee00746058bd917fa2ee43ff872d027e058c0988b8f086e55dc4ab82bf2159058e1c68bfd181618f429d957702c6221c63f84cf14be17cc5218f8730521edc5bb413f981614ec41c8d29107a04fc5bb8bfd18161cb43ff8ac12aee221c4ab84d909c2297c52b8a43046e0594611413f8a5204fa0b2c5f90f02274209fd2a1024b543c61940f7818e00c407b801d18162ff47268b0c81ef031c02c853b00620e3400e8ac118162f645fe8e4d17721ffc396888516122a6c52c8a5f14ae0dd46a68a251486568470a84d90f0224f44e880f70bf220f409240f787d2308c1ad8246818f016429d8031018e18f400e8c0b17b22ff43ff872d01ee2e3c91688872aee2ddc52f84e102aa290c50f8d29180a21ac3c48e9d027d03de063863d00b214ec018838d01ee058e6028d2918162ff439687ff003a221c4ab95771362296452f820d1a9a290c50f806130521e2474e8247136a14620b0c813102a15fc380887b1c1905562948661186628243db86f72a1e42ec32992a107125b0c09a83472522) (ReplayFast.packedGroup 6 0x2ddc52d843f0eca058c0fc408382462ee40188bd917ce222452b8d1714be287c5218e4d158200241dc80590a76302c0418d29180a1ccc630942519865cbcb37837506ee04942b1835506ba4b2a041cc0b024600c45ec8be71112297c5218a591a0e2b04004803d00b214ec3d7873d010607cc6ce8b771932238c0d0846501f620e48008359020a049a07dc73d0f5e4ddc3d180fb1b42148c10181870571020e3bf8c0b17722224531876114be34c452c8d5315820ee429d8131171e502c0bb84370e7636dc1cd962302be037c041854b0ac62ddc472894906ba0134802412380622f645f3888914ae345c52f8a1f148629646a98d071c9a2b04004803d0ea2016429d8897026a048c3e58821008a0fbc602805f171e334441c972f029a2ddc1ae8c21200216b42fc89d313aa27640e19007103d053639f88210f7a3c4c591412397b239345f381351112295c68b8a5f143e290c52c8ac10a76302c7468d29180a4504b978c6119a259bc0918124826b222452b8d1714be287c5218ac10a7605047468c0b1a523014399972f18c2330cb37812502465092093d24715ed04964448a630ec2295c68b8a5f1486296468385ad10e607042fc924513a2076c19984e88247085c56083b906aa0d745bb813f018e25245c7836d0ac503de41086bd09da340a063c45d2be90026004801c813317fc27b814c801300f402c800901322e944448a5914ae354c62480c70f5e1ef489d40c797720654b8c9363171d026601e80090e7e20843e5875100b214ec0188897028202240228c0517b22f9c5d28b8f110e0d9c52c8a5f14ae341c6a98a431892345c821851b1896334427489d11456017c41c87bb02c6207c2fc830480bf1cfc4108fff0fea326457282ad217d013e1b3960720361cdc2ae811b101d011601e873f1042022402c87af0d7a5c6427b84ed282e2c8c1c48a7b0bd1002602c853b00620024b608ac118162f647268be7174a2ee4444836f14b2297c52b8a63284a24b40bb8d07138e290c6248d170ec249145968ef11c46146c08d80610aba158c2a58937129220141118c210501002601e80311582302c5ec8e4d17ce2e944448a5914be295c50f8c491a2e00246948c050e6638d43c58cc3108e3cb4206804522724b043314045974a011440d8def171d00260188bd917ce222452b8d1714b2268c6a98d07174a39346058ac10806016429d877f001244e44e3804f171e0d9cb039043203a018404c805f0af61b8411c86970236159202fc47900be2c0a04cc88914b2354c1b39043138e295c68b913914c61d846248a5f148628944d18d071bda0e7c6fa811b100615dc56786ad248e1f74370856b064a21c2030c83f21161b3402fc5050ac626cc08d90f30c8d013e3bf803117b22f9c4448a630ec2295c68b8c4914be290c52c8d071c9a00f43a88059071a0dec22e83ef0ffa048c0278c2116ee513c02184cf145e035447d404f834211741bd8839107e422c36684e91266013c23887bf1a7e06dc1be8a2f2af6063457885230f51013e0188bd9009e050c55981ff1d7a2dda027cba515822d745178c79022a03541b988d30c8d002601e80590f5e2e940188bd90d86013c022812311522e3c0048191040e072406a8d791ff61892022c6c306f6117404c8b2b085a54d402291c8809f0e0c15686bc808b20ac54e88ed003e166c1c2403d803a016406380450062221c52f8a1f0cc214ec01e8bd917fa03dc0278c0500be26c46b3850700c203e6375864e80c309ac52f8a4314b235340308a1f1ace1cac5dc8ac114c61d846838a570c0a0c3c4e6813106ee4bc45ae865f0d62232c1ae9001019b172c0e0405f80b2031c02280f7009e301401e8bfd00622f64330853b00be1814421872b17722b044438a5714b218f4093830f139a2e3c1bb80cd039603e45ae8add0692125a07cc477110e298c3b08a591a0e35340fd8339163612a4252886506ba10ec4308cb480bf1bac07c86510b2e437c09a404f809e049402f40f7807a2ee45fe803117b201640638045110e295c6248a5f143e29643308ba506de2cb4778810b04d603dc0b08c050e56359c283865527261baa0b0cd47017a0496427950e81ef016406380450062221c52b8c49007a2ee45d28ef104d62cb45fe8bd90cc220e405e8c050e56042c5dc836f14b227343028b06817b14a445c405f809e066c6a3404f8e8a013a01ec059018e0114018888714c61d8452f8a1f148629646a98d071a9a02f45608bd917fa181401e8c050e5603dc0c18d670a0e017c5c7934b16ba0584706812506723a74435886d0d62462c24d84e4830730145fe8bd9017a14ec02f8b8f024f210c39586051582221c531876114b218f44e6861d06da03340928b5d068a2ddc1ae82a707220742092c6051aa6341c6a681611c1a1ac43aa40f797fa00f4602872b018e011405e803117b2221c52f8a1f174a03dc4d88e131e5a2ddc52f8a4314b23534030872b0c0a2b045318761143e341c4e692c106ca0d9c465865f171e2d7422e823b2d0103de5fe8059018e0114018803d180a2e945ec80bd0c7a14ec4438a5f143e598c39586051582298c3b08a59139a4b041b2836706e22e3c066847b01ee2ddc1ae81cd039e12a207bc45d14c2352452c8d4d04764ab41d780d507e20aa45ae40cd9082181452f8a4314b2268c6838d4d11f2))) (q (q (ReplayFast.packedGroup 6 0x354c0c1405b971e016c0b0c0091821016e4448a591a0e354c54091a700b63534041822280b721e443b87310e5e016c0b0424380120da4458423b88aa1ae4073927e845311548578dd08447222c52c861d110a296454091a71a9a4d3483384810c5e494c1b6887d2ee633c210bc6a10b2e1d1a102c00917f63e7461a420383021bba0fcc6051116383452c86b10d5a354c89f869b060e305a0edca571892297c5218c73030a21b2098c1311729065e37e856d0d46065c00a41d58f6e3d1a0e9c62b0eb503161b786050302043406c80c4839b18147b741c992161f6a0dfc7db156e1f7a0dbc49309662c0c29b8943078609cc124415982b21fd209fc36b06d221e4668860f0a0a0bbc3c68cc11ff204fa0cdc1631112295c6248a5f148629646838c73030a1eea0b1c16304c611247b341958c0a222452c89c706ce222452c901d1a0e333c018860514ae345c6248a5f1486066c2a58195100a31ca0cdc3670c0a037c82a90ad0d5a112442f41958aba152c28288052471064640984e114260ce20c6caa3207a15620c1d1b31112296468380311a9a060c8d2925306da21f42bc4187a03632244e641859ec6223a0c1c879111229646a98d07067248dc8d2872f02c313bc3ab839c82b709142248e3282ab199420c41519a8632020a6d5c529b2007c2cc41498df21bec4c9946a8283282c1d44135942e1d72098cbd116ce555c5018d3a82472f4c54d8bce81e70f9412f80f325e256c204ac37907ca025207cc73f10962b541de87f515e22694263822881ef1cac047935b0ebe2054093886100ce4002047c4d910fa152c1ad843903a2023a075cc830a090346531876114ae345c6248a5f143e33645218a591a0e3534302913918e61eec3c8887501a2223c0b9812081a311e47b1887909c9002645d8008818f0dbc0af8ac70822060456d40a9a8c603a204cc6051a0e0262044c72d1016022204cc9a30c4602dc8be408984821d72041c02b004e00a49648a9080bf349c552405983be0bbc19b80ea808b0da421b91791bbd00f63028049123a00f419786211e7216ac068403d89b61344068403b89b221f42ae871d0d62246c8be40318c0a1ac4b3f400f97a61cb45e74009803a002401e8059006200ec022800f0106017c39f84051d522f643028ac1180a2ddc5dc8131171e22241ae8437215a4ffc52c8a5f01ce037c39b87351aa6260c52185a50ac6067c47c85ac80bf016401e8009008a020c007803b0062017c5ec8c0b180a2ddc5dc8d2902622e3c444942106ba10dc8568a5914be181c30480e71aa6290c2d685a4810719843d78b3480bf003c004804500b2198401e853b00620de4745805f00a62b045ec8c0b180a2ddc6948733110e0d7452f8cf51486141cb37900101f217cc2e586050ad2594c0e0405f92120a4c41584f71ea1003e022803b001200f402c80310f7a003c02f88210e7e1014b8c8b4501ee52fc29085251df6166202fc20517b2302c6028bb902622e3c21b942522ee18145ae86eb1eb1011601d8009007a0164b60804500be020c7728089174a3014a038b768113020c01d8059007a0024022873f1042198401887bd129e03dcb8c8775086a3bec45592e1046613b4a4a81bf011228140028b8e81130144503408380b200f4004803b008a017c0ca87bd110e295c624913a80bf1cfc410866121861ebc29480a9109a5c6485d80f909ee1664a5f40458076002401e8059006201144bd805f1dca2b045ec8ba5181630145dc8b8f0e66509444386050309017e02c803d0012011401d803100be2f645d28c0b180a2ee4302836f2849017e12f80430f7a198401886c30dd61a8c79281031b5228ba022c6610f5e14a439e90b28077002401e80590106208439f80450112017c3b4803b1d862c5201dc14d028220843308099217e326436c803a81331cfca0b846109ee1e5400d893a8107031c01e800900b21984041809907023a2c29d803102462b045ec8c0b180a2ddc6948b8f0c0a221c1ae8a5f1486287cb3790011c6a172c28381c126961ac47068b5c8247031c01e808307023a2c0188bd916ee34a44438a5914be341c5218c210ffa0fba063c03d00120164330808301320e0474587510a7600c4063812317b2302c6028d29171e2d7430287332d3a3834a128cf50d5a0dac1b684af0f2d048e1c093f90906269a04cc6eb04ad020e04c8083001201640188bd9174a302c6028d29171e1ccc443836719ea296428391030cc203e207bc8ad24621dda041c0590012198401e87af015242ec27b8389282e020a04cc0590012198401e845d06f6020cb63837b08ba00c43de804304be28bc0818d3f18fa54d44768a9d06765eb400a82c903de19542a98a4723921df2041c7af0a521cf40aa815b02a1003e3de96a080130074004803d00b214ec0188ac117b22f9c4448a5914be295c5318d531486345c3b081231772020c07b8c05001e334404c8b77024b0d7403381dd04ca03ee61090010b5a070498285f908ea2bea04cc73f0f7a07cc178971880cf210c4448a571a2e3344531876114be34c45218a591a0e0d740ee826509d224cc4e8809900ce10e417a84ab061207fc15b921b02921e1ca2340998902049c0b18c22801f20845dc888914be290c52c8d531a0e2b0444b86c30706026421a800f02622e3c821839904665c6485e87bd099e) (ReplayFast.packedGroup 6 0xf1a24fd3891742222a24dc5b104c51266371811d1fb900a6002867f1139009e01380291af22a520bec60b010e1b8c0be90d8892f09246bc40af815e2ec224acb3317120052236c41d1e5e1cfc00b8853230511a6740802488cf09ec79683c7022223e2232cd1b03b32a0495481d888c72e0c167830505b6182c39982a688c32ffc55a8be1173e2f0c1638b7083b307645bf445f890a008a22ec2db08ab3d145e8445383022542220c43f019110ce0b0801d171e02bc5dc4431901a496424041d985c6001c5d4407583b21a3a004c00900e910be004853e885300249b741ed801207b209dc009027500960048024820f00240834427801260ca211c0090851108600489ba84130024104441f801249c220ec0090d51105e0048c5488270024372440d801239ca1afc00906bd101600492108803002458743ef8012362a1f4c0092c3d0f860048e1887bf0024b1043cb80125b6a1e4c0091a550f0e0048a368767002467343a5801235921d1c00923a50e7e004948c873b0024696439780121bfa1cac00915bd0e4e0049274872300247a04385801260221c1c0092f190d5e00493e6869f002420e434d8012201a1a4c0092c150d1e004956486770024ac043378012236a199c009118d0cc6004967c865f0024a9b432d80121e6a192c0091f850c760048fbe86230024574430d80122af2183c00911810c160048c0885e300245d142eb80122d6a171c00917ad0b6e0048c0285ab00245e342cf80122f9215dc00908d10a56004846c847f002441b422b80122fea0f7c009105d03260048b74815700245db40838012020c0558aad17f62e145fa888714b2297c5318a811aa6287c3b0926f052a2e0c1498f65093a12ec24989392b2a30d461580c917ba182cb9781c324a60e640c3867f23160d740c1c1d116750326004808301562fd45fd888714c61d845c28a59150249bc556829517060a4c7b28493186a56546158007175e295c6248d5300b6196467f86f51872193c0858b9b10b2141c1e3932519ea09dc33f40ab8106016c30b818300160b3c4438a591a9a2604055800900b6020c0c1800b059e221c52c8d4d1302295c6248a5f143e34c44c1872b1706032411586f50cb233fc327810b0a0e58846b3939b06be210423881ef1bda2e8c61c82fb2b762edc382820b0ac24ffa115c0090546221c52c8d4d1aa646cc4c08a630ec2297c50f8a430e562e0c5f2860b27fe273415391a5176e0d941b38ba3090e057437d8ab91e5e4afcaf5878b291a072c28b823f0575057624394c5251d0326004872b0016016c5ba956d15a608ac90d8ce72b0209ac13b84cf1746121c1c0930901920f8c200815d025618ec95f870b116d0b3e00494fd180502ae395888714b22a048d38d4d1022391c99e8003113a4d3c11e81b101562702160c81d113a0c1c3ae42bb910e295c6248a5f143e2964395860f1dee2bf41b3860d13990816228851e810700240418bfb052a002c1029595057622240048bfb2b2a212c3a2800b0efe016c52c8a571502001c624889d175e1ff49a48101092200448ad88a5134a0b54238826b173621641e142bb80122fec5b68887015e29645318baf15021d8444e8ff90ffa11c4155c0111149081604182950016346c540820481070a5400594fd010505a6147930907d60aaa080c7b70202122c27140f18e8a2694b36826b23063792041c009110e29646a68d530106295c6248a5f1a620a54005805b057605a4078884b057e0b041648cff09224cfc085936f268d0b26004850710961d1452b8d17189229644c1800b17062f948ad860b0ff63d6c32382d10dbe042ca7c847105922edca2691850846329c21396310a5a2f6a164c369072d0b06004884b0e8a2e0c3db82ad1c76138c5f28ba308e2182c1b38c2881e300241518a57189229644c18d531a9a2e0c3bf8d2b18121d74736823d054e21ec30586130c2219f45f2899519fe0ab40858bc701e212741608bb7004a2e8c590919115b50b0600486f517061c742208de908222d6c23893ab15610a9e00482a682d30024005805b0ffa560456a874510961fd452e833b02d20afc8ad849119fe4cfc5db810b165a2e8a15fc0090e8a2694b36826b051e229481d8ba282d3002433687b7055a38ec6ec85230a4e05a43d2826b28510aee004800b16ea55b47378c090e8a212c115921b04d626943d2834b0a46149c1c482b9a30a338a156c6f51d750a9e52c8a57139a5e041b3830c852b00245c78c1129fa2ff2149c8170d6636ca12bcb33177e104a115c009045509362a1912081cf1a243ef405b80b60e3c073801d001214cc2378b830d5e0ea4395881108d6284444d8a6f1d823b2400182bf001214cc5c192a708dd039e004805b0a660e3c235881108de095c5c186af113629bc1228a69133e29c4521897912da3b2476086050efe344c8d4824d129209b43a2884b11c2293c2af827f0aaa1c441b3923901ce037c5f882810e2a1cbc778905d0902157458189290ae909fe004853317061abc71d933f09be37f4264426d9372090c496425780b60072126c63f049a1ae4073823b0c4e0db426c8562849b30f424988df09c2037c313424588a609148da42238c0a061a02dc00900b62dfc5e794fd17ad016e004805b17f656546e886af0ab5060e5c794fd02c1016e02d800b170618144438a591a9a)) (q (ReplayFast.packedGroup 6 0xe64070835d118612ac0e8918b03fd038633f8a9681af21e41b381c32d4e1e2205ac033016a020c183803f089a222452c8d53150230d43fe82e5004e298c3b08dd117060a4c93781ab1e62297c50f8a430d6a1d443438881173e1ca40028d3b152d02d6019839700663b94183803f089a138c057cdd12e4a1aaca5c40819076200454388471e5a0b62019c0b5010202bc26483a914a22384183803f170600cc02d846f1cfa1abc5378a7114ea3b2450e8a430ec2372c20c80d71392121c1c083d110724afcb978a79039604ac07083dd16b249fc1f5873709de157c1ae85ac81c35cbc43c836b06da5bac3c485170ddd035e1838b830102294435780af099200fc73e8a6f1d92372c53a876114d2336c4f5860b0752238468983b906d200b40cf815f16b2037c39a873717d2198c2b1891b122e435a05ac3071706020405784c90c160ea401f855904860094afe833680670c1c5c18081015e132430583a914a22384689803f0066121c1c08469071e1cac4088a4f186e5fa499e855f14de25dc50d815d125e46d41228ab906da20e465b4033860e2e0c04080af0992182c1d48a5111c200fc4e48369000e265c4f48a1b02be00cc20c88ff120a02d4537892f0e6a1cdc66886ee816b020405784c9075229444708d13060e00fc5c1926f186a36e47b288170356124c240972f0a6e152c28b87370f1100ce0408a51075202bc1838b830992182c4e4803f06d22d041c7873f11c2001c4cb815f147e0aec3e58d13016a29bc534896d125e336c65d87350e6e067c06b8a7901c20fd43fe88251dea30849e3820713ce157c7f286a703d600ca070c6b30d6a120438e969681af294442088f90dde257c0c091752cbd02d60a1808114a20ea4057830717061324305803f06d22d041c780071436265c4708d1324de30d46dc8f65102e06ac355849309025cbc7f2893512ba270c105871d0a96337c4c2898712da24bc4d08cbb028e19fa057c08114a20c1c01f8b83015e11bc73e8a711452290c1d488e11a2602d408c85590486009421083d710763ee4b37823b13920b5c06f80a6816b0c1c37a808114a200fc5c180af08de39f45378a1d12da0ea447080b513920e04a268839257e48a409b826b0f161e3c43c85071b6e055432940b581022944183803f170602bc2378e7d14ea1d845348cdb14de25b435783a911c2344c1b49045005a067c5ac8db701be1cdc20c8be9068a24dc067855e815f02041d48a5111c20c1c01f8b8318721bd44e49021083202bc08c855908420cdc1eb873310760b5c53880d701c228a43ec40af8dea33fc09b82fb0bb10206183803f1706020c3a880af016a0c3416d82e31112181452c8a5f14ae341c5218d1702fa1f2c39f8017030e0b3c6688031027e10d421b84490156121c1c0885315723cac41c92bf0102072c198849b0f7504fe05a8307007e0b6c4448a591a0e2e0c05782e3030e00c41678a571a2e3344302817d0106005c39f87cb14c61d8452f8a1f1486354c186875107720624055848710a62ae441c92bf03961eec0b188792dd604fa0c4c307007e2224531876114b2260c6a98b830c0a0da49ff819f02be406c1cd87370631061e18380b5007e22245c180af05c618140be8083002e1bd40c38435086e02ac2438381289a10b4851946d257e06240f482e70fde063c328865700fa130439087170b89061e18380b505b600fc4448b83015e0b8c302817d0dea297c50f8083030e02ac2438381289a11b495f9229026e09ac3c5878f10f2141c8bb86530cca0baa0c3c307016a0b6c01f8889170602bc171860502fa1f2c52f8a4314b2260c6a9830d01061d441b493ff1bbe067c80d917707360bac06f83450882053a0beca5f143e0b6c183803f083a0f7c1e58785054d02d60578307007e2e0c05a8455060e2e0c01f8e4d089a22241498dd114b2297c53186af0d6a2a046a989a3143e1d845e58aa124de30d47988493090212740d5893513865cbc0e189cd0732061c33f918b028f05f4067c35d167502d6183803f015e2e0c22e8307007e11340578b8311120a4c6e88a5914be298c3578a8103b2287c3b08aa124de30d4243802507021bd40d588b7257e48a409b826b19f61e3a057c307007e020c1dc8b8308d2033c05782db01560b3c444843706d2182c8568a5914be295c5318463139a354c4c18cd91a2e1d8439f80172362067c0af82330ef6133c27c82d5083e13542a48cd1016a051c3da40af819e0c1c01f808308d202bc271c307007e11340418b8311120a4c6e88a5914be298c35a8a811aa6001c5358a1f0ec249bc5548bab03561274305972f03865c940c380d5016a155c26a8ba6819f0c1c01f808308d2033c16d80ab111210dc1b490ad14be035450f86f50cb2193c31b850709e64a941ef40cf860e00fc226808308d222246e88a590d562a0453591111e621bd467f86590ffa4d045cc8409257e033a0d5c9c5185606ac249403380663f9226dc6f50cb24d04add44438a5a5cca1faca5108d6272422183690ea20ea43e4801314de29a4119892f19b61ddc3bd873709f20eac15183f504920604b4f44cd89924e8420c44c78dd61b043a08bac805b0da4016428186ce05dc39d856305025fda262cd0f11a912be3d8812929da27ca0f2c4dd0e4d04e60f28138878f09dc52c8a570ea62734624884112ce) (q (ReplayFast.packedGroup 6 0xbc41b3888714b2354c8218a57189205845c18605139a009c18680830e7a1d443d78529068253bc3d382eb080a0c141358e0d04261ce459086ad03f20434461403f806600fa002c033061a020c013877f298e0b544438a5914be295c5218c491a2e01141788367009e0b3c6f781611706182c9c480b5060a05dc4e380050892112c42f880321c217dc63992390d9a308c2828cc105010016019804f059e009c4438a57189201140b08b830c16296417880b5060a271c1b38177271237bc53187611a2e297c52189a31aa60c343bf8005215a02ec639923909d214dc28289330ac6330406d918b019e0a0205dc60b10060c243e8885f035e068c34a40b58066013c1678083004e531c4438a57189201140b08b830c160bc46f7836714be290c3bf87cb04ce0b243fe82bf18e606141c9404f809e01140418033004e05845c186871af654ac56684f3148a46142ce839d0b6e4054065404f8066011417883670106009c4438a630ec2295c6248a591306354c3a8877f015610a418e8437158e012eb218dde808b00cc0418027110e298c3b08a5f148629644c18d53061a00fc1678161170611a430580ab086e0da40af8ddf033e4e241098045060a05dc0258c730a6e158c0c088ff082a0bac3eb8ca90725012e109880306121f4c38e8414808b00cc0418027298e221c01f81610e7a212c16490cf11721e8c45283d5116900fe013933f02c100ce022803f089a020c01388871ba229645408c351e621ff41838b830d5e07645e9884b15aa00440194045808a013c02540af84d63f944f1838b149a4f1a027c045007e3b9422680ae808b020c013844d1d160d941c48dd1215a13cc355910e807f020c013803f008a013c1c08f7d00d7121c012884b07a1013e01f8045089a1192022c027089a020c02284691ee62854ae84045808a012e68d8083004e531c2268a81000e29ac7988bb90ffa099c5d940458106346c5408007186a3cc402284691d025742022c02717722ecc585852b29f100fe5c1844d004e221c6e88a590d562a0461a87fd0866095cae84033914a252c118918480532e0c1834027860e2e0c01f8033004e294468988e1075215541b3802900b611bc3a88e7d0d5e2d645378a7114ea4d146b987350e6e25e4521876101be152c2b1893d008a1cdc0278249124e012c96a404fa72229e4025c8411605011640b881909dd00a6183803f0066009c2aa83670752344c5288b83005213243058045071e013c5378a7112da25e44de8a1d125e290c99292ef189637bc39487350e6e08cc03584df0a2221bc02584fd0a0a2f144a0866f164209243c18a788097137c119838f075229443fe881710321dec05a8531099e250c28785f511d6012c2a3406b8e5237bc1b38c4b1a26294427c87790ef61ef43fe855f25aa19bc4208504809f009c183803f006629441d4855506ce2e0c01484c90c1601141c788e11a2649bc61a8db91eca1ff408c88170e7e12742408941009e137c288806b0e6a1cdc2ae811b016a38cc4b48c491a2e199c370864a816b08cc12483db0eed01ae4978d71133206aa027c027060e2e0c528803f1b7200cc1d4855506ce13243058045164e0e3a022c72b263d00a6183803f0066009c2aa8367075229444708d13170600a402284030d0e04642ac8421186a1ccc41d8a6f125e3c5c50e806b0c260d6c79691cb17d22582022c307007e00cc013855514a2272400389772f46042c67f4029860e00fc01980270aaa0d9c1d48a5111c2344c5c1838f19fe1cac4088c37021629bc5388979143a46d44978a431bda08f430986111d3a158c581402780660c1c01f8b83004e00a418682db05c60bc4444860506ce296452b8c491a2e312c02282cf19a2146c0278504808b0c1c019808300520b6c5c1802705c6181401f888902fa1cfc00b875105e20d9ca128a592036273402284370156214c05a885b0d5a0b54706866105d609c428040b580520c1c01f803301061d4416d802705c60bc41b38b830c0a50944448a592036273402284370156112439b8d532086297c521830d04c613bc24e8d7912820924a038c2108e211b2022c7371112297c5218367061a00142f590ad01be158c0a788f906c500a60138307007e2e0c22e8307007e1134013803301061d445c188890526374452c8a5f14ae298c35786b51502354c5218a1f18921d845508b9524de30d499292ef06ce06ac070901b118609dc87340278066020c183803f1706009c18682db05e222241b38029059e118c305849f002e1cfc1e382d513ee0322014c027060e00fc16d888914be287c01982f106ce2e0c52c901b144a0c340418029086e112422580ab0d0e1074182817d1e5a184c053854b100a0e8a014c033004e0bc416d8307007e0d9c4448a571892312c52f8a1f061a020c85685eb01aa0efc16a8029083a0f7c0be8f2d017622fa014c033004e0bc416d8307007e0d9c4448a571892312c5c18a592036260c6a9830d01061f2c34380ab08520c74022891f04f62c02013c307007e00cc0138b9d06ce11340418b8311120a4c6e880052e4a08a452c86ab046603545408c351e6247cc2ab87fd17fe2f7c39f93890eee0f6c0144027860e00fc226803301061d445c188890526374452c8a5f14c61ad45408d531486287c3b0926f186a009c249849d035624d405a80d72036) (ReplayFast.packedGroup 6 0x297c50f8a43019e035c8998493015a036c06f8b37110e295c68b8a5f148629646a680e100122f72070c9d32742334447c85f910e645b4b2240dfafba2d4a06dc00507ca0a1a056c66d0dea33fc09b910d23e64ea405640d7800e26045d88baf26ca1cac74e80030582389443040cfadae0012065cd3d000902ee002873f06f257d471e83ab1ee102de6c1842e816b001407e86751b2d02be2e98004814b0dbc7ed83c502220fca041cb6705362d8a035c143060e2e0c399805b1116297c52b8a1f1892345c7e98b650c1614446688dbd271206ec731939b0dc60ddc3da405f96ce2e54b4490c480b72e445d58ba70c1606ea027c9dd1aad012e23b8dc4808b1cfc0164027800a19648408a8d007e009c1d5403f89f601ec39f8823006a001484b877b0067097c1d5403180be2a82013c00509f2444401383be805b3aa4002402793ea1aac9344013800a19b411a400b800a096c12893c7184d002672388110d560ca2003c38d000b001452888e108d6344c00e8b83001215541b380070806004c237860525521abc11d8a6f14d229d49a28d7312f2267c3b080e501be009c2648def0016157c1ae84ab03fe24cc49b8925016e12f2005c00514a200745c1801308de238423580090aaa0d9c0138b5909924aa45378ec90d5e0a8c00584b514b5002e002846b001215541b38a5111c200745c1801308de1abc6b9802716b2084c9548a6f12f213246f7934501be039453a87610476002c3a88d130ac6152c49a893d03fe37cc1244027800a004c237846b00121554528801d17061abc9a280e50832035447092a914ea1d84003800b004e1bd41a086650f3a12bc2af83fb00ae0d747d981708027001c013800b0e7a1d44002846b001215541b3801d170629444708d13298e137c00984c90c1600b42af835d006230d457c92d514de29c453a896d12f224bc5218761264a401c6f78213184612ac2e785f7034e06da018c027000a0074005873d000e004ca638a510ffa099c08c402d800a002c01380070e7a11ac004855506ce294447087b105961ff43818af9027a1b52009c6590dea39ecb1a400780161d4400280090aaa009c00e8b8308d629443bf89c9000e11cc4bb899721de00b423786af0026567c9ca905c805b009c0058005139211ac5288007132e00242aa847321de157c3d889770e7a531c01684c903ea388c77880af083100b60058027298e001400e83cf0f62002467f8659132a292485d801507fa01544c793868017001423580090aaa0d9c013801d17062944470805b071e20445278c3715f2157c5378a6914ea03544b689790ec24c9411e800b139200b4264860b04da24bc3a2884b0202105c3978031116e11c48c284a31bda171c1aa8bc4805b001400589c908d629441c78a4f0abe016c004801d004e33fc15686590dea265424894570c9e04b43cc87a107fa2b2a005c005003a2e0c528838f102200242aa8e2b030211ac61b8a6f12da29d43b08de7052e23840af8a6919b6067c239815b12f23b041b38af9149e009c3bf88df126a25240ff8ce1028a0f02004c005003a002c004804b004d00260058005003a2e0c52888e108d6344c01389c906d2001c4cb8a3f02be0024237860525521abc11d8a6f14d200b4009896d19b603940cf84191952157c1ae843f095607fc499893509d22bac24985d50bb6205c8b54009800a294447089c908d6001c4cb815f147e002c013801d1706344ca6384df001200cc08c8559066e29bc534896d19b632ec0cf8233007e157c0e3835d184610fc41e84ab0bee14dc14b8492807f531c39e87b1051e2d447fb40338016009ca63800514a223842358007132e057c51f801d0efe1f2c42582672cb21ff42af835d25aa308c0e885cf111d00c638780a4801700142358a51071e30dc5348cdb14de009c3bf8a4f0bde157c408801d1706344c00584c90c1609b48d487451096269471d915b048a0c443fd85a1073a0b440b489c906d2597c0f1892e8017001400e8009a67e009a002c00500162e3a002c033000a0b8c01f82cf111229646a9800905e20d9c8218a57189237bc68383e9061a020c3a880270efe05845c1819503350026019800505c600fc167888914c61d8452b8d1714b2341c1f48083004e05845c18031001203241ae8265008a02ac025c38100d501164448a630ec2295c68b8a5f148629646a9843706d2057c6ef84ab22ee07fc499893509d2422c57540099706298c3b08a571a2e0b3c1f480272cb24c5c65480451096141c17580ab060a0a9c0048647086e057c39c873b0dc20002022c3812cb20a3c98b8f050a0e4cc201fc033000a0b8c0b08b830c0a00fc1788367061a020c3a8888714b2297c52b8d53139a290c6249043008a0b5442d804b200e12040278739138e2c5c2a58d79016a20f42fa9000816b12040db81170ccd013e1868493146a0a8c013877f04c648e41c98c230b9e2122025c03302c22e0c00282e3008a0b5442d803f05e20d9c4438a591aa6410c52b8c490c0a273418680830ea20324025804f089212744a080b5060a271c58b8496816b009c1e7884b057e094c640947a809f009c041803302c203241e7800505c600fc1788367110e29646a98db7095e0baa025ca57189229644c18d5300660bc41b380830ea2009c3bf80ab08520c7421b804a808b00cc00282e3007e))))) (q (q (q (ReplayFast.packedGroup 6 0x7b43958191061e026c4e6935b1d3a0ddc047405b82f21ac421d81b28067001437a86611e4a33fc549864f021642042838521006a01ec019816d077e13e455d8093097227d42f183d3062628b2019c22b11161cac52f8a57143e31243c48b2d1e5e264c178402780020b6c055830d060e2e0c01982cf0c16009c16a84d5111a042c52f8a1f0692016c39f802d02560bc202dc00517060b3c30582db03da0e941bc83e71b25009e002800100660b3c18382db01560c345c1853b004e0b8c1a68a5914be295c5318d4d1a0e268c5218d170ec2334401c822b008604940644039800e345c668860b0e562bfc187940b06ee03dc031843b2ce2057c01d4027800a19ec00082db007202d4013888719a62a1452c8233065e35341d984cf043d00ce183800101561bd4332803300b60b8c4438a5914ae3534624805f01ca0bc494c8b2c80bf001c5c1860505b608ac1f781ed01364d6a02dc0050cca1bd407e8cff29b653a4327817509821b448838c8b09fe07149f983ab298100ce0028665060e1bd400082db01562e0c0578f2505e20dbc01382e3110e0ccc3028a5900862734395822a804f00140e28332800300141838b830002009c02f888714b2341c54080831c9a00cc00083070106393402d805f110e29846a48a8917060a4c531876114ae345c52f8a1f14b22a045e88ba917762f2c5a6923f265a34cc21e85111cc633440d5815f1f220dfa041c05b110e29846a48a89060e2e0c1498a591502009c04186af0c0a4aa46dd8f8507065d6444d80e301b20c2c24e833d0445020e002805b00be221c5308d4900022a241838b830526298c3b08a5f14862964540802717a22ea45dd8b4d2b1648fc9968d33087a03cc0d586b502be012c0419001090217d4274405b800a017c4438a591502341c0138001060e2e0c0608e4d00b600ce35786211f0a226c267873f0ffa1dec019877480b70014000805f110e296468380c100620c1c5c18a5f143e009c5d493a52e56016a060c3071706050c149888714b2268c5408d0701821abc3028b131cba001c95486af11360c2c3028ac51b7612ec03489131396154407440e5800a0f341d589fa8183001433283070dea00044438a630ec2297c5218a591502562c07283cd16cd017e0138001060e2e0c02f81171c9a222452c8d071502268c018812d0d5e36ec31092a91bd63e141c197591136038c06c84cf0ffa0c2c25d849d13e224ac11185732886101c060412d8002045c02f888914b2341c0188a630ec2295c68b8a5f14862a041838b830a762f445d48bcb169a10f40f0932d247e34cc1498cd103561ad43c881c0822f00141838b830002009c37a86611e4a045c07987bd2b161abc6d880051f0a226c39f9530822f0c1c37a802700022e0c041888714b2297c5318a8114861d8407286af1b063e12072c30717060a4c0008bd115422ea491f843d06ba3a0c89981ab09561aac10a900080bf001429d802700020c1c5c181430086222452c8d071502017c0028b8306f20f9c07292a9086a4ccc95340e5800a0de46c1841280bf03949cb805f17a103964438a5f1a622964540800117622a645d48b9116c62b146f58ddd04ee0c0c048c493012102de6248d17101d016e5e88bbb172a04ac5e54027800200261838b83110e296454097d30d5e2ea4bee8bce80030c1c5c1800900b6221c52c8a5f14ae29845318a81143e312468b8d490ec202dc0138293017624c454480e52266045c741923f087a1b2c0d5815f168e2e5c6c48e712e5e334439b800082570dbc24f4117969628645c940e596922e9c5c887b9175502ee002865919fe4204858807b1f7601ac7c286ab117a0822035c1e70009009e00280b700b6221c52b8d17189200241838b83076e0eac02b8b650176009c206860b072e01ac731973f0216292c5464027800a00241db888714b22a04a7480272fb502ee02d888714ae312405b8b6500122ec454c829117222d8c013866b081902de002800700b6221c531876114c2352452b8d1714be33646988a4314b22a040048751060e2e0c1bc80dd0526043454480e52266044405d86b5016e12745aa8bc10e122dbc4a0824b0092083468e40bb80b6221c52c8a81001236cc6e88f850ffa10d405d40b7a2662a245c186b50902124c91f843d0356057c08b804b09d2334405b411796962d0c5a78ff9200219cc5da4111800a097cb2880db069e228a086c00501ba0de406b8d832fb503960028ba716922ec41bc8bab12d6144439f8e3d04b2036c1d58b6318c61de206bc0050cb233fc09b863121021374104405b801213e44438a5915022a7c00286ab278e40e47c24009910e296454097d30d56002406b88d910225f741838b8317621cac1e1805b01bf133c8cf40d780120c1c5c1888714b22a04be986b50d661aac6a6898114c2352452f8a1f1486033c06b913309022cdc52c8a8101be298c3b08a571a2e2e0c072810d17ba10f40258cd102be13a2086ca5915025f72072c007013648fa06bc00506f226045d88baf16922e9c9b2872b1d3a000c4ce889d058208cc21a84812d6e0ed42748b6301aa07ec6d14009860e2e0c4438a5915025f4c35a86b30d56353452f8a1f148614ec009820b0012035c46c40e1915e33fa06bd7dd01ad00264438a5915025f4c3558013041619b429d830717061ad43598d4d1302) (ReplayFast.packedGroup 6 0x182c1f2828f28fe3564247810b28ae191c28387ab117246241ca823329e901ce00380050456007c16a80b3110e29646a6933f059e2e0c3058c7314ae345c52f8d3114860ee43bf847103be51fc064839308ea0d74611888f0a0a01e49c2401f800e0014059822b061a1dfc29d88930192221c52c8a5f14c635346838a430ec2102c167839306ba308c2e7801f094606a421c8127224216a402d8346803f173c23b847509ce223c4eb91a1154d00260038009003e00041838b8300e6222452c8a81004e1ff405980b7015101ce6d8800501a60c1c5c18009003e000444d889d0d561ad4359843501c60f8403980cd017202fc1ff80a517e6035491f8ba716c658346a540bf8182001205cc00529d202ea039c00501c6034c183800100121cf400f80b900e63bd441280ff017d038e00280d3113a0c1c5c1889b0d661ad4004801f0002025406e810d110e297c52b8a611486345c6a48a89008a3bcc91f844f16c62d245d5849318424e8430586cc81a7001c0028001060e2e0c004873d003e1ff405983bd00e6573440b95d308e60dbc443843d1d062a0c52c8a5714c62a044c18c490ec242e42078411165a3f6c345870d258e24b4240895d05fd009e013889a819b001404a83bd1a160edc1c285c109e6015403e910704d20c7c51740c181fa0df47f240b9800a1ec4685825f151a13cc07f80b8817f001444e93c7086a3ab431c8c8f02a502e688392b8815300140038b8313462a0468387fd0166205cae995cd077a0dbc18b889f0616111c4008bc3156a2dc45e98677093a181495385a7138624444e68e770aa208cc268855d043202a205bc0f9000902964458a611a922a2452b8d17189229645a48b4f16ae2d1c222860b06de271c0bb849910bd01ce56a884b0fea01cc578915b134900260528f9d110e2964540923f000e02947ce888714b2002405c82a3144a35340608b831b661acc2658ef303622ebc05b932d0e5a2184108820f01ce494a05cc0a51f3a221c52c8a81247e00140528f9d003e221c52c8a81113a3bcc21a8d4d20be03045c18db30d661ad45d38baf16c602dc2278faf046608dc24e84d30cfa157454d8365017202fc59c96c8813f184c04f40c1814a3e744438a59150248fc5dc40bd800a399432c8631053e1b4415240b7976623245d740a5800a0294183800110961d1400f80b706961e941138c0f14fe240c1928c74816f00044438a5915021d14151802d016e5f7446c40b7910e29646a68a81014a00a4be986b30d6a295c68b8c4914be290c9b28bab175e4cb43058c731722126435d40a5860e0004425801f110e296454097d30d5600a43a2933f11b2204405b923f014902de20b919e814b2e9c5d49159175d020e67c905e80e700143a28e6526421fd41128af11515007e000801f298e0c1c5c18067111229645408f850d5e2f4caba8ba880cf00145c187af0e7a212c0698f75273e1e8c83885270a460a8200fc07300ce007c7ce83071706132c6d983e10d5e0e82039c067003e3e7446c8887099636cc52c8ef30cda1aac6a6835280cf007c7ce888714b22a0491f8005003e3e74183888714b22a046a6905f14be290c0008b830816224c29d8bab16c638943058c72803f0c1c5c1800100be019c00f888914b2341c54080312fa61abca59401f800a019c183800110961d1401c88d9110e296454097d30d56004c00f91071022227421a87c3199209543fa87fb0b7208fa033c05b0001017e4258745170614a499f81d5017a295457886f50fea53e42dc814c80b74c840024039800a1edc3a2884b1bb22fbc2918224804f1abca854017800a4f1c0c5807c8003005c00082db0072107c16a802705d60b3c1838b830c16223426a8a5914be295c0878113022a287c68b82f1069233440228f9105e20b6c115805f15f900e60028001004e0bac00b82cf060e2e0c30582db01560c3429d888d14b2297c52b8a631a9a341c4d18a431892345c3b081e11c463344178807305c6016c01c822b00ce032412f96510f7a0d3c06a858280cf0d7403380fa80e70bac4468a571892388c5c18a6303c219b41788b8305b6223452b8d1719a2297c50f8a590c160c340398bed0192011420e83052e5e0f2c8a0837707ed01ce002866d05e20b6c4468a630ec2297c50f8a57061a08ac395830f24a60ddc02f80c915fa198c840803502be10d417b405f800a0b6c115872b06f22234531876114ae345c52f8a1f14b23534186835d007a191c1cf8d632736042c47c826b09d20f8c2388b1b0352135c039403d8a2a198c1fb956a8067222c52c8a57016e273200bc001004e0bac16d80ab061a0c1c5c1801705aa223452c8a5f14ae298c5218a1f18921d8401982e310b6016c01e82f108520dbc062901b0446029424e930509f900f600282d505b6223452c8d4d05c6017c52f8cd91486341c52b830d17060de407980c91b06107418287332cde00f2019c0050dea0b6c32c8cff0c9e042c2838b2d07be0bc417d93411f561c1a00bc0050002009c17580ab05b60c1c5c1853b00660b8c445860514b2297c52b8a631486287c3b0805b01060304178833306de1ef48a089cd060a1ca400b91c68183001416d888b14be287c521853b061a03cc064835d0182107418283df200259bc06640c1800a1bd43308f251b05020e0038d4d1706181416d830d0456)) (q (ReplayFast.packedGroup 6 0x65603c80290e4a1abc302833b0f96204440b8819155a22246e88a59134603020a6c09500a21f944a58851257e4614166893a821b0004062809f021a402422f83ed1aad04be5c180c50ffa0cec26382e7017205242f4407980020314078819f00f2442494d81750d561b4405c814d023e06546648db30676051c09782bd03d62c5427587f50fee06942cc41ad890a053a060c1431b7606b4034849d139624442a880c083332d9c5b08b6f04362da20a4c74d033100160a4800481e703cc002420d9fe20012003c00717a9082e0038974841319e40024207981a0012100c3f9000907e6517800483eb1b1400241f3a9d200120f8c28d0009026e003809a8167001c05941ed85e600120f4c2250009079e71e800483c72ce400241df9d0a00120eec76d0009076eb4880048043008400241d9800e22ca0eac9cf000906960d2800483a30eb40024043808600120e3ce3900090716539800482a7054c00241c3982a001206ec0dd000907064668004837b0edc00241b79cca00120d9ca7d000906be4498004835707cc00241a7845e00120d1d287000904260848004833f0714002419b957600120caca85000906462508004831f093c002418b9cbe00120c4c7190009061e54680048127024c0024181945a00120beccd3000903be077800482f7441c002417995ba00120bbd081000903b600380ec82e34984002416d98fa00120b4c3bd0009058e100800482b7001c4304155aca200120a7ceff000905369f98004828f26440024145837a001209fc357000904f66b48004826f12e40024133aece0012097d2d7000904b6b34800482573a840024127ac020012092d60f0009047e8e1800482371f0c0024117a8d60012089d45b0009043ea3f8004821b4bc40024105800e115a07fd281000903f6773800481f73eac00240f99a16001207bc0ff000903c607e800481d30de400240e3875e0012070c0070495034e0038246818f0ec400240c586f60012060c00701d102e622c80048157116c00240a984c20012052c25f000902861f28004813f0f9c002409587e20012045c00506f61cfc14e4085800a199407e94db165213ec9de407f9cc2001203cc0050d7e5b5a039c00507ce00041bd80fd0ce2334c5428ad919920c6c21a9281278e18ec89285c113c2132a027c00507ce0dec9789009025e117c0274061800a334c542831b08b6005a02fc00504a20e1a01cc8a30009007e4ef8a6e801307c40024001801202ac00083071706007c01c82cf00be0b544468a5714c6312468b876100c20bc42f3831d0852388c596826b05d6047403980c906ba06a43e24073800a1ec41de825f079e0d84b7c4061800e001416a888d14c61d8452b8d1714be34c45218b830c160c343bf83b906f2025405980c907260d74611908b0bee01840a180dd07ce0b8ca2c81dd04ca01cc18289630d9a13a4467811e80e70d743bf87cb114a223c23884a9106224d4042406185aa182c84580c906ba0bac21193a1009240fc106832b12fd017e00283071706002401c82cf0c16007c055830d00021dfc29d8067298e0c14171888914b2297c52b8a631a0e290c6248d170ec2017c178836f2272271ca05817700c201cc1758043019210a41ae900106b2491408281c080e70dbc63c8e51018a11f4500405f800a001c5c1888914ae345c3058a630ec2297c521830d012a02cc064835d04ca308c4b18c7303ba190427489d105e900e600f8751060e2e0c00480ab061a000401c82d500e60bc41b7888d14be295c5318a4318921d8402f80c900f20b8c42d831d08520d74563827304de12a40d48439119e05ec29b883d0bea098c6114079801200e40008307003e223452b8c49015601cc07082f080bf0014004803900020c1c00f888d14ae3124055807305e20dbc39e87b104be017c066807f0f4e09ac18e4073800e001416a830d0efe0ee41bc8095016614ac63a80c915ba0c14175888d0092297c5318a431a621d8421183931a3a258c611820d107a0a0c2fb8949129a233c025808a8073000400f873d060e00243d78529084a1e9c444826b14ae312418e401f860e2e0c00480ab061a00043bf822b003e0bc41b7888714b2297c52b8a631306290c6248d170ec200e4167860b27120c3c1e4872f063a10a4596826b018e046c4d2843b0e2a1574283806f2472246c7ad403980020024183888700720b5452b8c490156007c1788b83063a10a4596810b00e6181467f82e280e7007c178822b110e295c6248b2d021609ac531876114be336452c898306de2e0c186877f139a0c3c1e4872f018e269421d84390a0e33fc9c682e3093a0284b16405f800a03c4a758c7480730024115888714c61d8452b8c4914b202ac0008307003e0bc41b78b83061a1dfc02f82cf0c1627341e4872d007203242148b2d1ff20d7408e811b08762dac0ed405f801208ac4438a630ec2297c5218a591a9a02ac0008307003e0bc41b78b8300e6032402f84291ff20d74182833b072a0d1c21d8875153640742d4809e80e72e0c3db885729de0b8c0998304803f001c1158b83061a1dfc1dc80b3003e0b544438a5914be295c5318d4d148634c468b8761267e0b3c3058c7300e6029406483931ff20d74611843b087212a42fb84bb00d212cc49c8a3b129a02144248079200902160428335207e07fa052c0051706) (q (ReplayFast.packedGroup 6 0x297c50f8a5904560bc418680010ffa0cec4098815009e11c40b0847908f60aac16d872b04ee01647098d63059e210428a833f15d90166395835f1c25013e001835d061a00042018ff903520412002c0030022221c52b8d1714be290c52c8d071a9a08ac178830d00020164030804f059e01e430582db02c200141718aff227231cc04887cb02020fbcb3880d0812308ac1868305072a0d1c4b180ea809f018402c82a3000600444438a630ec2297c50f8a4314ae296411582f1061a0004062800905c61814027807b05b604a409d884b0cca1bd45e682e080f735343958e9d196a4d6c49692c109b20dc42b3856312862c0c6fc80d280c3000c00087fd0676013c030807900620b6a03cc05900060b3c3058011110e295c68b8a5f143e08ac178830d0e56598c0dd892d05aa0dc41b9810905c644e4039c66312b10186001804f00020cec3fe822b00c21ca439582db1096056456a40618ffa0cec0088003110e01640278001018a00241718605045620544098a591346341c52b82f1061a050c960892d06e2076435896710c460fbc46b86690dbe0532008c0030002004402ccb83009f000c0b0401180420582002c001018a067a001c029009e050c00080c50006001402c81cd00223e4c3528b95111236cc1498a5914be295c53186b51502290c68b8761113a10d422784bb092624e40308bcf03b601cc5b340618052000c02c80111f2600145ca8db30d6a1a94149888914b22a0444e844f097624e424e8cc11282124c2408a630ec2295c68b8a5f1486013c0e6814300c201ce610835d1846173c58184a903fe073c371864480c3222452c8a81113a113c52b8c4914be290c6a68a6524a648e438a8fd9167901660018db30d56033a002c00300520004010800500e500460018029009e3e4c5e540038052000c02780010ffa200440b88191022004402c860b00c21cf44438a591502268c03c86a500f602dc0c1407b8052013c001881100b2182c40c881710022f6408680c1255101e6078807900f602a408f4079818a054c9e381d080c3000400187fd067600c4c1a40598ffa2f7421780b717cd00463fe8003000202cc0f881ad2ba260d40fa801120a23dac00a4031818a1d14425894b03cd001600080c5033e03740304003809e00040188003000a00a402c8aa117962d9c5e88bd91112008452c8a5f172a2a045218753058e21047124059805200c47c94021818a027c012848707ba053c95f868115725ccc60e802103720672002c031000203c433880051b661aac05f863b09f603fa002c67101e2000c0188001018a01846d986ab110e18ec52c8a5f099e2a04698889d086a078c11989ab17ea59145cd921916d9000e0188001018a0a8c0cf8059000a07ac02c8001018a067c0278b8300062f9c5ec86a50436276a002c059009e000406283b9000601e4002802480f30004062819f006201ce7c98bd880b3000406280310329000e5c18001018a067c1518bd91706013c5f3888514b22a046f580311ee6341c9218a630ec2295c68b8d4d0c0600042018c730ab6276c02c872b00062c6ca05821102b500c602780790146222452c8d07134600c40d281cd01ca200440b88191ba2030403c8073014606940728dd1009e222452c8d070062066452f8d3102862e545e58bd1058e02420d2c04f014601cc4448a591a0e00c45c189db174a2f6410d8be680e7028c039800103ea16840148801103211a45ec86af009e07344448dd114b2341c4d180310181028e03c8073009e000406e80b51002022c230407980e61ff40278001018a02540de80a50086068c0ea812b0ef6035426784f12bba22140778a5914be4a246838a1f274a575c31240738ffa0004062833b00f260d4039809f2612121c1ee814f257e252c906874b2e6501ce0518079009e050c4438a5914be3534698808310222064b228bdd17362fd45b6860b058e377413b83c7009a0abc1b888e7127e0382030c00100c201ca051cb83306901e60278001018a067c3928079306a2e0c35782e910222f745cd821b17e901e600080c50676013cc1a8005890e0574002946d035a0052027c001018a01e4745800100f2013c0518085034a36cc01486af00fe04c20d2c0a3000201e40628195a49e076a0c1cbd3062e03046e840a3814601e40008171818a3a2a086c6af17b1028e051800100f20214332810d075605c40c181c10dea25c20c1c00100f200a404288171002028c4438a591346341c0728dd106162f643028b130181043600080790a76043437a8aee821b000403c804f0052050c04280a301ca37444438a5f1a6202443028a591a0e2c4c1858817174a114424e88e9009a30146ee8b7681230c2c5508b9516ce2f44228881701223772072c1430d5e1acc35a889915422d9c444881906ba298c25d87611272060a051c00100f21ff40148085018a025405281db0086068c0ea812b086a1dec40084f12bba03bc944907b17a5013e02780e480f306546d9802900f2043433280010d5e028c5ec410d821a00a403c8195042636cc44386af034a296452f8aa1179e248c5e8835d1a9a2a045218d31143e308c3ad961d1d3a0ad42a191b684270654086802900f20a8c0f5cdb3034b1abc35986b515422e545e78ae112462f4452c8a5f14ae255c6a68a811486287c62482c11d3a124c0ad8b0319d9) (ReplayFast.packedGroup 6 0x645a98bf717ba4e843058c73089e258cc05401980020314002830700563e7401280031b661aac0188b830d66132c0d8888714ae345c6248a5f148629645128a811a9a006443b88790e5a413c5ab8b9f1ca231cc22792390dc6605a018c20d23e500ae5c180c50e8a00c442581e7084e35ac0c8848b0035001e00080c518ea00161838b83000a000406280071f3a3b7c01284cb110e36cc21a8a5914be1abc6a68a430262046c119875d1069001e1838b83000a000c3e58007110e296452f8a611a9a2a045218a1f1a9226040158db3113a1acc35a86af169a2f3c5e88b67089e3a749ad8c23064e124c24e8e250a8614dc48881fb01d900ae0158724800f00041838b83000a000c0628617110a296452f8a571a9a2a046988c491302001c6d9889d0d561acc35a8435006600f41198cc9214610ac0208b9b08e22d4c5b68bf517ba09dc8ff40418006113c24e89a9196a3c3429d8708807b03141034033818a22048f9874b038d001e0028003110a29646a6898114c61d8452b8d1714be287c69883071706001c4088b5316da2fd45ee9645265a0a4c9d08cd1237a602c24e827904ea2504070921a800f000400180c51102026c3a5874d19fe0ffc09e40058002100c0028007170600cc7ce80250996221c6d981b114b2297c35786b3144a287c5508bd117a62e5422784b312ca0202019c00717061f2c019802b8c0a1abc0008403110a374473b8a5908a2113c0158d071502268c953889b0b6201a425d89cb125649cc25884c4806700140038b830546000c0008aa1169a1c945e7892317a2222c1498e4712ae296452f8a570d6a35345408a43143e0c9c624889d05823a7421a84810926056c2748211039624b423392bf039a186c5ca4007800a0a8c0038f9d1dbe2f645fe8887099636cc4ab8451089e296452b86b702b6353454082110c3224b2003c0050546000c019888514b2295c6a68d071502312468b898116ba2f9c5ec860328a6001c35786b7007a2e9408a885d047260d47b9844f093a12044a08667006e299428a8bf4800f221452c8a81000d00f6000805f01421aac10b86df092a45c4241828b1e2100ce0028bd9110e29645408033110e29645408001018a00f47b9889b086a1aac0cb82ed0dd605240f68216807b04bc00040338d5e001ec1a889a800b0c1c5c1800500660a8c0018001000e3b7c01288871b66296452f8a570d661ad46a68a81144a287c68b889d00322d4c5fa8bdd17ee4e84668844f3016211c5cd40198d6a1acc3ae82c102b60844107892d0c161a244fe4007860e2e0c00280330546000c0008007110e297c52b8db31486345c35986b500322d4c5fa8bdd27424cb44ce8cd130150066001888714b235344c08b831b661ad43598a571a2e312452f8a1f15020064395871b16aa2e749d0932d03ad00665c18db30d6a1acc62480030eba0b040ad8493042224b4027860b00322d3c2338bde800f0314050805f005a121c0ae874b07ba2ae402092be800b00cc0028007000600040128db30d561bd432c91f302a24f3a003c001018a22043a581c7144236ca002c033000a3b7c02c8bfc800b2ff40008033000a36cc355888714b22a0444e81b11a9a260430b82a3007a1acc003403d9502227421a86ab000218f415180c5032e00f4a9a82ed0e5238443fd81ed0d3e085a02cc659009f36cc44386ab14b202c4318403d950222740d88d4d0eba0b049a7815b0976185410889cc800f037c00340339f3a000c40b881910222d4c5568bf5007a2f744428a5f14ae298c50f8c491a2e1d84c1a8b830c164e84668804d1736023408a92bb0a2a00cc1b883730f5a198c1aa91bc809b000406280a1005a4c24243815d0e5209ac4048ab8807b3e74c1a80010006031404d8881005f1d2c0e3817519fe00468cc8146800b0314050805f1d862aac3a5820107ba071c20d4003800600040628005009e00f403c8a571a2e297c6988a4300060b3c014805d000a0044178830d0286267401780c9072619ac6ee8841009a0b52017c005037a00ba01ec005000203147458001000a0214008800305b60164017c003110e297c50f802905c6181402e80050002031404a80a5008600f409582d501fa035418283df058a00ba03cc0030699013605a804d05c6239489c84e880bb000c3fe803d000a004400080c51d1601660628d830659013e74582da807b00140018001018a02540528043037a068c0ea877b02560b8c26795dd09e216fc06a80ef005e0a1430283e90dfa1a82002c00300220bc4186822b110e296452f8a5714c6353468389a3148634c468b8761000a032402c8393184620e42e7805d059e05845c1860b007a018403c82e315fe44e4048804f0f9609043b94079800600140648011110e298c3b0830d05e208ac52b8a591346297c52180590726308c2e7835d1a9a20e402e82cf02c200045c1860b007a01847fc8435035234c4062861703c608cc4d582b70b520932030cb83107211c423c847b116e223c28286df0e5a2344496403d800600444438a591a9a295c5318761000a032402c8a5f1486308c1c988390b9e01741678c49143e08ac178830d04ee32d40308aed1ac608dc23d837300790176001822b0002058433286f5116e11c4244806100ba0b6a030ca6726b616a40274059800600140648011110e298c3b08a571892)))) (q (q (ReplayFast.packedGroup 6 0x290c4cf8cb5216e308c11985a902fa00ec23740278002000c011855f068600745c183a9071e1cac40880af0cc2014c013846f0d5e226c508805194e2133c52189890ae1009e00180010046157c00e86f50cc202bc1c78811075230e49ce80ad13924d044c986ab0a06005441d922f0ab1008e0018001003a2e0c1d4838f0e56204401184c90c16009c20c805108de1abc5f8889b142229bc53884d91d823b244f58a1d064e32d44df87cf1986084406c86ee80a3000c000801d0046009c06d84191706132430580a107520e3c395881101d219b40bb8013006a002c355812d0266049444d936b086a27240498a6f14e229d41bb83752fd207842568a1d14863a74377402780060004002801d1706008c264860b00be028429d83a9071e1cac40880e90042067c028867b1392009c237816f087a00645a08a7114d229d400a97e909c20ddc1ba8a43133e1d842e3803b00c6023a011c05f014203a458f848f0045017e2468116803f1abc00f889a80bb05ec44040598002000c4dc89c9029647f40c94031817a00c444086d125ed013e001843d08ee05fc208404d94524df200cc0032d3248fa007c0f1033e19c4067945f02f618dc26181b2800b0004689400394a2000600080c5000a3a2c1838b83000a000c000840300b20c3417582db009e0b8c445804d14b2297c5308a63144a290c50f8d490ec200641828025083a1ccc63082f1001e59bc13e88f107461f84bbb8804809f01640008307000a000c062804f004a017c167888100ba066c0fc405f80b2013c20e8001060e0094178800305d60b6c1868b83000a182c44581150ea61354064825d05a9017600280010172001a02cc001060e2e0c02c8019004a000c4438a591502017421a8005018a07e4081816d05a20354531876114c235245128d0715124a9c5a68b9517a6555c102844f001e20040df405d913e0c5c44e405980020c1c02780250006000400280c5110207740cd863903f21aac0ab404f860e00140018001018a1cfc020804f03f203dc01f807d015200f2027c0c5090e3cac0f3404181fe02ac01f4019800a01fc000400f8006000406281fb08f60aa4252843501aa07e2003c65902ee1c4a002c00f17060014115800705c6000c175888514b2341c19c8a5f148628946a68a570c0a0c340008403009a0064182802506760e541a38ddb15360bc41088c8306e60acc4ea830110da21d441e85f8803300640078001018a212c3a280410b8e0ae2020c005000e0b8c007800305d6221452b8d1714c61d845c1822b14b2341c19c8019000201043e5877f009a297c5218d4d061a100c3c8804f059e016440a886d01a2223c1788323090e229202cc30d090204142748a3d064611c4452404f9096000400182eb061a031420183150dea3204178879d29f200542388097147a21e411681048083000c1758b83009a000418680c50806021c3e782cf062a0bc423d8fef147a0d6c0824019800a001c171888514c61d8452f8a1f1486295c52c800f17061814115830d00020b6c00c8305004a0cec178970100f500660028007001e000c17582e3110a296416d8b830c0a08ac3959253009a298c3b08a571a2e297c50f8cd91486341c6a6830d003201041678cd102e601c44218120809b18140da4019800a08ac00382e3001e221452c8a571a2e298c3b082db1706181439592530082297c50f8a431346353418680191d3a210404d839f2a2e0bc42eb85d104ee4b04465868e80330014007800705c6221452f804f0c7a29645218d4d170608ac1868001080613a429b804d0032018c29d8120809f287c11583272cc6026c178404d9a9a12fc07a816512561ac404c40418e562e0c00182eb1a0e0ce43028001061a100c0e580870f9e4afc16786f5116e513423882f1163628f49608371020a06c432f402f83fa490c2554019800a001c171860500060bac4428a591a0e3534115830d07de1004b3880d900de074a003c0050456000c175830d0002221c52c8a5f14ae35345218d17000e003c5c1802b060a0cec012834712c60bc42678019059e182c72881151536246c592864680332e0c15680bc801f00140b04007800a08ac00082db060e003c003833b004a0e42003c00504560c1c5c182db0e56000c175888714ae345c1868001000e0b3c30593a119a2494c01788430032141417880370a2a2562017c00f0686000c029800501920b6c4438a5f143e290c1cf90010a0e107c2f9866d0add00660628fa7090e20e47978d6b0e161c3c0e2400f800a08ac18382db110e297c50f8a4314b228946a6800108060a8c007830506761074012966f18c2329465a82f104f6472cb2080d2801f0014115830717060b6c395800305d6221c52b8d1714be287c1868007059e013430593a105e2494cb31837106e601ca003c001000603144408c39005d00160018001060e2e0c00280071f3a00944438f7314b2297c5318db3036235345408a430ec21abc3598083169a2f3c5e98b95089e10c4007835d1fde11fa007c0071f3a0014183800117063dcc0128db3089e221c52c8a811a9a020c3578bcf008e250c5e98b09172a003c5128a6501a6048c10780e6800b000418380050056009400180c500320a8c1ff818f110100661838b83000200140158f9d000636cc35986ab099606c44438a571a2e297c52180c50062) (ReplayFast.packedGroup 6 0x24840fb83d901de05aa008c8a10aa9003e0048745060e212c00787b101f22afc5f784c103d1003e00483070056000c000838f060e2e0c00889c9001e11bc30286af113629bc4bc801d00120004183884b0e8a09fc2aa87b700d9003e001800100120e3c1838745005a155400784192fba29bc4bc8e2309921bd444086590411007e0bd8e8a803b3b1c26f40118006002400087fd102205a41c7400d8efe002600480010006007c1d4801109be00342378559060e20ec5c186050d5e226c72a8a6f1d9228747a78e3480130c1c5c1801d00fe002200ec001000600141d4801109be007c006846f0d5e226c5388a43133a13f45348cdb0c0a008c2aa89c9029600744c68e2b009e087439a8452803f000c00083a9002200342378009004615543fe81190e7e007c2af830707560d7413b8b830eee1dd43578233099e0abc4a98d07222d007e00180010012046439f87fd0022003423780a50ef657741838b830d5e1fe4168818b003b000400180230aaa27240a5843d08e645a469940118002000c002800d08de00243a880230aaa0ea429d801d0232156400887330abe010c20c8307170618143578bf111360dcc1b88a6f14e229d47648a290ec234547dc857d0aee158c3cb8b030c4e4e443198a3c803b0074001800100121cfc011818b0f8d0076001800100121cfc006846f0f7a032c0e187fd099e0c1c00f8b82801b000400280030012008c2aa83a9001a1564008855f04ba06f426f8419060e2e0c00e802f099100760008003060e0ea40068559001200442af825d037a20ec08c80230cb21bd467f864f2332141c71a8a1b150228945438f5301760b4421a816c8023000c00085590232008c0a08554801b000c0008023001a1f1c0458008801b000400680090e7e008c05281bd0832004426f801d0992009c4e480c5008207e407180f7030e00fc77a807d05865d7c01c4027800a000400183a90046155443792e2803b001c32c807700d500463de84f90385003600080030012008c006808b0f8d00363fe80090e7e0294434805c801300140008003004615541d4838f003a20443958b83004e100c004846f0d5e2fc4508889b06e60dc426c84e114de29c45348567001a28745218a29064e267c4b289cb1d3a1bbc0058581107659bc040400b80061abc30280752885002600080050006009c062801d17060e3c40880230aaa0ea40088559107638242af80090992067c20c800b09be00be462886f144d002e0008003000a0e3c40880230aaa0ea40088559107638242af80090cda14ec00e8b830992182c3958177001600d417c802f1a9a2a044e68a65008e250a017c0010006001401380b9071e20441d480110ab220ec0f7872b143628fc74e818d22da0d448db8321009a29c2004c00300020e3c40880230aaa0ea40088559107638242af801d004e03140a880090cb21bd467f93cf2332051c0ba40118002009c06283a9071e1cac011855500221324017855f06ba09dc0198233023603fc05c80ab0da200d406784df13da1062019c00310221d746ae82ae805f00040018005003a2e0c00884c90c160ea41c7872b1022008c2aa82a3001e106408a802f09be1444437896f23ce2664537895907764e440238a0d12862992017c0270cda03140bb8035001602e410340118002007401380c5004600cc7d380fb19fe4f1c0e38c8b0021009e0008003000a00745c1838f1022008c2aa83a91392052cbee843d08e638ac5a08a6f14e229a4bf48ec1143a290c66d8cb51d3a103c10785608047008c1838469000600041838b83004e137c01183a9139200bc237939714de29c450e8a43007a15647ca93b3099203cc2af402f8006000401384df00460ea401e855901ba00bc2648111233a157a017c023060e33fc204802c804f000400183071706009c23786af005e226c5388a4314de3b2401183a9007a15649d9855f1c52055201ec0450045009e0018001060e008c07483a9034e157c1ae803d1b06063451f8a81004a009a01ec0010006360c08c402f8046000c00080450231008e001800107720ea41c7801d10221cac5c1802309be0144017855f06ba014c264919d0ab2008420c8049026a08cc02a89c9007a10d4bf4889d1e2e2b44537884105de27ac2664055800600041d4872b06ba20440248135046e182cbee843d003251f45a08a752fd2134c420837703c21bba010cb83004204fc0674053800600041d4838f0e5600745c1802300a200bc2af88110dea30e44e4843d28fa464c56840518002000c1c7846f01863f22017c0030002007402f80a100460e9c26f8b8307520e3c395881101d2067c02a818928de09ac26d84c90c1614448f38d630216286c1ee8a81090e009e91f89c8804700040018005003a2e0c1d4838f0e562044011855f06ba009c264860b00c61064028846f0d5e226c16f8a6f14e229d47608ec913d628741938761005e1f3c661816480a3000400180230abe018c20c805306ba0d0c29d83a9071e1cac408801d0c2e19b402889c9004a121c0348a6f14e229d47608a1d14861d843ad8e9d184646f42d4912080d30004001838f1022227444d84350d563cac009405180062044bee80510031018e0018005000200745c180270992182c011855f07520e3c395881100422724bee843d00322d045378a7114d25fa41bb83751d82)) (q (ReplayFast.packedGroup 6 0xa40068017002603342af883f107a001426484df247e0d745378a7512aa1d847d1855501ba10640f0804912f9001600d801d000600a400283070012000400c801709be004c72e8a6f14e23b245218a290022001c237801f184259bc2af8895079e12bc20c401f803a006c39d82d70fb5004600e80030036000400480191cba005c009873d107220f441f800700221554450855f0f6202947208caa8023002418380030002003453a876114de255400b84df00260ee4079852b0abe05e421e835d08323fe4024847712f9001e007801b001200040018019002e004c066855f00220024183801301d214ac4ca865919fe001c5b9934107a60054a4b82dd03010066001802900020c1c00b80130d561abc23781f30cb21bd467f80d7212a18c40e2813903c9005e004801302e200a4004801d0036000c0008017004e132400994c708de1abc72e8a6f12f2272400c855528fa388c2af80430831006600d8003001200a400080170026531c23786af0e7a06ac281855e802f002400987af0e7a20e43d18523003d004e183800f0002000c002801d003600a41c789b9002e008c264860b0026137c00c80250aaa00847188e55142208845378a710a7a134c4f58a430c8600dc4b1891a8043003c00080290006006c00e80230992182c00b89b9071e1ad43598021039224bc83482fd148200ba010c307001e00a4000801d00061acc35a8019004a155406280131372014401184c9002e0e3c1b8802d0abe067c20c8021141a29a4160815b1191008600e80290c16288c68b89b70d0a314200cc00f000200a401184c90c16016418380030036002400e80010052003c4e480131372014401184df0992005c1c7802128fa10f4bee80190832157c0838a7114d229d4269810f05a60b5c5148cdb03c211c414440138052000c00e800f060e000400280230992182c00b89b9071e004c23786af1c6228445378a7114d23b045218a2911925b3c652820f0056100c0128cad0aaa320c4b04013801e000400d80290006007401184c90c16005c4dc838f00260724497936b20d20bf452086b50d6600be107982902b5004e1838001001e000c00e8005003600a4011802b004a155430b853b0992005c4dc838f06e2004c7188a6f14e229a47608a43133e2324c14966f12c6082c06989411235004e00486ab036e004a016c307001e000401480030036007400286b30d6a00942aa837306e2100c00b838f18420d745208a3f25e63b04512844f05663eba015c0290036000c00083070012003c01184c90c16005c4e4947d0abe06bc02c4023800200a40078009060e26e4013802300a1005e00e801b0006003c183800100520014006838f002e11bc4dc86af142213647188a6f1d82232470a8ddb09be29a44cf89eb0c0a20fc41e8bf1042200ac264802d004a15546418373178a141448d84b7001500b61838009000a00a400082111392052c1bb81af007609042af402b8052000c00e800f0002005c23786af1c6229bc760838f1bb6137c013c3070816002200bc003003600740078307000a0004014883f107a26e41c7801709be009c264860b005629bc76089eb125e23247d782330422134c01680250aaa00dc5e2891b0c8900b600e800f000200a4264860b107e20f44e4805906ee05f426686ee80570074001800f060e00040148005002e009c264860b09be20fc41e89b9071e5f74767959b13921ad4359844f004a120424e855509d21b8c08e802b141a345c496864b0a1200da015c00f0002006c00e80050052132426f89b9071e3ebc26980371621009e0078029060e0024011c6590dea0824018401780520074001800f000a00341838001001220f441c89b9071e008c264860b004e29bc5388a6914ea3b044978a29133e1d844648365046608440158403004a15540308373002e00b417c8241278e157c00987b717dd005e0018001000a01940d08451002e28f420c401783c602e400b402d801e000400e80050006006c014838f1f5e182c41f883d1372029c26b82b30a6e4d3c371916a8057003c1838009000200a400e801b000600141c78023004e29bc76088c904663ebc53a876114e2290c264860b107e20f44e4805902fa06bc20c855f03c202241ae8c230a6e46f42d48492804f00040078005000600a400e8307001220fc41e8839071e5f74767959b13921aac35a8435089e0314012801308621d2427481cb28ea02742938dd90f56324408d4023860e0ab4004401d801e00042ac401b801e000c0008118801f00240ef80090002000c006801b001e157c3e589c9060e2e0c03384df003a008c2aa814b1f4626644cb899b12f2260c521804f184630842fa81848047016c004401d8012006c18387fd016602da00dc009001e1d14183801d0046461400d89a50716149c1a5401b80060024000838f060e003c2af802308e200742438ad1086a122c244884b17061d1457882990fea05b4213801a80470024183801d018a339200ec00300020024183884b071e003c2af8745139200741a587a52fba29d43b08fa30aaa4cfc1139438803b000c000800d13920c1c1c78811001e157c3e597dd087a51f45388a7514861d846118fa30be6173c2aa801d0832012c0af888e803b0004004884b299603a4007855f06ba19ec04f9459114a1bec00a84710a4e17c42c984a7134a) (q (ReplayFast.packedGroup 3 0x3b245218c210abe033407c911908dd001e014800f000600240008005002e272400986af08de03342af801b28fa000a002c01d0006002400d8001005200344e480050992182c00b84df002620e441e883f000e11bc3578e5d1d8a29bc5388a6914ea133c2688ec912aa290c4cf80f9254e157c06a800b00220ee41ae8c230a86005420c81e112f9005600083070012004c07c855f002e0d7407480570e7a027c09394590226031c09b8233052a0ac40b1814504d600540b384430f3d004601480010036000c0a58220801700740018001005220fc41e873b0faa002c1019442800f00044e4801d0012003c00d80030002) (ReplayFast.packedGroup 1 0x12004c0b8801d0006006c0078009000200a400b8013000a001c72e8a6f14e2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477891 : (runProg 6 (evenMask 217) (s2477891,get4 s2477891 0) p2477891).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h28 h32 h44 h48 h52 h56 h58 h59 h61 h63 h105 h112 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477891 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u56 Z2755 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z766,Z3750,Z766,Z766⟩,⟨(R Z1427 u96 96),Z4155,(R Z1427 u96 96),(R Z1427 u96 96)⟩,(R Z2060 u120 120)⟩,⟨⟨(R u7 Z286 7),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z921,Z3899,Z921,Z921⟩,(R Z1560 u63 63),Z2273⟩,⟨⟨Z468,Z3388,Z468,Z468⟩,⟨(R u6 Z1069 6),Z3976,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1743,Z2421⟩,⟨⟨Z599,Z3589,Z599,Z599⟩,⟨(R u121 Z1255 121),Z4053,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1875 u5 5),Z2606⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2784,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z824 65),Z3792,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1462,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨Z315,(R (R Z3182 u61 61) u64 64),Z315,Z315⟩,⟨Z950,Z3917,Z950,Z950⟩,(R u32 Z1601 32),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z496,Z3437,Z496,Z496⟩,⟨Z1105,Z3994,Z1105,Z1105⟩,Z1774,(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨Z633,Z3623,Z633,Z633⟩,⟨Z1296,Z4074,Z1296,Z1296⟩,Z1905,Z2639⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u56 Z2812 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z858,Z3828,Z858,Z858⟩,Z1487,Z2188⟩,⟨⟨(R u1 Z385 1),(R u128 (R (R Z3312 u96 96) u120 120) 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z992,(R Z3937 u63 63),Z992,Z992⟩,(R u65 Z1670 65),(R u112 Z2357 112)⟩,⟨⟨Z526,Z3491,Z526,Z526⟩,⟨(R u71 Z1146 71),(R Z4014 u63 63),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1806,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z674 70),Z3658,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1343 u28 28),Z4107,(R Z1343 u28 28),(R Z1343 u28 28)⟩,(R u70 Z1950 70),(R Z2694 u120 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z2857 u120 120),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z889,Z3863,Z889,Z889⟩,Z1517,(R u112 Z2254 112)⟩,⟨⟨Z433,Z3339,Z433,Z433⟩,⟨Z1034,Z3956,Z1034,Z1034⟩,Z1710,Z2393⟩,⟨⟨Z565,Z3521,Z565,Z565⟩,⟨(R (R Z1213 u96 96) u120 120),Z4033,(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,Z1839,(R Z2566 u58 58)⟩,⟨⟨Z709,Z3712,Z709,Z709⟩,⟨(R Z1373 u123 123),Z4127,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1991 71),(R Z2726 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2759,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z786 u96 96),Z3757,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨Z1436,Z4160,Z1436,Z1436⟩,(R u57 Z2074 57)⟩,⟨⟨(R u7 Z297 7),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z928,Z3903,Z928,Z928⟩,Z1575,Z2281⟩,⟨⟨Z473,Z3408,Z473,Z473⟩,⟨(R u6 Z1076 6),Z3980,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1748,Z2427⟩,⟨⟨Z609,Z3596,Z609,Z609⟩,⟨(R u121 Z1261 121),Z4058,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1881,(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2788,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z832 65),Z3806,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1471,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u128 Z3199 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z957,Z3921,Z957,Z957⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z504,Z3445,Z504,Z504⟩,⟨(R u7 Z1118 7),Z3998,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1780,Z2488⟩,⟨⟨(R u6 Z647 6),Z3635,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1307,Z4079,Z1307,Z1307⟩,(R u6 Z1918 6),(R Z2645 u123 123)⟩⟩,⟨⟨⟨Z161,(R Z2832 u63 63),Z161,Z161⟩,⟨Z868,Z3833,Z868,Z868⟩,(R u32 Z1492 32),(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u65 Z399 65),Z3320,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1000,Z3942,Z1000,Z1000⟩,(R u65 Z1682 65),Z2361⟩,⟨⟨Z532,Z3500,Z532,Z532⟩,⟨(R u71 Z1153 71),Z4018,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1823 u44 44) u52 52),(R u121 Z2529 121)⟩,⟨⟨Z682,Z3668,Z682,Z682⟩,⟨(R (R Z1347 u28 28) u59 59),(R Z4112 u63 63),(R (R Z1347 u28 28) u59 59),(R (R Z1347 u28 28) u59 59)⟩,(R u7 Z1962 7),(R Z2699 u120 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u56 Z2875 56),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z896,Z3873,Z896,Z896⟩,(R Z1529 u96 96),Z2258⟩,⟨⟨Z442,Z3353,Z442,Z442⟩,⟨Z1041,Z3960,Z1041,Z1041⟩,Z1720,(R (R Z2407 u48 48) u63 63)⟩,⟨⟨Z575,Z3563,Z575,Z575⟩,⟨(R u57 Z1223 57),Z4038,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1847,Z2571⟩,⟨⟨(R u71 Z723 71),Z3718,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1405,Z4133,Z1405,Z1405⟩,(R u71 Z2000 71),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z2764 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z800 1),Z3778,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R Z1451 u61 61),(R Z4167 u63 63),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2081 57)⟩,⟨⟨(R u71 Z303 71),(R u128 Z3096 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z935,Z3907,Z935,Z935⟩,(R Z1581 u96 96),Z2298⟩,⟨⟨Z480,Z3415,Z480,Z480⟩,⟨(R u70 Z1091 70),Z3984,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨Z616,Z3612,Z616,Z616⟩,⟨Z1275,Z4063,Z1275,Z1275⟩,Z1889,(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2801 u120 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z840,Z3817,Z840,Z840⟩,(R Z1479 u125 125),(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 Z3246 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z974 u52 52),Z3927,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1647 1),Z2336⟩,⟨⟨Z512,Z3467,Z512,Z512⟩,⟨(R u7 Z1126 7),Z4004,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1789,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z653 6),Z3644,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1318 u122 122),Z4084,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1924 6),Z2677⟩⟩,⟨⟨⟨Z187,Z2846,Z187,Z187⟩,⟨Z873,Z3840,Z873,Z873⟩,(R u32 Z1497 32),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u65 Z411 65),Z3325,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1004,Z3946,Z1004,Z1004⟩,Z1695,(R u112 Z2366 112)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3508,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨Z1163,Z4023,Z1163,Z1163⟩,Z1828,Z2541⟩,⟨⟨(R u7 Z694 7),Z3689,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1354,Z4117,Z1354,Z1354⟩,(R u7 Z1971 7),Z2706⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R u56 Z2883 56) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z902,Z3877,Z902,Z902⟩,Z1534,(R u112 Z2262 112)⟩,⟨⟨Z451,Z3375,Z451,Z451⟩,⟨(R Z1051 u69 69),Z3966,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1725,(R u112 Z2412 112)⟩,⟨⟨Z579,Z3569,Z579,Z579⟩,⟨(R u57 Z1231 57),Z4043,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1851,Z2583⟩,⟨⟨(R u71 Z730 71),Z3724,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1415,Z4138,Z1415,Z1415⟩,Z2005,Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u56 Z2768 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z808 1),Z3784,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1455,Z2122⟩,⟨⟨(R u71 Z311 71),Z3178,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z945,Z3911,Z945,Z945⟩,(R Z1585 u96 96),Z2304⟩,⟨⟨Z487,Z3427,Z487,Z487⟩,⟨(R u70 Z1099 70),Z3988,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1768,(R u112 Z2474 112)⟩,⟨⟨Z625,Z3616,Z625,Z625⟩,⟨(R (R Z1291 u28 28) u58 58),Z4068,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R Z1900 u69 69),Z2626⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2806,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z850,Z3824,Z850,Z850⟩,(R u32 Z1483 32),(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u1 Z376 1),(R u128 Z3291 128),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z979,Z3933,Z979,Z979⟩,(R u1 Z1655 1),Z2348⟩,⟨⟨Z521,Z3472,Z521,Z521⟩,⟨Z1132,Z4010,Z1132,Z1132⟩,Z1798,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z667 70),Z3652,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1322,(R Z4089 u63 63),Z1322,Z1322⟩,(R u70 Z1941 70),Z2687⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2853 u120 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z880,Z3859,Z880,Z880⟩,Z1512,(R u112 Z2250 112)⟩,⟨⟨Z425,Z3331,Z425,Z425⟩,⟨(R Z1025 u5 5),Z3950,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,(R u112 Z2371 112)⟩,⟨⟨Z559,Z3514,Z559,Z559⟩,⟨(R u56 Z1176 56),Z4029,(R u56 Z1176 56),(R u56 Z1176 56)⟩,Z1834,Z2560⟩,⟨⟨(R u7 Z701 7),Z3703,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1365,(R Z4122 u63 63),Z1365,Z1365⟩,(R u7 Z1977 7),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2927 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z911,Z3895,Z911,Z911⟩,(R u32 Z1539 32),(R u112 Z2266 112)⟩,⟨⟨Z459,Z3382,Z459,Z459⟩,⟨Z1057,Z3970,Z1057,Z1057⟩,Z1733,(R u112 Z2416 112)⟩,⟨⟨Z590,Z3575,Z590,Z590⟩,⟨(R u121 Z1246 121),Z4048,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1863,(R Z2591 u122 122)⟩,⟨⟨(R u32 Z742 32),Z3742,(R u32 Z742 32),(R u32 Z742 32)⟩,⟨(R Z1422 u96 96),Z4150,(R Z1422 u96 96),(R Z1422 u96 96)⟩,(R Z2033 u48 48),(R Z2751 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u56 Z2756 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u112 Z769 112),Z3752,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1428,Z4156,Z1428,Z1428⟩,(R u57 Z2067 57)⟩,⟨⟨(R u7 Z287 7),Z3052,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z924,Z3900,Z924,Z924⟩,Z1571,Z2276⟩,⟨⟨Z469,Z3390,Z469,Z469⟩,⟨(R u6 Z1071 6),(R Z3977 u63 63),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1744,Z2422⟩,⟨⟨(R Z601 u5 5),Z3591,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1257 121),Z4054,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1876 u5 5),Z2607⟩⟩,⟨⟨⟨Z35,Z2785,Z35,Z35⟩,⟨(R u65 Z826 65),Z3801,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1465,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z951,Z3918,Z951,Z951⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z500,Z3439,Z500,Z500⟩,⟨Z1110,Z3995,Z1110,Z1110⟩,Z1775,(R u128 (R u112 Z2480 112) 128)⟩,⟨⟨(R u6 Z638 6),Z3629,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1300,Z4075,Z1300,Z1300⟩,(R u6 Z1909 6),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u56 Z2813 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z860,Z3829,Z860,Z860⟩,Z1488,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u1 Z386 1),Z3317,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z995,(R Z3938 u63 63),Z995,Z995⟩,(R u65 Z1673 65),(R u112 Z2358 112)⟩,⟨⟨Z527,Z3495,Z527,Z527⟩,⟨(R u71 Z1148 71),Z4015,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1812,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z676 70),Z3661,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1344 u28 28) u59 59),Z4108,(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,(R u70 Z1951 70),(R Z2695 u120 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u56 Z2862 56),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z892,Z3864,Z892,Z892⟩,Z1525,(R u112 Z2255 112)⟩,⟨⟨Z434,Z3341,Z434,Z434⟩,⟨Z1035,Z3957,Z1035,Z1035⟩,Z1715,Z2395⟩,⟨⟨Z567,Z3522,Z567,Z567⟩,⟨(R (R Z1214 u96 96) u120 120),Z4034,(R (R Z1214 u96 96) u120 120),(R (R Z1214 u96 96) u120 120)⟩,Z1840,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z714 71),Z3713,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1374 u123 123),Z4129,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z1994 71),Z2729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2760,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z792,Z3763,Z792,Z792⟩,⟨Z1445,(R Z4161 u63 63),Z1445,Z1445⟩,(R u57 Z2076 57)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z929,Z3904,Z929,Z929⟩,Z1576,Z2283⟩,⟨⟨Z474,Z3410,Z474,Z474⟩,⟨(R u6 Z1077 6),Z3981,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1749,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨Z610,Z3602,Z610,Z610⟩,⟨Z1263,Z4060,Z1263,Z1263⟩,Z1883,(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2796,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z834 65),Z3810,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1476 u125 125),Z2154⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u128 Z3200 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z963,Z3922,Z963,Z963⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2329⟩,⟨⟨Z506,Z3446,Z506,Z506⟩,⟨(R u7 Z1120 7),Z4001,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1783,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z648 6),Z3639,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1309,Z4080,Z1309,Z1309⟩,(R u6 Z1920 6),(R Z2646 u123 123)⟩⟩,⟨⟨⟨Z162,Z2843,Z162,Z162⟩,⟨Z870,Z3835,Z870,Z870⟩,(R u32 Z1493 32),(R Z2196 u59 59)⟩,⟨⟨(R u65 Z402 65),Z3321,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1001,Z3943,Z1001,Z1001⟩,(R u65 Z1685 65),Z2362⟩,⟨⟨Z538,Z3501,Z538,Z538⟩,⟨(R u71 Z1155 71),Z4020,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1824 u44 44) u52 52),(R u121 Z2531 121)⟩,⟨⟨Z686,Z3670,Z686,Z686⟩,⟨(R Z1348 u59 59),Z4113,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1965 7),Z2700⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z898,Z3874,Z898,Z898⟩,(R Z1530 u96 96),Z2259⟩,⟨⟨Z443,Z3357,Z443,Z443⟩,⟨Z1043,Z3961,Z1043,Z1043⟩,Z1721,(R u112 Z2409 112)⟩,⟨⟨Z576,Z3564,Z576,Z576⟩,⟨(R u57 Z1225 57),Z4039,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1848,Z2573⟩,⟨⟨(R u71 Z726 71),Z3719,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1409,Z4134,Z1409,Z1409⟩,(R u71 Z2002 71),Z2738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u56 Z2765 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z802 1),Z3780,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1452 u61 61),(R u57 Z2083 57)⟩,⟨⟨(R u71 Z308 71),(R u128 Z3097 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z937,Z3908,Z937,Z937⟩,(R Z1582 u96 96),(R Z2299 u61 61)⟩,⟨⟨Z481,Z3417,Z481,Z481⟩,⟨(R u70 Z1093 70),Z3985,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1757,(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z618,Z3613,Z618,Z618⟩,⟨Z1277,Z4065,Z1277,Z1277⟩,Z1890,Z2621⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2802 u120 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z845,Z3818,Z845,Z845⟩,(R Z1480 u125 125),(R Z2165 u105 105)⟩,⟨⟨Z368,(R u128 Z3247 128),Z368,Z368⟩,⟨(R (R Z975 u28 28) u52 52),Z3928,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u1 Z1649 1),Z2337⟩,⟨⟨Z513,Z3469,Z513,Z513⟩,⟨(R u7 Z1127 7),Z4005,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1794,(R u57 Z2499 57)⟩,⟨⟨Z656,Z3645,Z656,Z656⟩,⟨(R Z1319 u122 122),Z4085,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1925 6),Z2681⟩⟩,⟨⟨⟨Z188,Z2847,Z188,Z188⟩,⟨Z875,Z3841,Z875,Z875⟩,Z1499,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R Z417 u105 105),Z3326,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1013,Z3947,Z1013,Z1013⟩,Z1696,(R u112 Z2367 112)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3509,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u32 Z1168 32),Z4025,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1829,Z2547⟩,⟨⟨(R u7 Z695 7),Z3690,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1356,Z4118,Z1356,Z1356⟩,(R u7 Z1973 7),Z2707⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z903,Z3878,Z903,Z903⟩,(R u32 Z1535 32),Z2263⟩,⟨⟨Z453,Z3376,Z453,Z453⟩,⟨(R Z1053 u69 69),Z3967,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1727,(R u112 Z2413 112)⟩,⟨⟨Z580,Z3570,Z580,Z580⟩,⟨(R u57 Z1232 57),Z4045,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1852,Z2586⟩,⟨⟨(R u71 Z732 71),Z3733,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1416,(R Z4139 u63 63),Z1416,Z1416⟩,Z2011,(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2770,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z809 1),Z3786,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1457,Z2124⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z947,Z3912,Z947,Z947⟩,(R u32 Z1589 32),Z2306⟩,⟨⟨Z490,Z3432,Z490,Z490⟩,⟨(R u70 Z1100 70),Z3991,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1769,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R Z627 u69 69),Z3617,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1292 u28 28) u58 58),Z4070,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,(R Z1901 u69 69),Z2627⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u56 Z2807 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z852,Z3825,Z852,Z852⟩,(R u32 Z1484 32),(R Z2169 u122 122)⟩,⟨⟨(R u1 Z377 1),(R u128 (R u112 Z3293 112) 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z981,Z3934,Z981,Z981⟩,(R u1 Z1656 1),(R Z2351 u48 48)⟩,⟨⟨Z522,Z3475,Z522,Z522⟩,⟨(R u71 Z1139 71),Z4011,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1799,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z668 70),Z3653,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1333,Z4102,Z1333,Z1333⟩,(R u70 Z1944 70),Z2688⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2854 u120 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z882,Z3860,Z882,Z882⟩,Z1513,Z2251⟩,⟨⟨Z427,Z3333,Z427,Z427⟩,⟨(R Z1027 u5 5),Z3951,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1704,Z2372⟩,⟨⟨Z561,Z3515,Z561,Z561⟩,⟨(R u56 (R u32 Z1178 32) 56),Z4030,(R u56 (R u32 Z1178 32) 56),(R u56 (R u32 Z1178 32) 56)⟩,Z1835,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u7 Z703 7),Z3707,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1370 u123 123),Z4123,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1978 7),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2928 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z913,Z3896,Z913,Z913⟩,(R u32 Z1540 32),(R u112 Z2267 112)⟩,⟨⟨Z460,Z3384,Z460,Z460⟩,⟨(R u6 Z1060 6),Z3973,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1736,(R u112 Z2418 112)⟩,⟨⟨Z592,Z3577,Z592,Z592⟩,⟨(R u121 Z1249 121),Z4049,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1866,(R Z2592 u122 122)⟩,⟨⟨(R u32 Z745 32),Z3743,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨(R Z1423 u96 96),Z4151,(R Z1423 u96 96),(R Z1423 u96 96)⟩,(R u112 Z2039 112),(R Z2752 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u56 Z2757 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u112 Z772 112),Z3754,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1433,(R Z4157 u63 63),Z1433,Z1433⟩,(R u57 Z2070 57)⟩,⟨⟨(R u7 Z295 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z925,Z3901,Z925,Z925⟩,Z1572,Z2278⟩,⟨⟨Z471,Z3401,Z471,Z471⟩,⟨(R u6 Z1073 6),(R Z3978 u63 63),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1745,Z2424⟩,⟨⟨(R Z602 u5 5),Z3593,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1258 121),Z4056,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1879,Z2610⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2786,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z828 65),Z3803,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1466,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z952,Z3919,Z952,Z952⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2326 u125 125)⟩,⟨⟨Z501,Z3441,Z501,Z501⟩,⟨(R u7 Z1113 7),Z3996,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1777,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨(R u6 Z642 6),Z3632,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1301,(R Z4076 u63 63),Z1301,Z1301⟩,(R u6 Z1912 6),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2818,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z863,Z3830,Z863,Z863⟩,Z1490,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z391,Z3318,Z391,Z391⟩,⟨Z998,Z3940,Z998,Z998⟩,(R u65 Z1676 65),(R u112 Z2359 112)⟩,⟨⟨Z528,Z3496,Z528,Z528⟩,⟨(R u71 Z1150 71),Z4016,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1820 u44 44) u52 52),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z677 70),Z3663,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1345 u28 28) u59 59),Z4110,(R (R Z1345 u28 28) u59 59),(R (R Z1345 u28 28) u59 59)⟩,Z1952,(R Z2696 u120 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u56 Z2863 56),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z894,Z3866,Z894,Z894⟩,Z1526,(R u112 Z2256 112)⟩,⟨⟨Z437,Z3351,Z437,Z437⟩,⟨Z1037,Z3958,Z1037,Z1037⟩,Z1716,(R Z2404 u48 48)⟩,⟨⟨Z569,Z3524,Z569,Z569⟩,⟨Z1216,Z4036,Z1216,Z1216⟩,Z1841,Z2568⟩,⟨⟨(R u71 Z717 71),Z3715,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1403,Z4130,Z1403,Z1403⟩,(R u71 Z1997 71),Z2730⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2761,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z795 1),Z3775,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1449,Z4165,Z1449,Z1449⟩,(R u57 Z2078 57)⟩,⟨⟨(R u71 Z301 71),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z931,Z3905,Z931,Z931⟩,Z1578,Z2285⟩,⟨⟨Z477,Z3412,Z477,Z477⟩,⟨(R u70 Z1086 70),Z3982,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1751,(R u112 Z2465 112)⟩,⟨⟨Z612,Z3606,Z612,Z612⟩,⟨Z1269,Z4061,Z1269,Z1269⟩,Z1884,(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2797,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u65 Z835 65),Z3811,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1477 u125 125),Z2158⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z972 u28 28),Z3925,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1640,Z2334⟩,⟨⟨Z507,Z3458,Z507,Z507⟩,⟨(R u7 Z1122 7),Z4002,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1784,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z650 6),Z3641,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1312,Z4081,Z1312,Z1312⟩,(R u6 Z1921 6),Z2675⟩⟩,⟨⟨⟨Z163,Z2844,Z163,Z163⟩,⟨Z871,Z3837,Z871,Z871⟩,(R u32 Z1494 32),Z2214⟩,⟨⟨(R u65 Z405 65),Z3322,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1002,Z3944,Z1002,Z1002⟩,(R Z1687 u105 105),Z2363⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3505,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u71 Z1156 71),Z4021,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1825 u44 44) u52 52),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z688 7),Z3680,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1351,Z4114,Z1351,Z1351⟩,(R u7 Z1967 7),Z2701⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z899,Z3875,Z899,Z899⟩,(R Z1531 u96 96),(R u112 Z2260 112)⟩,⟨⟨Z446,Z3372,Z446,Z446⟩,⟨Z1045,Z3962,Z1045,Z1045⟩,Z1722,(R u112 Z2410 112)⟩,⟨⟨Z577,Z3566,Z577,Z577⟩,⟨(R u57 Z1226 57),Z4041,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1849,Z2577⟩,⟨⟨(R u71 Z727 71),Z3721,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1410,Z4135,Z1410,Z1410⟩,(R u71 Z2003 71),Z2739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u56 Z2766 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z804 1),Z3782,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1453 u61 61),Z2086⟩,⟨⟨(R u71 Z309 71),(R (R Z3102 u122 122) u123 123),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z939,Z3909,Z939,Z939⟩,(R Z1583 u96 96),(R Z2301 u61 61)⟩,⟨⟨Z484,Z3422,Z484,Z484⟩,⟨(R u70 Z1095 70),Z3986,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1760,(R u112 Z2472 112)⟩,⟨⟨Z619,Z3614,Z619,Z619⟩,⟨Z1286,Z4066,Z1286,Z1286⟩,Z1892,Z2623⟩⟩,⟨⟨⟨Z88,(R Z2803 u120 120),Z88,Z88⟩,⟨Z847,Z3820,Z847,Z847⟩,Z1481,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u1 Z370 1),Z3257,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R (R Z976 u28 28) u52 52),Z3929,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R u1 Z1650 1),Z2339⟩,⟨⟨Z516,Z3470,Z516,Z516⟩,⟨(R u7 Z1129 7),Z4006,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1795,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z661 70),Z3649,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1320 u122 122),Z4087,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1938 70),Z2682⟩⟩,⟨⟨⟨Z189,Z2849,Z189,Z189⟩,⟨Z876,Z3854,Z876,Z876⟩,Z1500,(R Z2221 u123 123)⟩,⟨⟨Z421,Z3327,Z421,Z421⟩,⟨Z1019,Z3948,Z1019,Z1019⟩,Z1698,(R u112 Z2368 112)⟩,⟨⟨Z556,Z3510,Z556,Z556⟩,⟨(R u56 (R u32 Z1172 32) 56),Z4026,(R u56 (R u32 Z1172 32) 56),(R u56 (R u32 Z1172 32) 56)⟩,Z1832,Z2548⟩,⟨⟨(R u7 Z697 7),Z3691,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1359,Z4120,Z1359,Z1359⟩,(R u7 Z1974 7),Z2712⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z905,Z3879,Z905,Z905⟩,(R u32 Z1536 32),Z2264⟩,⟨⟨Z454,Z3378,Z454,Z454⟩,⟨(R Z1054 u69 69),Z3968,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1730,(R u112 Z2414 112)⟩,⟨⟨Z583,Z3572,Z583,Z583⟩,⟨(R u57 Z1234 57),Z4046,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1854,(R Z2588 u122 122)⟩,⟨⟨Z735,Z3735,Z735,Z735⟩,⟨Z1417,Z4147,Z1417,Z1417⟩,(R u56 Z2017 56),(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2771,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z811 1),Z3787,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1459,Z2126⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z948,Z3915,Z948,Z948⟩,(R u32 Z1590 32),Z2311⟩,⟨⟨Z493,Z3433,Z493,Z493⟩,⟨(R u70 Z1102 70),Z3992,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1772,(R u112 Z2476 112)⟩,⟨⟨(R Z628 u69 69),Z3619,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1293 u28 28) u58 58),Z4071,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,(R Z1902 u69 69),Z2632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u56 Z2809 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z854,Z3826,Z854,Z854⟩,(R u32 Z1485 32),Z2170⟩,⟨⟨(R u1 Z379 1),(R u128 (R u112 Z3296 112) 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z985,Z3935,Z985,Z985⟩,(R u1 Z1659 1),(R Z2353 u48 48)⟩,⟨⟨Z524,Z3488,Z524,Z524⟩,⟨(R u71 Z1142 71),Z4012,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1800,(R u121 Z2516 121)⟩,⟨⟨(R u70 Z670 70),Z3654,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1336,Z4103,Z1336,Z1336⟩,(R u70 Z1947 70),Z2689⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2855 u120 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z884,Z3861,Z884,Z884⟩,Z1514,Z2252⟩,⟨⟨Z428,Z3335,Z428,Z428⟩,⟨Z1031,Z3952,Z1031,Z1031⟩,Z1705,Z2374⟩,⟨⟨Z563,Z3517,Z563,Z563⟩,⟨(R u56 (R u32 Z1181 32) 56),(R Z4031 u63 63),(R u56 (R u32 Z1181 32) 56),(R u56 (R u32 Z1181 32) 56)⟩,Z1837,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u7 Z704 7),Z3708,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1371 u123 123),Z4125,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1979,(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z916,Z3897,Z916,Z916⟩,Z1545,(R u112 Z2268 112)⟩,⟨⟨Z463,Z3385,Z463,Z463⟩,⟨(R u6 Z1063 6),Z3974,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1741,Z2419⟩,⟨⟨Z593,Z3578,Z593,Z593⟩,⟨(R u121 Z1251 121),Z4051,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1869,(R Z2593 u122 122)⟩,⟨⟨(R u32 Z751 32),Z3746,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨(R Z1424 u96 96),(R Z4152 u63 63),(R Z1424 u96 96),(R Z1424 u96 96)⟩,(R u112 Z2042 112),Z2753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2758,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u112 Z778 112),Z3756,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1434,Z4159,Z1434,Z1434⟩,(R u57 Z2072 57)⟩,⟨⟨(R u7 Z296 7),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z926,Z3902,Z926,Z926⟩,Z1573,Z2280⟩,⟨⟨Z472,Z3403,Z472,Z472⟩,⟨(R u6 Z1074 6),Z3979,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,Z2425⟩,⟨⟨Z607,Z3595,Z607,Z607⟩,⟨(R u121 Z1260 121),Z4057,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1880,Z2613⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2787,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z830 65),Z3805,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1468,(R Z2142 u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u128 Z3198 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z954,Z3920,Z954,Z954⟩,(R (R u32 Z1611 32) u64 64),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z503,Z3443,Z503,Z503⟩,⟨(R u7 Z1116 7),Z3997,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1778,(R u112 Z2483 112)⟩,⟨⟨(R u6 Z644 6),Z3633,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1306,Z4078,Z1306,Z1306⟩,(R u6 Z1915 6),(R Z2644 u123 123)⟩⟩,⟨⟨⟨Z141,Z2819,Z141,Z141⟩,⟨Z866,Z3832,Z866,Z866⟩,Z1491,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u65 Z396 65),Z3319,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z999,Z3941,Z999,Z999⟩,(R u65 Z1679 65),Z2360⟩,⟨⟨Z529,Z3498,Z529,Z529⟩,⟨(R u71 Z1152 71),Z4017,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1822 u52 52),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z679 70),Z3665,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1346 u28 28) u59 59),Z4111,(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,Z1958,(R Z2698 u120 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u56 Z2869 56),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z895,Z3868,Z895,Z895⟩,(R Z1528 u96 96),Z2257⟩,⟨⟨Z440,Z3352,Z440,Z440⟩,⟨Z1039,Z3959,Z1039,Z1039⟩,Z1718,(R (R Z2406 u48 48) u63 63)⟩,⟨⟨Z574,Z3539,Z574,Z574⟩,⟨(R u57 Z1220 57),Z4037,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1846,Z2570⟩,⟨⟨(R u71 Z720 71),Z3716,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1404,(R Z4131 u63 63),Z1404,Z1404⟩,(R u71 Z1999 71),Z2733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z798 1),Z3776,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1450 u61 61),(R Z4166 u63 63),(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2080 57)⟩,⟨⟨(R u71 Z302 71),(R u128 Z3095 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z933,Z3906,Z933,Z933⟩,Z1579,(R Z2297 u61 61)⟩,⟨⟨Z478,Z3413,Z478,Z478⟩,⟨(R u70 Z1089 70),Z3983,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1752,(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨Z613,Z3611,Z613,Z613⟩,⟨Z1274,(R Z4062 u63 63),Z1274,Z1274⟩,Z1886,(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2800 u120 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u65 Z837 65),Z3816,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1478 u125 125),Z2161⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u128 Z3245 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z973 u28 28) u52 52),Z3926,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R u1 Z1644 1),Z2335⟩,⟨⟨Z510,Z3462,Z510,Z510⟩,⟨(R u7 Z1124 7),Z4003,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1786,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z651 6),Z3642,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1317 u122 122),Z4083,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1923 6),Z2676⟩⟩,⟨⟨⟨Z164,Z2845,Z164,Z164⟩,⟨Z872,Z3839,Z872,Z872⟩,(R u32 Z1496 32),(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u65 Z408 65),Z3323,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1003,Z3945,Z1003,Z1003⟩,Z1693,Z2365⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3506,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨Z1158,Z4022,Z1158,Z1158⟩,Z1826,Z2537⟩,⟨⟨(R u7 Z691 7),Z3683,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1353,Z4116,Z1353,Z1353⟩,(R u7 Z1968 7),Z2703⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u56 (R Z2882 u52 52) 56),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z900,Z3876,Z900,Z900⟩,(R Z1533 u96 96),(R u112 Z2261 112)⟩,⟨⟨Z450,Z3373,Z450,Z450⟩,⟨Z1048,Z3965,Z1048,Z1048⟩,Z1724,(R u112 Z2411 112)⟩,⟨⟨Z578,Z3568,Z578,Z578⟩,⟨(R u57 Z1229 57),Z4042,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1850,Z2579⟩,⟨⟨(R u71 Z729 71),Z3722,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1411,Z4137,Z1411,Z1411⟩,(R u71 Z2004 71),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u56 Z2767 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z806 1),Z3783,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1454 u61 61),Z2117⟩,⟨⟨(R u71 Z310 71),Z3158,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z942,Z3910,Z942,Z942⟩,(R Z1584 u96 96),(R Z2302 u61 61)⟩,⟨⟨Z486,Z3424,Z486,Z486⟩,⟨(R u70 Z1097 70),Z3987,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1763,(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨Z622,Z3615,Z622,Z622⟩,⟨(R Z1290 u28 28),Z4067,(R Z1290 u28 28),(R Z1290 u28 28)⟩,Z1895,Z2624⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2805 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z849,Z3823,Z849,Z849⟩,(R u32 Z1482 32),(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u1 Z373 1),(R (R Z3263 u123 123) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z977 u28 28) u52 52),Z3930,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R u1 Z1653 1),Z2346⟩,⟨⟨Z519,Z3471,Z519,Z519⟩,⟨(R u7 Z1130 7),Z4009,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1797,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z664 70),Z3651,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1321 u122 122),Z4088,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1940 70),Z2683⟩⟩,⟨⟨⟨Z190,Z2850,Z190,Z190⟩,⟨Z878,Z3858,Z878,Z878⟩,Z1506,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z424,Z3328,Z424,Z424⟩,⟨Z1022,Z3949,Z1022,Z1022⟩,Z1699,(R u112 Z2369 112)⟩,⟨⟨Z557,Z3512,Z557,Z557⟩,⟨(R u32 Z1174 32),Z4027,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1833,Z2551⟩,⟨⟨(R u7 Z700 7),Z3696,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1360,Z4121,Z1360,Z1360⟩,(R u7 Z1976 7),Z2713⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2926 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z907,Z3881,Z907,Z907⟩,(R u32 Z1537 32),Z2265⟩,⟨⟨Z457,Z3380,Z457,Z457⟩,⟨(R Z1056 u69 69),Z3969,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1731,(R u112 Z2415 112)⟩,⟨⟨Z586,Z3574,Z586,Z586⟩,⟨(R u57 Z1235 57),(R Z4047 u63 63),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1860,(R Z2589 u122 122)⟩,⟨⟨Z739,Z3739,Z739,Z739⟩,⟨Z1421,Z4148,Z1421,Z1421⟩,(R u56 Z2023 56),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z821 65),Z3789,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1460,Z2135⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z949,Z3916,Z949,Z949⟩,(R u32 Z1595 32),Z2317⟩,⟨⟨Z495,Z3434,Z495,Z495⟩,⟨(R u70 Z1103 70),Z3993,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1773,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨(R Z632 u69 69),Z3620,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1295 u28 28) u58 58),Z4072,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R Z1904 u69 69),Z2633⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u56 Z2810 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z856,Z3827,Z856,Z856⟩,Z1486,Z2185⟩,⟨⟨(R u1 Z382 1),(R u128 (R u112 Z3302 112) 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z986,Z3936,Z986,Z986⟩,Z1661,(R u112 Z2356 112)⟩,⟨⟨Z525,Z3489,Z525,Z525⟩,⟨(R u71 Z1144 71),(R Z4013 u63 63),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1803,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z673 70),Z3656,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1339,Z4104,Z1339,Z1339⟩,(R u70 Z1949 70),Z2693⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z2856 u120 120),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z886,Z3862,Z886,Z886⟩,Z1516,Z2253⟩,⟨⟨Z431,Z3337,Z431,Z431⟩,⟨Z1032,Z3955,Z1032,Z1032⟩,Z1707,Z2382⟩,⟨⟨Z564,Z3519,Z564,Z564⟩,⟨Z1190,Z4032,Z1190,Z1190⟩,Z1838,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z706 7),Z3710,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1372 u123 123),Z4126,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z1988 71),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 Z2943 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z919,Z3898,Z919,Z919⟩,Z1546,Z2269⟩,⟨⟨Z466,Z3386,Z466,Z466⟩,⟨(R u6 Z1067 6),Z3975,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1742,Z2420⟩,⟨⟨Z596,Z3579,Z596,Z596⟩,⟨(R u121 Z1252 121),Z4052,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1874 u5 5),Z2594⟩,⟨⟨(R Z761 u48 48),Z3749,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨(R Z1426 u96 96),Z4153,(R Z1426 u96 96),(R Z1426 u96 96)⟩,(R u112 Z2048 112),(R u56 Z2754 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477891 ok2477891)
