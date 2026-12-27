import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2459143 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391851) (lf 155653) (lf 155653)) (lf 11879686309) (lf 7449747535) (lf 62129856929895)) (node (node (lf 1812111379) (lf 12482723847) (lf 1812111379) (lf 1812111379)) (lf 12752191638) (lf 1540278906820018198) (lf 206716307046456)) (node (node (lf 120409073885339) (lf 102266661453876) (lf 120409073885339) (lf 120409073885339)) (lf 103916332482716) (lf 68725718556749) (lf 3195149)) (node (node (lf 12148088997) (lf 139654620758136) (lf 12148088997) (lf 12148088997)) (lf 98531217785703672605851654) (lf 7047274569) (lf 3350935))) (node (node (node (lf 79791760533807327459983364) (lf 3473779) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819243183) (lf 7583965263) (lf 132507192090855)) (node (node (lf 46732801187861) (lf 12080783412) (lf 46732801187861) (lf 46732801187861)) (lf 12416622761) (lf 999917328870719638) (lf 8523833435)) (node (node (lf 12684861595) (lf 128655343566906) (lf 12684861595) (lf 12684861595)) (lf 17114325167) (lf 1144036915530023070) (lf 3211543)) (node (lf 15503581351) (lf 12101532530700077006856) (lf 62129453998121) (lf 3408201))) (node (node (node (lf 1417361) (lf 3441021) (lf 1417361) (lf 1417361)) (lf 132503030849709) (lf 6107619411) (lf 8855513644349823500462)) (node (node (lf 10671562903) (lf 16107315312) (lf 10671562903) (lf 10671562903)) (lf 94905178124558541550665770) (lf 1794139) (lf 141304358887647)) (node (node (lf 10805829783) (lf 126458065109076) (lf 10805829783) (lf 10805829783)) (lf 4765294659) (lf 1925347) (lf 3178789)) (node (lf 128104447402121) (lf 1663051) (lf 1117024664621220008) (lf 3473749))) (node (node (node (lf 1433745) (lf 12482723845) (lf 1433745) (lf 1433745)) (lf 11363464596172608782356) (lf 12544200348022960848916) (lf 1153054011731607728)) (node (node (lf 119307280507029) (lf 131951596797976) (lf 119307280507029) (lf 119307280507029)) (lf 33539064504365) (lf 999919527894007962) (lf 3219847)) (node (node (lf 270365) (lf 136354072559706) (lf 270365) (lf 270365)) (lf 97926090784102505085681668) (lf 13208337187768711561254) (lf 3309873)) (node (lf 129205167038635) (lf 630859) (lf 925803) (lf 3473761)))) (node (node (node (node (lf 1161964988953313284) (lf 3342701) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 1433647) (lf 14027448523) (lf 62129856897071)) (node (node (lf 3422740499) (lf 14630469639) (lf 3422740499) (lf 3422740499)) (lf 1515577) (lf 1540278906820018198) (lf 136904835801273)) (node (node (lf 1286173) (lf 119858847760436) (lf 1286173) (lf 1286173)) (lf 4228341791) (lf 121510666272924) (lf 3326221)) (node (lf 1368103) (lf 127008023109831) (lf 62129454243881) (lf 3473729))) (node (node (node (lf 109961364504713) (lf 3375481) (lf 109961364504713) (lf 109961364504713)) (lf 12819226791) (lf 7583965257) (lf 140203907735783)) (node (node (lf 117108525703317) (lf 13422960712) (lf 117108525703317) (lf 117108525703317)) (lf 16711622825) (lf 136903762043081) (lf 8255135803)) (node (node (lf 14832378013) (lf 139650460008506) (lf 14832378013) (lf 14832378013)) (lf 4228358193) (lf 23623073824) (lf 3375385)) (node (lf 31339370061861) (lf 128107668906183) (lf 132506789404841) (lf 3539273))) (node (node (node (lf 1679533) (lf 3383707) (lf 1679533) (lf 1679533)) (lf 1080961229026328720) (lf 6107586579) (lf 1974385)) (node (node (lf 117658348617879) (lf 1187964) (lf 117658348617879) (lf 117658348617879)) (lf 105016045559963) (lf 12765696388745191374874) (lf 140754603065566)) (node (node (lf 12819095707) (lf 14228095060) (lf 12819095707) (lf 12819095707)) (lf 6644392003) (lf 811045) (lf 3375401)) (node (lf 128105521225897) (lf 12175256455500821782594) (lf 7181262891) (lf 3408215))) (node (node (node (lf 1695919) (lf 14630469637) (lf 1695919) (lf 1695919)) (lf 103916265447589) (lf 121510599237781) (lf 1007667)) (node (node (lf 7969714099905612644488) (lf 98967321215016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570860061) (lf 8389369947) (lf 3326211)) (node (node (lf 1400997) (lf 131956831289446) (lf 1400997) (lf 1400997)) (lf 14228717765) (lf 128108608643239) (lf 3424565)) (node (lf 15772115115) (lf 6241755205) (lf 876589) (lf 3375461)))) (node (node (node (node (lf 565253) (lf 3309935) (lf 565253) (lf 565253)) (lf 7449485359) (lf 14966972619) (lf 61030076833871)) (node (node (lf 1220629) (lf 16643981319) (lf 1220629) (lf 1220629)) (lf 31339638497305) (lf 119311441649815) (lf 136904768684216)) (node (node (lf 6241361947) (lf 136351522422836) (lf 6241361947) (lf 6241361947)) (lf 69823216705583) (lf 122610245099679) (lf 3260687)) (node (lf 1384615) (lf 126458200178887) (lf 8121098345) (lf 3391811))) (node (node (node (lf 630801) (lf 3473785) (lf 630801) (lf 630801)) (lf 1450033) (lf 941365585509941392) (lf 140203907735727)) (node (node (lf 116558702772373) (lf 14362484822) (lf 116558702772373) (lf 116558702772373)) (lf 136901614280857) (lf 119311307448473) (lf 2089087)) (node (node (lf 1302559) (lf 126457259802696) (lf 1302559) (lf 1302559)) (lf 4094107681) (lf 1859683) (lf 3490073)) (node (lf 89464347826477860678582308) (lf 128107668906181) (lf 136905372803273) (lf 3342667))) (node (node (node (lf 647185) (lf 3506559) (lf 647185) (lf 647185)) (lf 3959840787) (lf 119861130461395) (lf 141303419363561)) (node (node (lf 31337759301653) (lf 98966247473176) (lf 31337759301653) (lf 31337759301653)) (lf 104466222637210) (lf 121510733373595) (lf 141304358969585)) (node (node (lf 14966841503) (lf 128657222615126) (lf 14966841503) (lf 14966841503)) (lf 4899512387) (lf 565285) (lf 3506473)) (node (lf 8560118009301034107016) (lf 129206509478091) (lf 131407411962027) (lf 3539287))) (node (node (node (lf 270353) (lf 16643981317) (lf 270353) (lf 270353)) (lf 103366442524820) (lf 8117540287063797563540) (lf 1666398938913718322)) (node (node (lf 7969822190145161560200) (lf 117659019165736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8389107757) (lf 51133398294557) (lf 3482023)) (node (node (lf 1859755) (lf 131957099724906) (lf 1859755) (lf 1859755)) (lf 47833655337027) (lf 1071984270166999238) (lf 3178809)) (node (lf 3288703013) (lf 13758980293) (lf 925773) (lf 3506533)))) (node (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (lf 7449468967) (lf 16040845519) (lf 69826438291535)) (node (node (lf 46732801122323) (lf 10201735192) (lf 46732801122323) (lf 46732801122323)) (lf 8120639529) (lf 999917878962176198) (lf 8389615723)) (node (node (lf 4093878293) (lf 116560715481146) (lf 4093878293) (lf 4093878293)) (lf 12819325087) (lf 140202699579551) (lf 3195157)) (node (lf 15503532199) (lf 12101532530700077023300) (lf 8121032745) (lf 3342661))) (node (node (node (lf 630813) (lf 3219847) (lf 630813) (lf 630813)) (lf 3288703017) (lf 5839167571) (lf 140203773485263)) (node (node (lf 47830836387863) (lf 15436226662) (lf 47830836387863) (lf 47830836387863)) (lf 34638710399003) (lf 977398781112287384) (lf 210015244730430)) (node (node (lf 2080595991) (lf 13422788680) (lf 2080595991) (lf 2080595991)) (lf 1441185969646010400) (lf 7181492323) (lf 3244315)) (node (lf 89464347826477860678565896) (lf 8560226109437932765320) (lf 1117024664621465800) (lf 3342673))) (node (node (node (lf 647199) (lf 1187845) (lf 647199) (lf 647199)) (lf 33538661834789) (lf 51132995510293) (lf 141303419314353)) (node (node (lf 10330428900450345598996) (lf 117657945423896) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 4094124085) (lf 999920078253867210) (lf 17249009904)) (node (node (lf 2214846489) (lf 139652339056726) (lf 2214846489) (lf 2214846489)) (lf 46734412161093) (lf 61029808136231) (lf 3309867)) (node (lf 1342130966160048171) (lf 128656686547147) (lf 130857656139946) (lf 3318163))) (node (node (node (lf 1319057) (lf 1187847) (lf 1319057) (lf 1319057)) (lf 12819308695) (lf 990910679573102740) (lf 25233924200)) (node (node (lf 50031738707987) (lf 131952670539816) (lf 50031738707987) (lf 50031738707987)) (lf 103916399665325) (lf 8389369941) (lf 3178761)) (node (node (lf 3020234789) (lf 136355548954736) (lf 3020234789) (lf 3020234789)) (lf 56630687899719) (lf 1071983720075411622) (lf 3522875)) (node (lf 499757) (lf 990906280989769924) (lf 1024077) (lf 3424615))))) (node (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (lf 12685025453) (lf 5302214727) (lf 69826572574827)) (node (node (lf 3422724115) (lf 13422362631) (lf 3422724115) (lf 3422724115)) (lf 12349390998) (lf 188022327492630) (lf 141303956185305)) (node (node (lf 120409073901723) (lf 109963242962996) (lf 120409073901723) (lf 120409073901723)) (lf 103915929829532) (lf 68725718556701) (lf 3244301)) (node (node (lf 12148121765) (lf 17046683772) (lf 12148121765) (lf 12148121765)) (lf 118211393167559) (lf 7047274537) (lf 3375425))) (node (node (node (lf 79791760605864921497911300) (lf 3506547) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11745452199) (lf 5436448841) (lf 140203907735787)) (node (node (lf 83417800140907063963435012) (lf 12482723857) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12416622745) (lf 119311441764553) (lf 8523833403)) (node (node (lf 14832345243) (lf 131953878499386) (lf 14832345243) (lf 14832345243)) (lf 17114325151) (lf 1144036915261587614) (lf 3227927)) (node (lf 1384489) (lf 128106595147973) (lf 66527500509225) (lf 3424585))) (node (node (node (lf 1679505) (lf 3506557) (lf 1679505) (lf 1679505)) (lf 132503030849705) (lf 5839151171) (lf 9372026984762365821102)) (node (node (lf 118208171548823) (lf 16643981329) (lf 118208171548823) (lf 118208171548823)) (lf 94905178124558541550665754) (lf 51133398278171) (lf 141304358887615)) (node (node (lf 12819112095) (lf 128657088397396) (lf 12819112095) (lf 12819112095)) (lf 5033730115) (lf 860259) (lf 3227941)) (node (lf 97318121808009) (lf 58829979623499) (lf 1925227) (lf 3490133))) (node (node (node (lf 1695889) (lf 13422362629) (lf 1695889) (lf 1695889)) (lf 11363446580124630417428) (lf 1531274456545656852) (lf 1153054011328954544)) (node (node (lf 119309428007063) (lf 136349643374616) (lf 119309428007063) (lf 119309428007063)) (lf 33539064504349) (lf 1810525) (lf 3227907)) (node (node (lf 270361) (lf 14630748250) (lf 270361) (lf 270361)) (lf 117111747322053) (lf 13208364209366475784230) (lf 3227955)) (node (lf 12550791339) (lf 5436448837) (lf 8389533803) (lf 3490145)))) (node (node (node (node (lf 73733) (lf 3162479) (lf 73733) (lf 73733)) (lf 3288719403) (lf 14027448519) (lf 69826572574799)) (node (node (lf 5570224147) (lf 15435874311) (lf 5570224147) (lf 5570224147)) (lf 3825639465) (lf 119311441748167) (lf 140754200363224)) (node (node (lf 2214830107) (lf 126455917625396) (lf 2214830107) (lf 2214830107)) (lf 8523341883) (lf 121510263619740) (lf 3162383)) (node (lf 56628003282983) (lf 117661570236615) (lf 66527500755017) (lf 3506497))) (node (node (node (lf 109962438246537) (lf 3408249) (lf 109962438246537) (lf 109962438246537)) (lf 16040452263) (lf 101553901283135817486237712) (lf 132507192058063)) (node (node (lf 117110136316053) (lf 14227767313) (lf 117110136316053) (lf 117110136316053)) (lf 16711622809) (lf 119311441666201) (lf 8389615709)) (node (node (lf 12684861589) (lf 116561655005256) (lf 12684861589) (lf 12684861589)) (lf 4228358177) (lf 193520221159456) (lf 3408153)) (node (lf 57727649128485) (lf 128106595147913) (lf 136904835915977) (lf 3162443))) (node (node (node (lf 112161730035856) (lf 3408255) (lf 112161730035856) (lf 112161730035856)) (lf 1080961229026295952) (lf 14430150867) (lf 7584211025)) (node (node (lf 1253401) (lf 17046683665) (lf 1253401) (lf 1253401)) (lf 103916399583387) (lf 12765696388745191309338) (lf 140754603065534)) (node (node (lf 14966579355) (lf 139652204838996) (lf 14966579355) (lf 14966579355)) (lf 97322144410151951708749891) (lf 6644342821) (lf 3408169)) (node (lf 6789194545579406164104) (lf 12175328513094859710530) (lf 61030076801099) (lf 3424599))) (node (node (node (lf 113261375897744) (lf 15435874309) (lf 113261375897744) (lf 113261375897744)) (lf 103916265447573) (lf 119311307415701) (lf 811091)) (node (node (lf 7969822190145161576596) (lf 102265856147496) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4094074925) (lf 6241869853) (lf 3350935)) (node (node (lf 1859749) (lf 136354877866086) (lf 1859749) (lf 1859749)) (lf 14228750533) (lf 131407277777063) (lf 3473717)) (node (lf 1417261) (lf 630853) (lf 8389484621) (lf 3391845)))) (node (node (node (node (lf 73735) (lf 3342703) (lf 73735) (lf 73735)) (lf 4228243499) (lf 16040714443) (lf 61030076833839)) (node (node (lf 29138736029715) (lf 1015815) (lf 29138736029715) (lf 29138736029715)) (lf 66524279119913) (lf 122609976631495) (lf 1153058409375531192)) (node (node (lf 2214830101) (lf 12080611380) (lf 2214830101) (lf 2214830101)) (lf 69823216705567) (lf 140202699612367) (lf 3293455)) (node (lf 15503532199) (lf 1646665) (lf 7584161865) (lf 3490115))) (node (node (node (lf 237573) (lf 3506553) (lf 237573) (lf 237573)) (lf 3288719401) (lf 1080978823360118928) (lf 140203773485287)) (node (node (lf 116560313417877) (lf 14630469649) (lf 116560313417877) (lf 116560313417877)) (lf 136901614182553) (lf 136903762026649) (lf 69827243663423)) (node (node (lf 2214846491) (lf 128656283091016) (lf 2214846491) (lf 2214846491)) (lf 4094042145) (lf 843875) (lf 3522841)) (node (lf 89464347790445215167578120) (lf 128106595131529) (lf 136905372803241) (lf 3178833))) (node (node (node (lf 385031) (lf 3539327) (lf 385031) (lf 385031)) (lf 1378133375302656018) (lf 1744981) (lf 132507192074417)) (node (node (lf 18143619768329) (lf 102264782405656) (lf 18143619768329) (lf 18143619768329)) (lf 103366643761306) (lf 122610245066907) (lf 17249059064)) (node (node (lf 8191210140627843104918) (lf 131955757547606) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 46734412128323) (lf 1603338648525766692) (lf 3522857)) (node (lf 1400875) (lf 129207314784459) (lf 131407411765419) (lf 3359067))) (node (node (node (lf 401425) (lf 1015813) (lf 401425) (lf 401425)) (lf 101167217803412) (lf 990910679573217428) (lf 1859795)) (node (node (lf 1269787) (lf 119858042454056) (lf 1269787) (lf 1269787)) (lf 8389107741) (lf 68725718605901) (lf 3514795)) (node (node (lf 124256223805604) (lf 136355146301546) (lf 124256223805604) (lf 124256223805604)) (lf 56629748359235) (lf 1071984270166999206) (lf 3359035)) (node (lf 4094042157) (lf 14832738507) (lf 925741) (lf 3539301)))) (node (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 8781650092566125297862) (lf 69826438291503)) (node (node (lf 29139004497941) (lf 11274616849) (lf 29139004497941) (lf 29139004497941)) (lf 8120639513) (lf 999917878962176150) (lf 8389615707)) (node (node (lf 6241361941) (lf 117660227125306) (lf 6241361941) (lf 6241361941)) (lf 17114325179) (lf 1144036915530088654) (lf 3227925)) (node (lf 1433767) (lf 12101424440460528091144) (lf 7047028777) (lf 3211591))) (node (node (node (lf 630829) (lf 3375485) (lf 630829) (lf 630829)) (lf 7583703085) (lf 6107603027) (lf 140203773485231)) (node (node (lf 10256524826167014998022) (lf 15704342545) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 33539064487979) (lf 1117012018962530456) (lf 1720444884832075838)) (node (node (lf 4228112411) (lf 139651399532616) (lf 4228112411) (lf 4228112411)) (lf 1441185969645944864) (lf 6913024067) (lf 3277083)) (node (lf 92919941079177) (lf 8560262138234951729288) (lf 1117024664621465768) (lf 3375445))) (node (node (node (lf 647215) (lf 10200743941) (lf 647215) (lf 647215)) (lf 33538661834773) (lf 1531274456545771588) (lf 1153054011731804368)) (node (node (lf 10330428896601853558792) (lf 119856968712216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4094124077) (lf 999920078253867162) (lf 3162371)) (node (node (lf 270367) (lf 126458467762266) (lf 270367) (lf 270367)) (lf 5167980613) (lf 13208364209916567371846) (lf 3178801)) (node (lf 11745468587) (lf 1679437) (lf 130857655943338) (lf 3375457))) (node (node (node (lf 1450129) (lf 10200743943) (lf 1450129) (lf 1450129)) (lf 12416508055) (lf 1761367) (lf 206716307046456)) (node (node (lf 10404224882845128286226) (lf 136350717116456) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916399665309) (lf 6241820701) (lf 3211529)) (node (node (lf 3557105701) (lf 16107143280) (lf 3557105701) (lf 3557105701)) (lf 47834057990211) (lf 1908841) (lf 3178813)) (node (lf 11879686315) (lf 1695823) (lf 1024045) (lf 3457383))))) (node (node (node (node (node (lf 548871) (lf 3195245) (lf 548871) (lf 548871)) (lf 12684992677) (lf 7449731147) (lf 69826572574823)) (node (node (lf 5570207763) (lf 14227767303) (lf 5570207763) (lf 5570207763)) (lf 104465954029718) (lf 1540278906820018198) (lf 141303956185273)) (node (node (lf 102265185861787) (lf 116560312827956) (lf 102265185861787) (lf 102265185861787)) (lf 1564735) (lf 121510733455565) (lf 3260685)) (node (lf 99517413531813) (lf 127007486189767) (lf 66528037642343) (lf 3408193))) (node (node (node (lf 110512261243017) (lf 3539315) (lf 110512261243017) (lf 110512261243017)) (lf 12819226795) (lf 62127843418185) (lf 132507192090831)) (node (node (lf 83418980732527781374738436) (lf 12483436602) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16711622837) (lf 136903762043093) (lf 8255266907)) (node (node (lf 10805813397) (lf 136351925076026) (lf 10805813397) (lf 10805813397)) (lf 1144019321196232862) (lf 6241787937) (lf 3277079)) (node (lf 26940786663461) (lf 110514274869385) (lf 136905372803303) (lf 3457353))) (node (node (node (lf 1417373) (lf 3539325) (lf 1417373) (lf 1417373)) (lf 132503030833321) (lf 5839151123) (lf 9372026984762097385646)) (node (node (lf 14429659287) (lf 16644186232) (lf 14429659287) (lf 14429659287)) (lf 94905178124558541550600218) (lf 12765696388745191374922) (lf 141304358756543)) (node (node (lf 14966595743) (lf 131955623329876) (lf 14966595743) (lf 14966595743)) (lf 5033746499) (lf 7047241765) (lf 3211559)) (node (lf 128105521160357) (lf 58829979639883) (lf 7449960523) (lf 3539285))) (node (node (node (lf 1433759) (lf 14227767301) (lf 1433759) (lf 1433759)) (lf 11363464594523139899412) (lf 117112149942421) (lf 1007715)) (node (node (lf 119309428007061) (lf 10201563160) (lf 119309428007061) (lf 119309428007061)) (lf 68723570860085) (lf 6241869909) (lf 3252619)) (node (node (lf 88521290514576) (lf 139652607492186) (lf 88521290514576) (lf 88521290514576)) (lf 116561924391109) (lf 131407277777123) (lf 3375413)) (node (lf 15772016811) (lf 6241787981) (lf 1024107) (lf 3514795)))) (node (node (node (node (lf 172037) (lf 3211631) (lf 172037) (lf 172037)) (lf 3288719399) (lf 14966989007) (lf 69826572574767)) (node (node (lf 3422773267) (lf 15704342535) (lf 3422773267) (lf 3422773267)) (lf 3825639449) (lf 119311441748119) (lf 140754200363192)) (node (node (lf 1946378261) (lf 128654940913716) (lf 1946378261) (lf 1946378261)) (lf 8523341871) (lf 122610245099727) (lf 3211535)) (node (lf 1324083581899038726) (lf 126457663258823) (lf 66527500754985) (lf 3522881))) (node (node (node (lf 237585) (lf 3424633) (lf 237585) (lf 237585)) (lf 16040583343) (lf 132505178595529) (lf 132507192058031)) (node (node (lf 117110136348821) (lf 14228267092) (lf 117110136348821) (lf 117110136348821)) (lf 101716973658265) (lf 136903762043033) (lf 8389369917)) (node (node (lf 14832345237) (lf 117661166649416) (lf 14832345237) (lf 14832345237)) (lf 4228325409) (lf 23622975520) (lf 3424537)) (node (lf 57727649128457) (lf 119311039013061) (lf 136904835915945) (lf 3195211))) (node (node (node (lf 253969) (lf 3441023) (lf 253969) (lf 253969)) (lf 3959857203) (lf 14698586323) (lf 62129856716849)) (node (node (lf 18143619768341) (lf 17046839422) (lf 18143619768341) (lf 18143619768341)) (lf 105015911211163) (lf 12765696388194831515674) (lf 140754602934462)) (node (node (lf 12819095703) (lf 119861129461846) (lf 12819095703) (lf 12819095703)) (lf 1613893) (lf 860229) (lf 3424553)) (node (lf 8560118005452542083208) (lf 12175328519692063703115) (lf 109412288176132714901618730) (lf 3473751))) (node (node (node (lf 1187857) (lf 15704342533) (lf 1187857) (lf 1187857)) (lf 103915996881045) (lf 121510330671253) (lf 811059)) (node (node (lf 7969822186296669536392) (lf 109962437656616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4094074909) (lf 51133398294605) (lf 3416479)) (node (node (lf 1400999) (lf 15436054630) (lf 1400999) (lf 1400999)) (lf 116561924391109) (lf 128108608413863) (lf 3506485)) (node (lf 3020251173) (lf 761933) (lf 8389484589) (lf 3424613)))) (node (node (node (node (lf 188423) (lf 3441009) (lf 188423) (lf 188423)) (lf 7449468971) (lf 14966972615) (lf 69826438324303)) (node (node (lf 46730922074131) (lf 17046683655) (lf 46730922074131) (lf 46730922074131)) (lf 66524279119897) (lf 122609976631447) (lf 1153058409375531192)) (node (node (lf 4093911069) (lf 139650057355316) (lf 4093911069) (lf 4093911069)) (lf 11732696719070832476190) (lf 140202699612319) (lf 3326223)) (node (lf 11745435815) (lf 44535120453701) (lf 7584161833) (lf 3178821))) (node (node (node (lf 368645) (lf 3539321) (lf 368645) (lf 368645)) (lf 62125695688745) (lf 1080978823225868432) (lf 131407411994831)) (node (node (lf 1237015) (lf 14630920282) (lf 1237015) (lf 1237015)) (lf 1116994424494424216) (lf 136903761928345) (lf 210015244730478)) (node (node (lf 2214846487) (lf 131954818023496) (lf 2214846487) (lf 2214846487)) (lf 11806195463340117327904) (lf 876643) (lf 3162395)) (node (lf 89464347826474012186542088) (lf 8560262142083443769540) (lf 132506789159081) (lf 3211601))) (node (node (node (lf 647175) (lf 57349) (lf 647175) (lf 647175)) (lf 1482805) (lf 51132995624981) (lf 141303419363537)) (node (node (lf 31338296188949) (lf 109961363914776) (lf 31338296188949) (lf 31338296188949)) (lf 104466155389082) (lf 122610245001371) (lf 17249059056)) (node (node (lf 1318945) (lf 136353804124246) (lf 1318945) (lf 1318945)) (lf 5167947843) (lf 1892455) (lf 3162411)) (node (lf 32438747504683) (lf 129207314800843) (lf 129207851638955) (lf 3391835))) (node (node (node (lf 663569) (lf 17046683653) (lf 663569) (lf 663569)) (lf 103366241058964) (lf 972894631594852500) (lf 1851602)) (node (node (lf 50031738724379) (lf 126455112319016) (lf 50031738724379) (lf 50031738724379)) (lf 68723570810909) (lf 68725718605853) (lf 3547567)) (node (node (lf 1351717) (lf 15704490090) (lf 1351717) (lf 1351717)) (lf 47834058006599) (lf 1044962122311188646) (lf 3391803)) (node (lf 401453) (lf 14027432133) (lf 8389533773) (lf 3359079)))) (node (node (node (node (lf 40134926082057) (lf 3391859) (lf 40134926082057) (lf 40134926082057)) (lf 11879702699) (lf 1712209) (lf 110620845065368920025317422)) (node (node (lf 46731190542357) (lf 11275477032) (lf 46731190542357) (lf 46731190542357)) (lf 66524279021593) (lf 972895731106496662) (lf 8389615675)) (node (node (lf 6241624093) (lf 119859250413626) (lf 6241624093) (lf 6241624093)) (lf 140200551866543) (lf 1004422578034032798) (lf 3277077)) (node (lf 15503581351) (lf 12101532526851584983048) (lf 66528037642313) (lf 3342663))) (node (node (node (lf 9887797121271134814212) (lf 3391869) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7583703081) (lf 5704933443) (lf 140203773452495)) (node (node (lf 10256777027746147745798) (lf 15704662122) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 33539064487963) (lf 1117012018962432152) (lf 210015244632126)) (node (node (lf 4228112407) (lf 117661971955796) (lf 4228112407) (lf 4228112407)) (lf 1441185969377509408) (lf 15772475619) (lf 3408159)) (node (lf 128104447402149) (lf 8560262142083443769480) (lf 1080992019110232232) (lf 3391829))) (node (node (node (lf 9961593105864873607174) (lf 11274616837) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 29140480991253) (lf 1531274456545771540) (lf 1153054011731804336)) (node (node (lf 10330428900450345598984) (lf 126454038577176) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 4094124061) (lf 999920078253801626) (lf 3187075)) (node (node (lf 2214830105) (lf 128657491050586) (lf 2214830105) (lf 2214830105)) (lf 5704851525) (lf 13208364209916567371814) (lf 3211569)) (node (lf 12550774955) (lf 5436448843) (lf 129207784521898) (lf 3408225))) (node (node (node (lf 1712273) (lf 11274616839) (lf 1712273) (lf 1712273)) (lf 12819161239) (lf 47834326425623) (lf 25233924152)) (node (node (lf 10404368998033204142098) (lf 11275305000) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916332548268) (lf 8389369933) (lf 3227913)) (node (node (lf 3557138469) (lf 139654083887216) (lf 3557138469) (lf 3557138469)) (lf 56630687883331) (lf 7584161895) (lf 3277117)) (node (lf 11611234469) (lf 5436465227) (lf 13429788193594112835628) (lf 3506535))))) (node (node (node (node (node (lf 548883) (lf 3309933) (lf 548883) (lf 548883)) (lf 846773498580123812) (lf 7449731143) (lf 62129856897103)) (node (node (lf 1812127763) (lf 14362001415) (lf 1812127763) (lf 1812127763)) (lf 12752044182) (lf 188022327394326) (lf 141303956054201)) (node (node (lf 119857371906203) (lf 117659824472116) (lf 119857371906203) (lf 119857371906203)) (lf 4228341807) (lf 121510733455517) (lf 3293453)) (node (lf 98967590600869) (lf 127008023060679) (lf 62129454243913) (lf 3440961))) (node (node (node (lf 92369178460297) (lf 3252619) (lf 92369178460297) (lf 92369178460297)) (lf 16040452267) (lf 7583965261) (lf 132507192090799)) (node (node (lf 83418980840616371454885892) (lf 13422362641) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12416524441) (lf 119311441764505) (lf 8255266875)) (node (node (lf 12684894365) (lf 12483264570) (lf 12684894365) (lf 12684894365)) (lf 4228358201) (lf 23623073872) (lf 3326231)) (node (lf 31338833174565) (lf 114912455614601) (lf 132506789404873) (lf 3490121))) (node (node (node (lf 1679517) (lf 3359103) (lf 1679517) (lf 1679517)) (lf 797232803100295312) (lf 6107586627) (lf 9372022478413690945710)) (node (node (lf 14429708439) (lf 1015825) (lf 14429708439) (lf 14429708439)) (lf 94905178115550791936065562) (lf 12765561280206010400794) (lf 140203773386943)) (node (node (lf 10671579287) (lf 136353669906516) (lf 10671579287) (lf 10671579287)) (lf 6644359235) (lf 811077) (lf 3227943)) (node (lf 128104447385737) (lf 58829979607107) (lf 7181459499) (lf 3359063))) (node (node (node (lf 1695903) (lf 14362001413) (lf 1695903) (lf 1695903)) (lf 11363464596172608667668) (lf 121510599237829) (lf 1007699)) (node (node (lf 6789122479188201341064) (lf 139648178307096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723570860077) (lf 6241869901) (lf 3260675)) (node (node (lf 1368229) (lf 128658296356966) (lf 1368229) (lf 1368229)) (lf 13691846853) (lf 128108608643271) (lf 3391797)) (node (lf 129205167055019) (lf 663629) (lf 876621) (lf 3539297)))) (node (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (lf 4228259887) (lf 13893198023) (lf 69826438324327)) (node (node (lf 5570256915) (lf 16107044871) (lf 5570256915) (lf 5570256915)) (lf 8120639541) (lf 122610110881943) (lf 140754200232120)) (node (node (lf 4093878299) (lf 131953475846196) (lf 4093878299) (lf 4093878299)) (lf 8523341855) (lf 140202699612375) (lf 3244303)) (node (lf 11745435815) (lf 126458200129735) (lf 57731273269289) (lf 3547567))) (node (node (node (lf 368657) (lf 3449251) (lf 368657) (lf 368657)) (lf 8781505959783715651750) (lf 132505178579145) (lf 140203907735759)) (node (node (lf 98966516727957) (lf 14362001425) (lf 98966516727957) (lf 98966516727957)) (lf 136901614280873) (lf 136903762026697) (lf 1711436586065559612)) (node (node (lf 14832607389) (lf 119860189937736) (lf 14832607389) (lf 14832607389)) (lf 4228259873) (lf 193520221159456) (lf 3473689)) (node (lf 89462576903014139050622984) (lf 128107132035269) (lf 128108608430249) (lf 3244363))) (node (node (node (lf 385041) (lf 3473791) (lf 385041) (lf 385041)) (lf 3557187603) (lf 14698602707) (lf 13577312605488242360368)) (node (node (lf 13745439023113) (lf 92369177608216) (lf 13745439023113) (lf 13745439023113)) (lf 104466222637226) (lf 122610379350171) (lf 140203706269886)) (node (node (lf 14966579351) (lf 126458199326806) (lf 14966579351) (lf 14966579351)) (lf 46734143692867) (lf 860197) (lf 3457321)) (node (lf 8560118009301034123400) (lf 120410416455883) (lf 131407411962059) (lf 3490135))) (node (node (node (lf 139273) (lf 16107044869) (lf 139273) (lf 139273)) (lf 103366442524836) (lf 990910679573217476) (lf 679987)) (node (node (lf 7969822190145161576584) (lf 116559507521576) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8389107765) (lf 68725718605909) (lf 3449251)) (node (node (lf 1859751) (lf 139653412798566) (lf 1859751) (lf 1859751)) (lf 1630279) (lf 131407143526567) (lf 3522869)) (node (lf 368683) (lf 14027432139) (lf 1024113) (lf 3457381)))) (node (node (node (node (lf 319495) (lf 3457393) (lf 319495) (lf 319495)) (lf 4228243495) (lf 16040714439) (lf 69826438324271)) (node (node (lf 46731190509587) (lf 10200743953) (lf 46731190509587) (lf 46731190509587)) (lf 3825541145) (lf 122609976533143) (lf 8523849851)) (node (node (lf 6241394717) (lf 109963645616186) (lf 6241394717) (lf 6241394717)) (lf 12819325103) (lf 140202699579599) (lf 3178773)) (node (lf 127005338443943) (lf 57729796874309) (lf 8121032777) (lf 3227973))) (node (node (node (lf 368669) (lf 3187075) (lf 368669) (lf 368669)) (lf 7583703087) (lf 1728595) (lf 131407411994799)) (node (node (lf 47830433718291) (lf 15435874321) (lf 47830433718291) (lf 47830433718291)) (lf 1531963) (lf 1117012018962530504) (lf 1720444884832075838)) (node (node (lf 4228128799) (lf 136352864600136) (lf 4228128799) (lf 4228128799)) (lf 1441185969646010416) (lf 811075) (lf 3195163)) (node (lf 89464347826477860678582280) (lf 7969930299079227113608) (lf 136904835670185) (lf 3260753))) (node (node (node (lf 385055) (lf 139269) (lf 385055) (lf 385055)) (lf 31339638579237) (lf 46734814781461) (lf 141303419314385)) (node (node (lf 10330320810210796666888) (lf 116558433779736) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1548349) (lf 120410684874907) (lf 141304291852528)) (node (node (lf 2214846489) (lf 14362312790) (lf 2214846489) (lf 2214846489)) (lf 5704818755) (lf 61029808365639) (lf 3244331)) (node (lf 58827831894059) (lf 119860593524939) (lf 130857656139978) (lf 3490139))) (node (node (node (lf 1187977) (lf 139271) (lf 1187977) (lf 1187977)) (lf 846777897163456660) (lf 990909030104334484) (lf 2039929)) (node (node (lf 50031738740763) (lf 128654135607336) (lf 50031738740763) (lf 50031738740763)) (lf 95509714816837451367415836) (lf 6241820749) (lf 3383707)) (node (node (lf 29140078370853) (lf 139653681234026) (lf 29140078370853) (lf 29140078370853)) (lf 56630151028807) (lf 1071984270166769830) (lf 3440955)) (node (lf 368677) (lf 14832738501) (lf 8389533741) (lf 3408231)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3424627) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879702695) (lf 5436465225) (lf 110621361578709332567638062)) (node (node (lf 46732801155093) (lf 12080021521) (lf 46732801155093) (lf 46732801155093)) (lf 11511308765289616048152) (lf 999917878962077846) (lf 8523833451)) (node (node (lf 10537361557) (lf 126456320278586) (lf 10537361557) (lf 10537361557)) (lf 140200551866527) (lf 1144036915530088606) (lf 3162391)) (node (lf 1892519) (lf 12101532530700077023240) (lf 66528037642281) (lf 3375433))) (node (node (node (lf 1286289) (lf 3416479) (lf 1286289) (lf 1286289)) (lf 91882494582086001678942224) (lf 5704933395) (lf 140203773452463)) (node (node (lf 10256777031044682629126) (lf 16107044881) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 67624059232283) (lf 1117012018828214424) (lf 1720444884832075838)) (node (node (lf 10551816850933027127318) (lf 119860995244116) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 1441184869865881632) (lf 1892579) (lf 3522847)) (node (lf 128104984289447) (lf 8560262142083443753096) (lf 1117020816129196200) (lf 3424597))) (node (node (node (lf 1302673) (lf 12080021509) (lf 1302673) (lf 1302673)) (lf 11363464596172608782372) (lf 1531270608053633044) (lf 1085498367650955440)) (node (node (lf 10330428900450345582600) (lf 128653061865496) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 8389107771) (lf 990912328639266970) (lf 3195139)) (node (node (lf 2214830105) (lf 131956025983066) (lf 2214830105) (lf 2214830105)) (lf 5704884293) (lf 108202919607636519910162470) (lf 3244337)) (node (lf 15772000427) (lf 5167996997) (lf 1071985919098699946) (lf 3440993))) (node (node (node (lf 1543675923) (lf 12080021511) (lf 1543675923) (lf 1543675923)) (lf 12752191654) (lf 188022327492678) (lf 206716307046456)) (node (node (lf 120407194837147) (lf 139649252048936) (lf 120407194837147) (lf 120407194837147)) (lf 103916332548252) (lf 8389369885) (lf 3178765)) (node (node (lf 10773132750418941878276) (lf 16644014200) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 56630687948871) (lf 8121032807) (lf 3309887)) (node (lf 12684992683) (lf 5436465223) (lf 1957999) (lf 3539303))))))
set_option maxRecDepth 524288 in
private def p2459143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b743bd8033051a217c01aca65006a21d418d8a0c806b1a5c439403381e619a401a8033001e003400580df0e561cb437686ef0ece1e1c131885f14ca0c1419c82d7057e218417b89cd0d2e21d2516ca3513c50ae60b182b9159a21c2507c011001e283a39bc29b153d0ae60b180b50e6e0c1453282b910bd266e4cd876885730c14079828d15820b5c15c8a828e6f2a5c0b18139016a2a1451688750e6e2b8e144801100160a3414b885f10ba27a40cc868d10d615ec2db886313ff2b8c1bc89ff0ff91cde54288590da221cc437828d052e217c42e89e914ca06240cc819506460c6c435806b10c20fec16f87370dee1f1c3fa8ae3145615f455c8865095e218c1bc8561157719ac23f4ab989f22aec5384a4593361efa39bc03310ae000442a87830fb60cec11b805d0e1a1b8439b8ab901f928b605a813902c62a5c5428a4514592b9e3028ae58a66156a571c57b031206642db886b10c60de4570c5330ac128b6144801100160a3414b885f10ba27a40cc868d10d615ec2db85b310c621bc1bc8605145a0e7256fca1d10e52916542828d052e217c42e89e90d72217c439819910d606245224add94e22192522c84d0dde1fe43e588470dee1f6c358803300021b542d98529145613e4274886501fa12bc39b88630dc20de43868a4495b714cc302857d0ab9291623f866b14892a16006800b01be1ca439686f70dde211c3c38a8495b306642b94a6f8022003c00589e9054a0624346857b14e606d45378862956b2ad44304a8581e60ce435c887510e62a1416f831b10c12b5e008800f00161a3c34582a90af616c42d5885d10de21ac11e85330372154c56acaa10e952a5e0b18a97159b0a6c5664ad38a2e2b4631e86c8959f0e1c2b84acd801a002c54f4acb833228ea54bc0330272000442a80bf0e421b8439b80fb02c602d44388a97060a0ae4532885f051a2b02564c529158f1ad4562ca1f0fb52b06007800d0016037c1338ab7954a1caa54bc871006604e40008855017e1c84370873701fa03ec4338163016a2adc54b8ac0958708a40354ac185120044006828d052e217c42e8ab10d1a129425485b310ca218c43784e508c610a455fc7bf0a5e2af637787de952f2adc008800d051a0a5c42f885d14ca2a5c43a86c510e6278416f84e910ca118c55dc7c30d5e1bcc4214a978022003454b886509ca1ae423189b99372211a55bc00d0016037c39686ef0f0e2ada55cc4e90a512ade19c8ab585be21ca559c5a50d152ac6152868e955f2a943c24aad831227a2553c7310de62a9a555c52d1553100435a4a73801e002c2bd85b714e52a9e419867c954b20fc3b34aa3885221ba550c83f0fd52a7e33e8a9d81be2a6e4198a998fca1cc254bc011001612942258a2b093a15ec2db836f0d72218c4ff8850948b215c42a8a450ac52a56544867a952716c43454a918c1e158a547c6ef10592a363ad8a8b906e1cd2544c82d105e1e1a543c5b714552a1616b82df15070b444304a8190721cda503c0330002281a53fca750ec929f633e8a7b94421ae253cc47f080e1ad253bc60b0d6929d637b88470d7129ce0da885c94e300440068a6894df0e7442e8a6d86f206644354a6b90621fec2ae4a698872117a533c45f10c92996152828094c70b7c3574a618de21d3a52fc4f908c5297631486ca94b7295c33e4a598cfe295e3578a559056294e41f883c94a312943484a4f894a1a3a526c1990505291630c8a4493e3004400689f09497112c24e4a49801e002c4f681b4948f290c12f4a458c3601723b7c6f50edd290652087bc94871d9c520c6ed147f20ac33e4a3d8cfe20ac41f876704c528ee150828294731bcc3e14a3788520e843d086ed0fd6154a51ac45f0fde20643e04a338f8628c63f2876c945f20fc3de4a2d8d6e287c3cf4a2b855e1a42514c263144f154c512c9cb0ed5288e35b8a219052287e4248846942f14cc50b4a1d8bde21ba50dc55b143327944144a178022003c2a989d30cfd285628784a0942713a43574a1186ee156a507c5330aa52836430869d10e5282e42386f7141320a433e4747904e1d1a503c0fb0d5203f2502c2c114071bdc3b94a01801e003413149ef870e27ba4f6c9ed0e9d27fe1ce89fd8de61e9a4fdc7cb105e21324fcc379073927de22089f586fe11fa4f9c36f0ab527c621d845e93df112c251849c93db1bc4418867e93d719fc4e8c9d10ecd27a6152828293cf0934172825e93cb21243fa49e386ba154a4f0c44b094a126a4edc41713b5277e0f485de93bb064c2d6857493b708b403549d98da21b224ebc5350b9927560f182d493a71fac4e8c83f10551fee40c87fa939f024422e49cd86360b424e1c6ff1385272e37887ee9393199c4e3c35d08b527164dc87c6938717cc01e49c186361b3a4dfc53d0ce926f636f80089377026422e49b98dee1eea4dbc6f70f8e11fa4dac57b0d15269e004817d134d26ce1e9804a93631c344d7c03d0dc21c024d6c6db001126ae05089a98012269e01e86db106e1bfa4d2c70b106e1eca4d1c3d50a2613624d0c3870931267e004805d0dbe20e4386499d8e1a01724cdc6ef1081266640d88491051265e062849c932b161433d4993870e26460cc8574931f164433d498d830209ca4c5c0ab08e926262c28678930f242c2c2890e930b26144b5857d12f126162bf859112d1) (ReplayFast.packedGroup 6 0x1b9600086690cca0044007800d0dca15ec3f78a2910bd1fbe43880010cca1b943f786850d06199c019885b016a2164008800d15de117c43280ab01da00ac0e089e88fdf15ec008800f0e631f0437887ef0aa504a600088710066216c05a88590252112c39888748dcb0004334866710e200cc42d8011001e0034372873510be098c3b686f30f861a44533c4b314cd1cd643880010cce00cc42d80b50022003434884b3096a12b4432886310ce117c3dd86f70f8e211c39a8875157e1a7c436847f0d7a0dbc1bc85ff10d62a5e29e85708e6b00cc42d8871095a219c368887315ea21ba372cafb10e1000643886e5000200cc42d87350ee22b323d3c18905051dc62bd8011001612cc25a84ad10ca218c4338aa314e11cd6144868c80031b9443880010e6a0a2c42e85b315bd1cd6144803310b60a7c43386910966219443982ef15711c7e50f883a853f00cc42d80bd895a1a42000c85f0dca21c400082890e6a1a0c2bd803310b602d442c800f001629944f48189017a21bc14f885d047a06cc3a586ed0f7a1fac580802b01da02ac56e429f8d0627fa05ec5b315fd000643886e50512217c39a857b006602d4007800b0002215405e8a6513d21c7c0c486dd0ee20a7c0d18aff10de08f40d9874b0ea21bb437987eb0f4e2c04431886f0022002c54b4b018af616ac5374aff8d0600cc42d80b510b216c4578c02b01de03b4092814302c91cd6019885b0d2212b457888668dcb21c4372803310b61cd443382ab0022002c346857b0d1e12d457e886315471ef43e086ed0de21e843f78aa307412bf62598adc943b188c4ec47358066216c2568afb0d1d1b9643886e510be00cc42d8a1d09661cd250ecafb0dca217c348887315fa1b4450e473590ca21cc17784f90e692a8e5718aa295fb003c00688730daa0bbc5718a2504cd1cd6007800d0e692bee01982ab10b52be635c8af793f611fa574c82f0f95297e4e2847e940f21243e349b993721ad2372ca5f0066216c15880b5140e1a3c259886514e21f0437886e4940f297c019885b056202d442c8af10d062ba443a8a6513d20c8c0c489ff140e00ac07780ed024a0592574ca5f15e202d455f86b10d72211c37b87e915d12bc6019885b05622bc443a86d110e621bc3488af5896612d4432886314e213e4579c4290f7a1bb43ee852695e300cc42d82b1016a2afc34884b310ca29c44dc86b895df2ab45034a7384e208141394a5f90ce00cc42d82b1095a1a3c52f88750da22b7a52fc8670066216c15884ad0d1e1a4405a89e90312297a503c57b0b56281c5394a5f8d6215ec007800b14be21740da874b0dda1fac574c6d515c715ec2d28a6f941e21aa094c2b1095a02ac22589e101d611cc28c812902c9281e503886a94bf1ac4506c5b30da91dee29c85850ee70de42ad474f889a19d2398c69f10da1c562a08674806700cc438829b001a002c33e88330de61cc450646eb8022003452f403580ba1bac38a4033816a00d401946e58e9e1e9453740358cd2003c006800b006a217c146826315d21d9a019c6e5006602d43bd877315c52bb618286b895af0b94161477395da2b5c53289e903120a5c42e819910d621cc1828af110c20b7c55c8865095e218c1bc8aef0dee1dcc3fa884705861ae433688750ac21b442c3886e95df0044005879f15dd2bc6182801100160c6c43a86b9108e1bdc3cf87bb14e22194257886306f22bbe2c0839c95af2b5c576c28d10bd2b5e144869113d227fc14b885c93ff15ec008800b150e16b443189ff10d52ad63fa88490f3d1dee05a86e50ef6058c55a4ac195ae099a55ac00d0016037c39786f10e9e1e945378ac08ef71dec34381630016003406f872d0dde1e1c39486f7108e0a0418283390d7221d418d8ab48ef7058c3bd4aeb8e9206d23bdc00b001a037c39786f10e9e1cb437787870ef62b0642f8ac115af0bbc439477b801e002c53289e9054a0c140c48691067215ec16b81b504de06f442e46e5816a219c372877b15ad2ba6376872b14192b5e33486670022003c006800b02c6037c39586ed0ece1ef43f5826308be217c432844b094a278424e84150cea14fc435838d141e2a1c2c1885c8dcb02d43bd86e4959b0a243474abf860a2992541cabf08c5215e3de883f0fb91dee146829710be21740c889e88dcb219c42b80b510ce1b943bd800d00162a0c378872f14192a0e345857b089612741b7801100161e941ce8ad710c5215e252877b90ca0044006800b15991b9643380b50022003400586e510ea21cc0b180df0e561cb437686ef0f7a1f7c3bd89e114be21923bdc50f0a5213a443446e5950604f418280b510ae000442a830d017e29941408723050e217c15486e503122174387877b00ba1bdc4238ad5033e21aa56ac6190d692a0e4338011001a002c54184a510ca2b360b180df0e561bb43de846309f221ca54fc4290a592a0e008800d00162a0c43a86d110e621bc0b180df0e5a1cbc37786f10f0e1e9419e8339047a0bbc42e885f14562a1c2bd8863152f10a41d04a85854a1a42541c00d00161ae442386f70e5228360b180de940f2b5450747538dea1d4a3a6c82f0e991dee007800d00161d243b281af0652099a39bc15104520c9239ac267057f266c35742b9908e1bdc3f48552806702d4006800b0272058c15c80330e6e21c2019ca070e6a)) (q (ReplayFast.packedGroup 6 0x1a745804beb919222c45c78899008200fc5f5882910561bdc37687c7107a2fb445083031602273434e88a497db02ac1408271016a0b5c24186670d5d2fae03e807b1686197a5f4cbe111922ede5db8be78c462c2a5f2c31b0d952f8e50387da96df2dbc5db4be18dde018c02f852297bf181435a4847815603c2377cb970dde23145df8846977b1c7c3574847908e1bbc33e88c4908f2f6c4608bbd11921bbc466869700fa01ec41486f7108e1ad42ff8bdd8da619825edc5ef11912f66302858517af1e9435a46ef977a23344648b9709c612945e6889917ae1a4434786d50d2e16cc2d8889d1152007414b81630a521f6c3ee87df0dee1bb43778847107a1cb435c86af01ba0c1417780b514ca22825ebcbbd119a232434b84e300c6017c020803f054a0c0c45082ef0d5e20ec37b88470d720c1418588a50a42133c1684bd58bde23025e9c5290d5e2f4652987dc979f1b543454bcd80f201dc0628bcb855603ba5e4c53f0ce92f1e3008bc58a72156a5e1c64b0a4d2f0618286ca977302445dc4bbf80f201dc144829b1132031425380ee977b00fc021850f0a11292e0628a4a97770cac2944bb9869a11d25dbc07d00f619825dac17b0aa52ece2568a669763211c37b8829168d2ebe03e807b0cbd2eb62ff86b496d71a7c5b54bab8b3a2dc455e8678975301f403b8ba7870e16ac25483bc974b12a43484ba3813e098a5d0c84d173f20bc3fc4a41948211725cec53d0bad2e6e062889897330a6c33e4b97808600fc2854b958f9220fc40e46e58dca1ef24e2c43906f20d7423f89c508b51b7603e807700c6010c1c8836b07711b6e00486db0dba2e4e37f85e900792e4603c807705120a6c0778898971f0a6c0b1867d0a522af655e882c971b0b5c3574a5f94be2d925c5c23d036d2e263e386f70fb614a25c3c09f16ca2e163de86ed17071f745984b81940e20a25bfc5a30cfd2df602f803f020d2dee02f80c896f30a8c0784b7781d209e40784b75816a29925b9c43908b52dc6214852696df17fc2ad4b6d80f601dc1548af496d7180c35a4b6985520a0a3f5c5970fd6278a5b3c2af0d192d9621c845c96c705642964b6180f601dc1448af4933319c44cc867e96bf067c2bc4b5d833e15d25adc4e30a512d661ec84e096af0c2c35c4b5586162d4e0b1833896a30a6c33f478d86721bd637a878c969f0de45a6c60f0ab52d2e0b180d896930a941374b478afe19e25a2c3790ac12ca62bd859116512d0e2bd86789683183c2ae4b3f851219f259ec5990cf12cee2ae88b896730d441b8839c966f110c4d64b3582be14a2599c4e3069a11da598c1630a512cbe27d8b2d887a10fc4d44b2b812209ca594cb0f11812c9e00487450dbf20e436f49bd82c60cfa370c6e106ae26f2592c161136326c402e4b238c1e1a7c35a45cd8b9a0f841e44b21917a17944644b1f8fea2c7637b88290cf12c6e04d826094d3027c5344b198312157258bc28f049a0b6412f4b158dfe00f2589c07d00f6198a588c65f1181296e177828f14b52c3e03e807b161b18a432f4b0b8bca22f2584c09f08b926b636e89ac960f19844604b0586f211fa581c83314721172580c2ef0d5d2bfe04f82609023017430e87130fb2204235dc30b0d751eae41b87aa85ff0fc41b542fd85fe011417e4afd82ce09ec1394afb889a136a57ac199039d2bc6316819d0ae50d961fb836495df0fdc1b54adf8b3624ea56ec291003a037a566c959094a252a560caa31262166c47a4aa38b02160c4764a6d870a15c2525c4a714952926314865a946f169c2b94a29831206d24ffc6a10d7127e6147867c8fd7274c33c46f1860a0a02372c6ed0fba14a2094c82b0cf1000600081290de2000409487eb0dc9218e0c882828fd702d40c88a3a8f4b21343b3ca8f0cf11cd640c87a48de30a6442e46e5851e217a094c0010252217c007800d0cfa20ac376876715810e960cf828283670fdc1b34129836604a4000803310b60e9433e882b10621bb437887bd0f4a29c443284b110c61b9439a886a8ee318a42b94735800202d41418189033221742d18a488de7179443646e58022002c2c589f8874b00cc42d8867094e2194000867d10561bb43de86eb10e50a7e517882a83771f0c33d86f3106506ce09480010066216c05a8281060a06cc433867d105620b437686ef0f7a1e1c5388865015603ac138815505ae0ce20d9c0b505060a0411480010366219452088590022003422f89f1086e21a424e849b0a22105403541b38066216c05a80ab036603b40dd8272836700cc42d80b510b202ac22580ed08ea12741d2802a825300cc151885a800300cc42d88710dca0a24000868d0ee21a3a000c87100021b943328011001e002c094885f051621740d9857b0b6e16cc4318a3710dd06ce05a887100021b94144812910be0a2c42e86670066216c14f88670d2212d457e88630f761bdc3e3847f14da0a0a094c8710dca0a24019885b016a216439a8683036604a44338a6513d227fc5784129816a21c400086e505121cd434181b310c615ec3338011001a002c09488651546117a0d9c57b001e002c54385b11602217443787eb047a1bb43a589e9031206ca372c00110e200cc42d86e514521dc455cc2ab0d1d299e158868e945319a43338011001e00343f7885f04c61db4379868b0f86299a3f7c2b10d19) (q (ReplayFast.packedGroup 6 0x2db62d68b6c886b01f421a443180fa10c2219c07d0865091e03d8246849701ec125424980f609220b2c07902c9328e1f883d89943058c1468338993f04bc2858c9d80920c0a64dc3d50bb932661ea85d68ecf165c3b34c9787aa14f431a85d6905b20bc4168b46992b0f5420d4c93958a14b2505c02501e120065058c468ed320bc3b4470d907e2002380c6971912185402e870d10721c042f685eb007932460a582d0991f110449e4c8d82361aba385c70b00b92f161bc8bc4991710742964c8989fe321e17a86ae990b046c1304707807a1f643834c83888211fa640c4e9127d31fe52987c88dbf1b7c0044797807a0d8438188270f2d2a5e1c38a9698fb079c1674c7b8122098263cc5b70d191a4e2db84b50d2531de20e836f077931d60b682ce83fb07f41674c738f8e19e2638c5e5128531be2db84a90d2531b621589a5934a0172635c1e9059d31a628786ce98cf113c33a4c65869a0dbc20e83b698c716dc5d24c618b6e1a4262fc94518bb17bc4a44be1888224fa3e3c82910921f1c416882f109a2f8435a4c5b8a7a176262cc5ef1289315e0cc827e98ab067c1434c538b160de433c8b81090d30ee42087df09fe30ec3574b5d8a7e2d72628c38b0816105c32f4a478cd2291a627c52d07fe11fa39bc2ab018a313c07783ab0e6e1a3a627c12502ca050c1404737893e0a0414186c50e6d31360a88324989715fc33d8a190ac13116139826f025602c261cc2df124130be2d98b66903b20743384bff8c620c743654be78876271a549c4a915252f560bd835d0e612e5e110865c972b08843304b6f889612942394b29864614643664b1d87b2137255fc5330a6a259a385c8370e1520f64b084af125d202e3388b9508fd1bbe46486ef17a91bfe36c86c88ddf202c45c86ff119a23242e888c50dde138c31486c90cf220ac41f883d185d202e45c86ff119a174459488c48dff232434b85d1118a22e4036885909c62afc33c882b105a20fc417883d0fbe213435785270a52311c35c811503f217bc2f285f91552086c01e861d0dfe20dc4054abf919223142bd8591183623024dbcb470ff326dc41447e3963a1f1a3e5c24d04bd1cc6398845a8cc703345b245d197b623045cb85d1187222e42718be7096612bc44c88a906f2198c2bd86830a662cc43ef882f0ff22dba331c3791192198c466869702c614a43ef87dd0fc620bc41f87e50f9620f4428848716021ae405a8abf1141198e03e807b0da2198a5f3cbdb11822ffc5cb8c390ba21bbc5f34c418da21a2a5f3c8c908f6310445c8533189222a41bc8c4517ce156a624c5b118452f9e3fc882f109a311c4668be713b1311e34b86b4988322e42bd85811881311645c85ff13b2233430788bd1887113438a4c41984622a25f7c07d00ee0dbc1bc8bee987f0c141424c3d83d2177261ccb210a7a2ffc01f80430e9e142a3dfc82f0f7d1fb641787ec8e5b20bc3964bbf9872213a5dac82f0f7e1da4130866f08b9174646488b10ba223145ff844f0dde00fc02184e30a16129424c8bcd177e233461e80af08ea19d41b3853f0a820e8c45e86910d322ed261ecbff1162113c37785d1118a017c01f806300862ac42b78675020a15045ac4bbf91921a5c35884a5179a113c0318c37176a1a3c34886d50b620e325dac8b9007e0a9415488a1015e2274580847510820d3441787ed161b14cc2c18bb48f4720bc3d145d1916200fc02185d1177e142a2e8cb0d0ba219dc3694b0b8ca2175a2e8cb0d119a232434b8bdb11822ffc227807d00f6018403184e30cfa20ac416883f105e20f442686af16160b5c33086470bfe1adc1828a63114a17441674b0b80fa01ec3308621161530ee08a852898731fec2ad4c37889e2f22586c8c917b623045f386ef11922c3433c882b107e20f427186c9185f298c6174b0d97b6230403e807b0af615fc58688b8986b1a7c35b45d58baa0b52619c6330d9130c61ae8462985f15bc4524c2d82f6098a615c6a117ad30a61bc8c2788fe156c612c7fb0f99308e03e807700c630861c883bc9443288435a4c0f981e1ae260fcba10d69307644c8beb1141306e03e807b0bca197c31088bc9833298c60bca550cf53056182827e982718144604c1188822c12607ca210cf520661e085d6902f206440b4c0d86f210a41cc4c0b8cf2302614f845a980f1104518c37916e22f8c23f47c38f8628c41304c058c0a0de457b86b4980719e43dec82b107e1ef44e3470f8e1e017250dca1b0cf1300652a867897ff00fc021850897fb0174388880f0e4a02ea5fdc42917f3058c2974bf7971e23125facac50a512fce0b18529157a1a025b0c29d16c222725f8c7e50fc515be18d856e97df0edc45445d18ba219d22b7c56f008600fc284850b089a1fd259fc6230d9d1fd616781710ce91bde1eb85d68adf010401f856f06051bb65ea88c88adf00fc021850b0a12113446482d70dde138c36786750bfe15bc46286d90c52188c45e86990d5e20ec41e86f70dda1fd44158b3f117214c413f81890afe15722b7c06300c21b44152827f0ade15043204beb80f201dc15884b3108d2fa621b867497c3199c24146ef91921bbc5ea4a638d3a298a377cbe117d21b4446284e30dde2e3c44c805f00c614742678b970d821b145f588c9008200fc14482a30cfa2284181882b139a1bb4452883d17db) (ReplayFast.packedGroup 6 0xb946a74dcb9b6a1ed438d875900ae016409c8133014a07642f1852d01ba00742154d49851635226a7cc89108220ec3b48a031a9d28161268a049a9313046a44dc990862fc42944d1789fa345a6e3c48708fe022c05d4dc580fe11142414dc38c1e25aa6e0c41f0a59171e2e381d89b7f0034005803301b536f6554852a9b7711342394db985c226a26dbc445010e120a6dac24d05c2098437480810e7603f26d6cd8d1b5a23fc6d8c28b1b6136ce09b85289b6313e46d7cbed1b5336a44204dad9b1a0adc41b8dab861636926d4c7691035281617081ef140a1d926d3c29313d5369627c8da397da368653a883a937710fc4dd4d9f880e11fa6cecaf715a9366e2f788e086a735a43858353133936366c689129b33243c302890a9b2f29ec33c4d9582c6234204bc70b133a34fc6c48a4108b60d7c1ab8b15012e1b7a6c9c35d073936462d38ace9b1f1c2c4ce8d3f1b1e36245204d8f813a02541a9cb1506a61b7a6c6cd451305362e69f8b091b1310f421f86de9b0f1db454c8a390ed61cd44e5809f003a0d746b98add1b0b14941d04d838e16267438786e3162a34fc1a94d458d4635126c0c44f095a348a6bfc2d91ab935f621c89588f871f0c5b24d7b86ba117a6bcc06f00e606e26bbc2c31aeb03cc26d4d7386ba166c22d866b13c535c61088219036135b633e882b145e35b26b7c70b133a2c5469f835f08c535b6385870f133a2c5469f83530dc610fc04c8a4086a710f41a9845a9ad72a3c3bb4d699552149a5e6c899179a22c26b3c4a919c935960c48a169ac712d46724d6189520efa6afc28d119d357604f8ca1155e09826adc54103be17626acc4390905355e16c8d5582b60ce268ec4fb1a39354e12682e31aa302841304d4f84c204341614d4d810203f26a5c01d0741352608586b899ef185c67b49eb82f616644f587ca9a8f0aac472410b90a61bd44258775109a1da4126830b05b2042a6a2ca7f11f9350e2088ca29a8318842b84d3f89f613dc4d742e1849a0b8222bc2630cd6115c2a94d3d87fa0f2a69dc7690fc934e621e843f135934de27b8d169a6b2dc44704d33895a2ae2698c4490dc5303e1858299181d20262fe803d101134be18986b89a5b12943454d2b916e222c4d84d2982c60372693caa1154a154c5dc82629a4b112c2538d23818a126a690c4470fa5347e0c5899e9a3b05842944d1b944219ea68cc4e71a2f108c2934d15847a0cda689c0c505010b861708d1182ee097a687c23d0fb1343611e864e9a1725c421489329a132fc42934ac78c0a2b1c5b84d0793f61ad2682c09f09ca1172681c6b91942340637a88528e7308f41458336821709841618ca10672042c040813301fa029438d873899ff1c9405d4cfd8a72183c3e98cfb90961ad267cc417071508d611a864e99ef26742f389ae99eb0c4c18889b099e71f944e889f899e303342944cef8b4a1a32676c4b3157133ae07c89a899d310a41cf4ce7895e33962d5868a99c701d4038852c99c31aa44b148b5916a01aa66fc4b51571337612687d299b717844bd4ccb999603ea66cc2ab0d19335e35186a912c9335629b85330032116c5b2835d01323342669c24d0ce21dbc3f24cd1870200243ce4ccf89ee33361af845a94ff0c2c53f87e499972a044ce4cc9933a1c640514cc78882120a662c529155613dc4d84cc385320a3c47447e585b21f92660c6a30d42247265fc4e912c132f62068415077932ee213842113610eb61d683b10cbd32e62748964996f166447f4cb5844e08ac0b94cb3833a15e2658c5e512e532be0f485d8995b10442eb4cab8b4e15c2654c69d0d322482653c59917e52d062f188e095cf1a6c34c895c942f14e45a048498296041241fc5e512ed20e62f785e512e1147e03285228a37147c033851a906f1a7434b8928905f053c06448278cea05ac137402b80ee00aa412cb3111a5208e23a812d08dd208634d869d1239207e0fd85d881d702ac075481d8556234240dc17b13cd203e25788058b561a423f2c24d051605ec12f47d982c60a5c19f47d78afa2b9a3c0c57f142d00860378020803f01bc00f402380de008a010c0130041007e009801e8047004c011403d8f0200f2004c78100111c9e3c0872680bb1f6402e4705901e1c12374c80f0dd11b9e40786e68f6f203c3db4253904e094a371c8270dc51d0e41387428e47209c391471b904e1c6a37ec8270df91f5641c88048f5b20e43d6471990721c623aac8370ea91cfe417873e8fa720fc40e434b907e0d2a3e7c83f0fa91dd641f87748e7b212439e478f90921f4a09fc78f027d1de63c787788e671e3c39947118fca1c423c9c7e50fad1e463f287ce8ce320943384763904619c239fc81f0ce11cf640d86708e272084338434b8f220d2a388c7930695094e3b18252827f1cfc09f47098e7a04fa02ec71300b91c16388805c807b1c2401e47038e0600f2374c7050079002637480088dcf1b9c00446e38dc600224efc54113bd312e2998c4a989312bc62446bb8d461aea3bdc6010ef52a4629c8a908d270acc3494af18a7e2bc211fc073047d029600680a4814f0034053417f801e05fa05fc015017d02ee00a80ba831b005c0c6438180320e021b0c01106c1277629f89dc8043002c010401f8016007a215c0750855008e0058022814700340514ca58d2e1ada5e6c4ad1799)))) (q (q (ReplayFast.packedGroup 6 0xba42fa8b1485d313fc17486ae9c4b27ac6c68e238bde243a710c7df1876345c58a466395d21efc3318d589c3f213442887bf15d22fc45b28cf11ab1387614b8e1b82c60cf270cc67d1c2f20a450f8dae9c2b0fc41b34e1193d6244447485991c21384e2f989ae9c2327ac48a86a3181e23a2706c4db19ca11da4f5c10b11fe383414589ea9be317bc4be4dbb97a214aa4f5c8ff13d6260417282b7106e232c43a824d02f6206c3b587650eda1dbc55289cb14062a645f888450f0a2fb4644883f1be22a2c3aa8e111b76239a708ccb909f2252c22684e3096611bc1a68d5f137e25ba6ddc4f9129621d427e88cb0bf626bc44a81630b961f641838309133a36ec2578dc1127536ee65c84f9129611342fd84e909c60adc41b8dbb08de02441a680df01b206b42e485530b8e0b1a707cdc917d936ee2718dbb197127ae14989ea9c1b042c4c14e0b8dfa1c0a704c3070612267a703c163014937ce6f983989c0b10ec22d4e0386e237ea6d5c161023614a26d2c09108ed35162f089769a77112c251846e9637129c239464b8c9614b21a9cbed1a762102085c6a31a8a36940858dab11dd042e6d28d4516361a8c06b82b706160d4c2f788f905fa1ae4479844d08a6227417286a3049a2134425810b0ed2294c3ba8289051a2fb416182c1119e138c07981d3096611cc2378691012202a432c826502ea081c02583f109bd36d62f788f89b4b3514351830b1b4a1a8c6da4e0193362fb26ffc5b10d2137f64cd82609b6b0d4c6da4bbf8c320ddc5df8ad49bf7110c23f4df989d237de5f68bd10a4d37d62748bec997701d465d4df3940e1e7a6f8cbed191213f42fd8b149bdf17bc4474235851a08d26f6c0ed01de04940b24deb855602f26f4c0b51ab1379e21c847e9bcb16ac5674a7594ea1e0a402c4b510092f2e06284ad1795378e25a85ab1bc30aac34849a19a761e1c6e542e789522682170c29105ce0b844d7473986160b6439c4ddf9b9a36ba6eec53d0d0a376e0cf85729bb31a8c35c4dd79092137a6dacdb50d71368e6d184d89ba3166433d4b1b9b5e2c6c6e84dd58b920b0a58dcb1b109936b62148dac9ba70dbc5254dd191f629fe3518a7e9b6313ac6d84dcd90a61bd46e5c30b1b730b646504db58d460a2c0854db181ea13226d7c6a316ad36b62d08d4a9b5300741ce4cf78c2a33da6d1c14b09bd35fe29683e50a513536009801702f606d2674c19b04fd339608f80ae990b101c1cc4c818eea1e125a9c019002633a444142e3849a0b8c6424b1b951e0e6e661867c86930b6416142e7849a0b8c58d4235849a35fa06bc3491b1a0adc41b8915073623a46728c81109a212c42788530e5a1e8c5748b9f102e2d4c27e84ff01ad04fe17381ef0581035e37a8905113e21fc42f8ced11a23534346868f0af612942578907120600746a785fb135e1c0c38d8d53046a267405c8159027e035c6db80a6846b15ec6d1890f0852183411a4da38af6169448583790c362b926a9c313062226726a7c41f06ea0e7a6a6c2891a930c2c2e54ce5869232044268a8f12222cf44744c818692363415b883716ae24525a9ca5314c52c361f7843087370c2c6d0839a8b970b7c5a94525914201aa1cdc4f914c50d266c6839b069223fc6d8894b0a4a23fc65c8dae86930e6c15b8d8d106e172c1458348940b13e464043498736363415b88370692172e479830b06a50d261cd82b71b1a20dc18583530692114c502454d889611d21a4c34906a6369449f435389d2368a1a4c349127e13a46d74349849a0b9427c8bed108220ec42187690f1e287c5f88a011aa60b84130809906a610ec35a84c50e7e10142e583490a9a21de1e587b1007a21dc004454d87ba149a1a9c09909f22fb44218bf11076287c42087bf06220c4c44488b306a50e6e6d68d4911fe252c1cd852585260a442a68980873736b46a4894b089a23fc4658875098209346c682e5056e20dc1cd8d4f13d6260440d876b0eca1db43b789cb0e6a280c54c884505860b045f681ef09fa1ba439d85c919da239c29284af1276007406e80db02b235322e4c139010e03f22a6cced11cd0e6e6d68d4911fe36346d4894b11fe11344f5898109820b9415b883717da322427e85c90ed61db44e58735153217ec4a588cb112a21d44d78ced11ce149456684af127600744da8307133a107c1ba839b0a9a0e7a4dac13d026e03721cdc41f06ea0e6a292c4e308e611bc5868091069a24ec00e8add0a4a26d41d04b0d88de0d346728b0d12dd357e29985830aa5172627188cb112a21d412682e104c21c1c048875916de11cc23b8959096612bc1a688e71276024c6dc844306e217246af82c70eee2ba423f4d5f827636d22e4c21303b2171c2e487110ec527ae17289ea956f2adc06f4a43948609826a4cdad098209346c682e5056e20dc1858d4911de226c42e8dcb05121ae4426884b0ed22a3c529877517da322416182c109fa07bc381871b1b9a23ec6af8dcf89661a3a6e6c2950cf2373c0528dcc9b9f02046e6c54f04c9372e42e889b049a0b946a786b9109a212c3b48a530eea1f2c1308bed05860b040f6808109fa1c1c37487590e7603f42f2805703b1352615b88371a9128166d08d4f049a0b945f684fd140a1ae4426884b10a21cb43b4877517e2280413082c30582020467189af0e061c1c6e54d4f849a) (q (ReplayFast.packedGroup 6 0x311c2f78c3b0bf22b5435c861b007a26bc3dc899d027a04dc6298f03885614b277fc043115a10e423f836b17dd36ce5a38829140e287c2bf887900da018402f885900c610dc2268f27090622d405c80b713fe30ac10d8e6696f71a5c43c806d10b22d1c4148833151e287c5f88c3b188e2b5435c85fb0bf2186c6d989b096f32de444c8b7b1dfe3c0c2394eff90f201b4030805f10b2018c21b844d116a27fc663847f061e0c3477f4b7b88f6018402f806311721bbc239844d16f622d44ff8f4d860a31525bcc07900ee2de27a5c8a11e9302ac2394f478aa619b41314f458b663d0e154868c9e8309bc17cc2f905f6012a740c9e5140e2aec23f84870c3219ac22184451d012aee4f28a0715753cfe12789a89a63112c252846e888f111c6984f3d8f9e1a842628e3f0d72101409d80810436267a665c4cd098a04ec0888cca9e771fb43b48e5f0aa53ce60cb85729e6f345c2938529083e04544d84ef38b4e18846ed49a7954a294c517828f16020bbc4dd8669148e3bcc6a889a69e6b152472f4e75889a39d457d4f338142347442b8b64884f109c27b85269e6313ec2944f2f84fe0a0c796c14d019139a61df8e6907753cae09580ae86cb0ec41b24f29847626c26fdc3411bf53c9e21b847e9b1721e403688590047027c0b182eb01be362c37d80229e4b1a8435a4f23896202ba790c4b101d13a5614d8e949e3f04840824f1d8a7a15e278dc30f0d79269e1af8357134d3c662998f131e2e347c4ce81b103ea26ba78bc18b1ae2157278ac0b909053c4e0bc89a89d5310e422f817b06ae098c133824f1d521b8c0fc8702853f0a7c22f4a35813e28d2700ce0113cd3c4629e86371d413c3e31986ca9e1b051c0644e2d8b522b6251ac59b06ba28d471642eb85d605f41334f0b81723562784c23902f206c2783c58306f20d746d44f058d2e2882781c4e3171d3c0606382869dff02dc7334efd85ea026c1334e2d82f638b433689e2986b183c61a435186a214dc2a94efb883a0ee277cc231066d3bde31883170d9d1e9e05a87a69deb06240e64ef38cce1aac6054ef189f23aec3378b088de302d43784eef861e26c2776c4f916e539462d68e509dd710e42424ee989b210642eb4ee78c72144c3674137826e1ae2772c22104913b8e36786510d993b8652987849dbf1a643574edd842e083419b4edb854209fa1a7c34f13513b662778ed78d361aba76ac43b09de1172769c23d1da310a43274d1185d634420f8c2eb04be07c419b4ecf8c461b622a6c4a70a993b3627c8e9a9d97079c16a4e0b9c16007a764c78514a62c02763c1e7063a0b52762c177135135461768d509d8719f4760ca8906713afe1ba847e9d7b16b43484ebb85de027c27c82610eda1da451c884108ba199c5804d87813e361a716c17b0b3638b275cc6150e153ade5c084849d6b113423b4eb38d421ae4264830501e60b423bec6e90ef90f261a183c89d632e341684e5588763952713c69d1c4d395604f8e549d5f1cf44144d578612355a697c6a31a5d3ab619e8115066d3aae7548339022e044c5b24ea9823a04645b24ea78956126a752c17d05d6097a751c1f713613a860f385d89d3f18846c84e9d945e1f4c2a3845a9d371a5c5804e999052281c6ac4e9782aa039a74ac16306721e1c5478b988e8334e43a0817e9d2714dc4d64d8782f6361c1314e2d86ba278c131866b1c593a462568e8f85661a3a746c23d03613a2e27c8bec9d1317ec29b89a8978f0de45e34e8781e203b40a08164946310e45184e858b560e2a741c84317e22cc2740c5610172347a73fc6311cfb0c843654e7b814239e61af8357135139de39e883a9ceb104426f4e73856239c605582709cdf1214736cc250ac12ad655a839e9cd716c41df4e6988160e42733c37d06fe267a732c43b1a09398e16881ff05a9398611e859f0c9d397e336825e9cbb0a944f4827f0632032272dc31b059d39660c48c149a8314f46a04e57854a09fa72ac2e509de28ce1308a3308b9394e28b863d0d9d39460cc82a90399393e049824f04c13936177828d0ed21fb4133825f0136024c33685530bf217ec1a889a89c9718842b94e4988861b7a723c49d1c8b10541c64e43869a11ba512ca251abd390603a806f0742229a71fc43b099138f64e8826083db07b40ec459d8b3a19e271dc0990dc538e606e87330fa11de63bc884481f303e407a80a49c6f117c71aca390ec52bfe1468afe9c67103c1c54e31973e2ba47144e2f85222e8a716ca3308bd38ae4e587129c4b01d4039864e9c2305ec6bc46f7889e1bda6c6c019002a12124f5c70b13671be401041a7807a1ee20d2c2d91a29035e06b89eb122a36347088e2506160b7c35188e90d72213442588530fda2e7c52986f514c6138c27c84e9120a242422681a7120606a446884b308de0d344d9859b103a37740d2890a9c530de455dcabb0ab526ce46884e3089a12cc23980a9114217fc40e8ddd1216183c48685410bb2175c0ef89b29bbb169434841a9852e35220d3c84b14a6298c274890909f2241422684fd09c61a8c16f82e910a61bd44268b9f0fda0c2c44f885f095e11bc2f285fb069a24344d781a91bba242c2c181a58a66357c2ae81a5034e0cda6eec6211bb906a6185889f10fe17fc6ee890b0c32186c6af899d02b60ce40d4833a9bbb37744074e278bee) (ReplayFast.packedGroup 6 0x3474213847f06de15c42bc85af0312227414c823d1e1206dc4d786fb00412cee460847b0ada21e40368393085212f429680cb02b61c3c3918dc706de15c42bc81990b8112de46280cf08f60edc2ff8baf0b4e12dc1db85ff132619e44148a1f0ada308c5ab88a516423d5433a49938ada15ec2cc8c8c876f15b41db857b132623142cc857f0b22227445c88c115b21884590499398360edc2bd8b3a916b15ec45a88c513262cee45c8583113a0aa47af4993916a23145b68ba9113a166c45448b58af615b42cc857f0b2e227445c899311510ede1db8305116a231433c88310ff620a450f8b3a96fb14cc2ae4b3b9c2631cc35a80b50cca0a1c0c48c55167522d61db830b114a0c142b6887900da018402f885900c62df44568675116a213442887bf0ed22ba45f88ef11ab202d453282810a4a0a2415582a9113222745c3809f09ee3aa245ac56d116a19d2709c8b11ed61ad245ac56d00c2017c03186b50d421a7c45a8e1311793bc64588bcd02c63dc26c5c28d1de12df67ab856d0cea017c2268b7d05aa05b413f828705560322611c56d00c2017c03186a10cea307622688b4876f3d9c45c85331ed223147b688b10d7a213442888530fda1efc396874d0ed22ba45cf8bf10dea38a42ad855d06de0dfc1be8189115222c445c853300fa01dc6c588ad189212bc4608c23076e16dc1a6889d0aa608f40bd8e1d1839362e454887900da018402f885900c6114c21c8d59016a347477f89e9096a149444c8b87051a3c5405b84f71e32362a7b6cf69118a11ec5e681631eda21445f88f739ea63dc6030805f00c6113c22588b5115a3dbe27285289ed715b4030805f00c63daa7b6c56d00c2017c03186b71ed71a8463388b49ecf3d9c44e8b6d118a3da633c8829143e1af27b3c6bd109a2a3c59e88c5183723242f788c10b4a306a7b2c84d1ec72ba46ac4f618b66197a7afc07b00ee07440b381ce9ebb017c01f81e902093d6e08b83389eb322b47abc44b1ea53d560318043089a0f5c4ef4f538ada19d27a8c6b9027a120a7a7c43918153d2e1798f298a061aba1acc50106b2116a793c57f0cf508de11b8f289e430c6c1404f079032131274ccf071c870de4740879e94f3281c50f8a789c2707a416a84d70bb936ce5228ed499a308f419f4c8d95b22272614ce1313392e6e0bd852497232e4414d8b9a96f30c341878eb882b305642944b6b83ea0cda58fc67913a6154a3bdcb1f0ef52c4e5528a5305ea099c5238c8c961f23142bd85910afe230445c8b0f0da62c4a2e2c82b10521f3c50f84c50b8a1ad2588c171059d069e0d3842a960f1ed42154aed8ff6213c62346dd8b621b72377c43918511b5e77083388adb23242f28541117911f65d086b688cb188c45e43e580f201dc15180ee81d3199c35a40cf95da0f9423e8443088a19bc21b846511721b5c2bd86791052287c377856d105622a4517883114c21cd450380cf115a36cc35c86b5043604f4552806100be018c074852516221004305839911820d342d48471113a02445834b1190f201b442c899e87cb119445c86d70af619e44148a1f0ada20ac58888a915da281c6d986b90d6a086c2ff813d154a21e4036806100be21640318ebf08fe1c3c1b7837101d215e42928199113a1b8c149817b00fe093c13140e988ca22e436b857b0cf220a450f856d105622a45768a2f1062298439a8a07019e22b46d986b9060a20cc54c80b5050e0a040c4819905120a8c44e889916f200740db8091065e037a067c0b500f201dc21c835d1d7e116c22f8091023603a444c80d10172033c1d083e51b6621e403688590d721ad4182821b050e26740c48199135e3c2444e4b1188ca14fc45c46d795da02d423288b900fa01ec36b867d1052287c668853d117a1a7c35a8b6b0bfe2c42668c56d08ca22e457680b50dae19f44148a1f08f6018c6d986b50bfe33426d9c697119133461c585708daf01e403b86d695db2bb4456856d11523a645b04c2d9052281c2414aed8ada30b4241843715d930b62b688a917df1e445bdc83316c3165c33c4aed88ca1bbc576846e960f0a4c6164aed80860d9a2b6c465117221e442c8393160e15ec2d38679118220a4503856d090e120c3e384450886182c668456d88ca2c1c2bd86791052281c50f80b5117201f403b856d16c20eda2b6c36f0ada11fc3338aed050d2d862d388c116d622f41d18b611e9a1af25b0c53d0bfe2d7a583c465117221e403e807b00ee01b442c8043077a0efc1b7836b160e19f44148a1f140e11fc2438667088a110c35a86b90bfe086c09e865f0dbe2304305899c960f01ec03c807700c2017c031828916c2226407880ab033e14940e7829311391b5e14480ef16c22262232c46509c62dec4644465968e20a450388310ff620ac550806300be15fc299807900ee018433b8db311323bfc23286d708e602ac2928b07016a03bc7a78bef069a154c0bd82a711392c1e2bf807d00f631cc2ff8605160d119603c8077086e3c9c582848317de22a405a84651e411b5e2998e430aa63d2c29985550d6211ec0bd889d1e9e0de44548c230b6a1b5a7a7ca07143e21e4036885908fe121c2b08abb0cce111422182190c321ae4371813d0e1d36ce5a38829140e3bfc6d98e43168e20cc5f88829143e20ac5508a8f0afe14cc43c806d10b2154c0fb88c90d2e))) (q (ReplayFast.packedGroup 6 0x10646564ac38a722d32536c587178d291e29e8ef2946f1a8456a48cd8a7e32ca464c5411879171e3198f1c83df07bc2e348c5881e0e32460c5ef12d122f666d8974917329b4456c03f00d522a60a78286914b00fc561485989f21a044158a2f14a6216244ec9491ab2255a44cc23d154a1e143ec48798e661f1242cc6af0cce116a3bec72d0e9a03743d381b48ddb0a94138456f89d2298a2b6c15b164914962748526891728bc5b9446589161a2a17bc01d052e06e2094c31b04fd01ee243807793f61ae2036c0c505460a0a031c0ab00c30ab4139405f8966010e1598690807f2c8401f8077119a1b4437640418efa0bda01fc8c90bde2c3c462803f053222740208128807f00fc59088c1119201ec32885e5117a15b42ec80430d3a018a021cb0f118a2c8402188990d0220ac2b685e5117a01ec58585f90bf6018403684e309f228dc02f88ad1c2a01f6258847280db2c842f288bd0ada01ec4628b0f0d0220ac52986510bb2298c031c1e9114901865298a2f0086226443c806d10b2024405588ad09f23d2c596845c8083294c5178aa10086226401f856d1642232446085e5117a01ec5858b0f0b5216d415688b911523854299804100be1abc16b8e71115a278c1ae817508c6024413b405f89c613e451b88ad015611da020c077119a232446085e5117a2c8403d86510ada2c2c70a88a9007e010c44c86ab0d3a272445288ad1eaa02ac2b78476807f2c8446088c900f6194403b88cd0bca22f42b685d900c2017c020803f00c61494181807d0d3a22947ae89cc80fb230403d88c5051e0bbc03e817b113a16d44548551161e1a0441a86f510621cd44158a530bf217ec021806d10b21abc6448707135e1d8437d820f003e361203ecb0f118a1a044158aa514a617e42fd804300da21645238b1304be099c35786e9049e13e438e80a480f701dc466807d00f61794232865e942b113c50a4b3b832209fa593cb81198d282e15684b10156282a590c8c900ee23342f78bb7118128de030805f00c613e42748c1d1159010e5ed88c100ee23345908623146e15b403180430bae0f5c2b6874e841f0ce419f820f047d28de5ed88c100ee23344648a370da22eda51bc8ad09f22fda45ac167188922c60488eb491432c9c0c646f781220b5c138464b8c5228da25bc61b194a085c5be43b797421af2067cbbd0d6d01de03e807b076e17fc06788a100ee22c42b6889d096e17462258674896f22b41db84b71172183c45e8077116217fc2b6806300861bdc7a944b7819e01dc5e688b1116a0edc2ff856d1bca22a400e835d096e352c1ce842906de23042d28570896f033c03b87350fc23bc47a94077876e033c2ff807d00f601dc44c84b711522cec44e85d10dba22b44608b6d0c9622e25b6c59b10f201b442c8e989677033c1db85ff00fa01ec450cb6d117218147b088c08ba3033c25b88a900ee22640b183b70ba217fc43c806d10b2227414b801d0b361b7446088a11172183c1bc88bd11923a043c187290f3e352406f839d114a02441a68f5508ed264e34382808dbb166c00e829702c608f4214852d0fbe1d343d181b90aa2352a25bc47b019e0edc2ff86dd132612da36ec47b076e033c2ff89931172181436e88c0932715b42d58dda80ef033c03b8c1b1171228603e807b0c97169432f40798966377203bc0cf055611ec1db807d00ee018c2aa86051182232403c88ad09f2271445484b50b62308203cc55508f601e403b806100be018c2598beb18921a4407880ef0a4a22a42d98091016a0bbc1bc889d090e0a2c0bd87c9154a099a25bc8b91892304a1f2c4f706be302a067c0cf11720edc30288c10bfe1ac403e807b17b9039e0fa81f9067d033e46283b70bfe018402f8063132619e4418883514c21bd406788b101ce2e4425b830d0c1a0844460833d175e058c2d48899113a03146b883e5173512de06788b1118a0edc2ff89930cf220a450f84b71ed61ae225bc0cf116223140738b911eb20c2c452830f076e17fc4c9867910662fc4418873514c220ac43c806d10b2347425b864b11520d7469b8ea3083e3212325c3b70bfe264c33c883114c220ac517856d10f201b442c8387159e36442bc85af1182062444e860b1e12025a25bc56d096e22a41c38acf1b2215e42d788c103123a3444e44b7954215b44f18535195e22f2073c0cf116223141db85ff132619e44198bf11052287c4188a6110f201b4030805f10b2018c25b88a90c96226406284a7115a228407383050d660c3c68e8281050e0a2415182a70312149444e8f0902f6331419781b081cf0d7433c8829143e20ac51780e708be199c35c40e786ba19e44148a1f00f201dc030805f00c6024407382a3054e149444e817b163e199435c48a18c96226446283b70bfe264c33c88350dea20c4530830d0c1a08444608baf0b52227414c8d71066e05d40bd82d711420a8c137464b918a033c45883b70bfe264c33c883317e2058c7b944b7876e17fc4c98679106a1bd44188a61105628bc2b6887900da21641c38acf1b22128c25585790b5e2304456889903122274305860d053608f470e8f09061e363a067c8c5076e17fc4c9867910662fc44148a07019e12dc460860b0c1a2cec5d481630c952ea645480cf076e17fc4c9867910662fc44148a07106229842b6806d10b2226425888ad0872) (q (ReplayFast.packedGroup 6 0x40c61378275054602c2817c93912f6260c4ab897512da03a4536502d816a0a0a815cb4111bd40a64b48379126940968128958a04f1a5c34c8976a04b3bb44a5502389f2302a810d01b07aa405a80fc535163d40764a185e112893bc6778890ea037232480b501989b211341b5836907ea0e8c20d5017907222f280ac9790bde25fa809c14d028e0b52808c96d09de256a807c17b051606d27fec57f1ffa2df2806c18b2017184c2ae500986ba28bc2f38d1f9376118c68f845aa00f113473a8ca309bd290e23b80911485401631290038c4e22b2800ce150bad3ffe5b9845b087625327feca190cfd3fee128873c9ff318cc3674e0b8ee233ae2538f488eff05840b18e0a862b1dfc18a454d8156153207ac0f519d5345614c8d149b4b138c6d24ff783420a1c24b88cc9ef70c847bd4ff5951603ea77fc4a31dfd3fce0b182ef0bde083a7f8c195050d3fbe23a8823015d3fb623b80e108dd3fae2d78f8a9fd331c44a44fe783223c027c5c63d1f153f962d78fe3870e2d727f0c4150d9d3f7e19180c105092f6e5ed89529fbb031c7dc4f0186463c027edc2ef06713f662f789829a8b35144be4fd7883205447eac22d11593f4e31b8635115918b6315862d11593f4611886608e871d0c3814fcf818e0c8c62a4fcd8542315a05fc07f017d3f2e2748bd29f931b643664d7594c60b0c2718d7497eb0b7c2e58bf50f093f1e3188bba9f8b22b4190822b0d9d3f0e2f7896c8493073c0e6820104913f0631c86ce9f7f0a8467e4fbd92722a6e2f2893281b70a7400e86811536036a7ddc573034222e27dcc63d0c7e22b275cc6171d713ade21c8eb70cf13ede5ff86cb177718bc4564bad8d2e13e47db86af175a19f44148833143e2fc45dd86b8975b0c9c1988bac9f6f13e434b88411076210c5478a1f17e219f435c832d0a513ed626d84d902020f4c0254fb38d2e299e42686b88fdf1fbc53384b50b792abe19b8aaf04bd3e6e15582a9004d3e5e2db84af1e4f0aa43484cf9895e16c46204c1786423d5250bc60f183e285a5faca5314252eb65fa86b896af15cc67c85748ee33e6c4148a1f08961dc44ac8bad123611344a686a916ad1dc6793844b1f2e255c5d6891b05be19dc226894d0db2284c3b88c169e4f112c7cb8957175a246c16f844d129a19cc5098841151e3ecc793894e9f673ecc36686c9045a18f47d84fb39f3a147431e841516bd3e760a7815118a91dc622586730af615fc7ce8771129d3ec619188ac9f5f07944564fad9c2e19ea7d5c63f0d953e9e18b88ac87870f0c4d84bdb8bde255a5d6c44b17b62564226894d1f4e3e6c4148a1f0ce62eb44ab4fa98ce617625d6c6a10bca25445d685d897b7112c4ab8fa708962f6c33985e50bb225427d3c44b03d23e964a88fa38bca255a7d0c31b02521b3c14382a7105d3e7e2f289509f3b112c2bf894f032616644784f9b9f2e19f27ccc6730c7a1b3c20a85789f2f112c7cb828f120d3e5e144844b1f323cbc055898d1f2d3e660c88f97853223c25b5c1f916d53e560ee82ce942713044108a129f2715fc2cc88f49e83166447e403f807e3d0239bc03f0e6d009e01f8026805300fc01449db807e276a025c03f00953e4621c8eaf0cf93e3e12f82630aa604641f587029f1b169c3158f8b870a15da7c4c96313fe260a7c3c6290c9615c41c288a49f0b00fc283850500953e0e0938e709f030a3c4ca4f79854602ac7bc4f7f854e344a035c03f0a2614540354f7d807e146428b806a9ef71b2c115828685f300fc17c4f799ce209cc7bbc2051eeb04bc1804f738a4e36ac0d34c1b807e0a0c2ba8c1b0ae53dc62098f6d889e138450a84d91ed7048c7a94c9182a2324220fc377083e0e7a7b4c6bd17422df21dbc605076e2b6a7b3c50509bd3d867af89830d3625927afc6970d42258a7aec97b0d2e25f27acc5410bad03a63fd884f0ffa1e4430280e91609309661284869eaf103c1eb4f558c7e1b3a7a9c14702093c760f085d89e27088432f4eff870612626f2cde5121d3bce307890c884b10941ad83989de3178c4864ebb8c5e1b22751c8410f7e2dca74cc4f9138a10e434b884d109621443df8ae914a62fc45b98b6508fe1abc293835f02320dfc2fd81a69d1b196c733c4091619395606b89009c2707ec1234df3821a21da6f2c5ef1225377620a88a48e3f1c7c6d74811943e1e3c35c86b5098a086c20288109b6317944864d9187e60f626c7c17b11d5361e27084d9024604126c2c0450a1535c62f789229a5700fc3668c1b0d91347e21e89aa9a230bfc27084d902460fdc28546e582c61b945844cfd832a09fa5a5c09f051a2d2a66dc12b060533560b682d4998b08942ec41a58fca2abc0d24c8d86423232653c5170c721b22646c63b0d95321621c857d06f20d742148df3160931261168640987b17844ba4c2387760ef41fa836a983b175c41c4c1b829a276a609c34d07752fde2f78952845708ac4564bf3818e126a5f5cb2511b12f6e2f285ef12a2188c4a94bcd807e14640354bc7887233525d7c291175d042e12a810a977b0a646534bb7807e047c0254baf8b36361a5d4c00f1e252e6e00c8e66827f1a7409f410b8d62042a5c8c69f19f92e0600b8d1e8ef7162c3bd4b6d849a39525a6c86b1a552cb614d8bf2964b0a3475d4b2185163442174c69d05d12c3e3548db09617) (ReplayFast.packedGroup 6 0x248281dc03f069a15ec865844d089e3b8c1b485a70b6a01ac55f8ce903360a2414390b1105e25fc47e82a3207543560bd8912a1a7145445650d189b241740338ca285932a3c2f282c8a19700fc77185150a26431633a8171115a05bc31886cb0cb208ba81dd03b122542c62f289731872216642c8942a15f011c7b3851502093a5635785e51871092e12586050c06259a125c9690c1e25c201fd0b1007e0fdc1258c9ba096405a1b2c1e10bb9092e01f90af218a0fdc64d90cd08da0d94125857b06ce0ecc28384e3060a0c640b290cb16ee3a5480a86791052287c35c8697219f2e3c4724e959302260c48a8e9511cd43362da83669937326c86690aea167054485950cd889a41062dd86750a7a405a64dc03f07ee0d9c2d383af218a42bc7c2846d049615ec3698b9521960c1418c8c9b20824112865cf852193060c8514c958a2618e464a50c78a1e4142166c2cd09c1431618d824a86cb119c1b247798d3a0b7c3bc8beca18724945f6891094af295c33c50c18dca239a85fc9490872255a85ec2a104e529b64ba893912ae25b4536897aa17724644a5810b120942e60dd8b72a16b0a8c139424b849642c601f8c4315dd42966b889269937077c456854119351de63bc82c09d2b0bbc74a506d8c720ae2825c5b106cd2e561168b948497092c01f90af08ce41b482585b10b6e41ac847c6d5156141b680b90af20960ebc125803f0af63e142369045060a1b4c363504b836600fa363d0870d8e19841008203048a09d483546c78bfe412c35b424b8496144c84785130d8e1b140a8906d1159092e857844d216600fc7c2846708da141c1fb836707660e8c82890b1216a42942d885b702ca092c5bb867502de05c40b580c9040e27a417e50a589c60c140b2867516ee42e437f8413214942e62bd862f0d9205c40b58659040e0b5c843903f216f19e44158a530d5e3a5447250b599464292859c0670292328c27050b1807e42bc283844d00d20194651810509c142be577803ea15b01a419250ab8fe2272c51c88310cf2251c5b98954a15316c480b50a79292255c7a7897ea14b138409181490209428e17c8274a0bb113426c84db1c2a418c82e50a1845a3d6284bc93311ee259c4a8909711bd426e84d8926a13f247c3028922a13b2494488824d0585426e0858912a13308d4472509786f236a26dfcdbf10b50d261268348a12b035c49450938da619842dc4d8f9b1e2402779cef3121534066808daea12325d4307896ca0db0884836508f875e0fd4218508da0e6411435c884d151e19ec81f508b92421784491504b909a2a3c8255089a1121a8c34f8920a11324a43538976a10f32a449386a712e941ae82280d720d62402842c92712261f9447e436d875e0fd41b6507d808e0124180505f87460da201fd07d007e417c8408fa6a107060c10348278d0a209a83ec03f20be420483e88ac8ef724e44ba896d12ae1dec4bd508182a2052457d4d019a0206a283fc5e512cd41f683e8541198941f6032905f089a401c0829063008e41741b3507b83c605ca83cc31d20ef0c7c456505fa0be00fc17f907702a23e9a83bc4dd02063e9a839d02720e541d659e88fea0bf417c339836b05fe011c6ebcdd709b141be41b86a3124d33161168cc4a0bf00fc1b483af06d60bfc82f8047115a041411684dd0bae41bc26f844f0a4541ce8248982a0e337c44c1506f820a13744568221045a1b14836c661202d417e0a8814909b90ae61918321115900fe01f82b920be0ec4033844d1cea418c239506b821641a649390678bca2482832d06101ae35c2831c11f0209418606b8926a0bf019c01f82b906ce011c0828e74968b25644b78b45127541761d88472a0b7093456b429f853e19e2059c0ed01de049405950598a72157282bc91f121636e446e5055928a10e44a95053928614e44a05051889e1262823c943142e2502810c91b087224625a7c3b107461262533c98312ea285c4b642c98cf225ca15cc03f00d2019c1b582ff008e0414192851309b900fe15c9021060a0d342bd803f0b6216941b3804907e20fd44649043059205d4822904914ce2afc82342c9889a13642868419119239d416485a5157e16cc2d88069060a15ec12386610d0a09bc82290490d7221343f68b9f209e24e44ab8975169e25b2827cabf209b154c2f2890d02f623da01fc3050af60c6c01f8411119241148248d97207d412e33c903ea0931a5c34f8974807f408415c8e7506360404226857b09b20f3c1ea841308120d9c1d885a70b6a012c18284730da619841188201208a40fc01f9041a07e386e8118829151e287c7d98975186a25b201fc0ab007e0a2470d8680a07f25cc81ec5e512fd386e4148835143e1bd470d90358d3e1ae270dce1b11bd370e6e189728573408415c85b106d1408e6618680a03326044c1902312950ae6810836b05fe0da402483f50b6a410c81c902105fe410c2bd834d06d6011c02483f506d2169c2da90410ce6232455f830509ba406416682c90bfe40d40ba903d207e409c15c86b6a08f1fb42a95035957e0c1481881730312411482387fb0aba40d44b650479062213c823897f13f2244a823d0270d6d411641f8982a087144c3179018a08313642899039883240e281fcb1f12fd40f658f8980a07705ec58f503980d240de1238bdca06b25ac819cbad1281))))) (q (q (q (ReplayFast.packedGroup 6 0x40fa0c7c21f089a2f242b2821f089a00fc7a48473015a0db41f884d906c600a42df8da307ea191c0c0818f2086143420c8645037e09bc0e49092837f16fc1359093037e0a120c7c181115a078c0c78243059e09ac0e546478b7213761b1836d85f23e54025421f95de087a1b5c97f130625b44ab8975127219e429c9112843f159417f8369043e16c480d42c989f2250a10fc3690aca0bfc10f85a72035087e2b2836d06d200fc17f834d0af642bc2da88c913aa41cc10f844f09b2368c28688ad03c60b3c16b904505921794165c97f11fa25b43078dd6859325cc47b829910b1087e1b58049008e44e44648647043e19cc81c84d8843f232432386d3043e0b24818421f915a3d9c65a821f0cc10b26464904500d240dc2ff841909ba0b2c0b98189059225fc47e896d05323ff2164c2c9109a311a4eac03f0aca0bfc857904321de275486250ab8aa62c7c855894709f225fa89cc16702d20b3c134827ea26b25cc59e88f6a15f159417f901aa0f72994152910521b53d9e83d88ac9baf0a6468d49d59dc6144c26989d51159289e2268bc88c8b441406445658c8a289c22685650b62412c70a804707ee375a28fc0690a3d159651385651ecd417e22690e708e5159632285b70aca41942b286450762423a823c1a104fd289e2b2864506d216c42db90650c8a00fc1b582a51cae059c83e826e944b113487390071946019c83145658c8a00fc51285ab1c2a0d9c1b483f7089a439c33a84730aca289a512d05f144a3d9e2268f66944f1a0c3654a25807e191482f90af208e0d342bd85b7144a249c513896c944b191401f8a2520bd44ce47a87e5121528962db90af208e0d346b888c10bde23e4487817b144a1f92857c44d0b62412c7718e15215d411e22690471c2a0d9c2de83f720fa0abc8738270a08f1134823846d22530a94863c27302d619d2823c3b1089a1c54823505f8c8a0d342bd8aef06d60da417f905f076216c42db90c7226644a489a8d8f123e246448d8533226d44d662f913512da23f44ab89130a6605ec89bc4390e6144d634e911f10821efc5b98bf6a26744248948c5f225613e4513c8fd122614cc0bd8a270fc944a683e91290ce6439c898c16b04e944a689481690bba405a897d12b128141068208956a25b13e44bd512b89f225b2894c04720fa09d413782b101611c7e38f8a62a24f20dc35751258c0a1aea891c8370d5e0b7c4948e9b120144865e28974a23f1abc16f8b01120130364b6895712f6303449c511d85be0bbc4804a6da10e445c536511b9d46298a88cc0c11159445e3578c390bc6298c4915115827a2672889c60f14321dca888c30b122d443e4ba89511dda250a42cc85912e9443604880d8a217248c085890ea213249c27c8918a20f0c2c48f5105829e051c26e4d7d9afa252a881c6bb188e249a774c3d51dd143fe7d790fea2030a3c48a50ff8bb208ac0b950f189b6137c2898ca2858f43ac45641f583ea193a109c8d71a1e23ba0ecc2c70586084c0ec50ef8a2a00fc7714a019402217a875c19b050d438e4a0893d160a24aa820c4f912791d0e356852882ff1d0c0bf4eaf853e046c6054e3d9d5e19e264ac8cd11591b1e71e867a8c8b1b1c01f90ef192a19cc2268aef06d60da417f80470bae17747e4816d2082019c87586450a2a438a875c44f0c6616bc83290df21c743ac26e5041820a3ebc20c84dc9f93175c11385dc992b43bc363857b208243c464a9015220219e44148a1f20e236bc6b84c958d8e43bc82090f10b720ec41d183af192a431c7e4803f21c543ee0ca822ea1c714548704a6992ae25244898a6911c93f2636390ef208243c47e485b91a220d8c1d8857b21c6138c2368f8521fe405487d9101924e25ec4b689830d4618145eb50ff830a42f2871c4d907aa11cc82e90e321fb019432250fb8cf220ac52990f4a1f31abc87bc69d1ae143d62f790f392462fb44874fc98d8e00fc7e450f18b5e43c47b3ce1506ce3d9c86b50418d8e4102878c53d192e2bbc17f85dd1b463eba877c6c7202d4386456819504fe0a1c15380c8a1a31b3c4e984d8a08f4344803904708e5274e2098ca28d8f1b1c1a6857b21c219cc226836b06d20bfc2d385b50bae1774311816913a6011c83e9030a1db15047d785d8a1d3173c33a40ff81fe43a2875c14702da0a1a4e9c0d7124a23ac6c7891f198619ec4e98d5ea1d3356c02550e789b2411c26f50e58c422e72871c4db1ab62eda870c7150d8d40ee4ab896d160a24e250bc9ad1c411b1e01f834d0af640ec363844d089e0da42d385b5142d437e143827f211b0a8c417506ba1621ae250bd045211241ac846828104fe062450b464780ce01943239036a08f052c8314849905e0a12363c6c7207600fc2bd904707620e8c1d785a70b6a437c822908d109241ac7bc8f48a11b423481f4849a1c241ac417828502ce09cc23680ad1092401a870c50d0a22436e67488aca11b4224144908d0cf620a450f90daa1bf2bbc1b582ff09be011c0248f530296127481cd0390a45411e70a836706d23d9e02388491ecd285e8238afd0122437c4b98a1712d5437e14f84391f49437635c90db8d6a42c430790d98bca25b2363d0d71a220ebc81d86d3211215ec822903f21a2138c36350d79c2a0d9c1fb84d88d8f11b47c286790d8e20ac5298e9521970c2c49350b18616) (ReplayFast.packedGroup 6 0x454c67184dd12921a5c2fd85f915aa1ae4187899d0e161ecc89d44dd967a20c43fd91530a6645244158aa1141e20cc5f88a2f0532170c1c9864922ba199c34b84dd122634746679161061e1acc8a8855b07a610bc1fc84e30a4e0ffc63651619052287c6d788350dea1af48a78619008145763698b3d0532192468d915d0bfe01241e9842f22bf40dc330821d0bb5457629988310ff645244158aa1141e20a450f85c30d72457c2fd915ca2970b4416781012295457e41887fb22a614cc8a4882b1542283c4148a1f0b862b5435c913f22bb454426e8912a27f294c89f515b90662fc40b18d7ea2af031c8029156a2b302d406c5157a0a20e0c876515589fe0bcc35751538316186c5be5151860a432c17c8c6aa29f20d437a8b6aa29b25241af83ed214d452e0f0804a9eb720d437a882b14a60bcc7ad86aea293006400b8560a28f227c1498e10a28b186c7c7c30d0d6d3ca61e983f89aab0bd479442cb8b7e19242bd82cb1f1e35548a38829143e41cc8a28974a28f23dc2bd867b053a38ec46f514592ce1ad430d8ad510da223445d839310662a3c5f885fb187617e48a1c03d135e1ee44ce842b026e14b289dc9af085613fc89d4d55a286259a020c9af008235544ce51438cf220a450f894320e625d435c86b50c362b54436888d117620ac8a0ca530bf644fe2fc913d9e963bba7c7cf8f21b144ee0b0852e9f1f1a7c2bd860f17ad38ee030910e89bb05ec149867b10562a842a9835707d620c43fd8a611e2e20d437a8829143e2a9426e86191f1e0c3c5b58e3b0bfa19a44038d510e0d3e3e149870b100617f401b8ea5049e3c6271dcb6b0bfa200c403870b0e0e04dc176833889bb05ec149867b10562a842a98357154a13743348b211f1e38ec1314e1b8f320d82165d0730af6386c16589749c3715ec8118829143e20c43fd882b154a294c8398e1b1986179445d888d10da259c48688f70d1212dc18785fb0bf20bbc0bd8267023626bc56a899ca2731164133513585320a6c46749d193a22c5a889c0b71735443e258898aa1ff14ec2ad498b889a262a1d4c4a10752126a84bc44d015a425a87dc2e5049a0b02878cf8515f543be86a8938a1af31fc58050d589f224aa866c5131d75431e49c837912ad3e9e18c8fa6a15f0b5411790ab820622b2851ca8f1685425e7c284769d43189c750504f998a31f26c2c8c509412bbe1ea86250bad15962378477015612f21b2c0491b09087e53c8b4c807f159410f803f15de3e148278aef00c2087c7c290970a7e0d9284bc061043e0fdc2d3836680c30184577caef043d424e1778910a09710a4495468992ee3a6c48640618aca087c030803f0d1101868258060a0f714cc3b94061843e00fc03085650d1341ec80b4061843e0fdc01f834d0af6159403090cd0d1241ee7c281e10a823e142ee904f89a2398a612cbc506f230921b2c365202d092e2f2824aa097087c1fb904aa087421c33c882b14a63a5459688e4899f133c7318f84a06340c4489503989663d22818c939129223f45d788e49acb1fec6b2501b943e17948354fb58bca44d27cac24321f53926482817b11dd390e3a3818c94cf299c4994c9b921a250c5a588de97bb17943f1c9330fc6299e4a1896712a228e621c8b0489ab36c4489446b8bca25221b5c40d0832198210fc36b043e11ac26a84d907e2326a125c96712ee24cc4a88971049603a43b949d58da22ffa26ac46b09aa405a3fad07314cd1356235856500c2087c1b584d51a86137c0808c9d2095135610f8565007e1fd2235c21f0aca11ac26a84d909b63ed4081820507aa150487f44d5807e13542b24859940e2162235c03f18d615921b5c36b0aca00fc23584d5919213540c745d589aa1752235c36b0aca087c7da81e109b6040c26c83d5007e0b3c1028541195e32d445643af82c2083a1b5c21f0aca0ebc6a18da3202e11ac4ea803f069a15ec8398a390b6a390c16781e3115a14341b58bdd1961390e80b8a39219a01240308565043e0ebc6a184df1baf04041814bdd8cf220c44148a8f0e6a281c72085e50bf622344b3886d12a224cc6298e03160a388404589ac94730184235857b069a1a2651c903e875f405c4ea8565043e00fc86b84d90d120ebc4e981dd059e080c5ee4a39a04620ac5508abf209a0ec42a941c5832209fc0e2817293ab405c2b2821f00c200fc4ea90f1020201ac31881e3059e0c0c120822f02de19d24eac21f007e434242ccb050cd61582344c4d909b60fc4080804a8c8f330c68d464582060b5226ec2931a3511ae10f8bc886db26742228e4886d3407c2f283b085ff105420c8578843f159422682ff1192113410f90a906d1087e22682ff0aca232410f836d089a01841b485b5089e0d342bd8abf21560ec482787f11472179488743b1a1aa23f21b6c44d215d087e22683690b4e42ba0fec97b0c06260a0e4d12d1289063e0f482d480c3159401f821f00c20fdc2368f8505f207f48514061843e1134030818f08d61a24863418f843e1134239856500c200fc0c78e1521ae0724286907a839301842b2821f089a3d2401f8473031e38543228a64837f22ec446893312ce21b446f88f71c86425a0c7c0ad09b901862b2821f089a063c1d8846b1c2a0d9c86b83f5144e16fc46481810b7e15ec13980610512072425e850f2126411483985ff1a36)) (q (ReplayFast.packedGroup 6 0x45b441f516f9306138c8228a6322da24a2851c1e1214626028b6d151020645ae0f482d2a2af08743304e29844a0b4267ac24d0e79115e5508aa508ae1f4a597c24d22ae2cbc3e94bd79392278c27d8bd684bb097414f4bd783ee20221a5c07500e214ba0f0c34b03c240fa3d2c117041d07861a581e10b6a15ec8398bd720fe15ec8398bd70f4a1ad435c8ad50c1e186c45d888d10da24cc33c8a8f0bf644f25ebd09117ad1c161bc84e31f0a07ac382884d109621445748b9f14a62fc47148487224e14a430d81351e6d1c161bc86970a662efc35a86b91a5e186c8b587050f921f743928d170a52371c0af8cf4a2d7294c2fc8c6c8697310c1a551699b5e24025cac4311729459e34b915ea27b3884187870a900701d403788af06f20e7a323c28f12050d2e2e181e10b6a15ec260880310e22244461896b126e25fc4a385330d2e2efc32389110696212c35a85ff1d6236bc49243cd832a22b21a5c35d0a66294c2fc85fb1aaa2c5438187ab1a720f343e9824f0dc60dcc1a5464792fe251c89e8646a2cb212c6d746478c8e251a89ec97f0d2e44f4425915ea27b15ec2da89370d2e14cc5df835d154228bc52989e30bf205d40fb913d10a22fc427c86af0a52118c16b809104ee058c15688e2a27b1a5c461889110e21ad435c861b227944fe12e845e900715ec401906f227e19e44148a1f21961ae289fc80320de15ec89f86791052287c88386b8a27f200c837857b0a6645945df8679105620c441488331542294c2fc87fb143e2fc450784b722921ae4671913f123231b62fd8c6ca2cb200c0f085b50af6245c798c7a51b5d200e2e181e10b6a19242bd916510e6231c4b68939129214cc1ae87eb0cf207dc4158a2f1006199c4e48eaf07da2022401c57b03c216d48b28939129219e44198bf11052287c4b685330fd607dc463889310e6170c3248bbf0d6a186c69b85fd1006201c3858707026e3cc28b2c57b0d2e19e44149161943e457e35a915d8bfe3ac210bcb7d042e1ada8abc35d145e347a8a8c54115de22b431390eca297298c48f514794c6245a89cc3d3119140de68e8a7f8a4e26bc1ff89ab8f6a0b2a1edcb3111c50b3622c8f7283c307844bf82cd19610dae04e80d8859b16fc0f083db11f624444d5803f14fe249489c82cd0a3e0dac2918151020632447318f85060604ac75a436b8da60f54312842d06d6176c0fd9036859b11341668eb10c4a189c89dc8ad0206398c87842cd86320c5c45683d50c4a0b342ed5139889a128c89c85110a1a22b431381e71d420c5c2ea85daa273455c1d449ab87b626aa758c541195d26ae0f088fb122205ec4bf896b0af6424c14585fb1356303e2a08c669357251c4bf88c3112221c44aa84390bf21a5c29989ab109a2b5460749ab8ed23cec39f826706ae093c4d54c0f8d2e21047d983f9861a44f21edc1e112fe00fc47d85bf07b6443c47183f91a0224923a1c03d135e1ee43a14b638c320dfc2ad4743933a10ac5b143f987f21a5c89c83050d7221444298bf10dea443c471829702c61d0c19c43db83c225ac1ed85be916310ac29343db928e25fc1ed8647924a13e438f43db91f625fc2fd8697072619242bd84f90bf20f6c89c804907a610bc32385ff0c4a189c35a88ad1096040c5298eb08c8f1b4c8af43db89f21a5c461889110e20c1435c884d109621445cf8a5317e2454c7a5803d135e1ee416583fb1f4d0b2e4ce842b02b614aa0f0c5bf05960f6c1fc857b007e191c47a896d0d2e303c06b890b123e05ec149867b105620a45298aa5143e1ae418281e105de22c41334c0f92da1a5c01f857b221e237414e867b1052287c35c83052272441a323c2cb07b600fc2df83f90c9215ec1c9915d181e217443e889b11fa450c467910f2046191c474882b151e186430d8fb314a617e418785fb191226c2607d15d0a66114c1c98c0f01ae408c6618647105620c44148833106a186430d8aa114c21fec50f8bf10dea283c8a391490d720c145528aa10b860c3c4ce870b0e321f543d9913b124e244c1d88d5f22ca0fac127914b0bfa0b5c01b823905d61f64052513b8bf217ec89d4c0fa2ba0e4c88786790a6620ac418882915421fec50f8a0f22921ae418291512272303c451914311a545762e186690d2e21cc46388fd167a20c43fd915322ba244c1d89164a2bb23f459e88350dea20cc5f88299118e224c439825522a2443c4728b8f02c635fc19c811d22c1450e5a3829b171e20a44198d1b09fe13f450f8bf10c32186c8ae41e189c63e1435781e105ae0b3a89cc2f922950fe61e9842f06c614141fc4f3580e201cc19e44dd95f63ad407f906287b70b2c2df84dd11ea21ac44588b7072619242bd896d0d2e3cd41ed83d3085e00fc1fc84e30cf220a44198a8f1876287c5f886b50d7235a489c4f3592da25042bd8f34a27317ec10d91429e6b1a5c14c8b3d181e20ac414891f1542294c5528a1f0d720c148a582d705f21abc4858f3502f644e42a9516585322cf44158aa1154a097c5908d5f05da0fac404516387fe156a26ec5bf072619242bd84dd10ba21f444d88fd0d2e19e4418882910662a3c61d85f90ff6287c5f884b715aa45762fd9142a27f17ec89f86b898db0ba467a46b38f6610aa26ec533059616fc1c986490af62cf44158831105220cc55087fb143e2fc450780612292) (q (ReplayFast.packedGroup 6 0x3bbc33c882b105220cc5298a0717e219647e18ce310e6224c4b6892712ea252421c914d1a3a1cf423f82510db70df436d4eef824e081c51dc6c50a2a144c22690c48e83338c2f2896710da237c2fd916286d72afc2bd836b0b6a408c661882b154a2a84826906705be17942a887cb12190dae8438679105220cc5478a0717e2338c7de85e50bf6259c446886d12a22c147108e0322fd081e76d8127157e19242bd836b168620ac4188829106620d45178a530ff6281c5f886f50cb221cc44988c712da25d44a485e7040e3f0c21c89f51dc60c1416583930b6a23f414c900d0bd23aac04b89af02b61ed478142cb929210e481d42079db6049c1b58b431056294c32c89750af62a844a485e712da231c449887310662fc454c88310ff60b2c1038abf0c92113c26d84d91dc60bf40a480b51ea6418c78f81090e820e4c2da88fd018a0c8413c8299201a17a447288ad04ee058c1fd817501b245bc22c85528e8325242bd85bf127223144f1849902ea12fc15682768cb3421c74a86278bca0b221b5c2cb040e049c01f909715f6460c08242cb9db6421c55f86490af6138c3138b43105620c4414883314a61fec5038bf11d2a21cc44988c712da249c4ba89490bce0dac4ab90a708720d741ab873d13ea24e412885b51ff61b7c47e87b3201a0b2a1b5cedb024e421c2718627168620ac5298e9512ea15ec55089490bce25b4463889310e620cc5f88a9910621fec5178207157e19242278ee3060a19641c985b5075223f405a80c50532453c80688e52106058c1b5916e8cb32524449887304aa15ec2df8eef03460d744f185e90e82116a313cedb024e421c2718207168620ac5298e9510621fec01f8abf1dc6189c51d83230cb128ee2bd910f208519664ab896d14a6138c2bd85bf1dde0de42b0818914763de406446278a9a433a103c127007e196476d8abf0c9215ec5a1882b14a62a941039185231221cc44988c7124e244c4ba89490fca179c31388fd0b6a24e28c4d0871d2a44242f2890d1d16250a8c3c9271226290e16c828f049a290a8c2cafb1d6a418c8c1c1491dc50bf61d48d84840f1dd45528a5305fa421c2718e9510e6224c4638927122625d416c87e5162e09342f488fd02ea16d4777900912923e1410381d305820c147715181889a136c8318476a2ff11144d64d5b9ab63e12546c0fd151a08fa59fc321167d45f62188660a2f745048bcc6230d91451e4b68a391291450e4f18948a28314548a8512586363b8a2eac5d51dc5425e0229096a14724e48779146a033143c3644fc39f86255a76dc1270a822bbc8a885151db53f0e8208a6312353e063118d5a9ddf451c49c4edb85723b8a6a8cce30f0217ec4fa8f7299bb19bc6a84bd799ca401a2ddc6a319b916e6258846e80fb113403e41e1851e242a0e2c44f1a4601b4689850d0a222292093c1e120e2078480a85b90b762f5c4bb8eef12f6181476d89131f0220a450f81270d6a412435e83050a8207a40e24edb8af619e47778edb12f53bbe2bd85ef0d2e22fc437888f1f86243c147867b105620c44148a8f14a617e43fd8a1f1f662b542fd8c89096e3bba7e1c5ef111e21bc45f8697072615ec8a18061221e23825ebc1e10b7640547e189770af6317c5eb897b0cf21814415883110522a943fd8a1f0d6a2f5c4bd86050be2244c14788c7112621cc2998669209235447528b15181e2f6c35e8b631e360c343854fc392ee15ec62f8bd712f619e476dc83110521fec50f8adb031225ec3028edb0d7905ce2a081729db70c1476d4bd78bde1a5c4478679105620a450f8ad51542283c35a86b90c0a186c45f914112f52cbe2f786af05de243a4bbcfc312d1049e4bd9125124d0496092812704e1194e4698a6311c9189e55089e302fa28bc59786a717ad07860f090a30b6a24ec2bd898312de14cc4c08679105617e403088350dea20cc5f88a53151e068c3298875119640642298627106e24a461d82df14c6138c41f85fb0e0626bc38d875d12ee2454880824d1fe61f4c3638a17810a02924bbc44d0aca14448a846278af6078432990a30b6a24ec4c08679130625bc3698829140e2a3c44a8875119617ec3138959160a380c3338445142d189e2f289770a1a144445682430c4e079c586c661161a176a8bbc7152089406651789811306225443a88cb129613e468e835d134e2cb42fd87032032118c38d8b13887e028a3cbcb130f2d428e2df839303c223fc4c1896f0a66260443a88cb0c9215ec851907505321f7c420882b10622a943fd80610bf645dc226916311ce443c258891505de05ec12f82670cd2024458084e308e1458e5c7816309fa13fc8b1852ca2ef14cc43a88cb129617e427c8d1d0a4e458e4d787b5085610048b14f4989623d228bacb151ff734e47fd89aca2e70dbc570516f935e26aa841c611206e156a329c1e1130225bc4c190a31082194c16b85e512ee420c83e917305fa449c22684e309b200fc26e8eb50bfe174c2e780ab04da239c0b9829b22db06247fe5083930617944bb8bb783d24544081831905a9194e85188410eee07844c18875119645bc8b6883712520b7c2f2883f0bf217ec8b98afb01e60ba458a87550ca6245412681d88ca7113426c83d315f600fc26e86530ba63ad48418bb6a2e707844c190a3108245c64948a6309f2252a8b6c1e11306) (ReplayFast.packedGroup 6 0x24ec6a9884114c5354e4a584f906ba1efc8128463089e024489446bb8d7622c42d88939037e287483790cb0e2a10dc227870512ad1aee0df8c430d7530e62528206945b0d74138826f012205d45164c258b6241bc61286be8d7722c42d886bb0d7e06fc50e906f184b2be438a843715c52be686a871e95c70b7c185870510ce22bc443865712791c161bc8af88d7f246c48c89172212271235dcc0f037d0b867268840840f113c7db849a837f3dc445881bf0d06081c55f85b10af60b84493898312ea24e484886bb109a2e7c561877306de41444ab42e1837e00fc4588683040e2b8c226846f09c620fc8438e951076287c835860f220506fe7b88c39040e22c455f90870b6616c42bd81bf124e260c4ba88731126231c49c88fd21221c144ab83790ee633b455d8c250ff623943b2879f016a213c00e86bf073a353c1828d5306b6299417089128e0b12947d141bf840e20fc2bd88b10b6216cc1038c39089a2afc843905d15361794490886d111a22ec4a88bbf0e0a035c81c895106f223dc45d888d10da237c0df8e8106b620ec2fd8c6d05d21ae458a884d15d22e7c243915301721c2a576caed0ee5417625285e512423e8e55880d698733dc44588207157e16cc2d8857b208a3fa457189751272432c8489061186a0a9442687ed173e278c83d8fa302ea36046224ae39162081c2d890451fd22afc2bd8659108220ec3f68b9f143e2b8c8a48c391266444461a4c398bca248445d8c392162195a826c6ef12ad406601f846ea01339bc0c4827e9f6f12644628f6a9f6b256430789509ef724cc307893a840f22c436882069ee343644b341bb83762d92624c6c90d9a33d46244f6b89b23dac270478393ca1e0a7a9c16311bd3ca64a2890f16962382771c29b11a13b6e299890a9d530b644874d5ba0fa0f626a8c06700ca190267ac4171ee132c65cd847e99331b341168fb097bb18e464c48b1824e010445886cd0d9208b47d88639202d2d662ec81ff06012d0e0a1814d01dd28ee35782df1ae1269e2828507089a0ea47a98b589163010436c40ff87a603fa3f1d05d23011ed64a0912b2295175634e90fa89bb2bec75a814920c50106020812709ba1ed4035903f03ce18c418e8ea10baa176a3dac1271dc6049c02084dd063a0c7c456897f19620f5446447978366417226ec041124a25fc16f869d12d614cc44888710c92049c26e894709f21abc420883b10861efc5748bf10bf21e5c3a087b48f2f25fc4a38533124a1a7416f84f90d5e21042fc884317e22ba43df883b112221c432486510f2e31a43dac9551dda10e45b2835d06ae1cf44fa80830dbe1ed4458479792fe251c492869d05be13e43578841151e230c4488871060a195c49b85b5064645447da46578a661a7427c86af108217e441d8a030f7e0d7422d84630bf619bc21e82c3021a45d226ec04112fe1794020812712e6188c26e91790d96049c190806a89bb049c0208973228201044b98127007e195c3118d5b1e5213721b4c6a719e90b36149881a859722dc40188a6812f0c6c7db4041824e0b2c28a85130082025c5ff88ac8597049c89280968083025c15b8edb157e1924093857b2012143c166825506d219e44188829106620d43fd8a0717e21bd467182cb072616d43cb85e510e6224c4b6894912ae453447e8d1d0872356414c900d13ea17a44d7911500811e5e33c883317e220a4503882b145e259c4ba894311ee254416485f908720a646a88b64859715ec33c8829140e0b2c3f143699476049a166c1272012143c76d86490af61e5c33c882b105220cc5178aa5140e2fc46718b43072616d466189a70bca21cc449896d1292244c4ab914d11fa0da421c8ea90bd227d416649a792ea2434446886d12860b244d34b438cf220a4503882b1ef643bc8208bdd228d1e5e09390090d8a143c28a85131db62afc2bd8453168620ac4148833154a281c5f89019072616d43cb839308a6330c28785e510e6231c4898957076217a458f85e71bf60d843cc803d20870bb46d582668f2f330c5508abf12ea243445d886d11ee254482685fb02f637ec2fc8796a03343842df5009824e19444e080968597402482085e505950b261648974a01317944a4893906ba429a7bdcf7b12ea243445d888d10da269c4a14f7b8bca21cc44988c7129224e448985e920113bbe3f288ee9aaf247c48d891720422c121b5c10516b1081e8668d56812f3b6c1038abf024e15ec1b58679105620c44148a2f14a61fec503865910e6224c463896d12ea25243a08fc3059610e42da89f511fa40342f48299219a025c0988e7f9cfe22b23a0c44f1ddd0dae10381270af640641b589270cf220ac55280610e8216d447e87e5219a244c8878d570a2a20bc7bd88ac9aaf1b2477186311f611d0676d8abf06d615ec09382072032255c33c882b00c220d437a88310ff625d4493896d118e224c439844d210e16fc49c87730bfe1844309836d122615947c28505048a1b24289917c86db09341478d5706da1f4a1b5cb4320860e4c09382072032113476d9087157e192441588311066294c3fd8bf11d2a0dac2718f490af61d02821c127040e40642268edb210e15ec33c882b14a63a541b584e300c2159280cc44d1ddf143c80c90cd1dc618c445682fd8a1e05340a482fd09c1081e76d8abf024e15ec84382070a1e)))) (q (q (ReplayFast.packedGroup 6 0xdf41bf8a6513d21b9c37182290e761c0c19285c905b604c416281d50e1d109632480e9098220dc21a910909f213fc27e82df0bf61a4402dc865115600f43dc87070ec22c54545894b1b5e214c37a885117e2212c3ba884d15d20c2c35f8393096a109446b81a302c614b419d842b00b608fa35fd04121de438c1bc866f1baa121a21ac0e90d2210d435d465789b602c489444358ef212d41d48875112a232c49489591afa24ec16f85330b020de432b830517b90ea641b86bf075219bc57140b1823e02c21c7c38f09c610d23f1c4ad00850e3e3f184e301d20e3c3488ab5054a106c4804ab581d20e3c3488ab501d22a141c7c7e3071e249c2f28c0f12410e3e3f184ad09c60e3c4588b4f12290e3e3f184ad071e1a1c57d4beb85be195a4e7c66f139e09c257cc77910c2228c48d8929124e408474c906f223e1ad435c88410c360c3c3df8ae9137632c23f1c649071e2be4271877901d22fac34882a50552035c72a87e312352fae324838f15f203a46f04af989c61de43438af917d62184451891b1252249c4698e99170e2bec8b44beb89c61de457d853316eb2dd44c188e7122a2ebe1268b2496eb41bc5a7824d0f2e22825a7c71f12252bee1b28f7504e204b40584af9896a1afc25a84e30ef20ea41268af9120e27144814af986ca3dd4138826f01c2059c4f44ae395c62be220dc41b156a24a4493906f223e21043df8d8b1b02234a55ac2a901ad106e48c90bb0566106a3bcc779123122c645889191252249c469906f1547447c4d3ca451b1522c620d88b11306432c84c48b1849a2c9438f88e69143255c5c388e48f2f447c420873f08722faa1d4c779075241bc3bc879712ae271449c479786161e5a1c7c0e909c61a344508a930d1612b41c7441b9292252c46b890522463b846e5438f854a0aa41c7841a9143336415282a901ae395448d89190fc72e1c46943a9930635f449d88370a660d741d4479795f214cc1ae83a905be10e443388af110e195a3bcc9490e3e252a21ac91f12da1c7c4b744259292252c4778d0111ad0e3e551838e8837035c48f43a99c6a116a1c7c53301ae395448c88eb122e363c469835d175e19bc39842fd8a66334a0b5c915127623fc6be8bd481d306fc074897682130c145ba40e9837e22c40b5844d01d2129408482fd169e3bfc23789a7042b15042e84109916204240df82150b6e419210ac8b102d630e4074c8b1021206fc07485b720ca085449388fd12260ec4126897b0af61f94145823d05b22abc3b58aa5202e0c1453087851dce1b3436781b10fb21a1431d818911ca3f7c4564215837e042445880e90b6e05ac25785ef124623e4487817b089a0a2c3bc8e0081d3085449c81bf12f605ac2148957124e0424489824d06f214cc46388730b7a068c226857b05b203a483d8ab50fee1ff45cf8aa513fa2fc440a8061181a10940fa85510efe09946d2852e81d306fc10a897b02d603a42ff86010d9e25d41908323075222b428283d5086a0e3c20d477989c6406210ac5ef04290ea684087e2842b03a40df8953037e04244879029126a223c4378923116205ac2de81a3089a15ec10a907b0fee294c03090f309c62bec2378eb50966339210ac24d0a661a74226857b0bfe1b243678683060a0c8c3cb846f09c6447c3bc8841042a2e7c39f85610886111445040e9837e0ea44bd89391306255c1bc80e90fad0ea6458816b037e35c441b81090bde243c4be830b0daa1ae4676885311c21bd41468d4882d705ac4588109037e0ea412549eb8bde14cc491905511f2243c34e8cd2875322c422782fd075212a40638499070634ac456868506a70c8467442fd889e0bf4458424b8af6092c1c985b706a6249c44988c712f6252447e895712260ec421c824d0fca0a2c11e82d90ed61d945528aaf14c2281c3c28309060e06e44fa87d913d50d4e2db85ef124623e40e48353121d092e1258bf718b23a8e2f789230d3a3a8a804c5ef20c13f56885897c82d706fc0b590169f6f25ec30289829ab7019c87e4c49924e25244c188e51226209e865823482d722c40b585b7037e303c6a9824b955a25220b5c109037e4192084c8b1054a042422681bf0496209c33a816f02d627a472b8273064602ac064424b849612bc847424b988615ec1258c49205d092e1258c49894a423a125cabf04952ad655a855a821304240df8c0f202d209e22788b1037e209c2db82fd840e1a0c3668c490d920bf46538fd4904f113c45881bf0b7a12a41d484991ed60e0c69586750a82356c4134fa386ba24ea642c201040609d25eeca65016a4022084c1bf0212405a556c95712f6321449c4109821206fc4588aad0e2a19cc5ee82a50572299472b90db02ce03046224aad92f6260c83786050d6a21345748b9f113a2b6c05a8aac9d4724d40e4835d1d4628ea084c1bf1ae222c40df82a517ee31642f785330d3a21bc44788bf039228ec420883b0f7e17ec2fc8eed16ca0d5c0488ffb04e609c458a818320fa04240254b2b82ea2caa6a9cbdb18be17bc89689c512691fbe15287ef0d7731140b38f2e837f06fc62186bb12da06fc89788b1143a25bc38f891e8d7706fc62188b1037e287435d85b11276252c1ae8533130624a42d988ff0af613e46a98915049a05ec5d7913711ce36044ac4d53916206fc50e86bb1296260c27c89290b62) (q (ReplayFast.packedGroup 6 0x25240ea85150a2622b41258c58844b08944b58533044a251c4aa8925087235dc4bf469593f628e21c7c5b30d2908961128533129e25044b6912b123e21ac3358665160221046fb87bf15d211fc1ff8bc6844b08944a78941123e10e46bb896c84970c8411ac6d10c621b2a112cfc5044a0e3c49342259f8a08947fb838f046a0954155824b0ef21a4211acfc5071e08947fb8873118e255c4bd8893046a2392586c4b90d1d10d62db8f42844b3f141c789271f8a3fdc1c7822512ae10d44c142259f8a0e3c36885150a263fdc1268bc115f2255c4568939087218c41bc86cb101608841128b0d210d2f0636885150a262f026aec6d11e892f0612688e5115a0b646ae863117813fde1c7894895f316c425a8c408d7f2fc45ad438f871e35c41c78af90d7e35da57ccc59071f0954324838f22122be473fc5130a2a1b4473f438f871e3fdc80684391aed4036820871f12b13fde34e824d0982252c455893d10ca1c7c6d7830b09c60fb427f884d10961cfc3ba8437088a369409f80f3162a137c545841101fa04c4291438f871e1b448bd438f8d3a09341c786589f8b07544b585331f893fce05084fb08b93f160ea8955128e10e44928d7703aa25fa79ec0191e793cde21d8f369e67003479947018c2e1c025fac2b717e93e1e0638fc48d77113c35d477f80e21dfa2d1c3210b453dce2c0907a9edb18cc29e8f0f15a61b2428c8cc511593c662c18f1886db005c1b64023851a008a79ecce3206d3cde0068f3c8e87338c3a14cb180e232c2799cce31ee5204635088109df7338c79b43f98d2e0fe277ac28d1fe535761468d5c8e6f12d439b4ca99952445a74acca91d2936761bf8d9c8eff002c3bf45a38c7e3fda06dc5a301b512de2bf84b69d4713ec7994e778b06454a512c46d1449388e29c900c9c1713942934dd58a1e3db26e5c5a71f0d071615181c49b4f18ec7584da58d3a416a5afc53f16bd36862258efe9b0b11ec70543c987be0f2224ac495105d35de12684f90d3a39dc5f64d498612056c7614d4780e201cc19f4d2b9676064419082489963056c6584ce982b614a266cc6091dba1572669c60713393346186861b0d7930e65d88dae875f11144fc882b154a20d437a82d9049a0a3c6d38ea50f861c5c3ad83af01493036416884097d702040ec4baf9cee447a5bac9031b96235259bc36f1df52bee54580fc95c7298c7708d4887531b2436690cd0c620ea256bcad7129516262c4858f0b0e23e22c4c9350b1223b256bc915130624a45d788e6956b273c16b91268f87111459b469585661a5211ac2d9049a10e40b1809f051a08d457f87c306120c1c3b2876d154a281c5f88785189e0cfc4ce823b1a7d2a0e36a8f42946b29d46e549eb950a244a3cbc2a50d19195e1b7841d076917261488a348b772e7c7268ae1058b05d477a41d583aa16ec4a482c50b9225ec4938d4705b209341448163013e098455282a90f0a334447e42c58b7625240ea80e90d221de447286570d7607542dd80e90d2225243bc88e50cae058c4b6897b0afa14cc5d282c51272138c1b2842906ba3dd42978a830fbe02443f6827702ea278a3bcc96d095a12d45564657924e244c16c824d129208d404f828d060a09843b68a99169602d414045bb8b760a94074869103aa1de425684b50cae3a8c5fb477983aa23040ea8d710cae13e42dd81d501d21a7451d88410fda1efc3bc8ba50bde14cc27c89350b02278c5958c308ef31aec2dd46bf8bde41522ddc1d50b7623043bc8d810d7e31623bccc590ef20acc4f547798a66388c27c82ef21f221043df8d8b11a61a7412687968b7716ec07481d5174a081c25686570d7f13e435f884121e91afe3df8e231b16366a32bc1d518b116ee0ea88c103aa43dc29981d518b216ec6b8824d1c4516ee27c911f10821cfc20dc43917ed07560ea86d1219a32644ec43a9889e12a44568149029a3614270438f90821cfc63884391f3d07560ea838f054a0aa4832438f83aa1b54074868c83ab07541c789271292260c86582a51226418411a82b311c90e3e1d4844f03aa0e3c41b82a50b7613e488f88410f7e106c48a90951b160acc473441b906e13e488f88450dea0a2420d89011a9220722ddc65712950ea60ea838f0c9210941d489271292260c4ab8533087236bc42585bb0b930a9448943a9854a172427c82a901ae2be472a41d583aa0ea435f891f12da2504485824d164a360446e46bf8752075407486bf124e25244c190cb122608d405e88e48d7f0ea40ea86bf1252252c48a824d164a360447346bf8752113c0ea838f01d2195c348883709f2447c42087bf095212b437588b110fe227c480890306162faa32bc83712322414126830b09b603cc56b877522c90ea621281d50752249c4a4898312ae244c2998435887236bc2dd884a8753075432480e9098210d41d486908b9310d441b8919120a093416f830b0a661ae4426884b0e7e1dd421b8d76886b20dc494894b1afa245412684f9160214cc73b43a980b613e41d484b50a662dd457c890080b720dc48c877905be13fc27e85fb00b507560ea842592da25bc8979107229620dc6d041d5871e0754162c0e90d2212b4227865683ab1304212892710e6224c46389491306255c865853320de10e46d7884d109621443df8ae90e7e1dd45f88ccf113a11fc1288d1d016a) (ReplayFast.packedGroup 6 0x128405a8fe920e610cc27c868910821cb42f28c9a8d1317943444d658bca237a219d09111ca244c49c89750d6e2d2c2c083050e5e359413f43f58552218a1ddc3bd07760fd42194d81856202f26a9c4a9089e031415580bd19fa0eac24e4cb1996227a2685c2a50b7a1a4267ec1c519ab031415580b2999312a463c4cb1914a299263cc2a918c10f3624783cd050530d63f790168b1316244b488f50b4224c2614c4e11b22136a612c30518692da67a98d0b0a5d1246248819116d12f760b78286978f143428888ac97830c5c67e4ac58a5a2b145914bb7862e0922431c0c510c52e36102904e94bf36041558d130a1a3e9a516c4a90b6e1a2a3f7cc0f003510966fe86ae84a738d458442258a661604516401b803610947d2401b884a3fa43f7867700b6089400d87ef084a41cc21c8649157e19dc02d82b7054a297c1528252968b1b446174a5f92de25b489789cf0f92212c6ac810982121ae2129d07308722afc12a8253107e17942fc85fb09f221b445d89cf138a3a643e487dd19a23cf423f4253a0e610e44398983118e25d484886b5172217a42f3884d10a22ba45f88d591a3a022412987028fdf109480b426d84da0b4a212c67700b6006c21286258a8207a475085d90c4a22b408182d322720be23bcc43914bd109633b805b084a006c36a87ef18be0abc5e0868f09721de46a988c095fb1b443cb4ab58b0e3b42557c98311ce13e4592866916012ab61be90fe93931be458a802102ee06e24d5c9330b1e23da3cccb3111a11e562988674886b14541dbc31f0d990cbe42688150fbe0cbc296436182b614b21a9c5f319750cbe35e832f0c9d05ae2f985f1047a0a2c2be85330fda1d345cf85531e2e1f5c5b1834106c21e543cc870b135a00f4187824f05da2aba00dc01b1bca006c4d586d502d6255c4b6894910e6224c4638fb712f6260c21c85330afa3a8c5568c27076e0df43b48ae9173e0d4c44e8adb0cd202d40c48cdf086a0a0c47283b105122e8a0b5cdf102d6317a4d5c01b0cee016c2129016808712d42db8042884b109483c84271b4e22b2213c103031d10961ea863913bd0ede29984390afa309c1bf87df109a109c6688f1b18510d4e29986b5109a1efc39f85f3199e3cfa0b5c8c113562f6a00dc6490cee016c21283530036227c42f890b120e241448989151d32311c4e48ef280370d4c212867700b6006c4c1816b139241220b5c94912ae3a8c21c896d118e224c43989830cee016c0b584f7139242444ba86b5172221341278ae9076d29a67b187de93930f5431289de914333541434353884a192433b805b06a6227c42f890b120e241448989151d32311c2ff8eb11de50d4e212867700b6006c4c1835320923e9c75889c9031d0d4e4a489571d4625b44c1867700b605ac1a9884d164611668af897486a7252427b853312ae10e4463889310e61efc3b48ae90e7e227423f824f016a0df44d68b151f4e0a0414482ab05d61164534416b92ae22844e282ab0db624e200dc42500361a5c0b5835310ce22bc4439041160221043df8d8b11b20aac36d892d06ba17e42fd8d1e86a705ac212801b08721a5c32489ab225e2c04420883b0f7e287c53c8eed13761ae41ae830d06a527260819002935713e421c86971602210441d88430f7e2ba450f8bf10dd626ec6688cb10a5105ae33b805b176e31c200dc96f1296256427c8533135619a459288e705561b6c49d837906ba16044e4913702d61eec3e081750b66279439a8b45073a062400d81cc9357252c27c8b0110821efc8128d8b06ba239c49d86e185561b6e25a8dfe884b19dc02d822593aa1b4486690d30449108683b86cc876f1b6c23f435389f210e474d884110861efc5748bf1199e3bb45388d8d19c61b844d542258da241e436640e18d3a1a8c4c1405b80b625ac299805b12fe089402d8947124a2d3c4aa405b83aa089402d8941129e247c48580e112d20d4c2898515115a082445b888b225625b48a5884110861efc5748bf116ca356468e8ce90a4e14a403f842102c63322070c1d51cfe109202dc533044a016c07043538a3e25bc6268bdc81c3250448f894f169e25b202dc1d5044a016c48d89011232038449183530a3e24a46268e5714ca062405a8d590f9a1fec56d4353854a0754289851506a622b2070c2a5123624648108927221239fc28f8837189a299405a8d590f9228bc5298ab50fa501de2f7892680b70754112805b00ee2e3428f8c4d01c2241c4ac8bc712a503860ea8b8d0a3e313403b83b701ae395c5328afd105e038484743b780ee2e340ea851f189a30941db8a65016a10e42418ae9109a36bc5a78982876f147c62682a9122a0c2c8b4884d15d2356405a828503120eda612c90f12fa2f7653286a306161ae405a8f6497830abc63c4b8d83aa14542898b8d122622b41528352971b01dc5a78bf6939f28bc52987d3171a273a5a7c4f908721a74531884110861efc574873f17e229c47768b651b1a37ec1288d1d0a5226b40b18717014501de0ea8bc10a3e31345a78a65016a2f744c190cb113a1a8c03b4bdd94ca02d472b82a5201a10e461284830f92294c85183790b022f72612c5b10d2212d445a4b4f922a244c27c8b4e978339fc0ea405b844a24145e0805a978f0c2c1db81891cad016e62f86491292252c260805b054a3fa461286909783))) (q (ReplayFast.packedGroup 6 0x328c0329181063a1b32035d0170ace0fbc020851306da14142188f8500d618c46fe436d87de40fc53690170c920fbc28785150a26159c1b6820911590db622683af069a28941b68473097a11c455f85e50802259a238cabf12da10062bf8b1f02ea42d21b6cabf210e3c4c72a800d0bca259c45d8951126624844868b470afe0de4147882b106220a441a8c4b0e6a2aec37a836d08020e621d7cabf210e114c2b28f131caa00340488471097a032c2f28967111a25444998921121a0de41d7824d101539562f28967124224342bf824d051e3952789cabf210e25b443988c712ae24e44ba89271226162c1bc8b47051e20ac414883518962aec37a8aef8c220db2536caef200e143c28a8513089a29b433a806b02de0c7486d908d050d29b608090170ace0fbc02085150a26025c45686c114da10c46fe804a94db32745364dfd8482197a577c50f07de113475a846f097a3fb40728f2094db22b40f19079059d276e415883114a61fec53645679bfa159c4ed853d15de143c7fc8cc51f613a164938db91225276e6fe85670a1e3a122b3cdfd202e18a463483231bfa276c80b862918d23cf4282844d1e7e22b421885671e253cfe2878da68acf14142e8856707b2375279ed01713b637f43148c690a1e113426c8e1509b9276e6fe850f13b537f66fe853d0c7e3fe47428aef0716171c19188a49d0b18cc36483ef0db137f671a863f1d0a11343678dfd0642369c4564dfd80ce37f279cc6cf06420664456840f0aed3c6e71a86ce9dcf16444bd4ed189ba1b3a750caa514a63a548424e8f8692249a742c9db0c7f144c28a863e93b7276c4e0831b0c7a44ea73fc5970b3223b272ac2ef0d8d38d631490169c53065c2bb4dff82c20ce26fec6cf029230a2677c6d119dd37de31489d887df289c1f74dd786423eaa6d3cc511b0d09260cc8248834b23f449381a512250fbe226871507dd366e14588ce9093144c28a86c5115a0654424498b89660ac44c5803f0d210fbe1f78d618da2405a6a9c4af150d10d65f1852c87df0fbc6468d53086a0c6c77388ac9aa711341f78c8d1aa61b3477390d29aa732341918d530d9243a46c34d538646144c4564cfd9c2a176a1f7c3ef219a405a5cac4b31d1d0fbe1f78b950c82434c3644b95857239fc36643efa02e33e45ff8631046a08845ca865d089a198401f843108ee0fbc8734b958a0a2e5267dd133123d18de31b8f38981f06641548c1b18ad191600d82270c8a019c28a831f02063fe416882d5163a05b472b4645844e191436889d5219a22b2322c2270036303c28785130c8a16ac31f48cd91fa24e436e88e48c7f22b41c5863f119919161138c0f0a26191400d4cb185622012322c53f115a41e431f8644981f089c00d89db196222b2092c12502c9276e18e8f548427084c4a24227803614fc11348b9848e197a321caf1115911ae34b846a844f22e400d82270b4a134c5788f9d1159134e20a84190ae1089e45c801b19f62f2463384d3044e01940a8818f0c8619147428c0e844f22b40f182d513b608b42d5838b1199088e11182270ae533ee45c801b033e0bfa61bc8e111f2172449a48b9803614fc00d8c370b4a22e464fc19f155d2c7664f8b1d193b011c64e48b9986e22e400d85a50632276a61bcc37003632c680b83d50c6a277a628c413081e2d7a61bcfa71171276e2ba88a513b615ca45cc01b186e32c400d85a50a7e33ec03380690c562abc45c8571032616940ea8c5099f7006c2d28af10c8a22b431081031cc60b4416a816d19f6011c0978b1c99f7395c1814cb19962006c64b90169963405c00d8427186b3ac431b88ac8c8b15cc0ce816d0c8a22b2607c579192a05b43224bc78552315a2bac575045615c2557c573082e15d252fcf7b1261269e78682809163103c1da4741a15e0b3c16a82031bad0ea66cd88e4819f1a5c06741d5848e07ec10182ce8037006c0ea850f186a1b443a083a90d1521e604f82648fdf21b444688bb136112461218195039d123e3da896c879b13e4598865284db25b4299849083ab30d41e6801b04da0754288850d054a1fbc8448abf10f231140ba8cb1091e1a442bd85b11162437482248b1909a212c3f68a530cb2450c8514879895a07121fac5b30fc50f3600d826d03aa30d41e6906107ea354c43c43f584da418400d802b07ea21e672a90bb09f222c21e6c5110a1a16cc15483cd0d210fd62568cfc85c338a4169426d803609b42548c350b621a442278c67054a3e6c3f78c2307063e9c0b882cf17ba327c24b84d91a220f641f78d6084db006c170844f14be0a94622912902d202c413642e180360b844c1894b122a297c47389a7155d0b8643c87ef20e60fd45e3894111ae23bc49589050b1e2524177888511562194313817b05c12f1e1fa8bc11b623594219c4f908652f064a488e52062244c47e89390cde172243cca5f00350fd600d8cc907ea1fbc82246278c4e1aba248c58113c510ce4d38e9a87eb006c1fa82a908660604622446b8d5e294c67d4433803630d42d982a90d2212442278bc1094202d41fa843312822374485896d1b1621e45a54433803630d42d982a90d22303c248844f1782128405a83f508662134425872d14a6326c2358bc71b2313e43444bc791ca2d2c4894bc185522f045e34433803630d42d982a90d22303c24883f5089e) (q (ReplayFast.packedGroup 6 0x3a8c1bf85e70bd200f44d787b9133a10ac1b043ad90ca22ac442894320a62504482894913f21a644148a8f0bda17ac5038c3b162a1f0c39e847f049e0e9e1be89ac86d704142878209048a0dac438889112e625544b5893712fe13e451c86990f922ba452987df074d0dae02281050a1e08241b5894f10ce221c4a8892d2082255c2c586990cf220ac4198a5317e20e9e357852905e2056c77d436b848a0114287810508720dac33c836d8afe165c498436b9052281c53385e5207509160228fe8832b06547d04241905620a45298a071bce3f0a117c67903b7295432c4105a02e04140ed8af0833b0e9c32f41058a1e18fa07fc5af1c5101ae8258944808b01ac7c28bc51f020112035c44d008a268c082806b178a188c07f88ac820b01ac5e28b3f008901ae022851522a22f12022c045033a0fbc0358bc503b6113411785071f0a1414082846d048a19d4642824113a618bc7b582b917b909065e2806b089a1b3c32f90b3085a0daa0c1cf930cf504161b6806b008a443c11785051f0a141c0ce83ef178a076c22681050c5218bc1b583230d9a19540c18bf30721060e0c183b4820b14142838bc500d61134367832306d6141c226842d221e3e146c381050c8e09040c1c183077211a485e802686db08bc7c2819d048b1dec5e2422f808a067422684d909b608bc6518067048a289478f91310ce90916226819d09b208bc4e989c0845f1134022806b1e92067426d8bc51a763c3411786310c5e42ac26e8bdd0ce908be0ce88b11da101f6216865a808b09140ce8bc507de113452180450c52274c26c84e11ed6138c2838105045e42cc0c88286808b290c035824506c60fbc5e2819d03b6113402284e30a0e01f43678305216635aa03ec245008a119c28384e3148628940358363033a0fbc22686cf216605945bb836b004a369c1174045848a290c5128bc5210e01ac1f7819d03b6113426c84db194603cc0338069085a3bfc03e8f0d21a20c14200836d075a383441a8d430dea0414022865f0462091c0c88283051211c21d6caef08e6330c1cd88351a861bd43568ef907591006200897e80fb01ac1228a43144a01f2521c245033a2f1422688b113a618c431790ab09c122c60ce89c0848b22c452184e3048a06745e283ef1c221b3c3148e5497e7128c5f94e55a07e38344158a53171e194a706ce0d0cf938461228a4309c622c4282850707de2f140ce806b03b6113418283231ad70dac6a18d6b0cfa0e6c5778e0d968e07826b5c911124a25fc47190c31dc236e26a1c82b106a294c37a86531d2a3a12577c1991f1522c603584b11486141428384e3048a06741f78bc503b6113469288b106d60c8c36786cd0c5219546b5822e916310b41df83b5004a0e1411745b98c8e13821b6d09306da238a122c19d178a01ac12285b8848310b4458422f9c1a40fa0edc5a70081067628a8513115a06745e2863103b601ac287844d1e922bba0cec5150a2622b45e28631033a076e7c2824103b60c840cd822e833b143c0ce8aef905e1d0619090ea833b06740358d430962417c5e286310a260c740f1819b0e81067628a8513115a01ac5e28a4307de3e14577903f033a138c3188e0d0642076c7ca4e0d9f26408c750882a9bfb0a9c0128490833b14fc0ce4aef95de290a535c89f1c22226a0cec19d0c95290e03583ef089a11bc5358eb509623cac08f89cd207e461c2f28a429ad700946104c818b3223e24dec9bd11a5312e6af88fc95cb2b944b64bc59886405a5ddc63b0a2a144c8764b6986423fc25a0c44d137d100620089128c8f103c61445b9889a16e43234aef8636133a521c90d148624821f4c6d90d950f8e1f483e30a4d29ce4ba892706d2244a536c53512e929ae226846f1e463ad24edc7e511f501ae621806a8c8f113470645678f861f4a07fc4d901fe136a25ec2a305010db6488909d19023282122c77b1f0901ae03583ef207d01ae122856700d612f410384a706da11a43238f8509c629ac4ed8841151e19f41448a7294d725b449c88e50b162cb2323c36d048a138c0358567097a081c84384a70c8e433a3bdc31b14d5108e18d86cc848b29b42b3806b097a03a41b68f850ef6108c4ed8841151e19e433e82891ef200a47c98185848a06140e849db89c63a52211c56706da3e1425e806b14da421c0f5896d127225d429c858b12ae249c44988c710e6138c33c882b106220cc52987fb17e21dcc67485ff0c2618443858f790d9e194c1828163216e14bc16e842316291dee271877b1952276c421867d17e23de414d8b4116d129b61b684bd0ace138c8438a6d0c8f447c4208a8f0cf219f40f0858b0c8d29b6843896d10e6231c4ab893912ea244c49385390b1627e41bc882b106220d43fd86f5178a15843098aee897b0db47c284bd063601ac535c9c11cc618c431790aa918b25b44ab893912ea15fc5e244bd87de1b6418d806b0d990db60358567089a136426d88c5202e0db425081471f8e270470a918086db113403584d91c2a0db2238c6ad066d0ebe747891286db0db403584dd075d10067478d6b13f10ebe1f7844d0aca159c1b6806b09b6460475a846f19ca039455f8fdf0d9e06242ff8f71168e15fc535436da02e1134035836d09b6040c5dd89c086db0db4226806b09b201a465180651dee46021b6c3ef0db2113403584d900d2) (ReplayFast.packedGroup 6 0x31413c83cf0812081c1dc8027075e136c27183651eea142c096865f038609dc6a18e0c875f009c84380f320c63c7c32f81c304ee38344158a530eea19641d744bf889e019c2078d868977019c2278f3e891f0524020831b13821b34242c62f0db111b631790168293090402088ad02920f2619182ba840f011425f820683af030c753414982fe010412088ad018e28541b7814918d2075c02285ff07922afc14082891fce19f47c9882b1436294c24741d7808205fc12088ad03ae0526227814d029216e450a43c982fe113c1208041115a0b260818c2882ff05fc16483b587aa18e47ac42c9808205fc15c82bb8d9e3b3c3664245920a36e446b422f93a219f20edcfb11ff105fe0bf903e83af1b3c36686290db105fe022850f045e05fc4a78c0d1f8505fe0bf850f045e091412081db05762d1c1fd86790872421c022886b111644bc247891f03ae2e64420883b0f921f743df8ce916e62afc39e859706ae094400486e70f3a1c941c080bb09090aee7068b47115a2e64191846911b9076e0bf850f008a076a0ebc0450a2905fe117896d168e01042608241048a08bc4ab850f124e0aec164862f0d9e0c141fd864912ea25b429c8439210e20ac4198a2f0e1a1f4c5f88251076a13dc27d84390a7220ac3e9825110520da44498873118e15fc27081d7163e17a40bf41d790561c341ab81d700121ee426e43b5912621cc4638b7319d2075e1ab80090dbe1ec44ce83c903ae184c4eb42c9848222b419182c9173227e4472846912250b26260804104820114122822f12ae143c49382bb115a0c8c36686cf0caa17fc21c896d12ea03a44158831059228bc3fd846909760ed41a68ca316e6138c26c91050d760a1c150818911fa163482c43b592ea25b429c88c50afe27cc1da42bb92ea25b429c8439112621cc463897b0dfe19044c486010b0a0fec4158831105220d438687fb0dea416455682ba845f143c022804108da255c7e1822f0a2621043148a8f0cfa0a2414c85cd11e111b62878045008211b411785130c5201043678323008a19644208a8f0cfa19e414485cd0a7e372c73f45cd8d9e0c8c56c8a4d0ce63ce47b5422f8af608ba28aca530cb111b6122850f0082144c02285150482010431486cf064622b42f5867d106a1bd44158a2f10520fec1828975124e224c43988c70872421c5368f910b9a093412884f709f6064c47e85e91a7e2c543818ffb0e360d5c22f80a31c3a08c4119865f133a107423645eb8532064c47e45cd924e224c43988c7087219f44158829106a28bc37a8ccf16e63aac1ab8ffb172514564ba8927112621cc4638439210e15ec33c882b106220a45178a530e6a169c2d490a314da23f43f587d306d2179c1ae85e904a23abc22f870317521c6c59c801d0145144e36c86ff15a23262287c045048201044e0831b0bfe1b3436c86510c5218bc45681030a1e0b546148b1d072205b421b8469025212ec7f48289054219f4013882b1062308c51787fb118a13e44e38fbc8a1f040c18f82d089c319e441585e708721a9c29c87d304a220d437a88310ff628bc14c85e91d5600f43dc84dd1c46360a26ec829140e11b451c842a897b13dc58a42bb8d4e1cf41288e090d4e094436f80090e8a1ec42e681d7057634540c6447186fe379a236c83317e220a45038d59026a14b2234c0c10979119e00c80151dd6221a200c1991fd50fbe00c80151d6e221a1d6c16311a9064e29f8193155d0e9e1ae829e87370e6c6408978873716542c888fa86d70b6c4bc83618b2e24d216dc5910b2624da120c2410082011460b801a8483010419086cd0d9e18c436c423585be35d20cac2db135d010628a8513115a2eec0204105802a2ff202dc53d0b5a18da020c045202e18c4020801b046a1b442d28b968083405c2878045020a01041b5819500b609048208fc3171e210446c8a8f0cfa0a646fe88f0848304142878045032a016c1b5901700820d8412a839b048219f433c83a70b1a14cc5cc83ad169e23ac6fe88d2875b23f46fe88e4874f2e6414c88dd1bfa23d2120c255210e20ac41488330482294c5038bf1091e356467183a7124225d42998b4e874f0dfc5178a710032294c21c82090a721f4c1d384f91dda3b7c1f184f91a3a33a438582f116290e9e04480b504120c845cd828101720a8c472439ba10e219445588851286414c4a0891912920e6c33e8299053623bc6fe88d6873720ac4148a8f140e30ec2f685eb162a1f0c3e9847f04a20e9a1b0c045020a143c0ca805b06d6405c0208631075a10e4164839b0cfa0a246fe88491cf90b26415882914a6123c1648921121a3a2c4ba42c9a10e14e453984f9223d065681f850f1f4a011480b836b0726143c08286310c920d841648679032a3e4a164c31d1fd210e4104882b106220a44198a2f14c2281c5f88a711bce35646c68ce307de17941648d1d0bf217ec53f43ef816a08244ba896d1a3a0dfc2bf85e716d20a0414388fd05120a8c0c48f090e8623921b0d01706d6143c08280410a2a0d841cd867d0512025c6fe884886c3011480b8649020a0eb421c836b072608244158829106628bc5038bf11bce35646c68ce306c213e477685270a520f8c1ff842b026a26921b0c105202e011432483ad105628bc5388829140e379c21c8d8d10662fc4671836b072608244ba891312da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd944a542e7895216ac1c382e7083215d247bc5e511ed2af62ce8abd153d148e175852304cd2dde5bb88d69aeb395c646cf2d13d12ca66538c8d165222b26b5c041122935462d08ed29a8702d459b4d418d9a1b2c6a88d3b883212fa3f1c5ad0fc5348600d8715054a09cc622873708a121e643c87de9a2b06642d48c5716af14fc60d483f982641123c1c53f16ad07460658f97130624ec014878312de16040e845bb8b0216ea3c1cc13107d07464c184530b660aa43488acd1f2e24ec146816305de0aa4465889510ea345472881d1039a25bc118818906f20cfc3c18ae09a2b0bbc0ba8e4d0f0e32841828b3a9a231a4434785b10da9029e06e80df00fe029a0a1c2eb04c6099c12782ed1cf105060a18141050d0d5636f8355135d336e33985d908261772058c2a504de09c40b480b105a5126e343849a816308540584595862e3b2a0d8c23d0b2a06c23ebc06721591ebe27289648ef714cc1ab835f00222e7c21d86a10c0a1f5c39f91490d6a212c3e78e3f098a023420186e30f5e17841e546f78fbe1f743df8a530ef61bdc76c4b858d62191466d82af0daa318c74881c7170a341e49a85ef12712e167af84e114ce2b1c4708b851971336e484890f0d42336c3ed8a1f0d6a1ae46cc8cf5860a2f1a66dcb711206010c3cc4a6792d2299c4984cb997ce24d2655c30518ad328e3028f24992f10ec3724c858f7e2f9a640c451179131a648486e511b52f3656986cd1f562f32614c90f11a22fec48143a3874625b2611cae90f7e12ec24790e28a4b24fc0358524869f10ec76a845b06b2027404a834e955f186c18886b68a7714ec6904575893a2abc24c44d389a615d216dc2db0cf12bde2c8895e86c3110457b42db85b60d820e1c1c32049305e277894a982706642d48c0c981f0e146554c0d8a7a392a602c59511e52fce2ca88fc97c3257c48788e112f6058c274869b1b922c025eec2a31a252f2e5cb8efa9493169c5244bc593fe27ec6634af795ee27fa577c32106462bbc4564bbb8f1e20ea5cbc6b504361ae25c9c2a911ed2de63f288f296ef0d7446a46bd8d7a1ae4350860512bd2da665e83ba96cf287c3c78eb2967f215c5f341c19b0212b4092806d018a07041d5849e8e130f8c22d412d8cda093c3718b810e1e186c2ae40f78d5203dc0ab8309017204b43844b379a0e331a59ac4410d423012595c5a51a812c761558cdf0d8a0a02506ca0d0d1d2bce15789f2941b283434846478c8e252a55ac7671c0a258a024c65d0092196a522ca4516012abe24b814f0ae929fe04e845c94e71a8479b86b494cf10ec1ae8af308b504961588bcb1a26050c092490d8b5a2432521c5ef12c528ae3b88472944b22cc02088ca84b7294c517869b08763b6422d81f902320fac58a86e90e3a2894051825b1d261f4a512c0831d39156634d80811c7d10c611e8587085200740b1852f0fbe1f843a687a3102e2e2c1cf8559156901262188049048d065616e8194943719144b24a199eae175a245c48b0f9128563108eb093e716944e949d79f1a22b24e9c53f033e306c13f49d182ce395a4e3c6b9060a22c23bec163003a14a43ef872d0efa2cac06f49c3854a14fc2d288b1033e306a4d2ccb91305268e4ab84e91299243629f8c0e918b19cc0cf8b569163067c72b48798f46352a424c6b913f6379a40fcd7d008212ea3a2c4ef0f7112ee3a284bb12791ee64b185e512b91dee76a845f0ecf0d7449c474589762f82392cb3111b11c362d98a2a87473d844c18fb70d69081e2258d310746081a37fce6319b60b4235dc4a50896391c4f046a788963fba25ec4bd0ece260234cc5f1138512f61c981c312961efc353817b02fa23fc34c894b1196225443a8d7d087634e44b28241095a239c04f8c3109f612f2353c7bf12960e4c0e186a70ed21fb44f18adf11fe1a643378d7d087625943228241125212b4473887905ca260a353c66b0d33116c323c4f91305190660889648c7f11d41df8673089619546ed8e688c6f0dcc1bb899e8c0313ac59a45ed940a258c272894887570eac0154523935a0bb458a41c78b5a1a320dec36f182503c615580ab0966018c34881bd038e09fc29180f08b9b25ec274869b0b9a25c415584410a8217b47398ced01560b5c13986af02ce20ec13f878f0daa131436188188bdb150423d84c108a219d22f5c53d0b5a303a2e6c5c3202d16e635c8b790d69148e5a181248a3b2cac22f4515829e12fa289c0350f3a10e46ac847f17fa001c1c0450f92923dbc4b1450b8afe2d1c50c8ae089c3258c26ec5ef12bd12fe28e80410a45049e0208126891f12ec247845c897710ec21c894c894f257c6638952891f28142728962879f06040c881cc879308cc1838e1c876b20ac4148833145e281c5f88b731906149c1a68b36875f020c08c89a8815b02b415884b31f0603c21b2c43b12c909de3e08a2f0e6a1f741d0877f0a5d09061548ebd0035081e253899683b70bbc12a8a132246010448e41c39f46252a0a4c81f0cb903a67fc832103b5011616f8900808303a40208045003605241208c9703b505260748045003601040a48e350d9105fe2d68b6682933584074c0e9076a03a41208041079222b2074c0e912e603a481e412d8eea0d22074c48f008205fc0a48cf518d2113c37f83b5097603a4182804500ce344425f8a151baa) (ReplayFast.packedGroup 6 0x2ebc3e48bfd1822254a5fecbfd1bd52ebe51781390a8e006c4af894512f613bc21d80cb117e223c4378bae97fb15ec09c85470036257c4a2897b09de2c7421d81c1126a25a465c853306ba1efc398884102ea3b6458082d71692243a059c0c5055600ac09280b2975f096c22e46958d2a27fa58ec97b0d363d74020895e8a8f12cc0e0813905561a442a3890f015626342de45478966070409c854712a6112c402cd231c8a265a2a3c5470daa33b22a3c1c1126a04e44b4804112be25ec34d8547160231fc60846e7815642d22e6c0c50d7515c62598690838312d463c81c08a8f0104274895e894f39ec13341c18382243c4bd82ab11f204e44b484a712be01045c9801a894f05ec14582ef0b0622fc447886f0d3613a458082bf108220ec337824f0ed23cec3c785fb04ce17e4103c4c9098a04341a189a88383070425a8139150a081c4a985470ae1081e15584b517ba0c6c68841c1894e25f4020895f040e243c2e68953018a2c740e0420791f2248c253897d055601044af897b0d3a04e44b4828b05fa05ec220843b1c02254c4a284e3040e02f22a3ce3b0035129e491810b121e0ac435884b51a21089e22580c50556265c2b583ab017904e6113865909660e9409c87bb140e0aac402802b0ad602d451384a6844f0e942a38139145e1f743dd878f140e287c4be8953019622fc447894520aa35646f189351b5e3afc491822712be1a842728e3f172e33a46db8bfc82730e9409c86e7128a243c658893512a60d740e48b728dcf243c1d28953131615c62e6895e8273151c4be83a512a604e44a284b30cb20aac402802b0ad602d429f86750ae211344af45718d42331c574884d0d72067c60a456b850203bc0768b430152059209cc13906ba378c49a4139874a254c21c845304aa151c4be80cb111e21bc22d845f013213944af82271246442c351824d1d520c2c6d7804310922134425893506e22ba43ba8d590dce0b0c09c8cfe8ad313e45228eec8a8f0e944bd8547055604a418d85710ad215ac14086cf0a2a104460e457182520c6c0d0828101823ee4456853f1fc215c22a3c04112be25ec34d84e9124636e458088410ed21efc1268255074a254c22087e511f219644a28b730a8e2eba6dcc3a512a6173448742e78b5614fc17342bf857e097a1d2c2ab018a0e926bac5d90d86395a61fc04120892e4e2578d1094bf155400d8041172612bc2528a5f1f692e4e15490170b661a4252fca5f0b02411446fc0411892297c84890170b662afc0cb860f0c32186c61f8ef31726017c46f4c3f8082312452f83790c3618643079091157e065c4c585fb187e15840c48d74987f326c3fd8b9f109e30ec61f4b9386f2068c64d8b93191217ec61f884d15d217e424380b90fdd30fe43688bb111a326c35c913d15d217e4243813d0fdd2e4e64d884110762ba45cf8a1f090e158435c80b51726062461f4db3894a0fd46c886a69b37259c4998aed12a13646252870c9893065c567ccd5095e12942d68ad68fc718b42bb465989660acc75e41978036196415988050cb20acc00d8041044e31240cb8acf064a315a0cbc5ad00d2065c2bb87e30715312632c801b202e18b4567c2b301822932173c2e7159d2b5e0cc87828cb3364456b8041044e326c6248659203620ea56bc041044e2b5a6c8c01b15e6405a66ac2a91d7932ce0cc8576931b0abc4c64c9b8bc60104839432f9c620cba2f1cae70bc625d2022c0450556326c431802a993712b42258cd4979b1f3c783434f940a36cc5804045808a112c2278437069e17b47b08bcd11ae2524614ce8316012f361a785ed179a1b944724bcd869e17b46348bcd0bda3d843dd87bf0f1e21042628bc1078223246c8434f8bda3d8444f887f10be234448489051206244c59887df0fba1efc529834f05e21aba115c8e5129208ac49c4bd1848a366c4684245851a0a5c474422b9226172447e4045886e113c225822b048a011415c84938a2e3aea022c44f089617b421b822b048a0c6c594804517a21da42494bd18fbe21045e08430848b1b4436186c50bda09143ef8841086227045e0c821223d091636885ed060a1efc18d804513262f0488f88450dea2f341228918979b117422d809f16ed01162f68909120a30a4489804517a23b625e0c69b11b62c2449f499391ca2c244a445e38d4a258a249d08b05b240741268aff20562392218c97b11ca2fec49c42c79f5e3ea2115c22b0a32145c24a82c68457112c22786cd0d9e1b442f6822b050e09fc78080b505522f042f1838d8c7218ec456422b8d9a1b442258493089e32cc2f686cf032208ac31c8417071a0a0405a85e312f6239448988fd12720a3421845e39de22b9c58088410e5a326c2f18f28871b1a1c13d849e84570e3411580c71326127a249c9dd179a394c2498c959eaa3f3c4564493892614643608c9493bb27743618d0585720e245af49dd95a60ae2232c5ad08ca27723d7c7af129532ce46e895b12d225046dc8931078a139442bc85717f50f1646e895b1a0a242a1e1c3c5078530ce29e838b19652c2e29e8f0f1866054458584be9bab035c4754dcb86f239b4582482f905e0a026dcc95b087625026d3c0b9170123b647688f1160a23d26c6c91911de250417e89049b0f0c2c48e4d8391d6166c48b4d7d8d9605443644575915a12fc31889d886cb)) (q (ReplayFast.packedGroup 6 0x1ad450388310e6a13fc4b380590c2a29e4555837510da111424385fb0b2e1c0c6a7872301a602ea4b3c6970cfa20a450f8b971c8e25462f285fb0fdd24ce4de8289202e24cc53688fd05320a2c81f891313e61b6c4b6802b12722b0405689490036250c3689045024a4244826494392922ecc4ab85ed138924ce47b89bd0512405c2f28299051640fc6d889f30db6259c4d5802b126629541828951128602b605584b3015925462f28967202e114c00d87b909de2a8c3689045024a1a544a84aa3976627144a84a5592ce2afc72b8bdd031225441bc85610fee28bc0b382730dce024400d8943097635ea4dec9bd11ee0a5c6b249bd91fa0a5c47246f98b4e01f22b6c147020d0e86293852907ce15b2093c5af024d007e1ae85970cd62c7c0bd817d1a721be458a83ed07ce118c1d0809f003d218633c8a551aa9211e30c8a10904b0bbc76c43c386de320a0edc0772149069e04f834e80f33db4585407780f2234c03b81a70b4a378203bc077096a076a03bc91703b612b448d892700ee24641ae8eed0f7e210472a89271712069c4e1911e83b7234c03cce55124e01dc48c8b89034e270c551890080ef3134493807712022e240d381db1f2e249c4128d7080ef01dc48e844d0e2a41a203bcc4d1b1e01e4475890111a60a340d388611146220403b8189191a1d4c3b786f50362249c72a8847223a3bf4420883b04be19bc1e18ce7122e360c72643c38f1e248c03c88d3189a24041468b89034e155443088a311021b444de8929046608e4650830f098a0f0c4084c8d908a211e62689011712076c4934077834e249c03b89230b4a30348334079834e0aac03c90a482cb0a944078659096602ac01580ad81da02b442380c102c92f3e152819f179d31360d382a513e642925e7cc8d04fd2e265c48919124e13a448e874f124e39a40d34bb98b562f3a5c4c453221102ce25680b28f4f2c8c4268ae9173e121c3d38a9093530a347ed80e7061a26c20dfc4e91241069e0df81a71aba42920d3c1bf034e42943688ced037e010448e90a5124e13a40d38cf9122e23ac48f88d3052e058c00e8921123614a43ef872d01ba02d435d4921971230422ddc583154217e41a88aa50bf63bf472789a886a72ba45cf847f090e2b840458da6837f0d4c48d90a51caa249c48f8929034e14cc43088a3110206fc25984af11a6245c014858106f22bb45df861b105e2ba45cf847f090e380c570808b016a02e40c48b8113d223ac48085b3055216ea417c5fb0d1f21347108e470e1506fe4908353123624a448f81a71caa249c2c185fb037e2474220868f054a2e4c48b851f8e0a396471441bfa14a247c0d3892906a63954493844d1772262c1528a85037e147c626882e977317ec2c181a310c2228c44089011b1e447414585f918f21da479d8bb904cd31e6420884d19122b547238b971361248647587b785522832347c1a3124e13a472a88a3110224046c7911d223e0a2c15f8841107617e4337824f0ed23cec3c7820704cd0d4e4939067042a069e48c801b123a10ec347892919820d4c46984e502c61b9429489010fbe1f6c3df8a1f034e34d21a9c353095a0aac4938d710db60fd405943538d1e24a448f801b1232330448e88611102246c7398917096a0aac63c86910db623ac2bd89231a6a181411e884d109e21445cf881717e239dc3278deb1a3a0d4a347c01b123a246449384ef1caa24843db868f0da235c2347c68f0d1a12d42d888d31d0628ea3dbc2a5124e006c48e891909de39545e087b72149355e3ef852892432484852485786ba10ec42b845a9243006c48e8919124e13bc72a86d1122e0d7421d845b0bca1eec4908a070f1e287431186cb098a355c1e090a11ef939ce4e284ef124d39b64c5801a904b245c4208a8f16c224947368825123939b66098c48904b21045478b61124a210c5f887bf09d22f9c48c8659104939a629e90669cab249c070804110410f3625485ab1509069e21d84e508b6069c1ae8916834f10ec493839309d21a6c32488611146270c48f83cd0f7628bc3df878f0fba210461d84c50a4e1abc1f083fd03f2069a1e6c927087613a422d8ed508a60e4c34d864910c2228c66783570f6e17947a585fb162a2a2c3d585590f9e1f7442583cd1e662be451b89288ab310ec34d84c9098a156407d805907951ede48c84ef08761924420883b10861efc3c78bf11daa116c1ae835f09921314040810d1bd6149c07d83fd08561edc39d4baf8a020fac5d74e4b8bf212dc4d84e47861e1ae2722c60d1f1d38ee09b852884b728bc12d8ed49c6b093c04c82629c63199c335866f08ad38a62998dca9c2310a44bd4e0da29226a2103c00d040d08d634e82348b8b1a7c2e2448f88a6123a313d0490c4d38262f78e98875f00341d742db8cee0b6a557c6a3155d381622788c4973b18cc5ce4519870612ac24f42c7893e127428c8517058d37ae2728ce89b7304e45f04b25964a236a59ac97b130625b44b18939166a255a69ac6b51b5e427a470c13911c133fe69a88d498ff058c4724c1d929224fc48c8bf511ad302680889409447260c4bd8fb714462622584c4f9161103860708837124d1fe621c87f90cf92ff621c8a78975f10e4604867c8a8f35fc781416f82de0a0a0e0c0911d2d045608a811d0a5104e609c85470036257c0e0893512d2) (q (ReplayFast.packedGroup 6 0x391c24d803f207e096c81390451052287c8a280010b2e2afc41887fb108e20ac52985f9069745544a8425b80821ee42f18393000200fc81f859709362afc37985f909d219e452d882b106220cc08a8db10ff62fc47cf914906960d4c6b2825b18e236140d9854c86a700fc81f8597044f13a459642198ac208642ad41c5854639c20c5c6d70d5d00fe0c58f9f0726000411381c5008a20146b28227038a36c401f87b9193613a46144227807e1ee40c58f9f19360e4c25284ad18e23594502843b02c6069c6d882a50dee14a20e2c03f0f72062c7cf8393000220e4152870d11ee24cc0158ac1024a13a43be8d64807f062c7cf80011072006c22784a5007e36cc698847511ee24cc2718091044e07146b28163003a037c3968d56844f20e46d984a5044e1a9a01fc18b1f3e0e4c000801b094a00fc34886bb0082113c3db8a8504f2035c0ed867506ce3274588418b89360de464d839300022afc0c58db1054a0d4c3dc8441190613a40df87c902c6273c6b28c71015a03c40154353831636c4152849b06f2326c0008abf0de6010400d898b208a35943d3888d117617ec2c08aed177e186c52f868f11ee1e8c1a9801d1671062e24d85810316126c1bc847b19360e4c0008abf0bca1d148228d9b11be16ea3a2c49b06f2326c02085bb948a1ee20c5c393000223dc4998ac11142005c0c58d65003a0bbc24d83791936000455f86f30bf220e42f285fb02f622ec72685bb0e961e843fb81b9073e1dcc118841d0bfe19843688c792089062e47b849b1142062c00b800107262b0449982ef08f6326c55f86f3107217940bd88bb0e8a33b43689045177e20bc3b48ae904be19bc582474580020e4c56088f7157e31c400d84bb0e8a2f52450c00107262b0449988f709360de455f85610ffe1d4c6a6825514d61ff43c887f7154a294c17786f30bf2372c701866f0882111412f82610f723b1408d80411d364112356c14b1141045627481148d1310ec4e74115905620a44198a53140e2fc435781f90f9e110424181150a520d2c3e984c9026a022458a82bd1fe9168e27a8c868937000483f4221888226620c9c4b31565036e11f833c80b332246d8400181b63e7c0c9904500020674499822100b240fa24cc415081e136224bc38b16bd08863448b5f1072270c6d885a501b63e7c0c9902700020e4c1b78a451441067606d868900020e4c41c85a913e626ac1c5419381b63e7c3448001107201042f187b904420c141918321063622b41fd8643207e06742d489f303260dbc33e8829140e320a0cec44111ee24cc5bf819d105620a441a8a53140e1bd42418e95026a1ab419c42219072190c02087b90bc6036c7cf8001207e13a45c78a5b1aca36c41518fcd050223dc49980b5164e2dfa06dc6890442036c82286cf07cf168c7be40db8442036c0638c5481b7126c34b8221144e0e241b780011072067c456828704fe082405a8499018a0a242bd85a50b52359481f88f7003a2dfc06d8831105220cc39a8a1f15320e7c06e89b507ce2aa424b449b8d2e088451380011072067c143827f09320a242d285a9207e29ec47b4497822625420cec8350dea20ac5298e951eb61ab41f6819c8443289c1c48305044222b41919045204e2a8c5138389044222b419183190d1200041c98839092e066402489670da5125e5138389044222b41919045204e0c64063830514a9088651383050d1220e40d08321044241148138497154615cc24c865d0ce60a0c24d86d2954720e42d48aa30b4a40fa551c93311ee000453dca7b16fd125e5138321208a409c18b81a1060a125c52ac283051220e453e903f12cf270c03b89671b61289e3448b5e93e716a46594689907227cc4e185a50c5241142ff80010726311c4258a530d1213a4510c7b91c0a2f224f9c8390c5241142ff8001207e165c7828678935714fc64f4193832624ca000ca9b000227ca0cec33704662542045c62d114a15da000ca9b06de28844d58f9f033a24cc6f180cb207e19f44148a1f140e320c3dc8041208a409c35c848708fe00540458001027a02ec22186df0e4128861b78a9b13563e7c0ce893311ee3594510903f0cfa20a44198a8f140e2a645f88c831b7e1ee402090270ff230ec243847f19c60054045866b088617ec2fc8599175200f470d8b1e944326ac7cf88391936270c6d88a21148a289c3dc4a45888213a486b847e9443326c638843909f2291458449f39072169c5ae49ab9072169c7f1419d907206743149027208a17fc07f82a9207e0a24510867c833b20e429f8e2c81ff06647c685a718ae29340a688ad0c5a0884248819d01fd259e4b389ab0f7223dc12682e5056e421c49984e902f60afa4d5c96704aa010406b496792ce27cc822496780821ee4172824d056e259c52a8f9e92cf259c4d5828d1ac9295602087b91426210441c908708821cfc2988abf0c5238b24f9c71f09f231c427487b9189220e42d982b7210e0aa42b88d651b9a43724d5c8390b66259c6b28b6d18e226462528f2692cf0fd441c486d92663e4c52c46438b4a1b446eb86291bee297432d8323081a22b2269c4ef04b5127606b81da89330e241bac0c70c85034e069849d0932030c29f84d281a719cc4c840598d2e19f44148833151e287c5f88c3b1a2e01646b4896680b319f41f6883317e2338c34b8829143e) (ReplayFast.packedGroup 6 0x25b43a783a3087614cc426884b0fda1efc5cf873f0ef61f3c6258ae508c2132426285f102f20d1420180831be518fe4bb8bdf0bda12ec42687bf08ba31722e6cf610c8a03821e6c6d50f2d088e5b9834d0a4e195c6f341c3838623fc11183cd12de173483885b110da009c82290950b6221b448a898305de12bc345828b0b0605ec31f834d1abe3cec3f988410ede097c33486af1886269231fc63f077e339421686ff0b2a190618c88ac8b9b0f3447f8223122a260c00d87af129625bc2c188cb10ea225441b84a782f60a2c1778b01057e21042fd824f0ed2129c79d43cda08a0f340e185ab033e30321e6cd4512fa070c111891511fe378c473805903b60b6444c87e48447070c11183cd0386088c6588bce844725bc29981c3054a088c4c18b931a22252c40f801b0f5e20dc25a89cf1706239a148c7df0fce2ba437a8c8304b6331c1e4911284470a940e184a91a21070e4c18223122a070c4e18df08387173411189150386260c36e88e702c624ec4ac896f037e25942268715187d070e4c189591276070c3dd9071140e270c3204223a08a23fc36e88e7052224ec4658875112a2b7c0bd898304461fc43b683511dfa17e42fd870305de393c3714223927617344ac88ff0dba239c56f907112ce00744fe8791073e10744cf853d0b4a188411185d8933f24ec2e6895912de2c1421b871492cf0dbc1bc8b2b12dd20de4b388368c8325bc00d86408dbb032c36e90711296173449d89830c8e267c4e1891505de288442091271db2286a510c915097b12f449d499f9306252c4ac88cb10ea22544b7801b12ca304426987c88dbb0aac01584b30efa1b744c18001212a15ac060854122a2104a36ec86d0b7a351401584b3055617340cf856b04fe03047e98b5f071631444ef87d68b9b1b744cf894b074a17324cfc6dd08a602ca36ec99f11ce23fc36e864700ef01dc5c146dd91ce24ec36e897c80ef260c4a58a2f14a6362c531891500ee19144b28ed90ee63b52505c0910dd927be54f897c936b0e743d487331357058c14b80dc933f112c8bb46f38de61aba209c67503d2104c66d899e93532a1448a44138bb2177420983d6933f32744cccfa7059d259e3228f6092a302e405b899e91ef2bbc5e348df95de3f32245c48b1bcd168614b801d0b42058c2148a9913fa2fc406f8d4b17f6024459944759ca206641548af504fe080477241b3889612945b781b308e921e643c883912f5228672389fb1e2921e630185ef12e921b61558570900b38e466347d988962f2228ecaa1145e14742a947a189ca32e23bec2b101591d3e7db896c8a4b0314689816f03d23e9c28c8fd70822177a1cbc4dd0e8a129425684a90efa14945bb84a5095212b43a2877d0a4a3d842f7897d11f2251400e874f0f7e1d3476a842101220a94376827305ae05d476c883b1086287c5f886b90a52149c18280d5072e28a472b474f8fbe210442686af03f21d3a3becf611256235459887df0fba1efc5298e651daa1abc481877381221bca292c77311ae01ac4a288ef0a4a168443c47739ec210ec22d87bb0f8228bc3df8a1f0e6a1f744208cff0d5e07e43a788ff1b5a25f23a7c15916e2223c4378bca8e8b1294502844f1792006a386c53d18cd1bce16b86ec8daf18842ec46bf86ae154a353ccb70afe304c4b746558b5e2bd22bbcbeb014909ee4f78387077a09ec32a85768d1f16bc56c45e38e9e19122ddc6a10c16346a111c2231c26197a2b0ccf1198d0c7636486cb063a3df224cc0d70c8a076a210c95f11c239944874417823e15b21fbc60919a50d4e6be8e7d11590d2e485895b12822db446e4231a2161ac480441a78b5a2b6202ccf11119207a46288fa7115a404c62a403f8c5e1082000c839007e2a6c0eb903f00021b846b240018196069c6388163000200fc54d81d7207e12bc41c85b119f2411402c852909c613a45b78d310f7212bc5428bd680b3126c01f8a9b1072075c81f85b1193617e43ee87db14a6287c5cb8e4715aa254454280588003075c81f8839034e31c40b1803f153633e4822849b095e16c464d86f30bf23e5c54288f7126636c4000841d158a14b444688bb0fbe1f6c3f3817b0ed2287c37a8ad51dfa391c4d4400183ae40fc41c803f1536069c6388f9f1f2e16c42578a851b620bbc065802711ee058c64d8001077a30841b78417148a197c3dc8231089a1f6424c86bf0f15069e0eb903f0002114c00d87b9087613bc64d8abf034e058c6d885290fba0a944e741d78ac2075a12dc4411e29075e1a583f700022afc24d85bb1f260d4c41887fb229220ac12d904500821ee43798d6509a6075c63843f78bf20134027805112a10b867e8833e83af00042dd83531056294c12d904500821ee42f1803f15362afc37985f909d20454580886d1d2a3e7c3b88db105ae075c6c2854d05c20fdc091850883af3df46d081d7115916ee12d904500821ee427485e3007e2a6c41c8a5b1b6215846b282ad004a16d41e7456184b6411402087b909d22e3a1a5c49b0afe096c82280410bc60bcc3dc84f514ad096e24d869704b620a450f91451056294c2fc8ad51c8e0d2a2adc2f309fe29621a9c9330305096e12d8bad18e1096e01f8a9b000219e47c9867d05120a6c1478d651b6212c4505802501563e0c743403f84b6409c822803f207e165c33c8829143e)))) (q (q (ReplayFast.packedGroup 6 0xcec1828bdd1005092614b8897009a013c0178051005a00c40d78b4d05ae0c9c16f8b491146092418d88cb0d2a22bc132c16700d9090611a889f0482351c79a82d7060a09264e88b4884831db43c54235809a013c0178051005a00c40d78b4d0346095414582ef1a8e1e1c3a6858314d506de33c84e508762c0a0d7c8c7035e06da112c2d7152a351a0dbc02f00a200c4027802d009a17943f741af918e22640db81af118e270c44c41af918e226444f88c7044a30340c481af05de29843c4828b1a8d06be0bd807300de0a2c0d741b79186166414c822500e601bc33d883114c206dc0c48c0c843b18840a4c5d90cba052410e8246844b231c11282350532230a11ac5a5113108962bd81a3044a08d453542258af601cc0378225031206dc11ac76d0ea1089611288c30b56229c2d288bf0af614f40378075046a1d443a689fd102a0e7c1b785790bfe389211ac225118615ec6bc857b0b56229c0ba807300de01c403a8b491cae27a416b8305029a07b41b7839f0f521bd419a42258af637444188a611af215ec2a8867f10621cd472085a703ef22fc0f7c5ef118d07b629e8fd30af1074664189528387258c6418956830b260c8488ae482231a9c2c8897c81fb162c33c40a58a7a3a7a030c831168d016e838805b038616cc030894b0482191c1b280a5218226a2052c1c300b60292030c1c300b60184052c2b3141901860e188e700c2074448a4061838616cc542805b8386018425988e701fa24540e881c3055202940e18d4500b6018425784b30b5a00a412440fd838602942d68061095e12cc01482af15e6351402d8248814b070c03084b311ce029448a81d11a8a114c56684af127625bc0b18c4312ca30445f189ee814b018425988e702c625bc257893b08a62b344c181bf12ca02946218d44814b018425784b303860abc01480778b660f3a030c1c3129601842db84a9096a207c47386472182245403b83cc810b270c36a817e80c3018425e8841130617343238b0080c324ec4a581c3121a25bc00d896506ca1ebc03082d70c7e3214420406183862454157822480af01840428a530d3a0b9412682b71426152402b87d2811f0d3423c4061830a023c0308981154a294c34e82e504aa1abc88082e2811f294c34e82e50d5e02143ba824d0616369408885490fa6130c02bc08514a607dc34e82e50d5e0fb44cf800f0e0e1d64374873b0eea09342f281d9011e03f402b813b03d90216552824d05ca0994529869d0d5e046c00687cb03de11540428235051a029211aca530d3a0b9435783ed133e1c742fd86e883df2a9412682e504ca294c34e86af02360fb400687cb00c2267c3e981ef052a024c4488e8883df093400085c3154a0b941328a530d3a0b94357811b07da00344cf8775049a17ec37487070e761c743ac857703b213bc529869d1aaa0b943578775049a115404c87d301fa04ec2ea8da50de607ba0f6c1ed0ba906160208061133e1dd45528a530d3a0b94126818512c221a41668c890d5e17ec2f283ed09f226bc38387030eba1d6438d828f162e09842a785770cf62a2477a418594a637d2030c23514a600040308775030a1a7417286af09c610442f7896688231b4467c8a1d0c461b2c18281510baa074c2ed8cfd082234c42ba423580c208d452982e50c7d06160308a530acd018611a804100c237c4020883f0385018611a8041030a2a94172824d003611344b8846f00c21a424b8c2351be212cc47381d10385259e6fa895e8de7015c07e45678bda2fb211ac77514a61a74126830b1d3617546d281d30ace000437989a5046a250400d853312ce24fa11acaa50fca1ac412a82b71baa0c2c3ba8a53000225c4126844d046a36940798e9b09c639d426085d503a6159c4d2811107da04fc4cf8aa515421a741728255056e16cc4c88daf10a61bd434884af096612fc5ba9057026216042998a0f0fa62c540478afa8d231a44239828918f525c65298e9b0eea0c2c2ea81d30ace00044d28da513762a9434e824d04aa0adc5bc897119f526ee2b389bb132316cc4c849bb8ace16cc1268a531d361dd418585d503a600044d28da502220fb409f899f15421a7412a82b7134636bc426885315d22e7c37a886d1f2e415c5ba83790b0230442998219090e2efc507888911b602e44d849a58a7a1b5a2b3c24d154a0b942b385ef128a2bfc470456794a63a6c1f6877506163694088824d027e267c172869d154a269400687030e362c54040809109c6114c5b780a5051a279c2a485ef111e159c4a949a584c20a342f788e0933f294c4cf8df51449267e03980710d3a0b941858a75067525c6299896789861f4a44cc5ef117d21e6419876d97e2338a379ca531d151b7627a8a588d1719e44158a2f1376302c7f98e78830b01040e182a90d1616cc41f801b1f0a21b47cb88e7005207440c289148d170104838465785be296231fcf61134a1abc4c14461a08e446414040838daa020c2548ab08107195c2f686d50b9a070c1e68cdf0af616ac1d48c5f202e118431f81630b8602446e486f30105195e00d85ab0799118662f81c30036173409c895f12f613bc23085ff10f20a94622871502d23ea2230c97b03861c7c0ed896911f2160c09c86b508d6179442682d712e22e7c0588b7d0807062472e41799cee186c186847c810721cc47e897b12c6) (q (ReplayFast.packedGroup 6 0x1444884670f2220cc33e8885000a2244001888b05320a3c43e887f03263f3444184010571064e23d80051122119c3e6873500a7004c00c85971b2500160298a07000a08b444340538e52000c4458053110616ac0098015032621fc658887b135621f447b80848327064c442872900a6220c001888b002a2d2c6f1887a83271ca4001888b00a6220c2d58013002a3e5c436887d00ab26ac43d4053803200144438015090e1f3439a80530726164c5a9405383ee001444380031116004c00a8019111e014c44a80410da233bc44481930512110443d84810fa21ccc6944053805a0014443800311260154029801510aa006434b848715d21f7c4268d17188e30ec2fd89af101a179430e41f7910a0d7400288870872005400c88931dda1eec5038480800b000c4458013002a00640028d67110607dc43d822510fa166c165888506ba26d2165c1f710f6089443e82970006222c0028d671106166c00b8013094a112c559888f171616843a842258006222c0028465179107de00183a511150016001888b1126001425284ad0d0e21ec0fb8cef1bdd07de44988850006222c44a85ef111e270c219887e800b224c112888f0da22254001888b138621fc0028889089e26fc24d40058006222c00b801309d23a6c42088430e9a2fc41d28cd510f6009c43e8bf9201e10742cd8ba71105000e16580050006221c0fb85810b06220c516887c83ef14cc00b801322921ffc3a982cd03ee45243fe89fd059600140018887055231bc4418003110e0b2c00280130032293c6c98884859b0b2c43f91490fee2a840028003110e0a9455882cd149e12a40ba888513c6220a166cbb3054a293c62240dd802600540b180dc846b0a9c43140618ff60182002c2cb046a001444988950006221c00b801300320b3457087f70ffe294c3a98e9b201e1d143db887c859b000c443857b0b02160c441887d05522e9211ac005112a000c4438017003221fc11a860f111a0b3457085810b06220c43e84a9150d0b3644a87fb109e0b346d78880859b459c449423591261a5c29980170032307c2b1410f8bb207a45ac40058da208944474003859a000c44a8005021e1b442be888e821f08d44448441002a006400284890f9228bc0018895059a15f42c08583111e220c43e8c2f19f21a4c449887f110a2c2443d4005859a15fc44840038032005c11a88890882005424487cd0ff62a443e487cf14a61a8402a80050006215444984e9098a132435785fb0bf2043c43b42cd846a22242208017002a00642998e6e846b08d4165c891002e006428542358aaa006c0208895002e006411687cd0ff62a44621888c845b005400c8486844b17bc44941f7a01e21f20f7c3430f5a17941e541bd89ca24f20d7cc69127d069e3eb8325045a30ca03ac96d1812452a039c82119c101c6332855c80df019c4cc40518f620f2a027ce8d0bad013629e8633034d00c62808ccc805f00b40058013136100b603788c3035e01c4459801b03ee0134027802f00a200b40188b4d00e6226c67187df0f463e5c4538581059501c60de88c703ee22bc026804f005e01440168031035e2d3403788c300e6226c038807509821a6c274852b0fbe1f7449087bf14a6229c7cb88ab0d5e399424782d71416227a0dec1f7115e01bc46181af112e07bc00d88b31156231c277804d009e00bc028802d00622d34039889b00e201d470589210fbe229c3df8ae90b6e12d40128eed037a379a0f7c06f118601cc44d82b303de22fc2d9857083ef01bc461807311360aa403788c300e6226c1128a510b6607da112c1af00de230c455801b116608d411288a6846b01bc461807318c6226a112c35d009a013c0178051005a00c40d78b4d0b0201cc03a84e504ee2f9a0d7c06f118601cc44d81af118e1a5c67a807100ea324c35c41af918e232c03788c3144a1a6c27481af19de22620d7c06f118601cc44d8289055e227c764823480df21e4037867c81bb2a9c06e406f851e227c14d889700e6226c03788bf044a232c0d788b7052b06647e685a915de01b43c1422580de22fc147889f00a2013c026803100e200b403a802f0a5a1f6c50f8225035e2d32112c07311360144027804d006200b40178fcd18260c1481a87ee835f01c403a81af0a5901be112807100ea14b43f0859100dd089643c828f113e01cc44d8051009e01340188071005a01d40178a25052a22bc29687df15d2331c05a8acb04490a5643c828f113e0a6c44b807311360144027804d006200b4017806d033208964c48b4c80df205c39a806f1c4906be41687de80df17fc039889b00de01d43018605117622dc0cc853d0af22b641b785af073e229a031c18100c501ce03988c305320134027802f00a200b401881af169a01cc461858d13da01cc4618295113e0134027802f00a200b401881af169a1634112804d009e00bc028802d006206bc5a6806f00e6230c2c68d7902ea01c413782750546024444b8a9d0d010a56026804f005e01440168031035e2d3403988c30b1a068c12a829510622984535429580e63744461407380e6231a124c0c70d750906015877c80e701cc44c423585de351a056c43b0ded01ce026804f005e01440168031035e2d340d1807300e208d444f824105120a5c44b86db114e00ac2c780ad1156006c45982491db2210442287a30dea) (ReplayFast.packedGroup 6 0x31821fbc22d07ed0ace22584a51a62208c284422382fe24fc1118d9109c1088e111817f127e354c49782af129a13842d986d115e6258c2b8805b12b6236c0b1858106f21c7c29481db0fbe2e7c2018ae0844730bc270417f87f2236c1118693125e0acc484817f185e2ecc4ad86c912bd0ace1fc88db0446258c15984ad071e1372159c2b300b60fe446d82230d2624bc1ae8453129a12ec7ff87bb140e1ee402686f685670fe446d82230d2624bc1ae89631ebe13841c784ad0d59088e4b183f911b6290c4af85b30da2016c159895b15e6242474d884110861efc5748bf10aee24bc25a80d3044515de4b18a4312be1b4402d82b312b62bcc4848e9b10821efc1fc88db06ba0e947ff42b39486257c368805b0b66258c1fc88db10d20acc49785fb0bf215dc4848d81138a25322bbc35d1d3621043df85768567290c4af83f911b60acc36d422384462532364ca3112990fe64b186c9121221a42f7895f168a2bcc02d8f6112b617e42fd8b310fba1f6c5298a1f15aa1c2c1fc8e470d6e186c19d47c3813e032c14682ef176a2104580866916491b2604f87c3125e30c436489628f8709540658453199212ec63446c98f7e210426e8e9b1aba016a356c5691299053e0b18bd2807f076c4ea803f0d91025e18d8097029e1ab23dec43516091ebe18d80128f5301a403284be8f17390c1b240bf82c60a5c4d580bf01bd1e267c38e568f0725b446e8d0111e90c9683683248d772dbc04891590d75012636889d90092103432d42418db60902267c4cf07950c966ad83248edb145c6d0475188962c6a3a2c0690c5e22e22efc53d0c6a177a267c7ad073911be22588c4884f239463f801d0c02029a1ecd16912290b260ad823684d712c423c40e582c60a6c7608680815f15042ee40679f2619e2023c103008e43c418c8e62808f011c0a88426808f113403382c902a2133c6d183d9008e040c16a816d19221134081900708ee053c0a880af04d60a12057c44d0206401c2378477029e054405780e5050900b61418281031200b20b9c1e902e51d0e0b0815b0e1f2bec112470b8bf63d2c112470797e2088a028c03d00a11c0e0b485d88e030f3c1b246f792b62c1449746f385da37fa374c90708822422371c533128100b6182802c8d170f34112447d86760892016c47d16f9000e001802d0d15007e001802d003d134e001802d09a50a4601682908dbf000c01689508743000c01683a08b73000c01685b8894f00b400184a687ef000c01683f68d4f00b4001882e8d3300b40018e4a840f000c0168206832b00b40ca4695805a1a621aac02d00060d52291c02d0006148a31bc003005a18da0a1c02d0006050a1d7c003005a0eba348c003005a29ca096c02d000604b2289c003005a144a33fc003005a39e2082c02d020918fe00187c28c0700b470645d5805a20222d0c02d139105ae016800302d508de001802d046d16760018ffa8b2700b40018c6c8047000c01680228b1b000c3a143f9800600b41fc4577805a000c68f40f5800600b407a456780063a4a2b1c003005a3ae22a4c02d1c1114ae001802d1021142e001802d1995111e00184468a0300b40018e808987000c0168ba8897b00b40018f18895700b4710449b805a389a240c02d1735119e0018d8888cb000c69c4461805a34fa22ac003005a35b221cc02d000635ba219c00319751006016800319ed0026001800887df000c36f43cf80061b8a1e6c00313590e76001802d13390d96001802d0e1d0cee01680030e1500d6001802d00690176001802d00b90b8e01686e8859b00b4383403d805a00f2165c02d0e0508b601689ae844b00b458a41f7805a2e020cec02d00061c020c9cba11ee503761bc877880e717944a48a6d0ece154a00ac283002a09fa029c6cb05aa052c69d401793d2395c00ac3230191004e0398e54800b1e741c04003800a2244001887d053203740028891000621f414c8015000a224400b80131ba216644188a611a9a06d443f81750dcd000e001888b00a607da02acc130339014e002889100a6220c2cb8055000a224406288870cf220a4503822c80a7000c44581990b5e064c1c2805310f60a9c5ab846080a70014029889083ef00144488a4d05120a9c06ec0dd10f5064e001888b0b5e2d7200ac0051122005402ac87b00a70a6c06e401580aa005443e88850006222c41888290e6a281c23380d311060014029889080ab005443e8885000a2244001888b00aa223c2ce888301a616441f74055800a224402a8b611105015600a887d000a224433e8003111616a40028891051e21fc0cc8acb1bfa3e3488c4015800a22442cc8014803318b47dd4015910a001444883ef000a224414c8005112219ec4188a61002a353443f40158032225400a8e1711010056009883114c220cc54c801503262f7402a41938006222c00b8013062e0c644568b8b0712223c3168b5e8033006443e8005112208946e88017000a224400c887d0026064c44382250006222c0fb88830b3220c453082cb0b4e2e2c44742cb80063f8c44541f7803221f40fb8225800a0a6444841f7910a07dc00c887d0082222421d800511221ef45bf40d38b5e0e1c25580d28033064c443800311163f9444281f70082222421d80051122004c00c888306ba116c3e087350b2e0e720fbc04109ca22220c9c47b110a))) (q (ReplayFast.packedGroup 6 0x92e25a8de0828707fc026805312da25ec2be817f0a6601240208873174a0a2415582a9054a239448983b1042a17b44a48993013e1cc43e2876f028507fe029896d12f615f4299804d0092010408f84370cde110421d895712922e94254876d1f2e0a247cd82a50776244c1d8836f1a4e1fdc572417f809a012402086b102fe23940ff84a9095e17b44a4881f0dca244c6b0879683ff0134620901682ff012457c88bc80a7014c29e863302fd014e02986d1117905fe0268dda80a70134024804119ce359c2f6894912ae014c4728797170e244a029cd630091013602485b1202e01242d5896d00a6255c020811f0882013434285b711fa04ac489817f03b6004c17e417f8082104a095c0410e2a05fc5a48273015204ac18d8a650ada063a0bfc7150ce605a40b38d74815319cc0208b4904e604ac83e8b59060218e40ff83d70bb9014e02990a90091014e02686850092014c38a844b01521b0436186390f120a02054c5ab0e2a19cc75887031a41014e02485b112f616ac4b685b70af60e4c02985ff0c0e182404b8eb1124d025e47e891305160ec411e82b705b21f940d2876b154a0c245308785067606e468789b280a701242db88fd12260a2c1d8804d0d0a1a0c2d8897b047a16ac4b6857b10e617cc02981db034a0b643f28309060e1dac55288170f0a193c19f81610865014e11e85330a4a04a4013818903621d2c3a4874d1542279440a85530abe3194327404d809216c40268b291179013602485ab0b620134493831b084635040f48052809b01242d58cdf12da255c4728041023e110463f85b10b6e23f443986a905fa244c0bf82910a1d01260268d5d11fa025c49c80a912ae010408f8441009a09244b6903b0b1e1f343fd824b009217fc3119120849318a46fb87a90091025e49c80a912ae010408f8441009a1b442bd85b30b4a23f44b6903b0a66431c71487d1184e062439985ff13b2025c0ed801305fa244c15289e9016a030c4728dcf1285030e00e89aa8153013436880a90c5e18c47be8c9881530134368849306a50136026893901523844020811f18fe09244ab84410185092602080a9049209de10a9016849317b44a4842d0861030e3de8956809b405c4b680a912f6013446640a992f6010406185ed129202a455a8a2f0fba2f0a054c0a912da24e44bd8041018625242f68e111272161c55a87670be61f042f888171aa209da061d01701520f442a080c3200209241c640c380820acc69883f30bae3f2431c8f7d115a030c4f043d1927225ec054896d0b0e3844020811f12ae431c22087bd182205840ad87cd15d21fec3ef8d1912da21cc57285f307ed02a64bd842f096617844ba853d0c6640045ce85d907a234c405443d18c6614f402083f3143205b42bc40a98a7a11e4054816d03be012c2bc83d1071510be49c8949008217b44bd8b71085b1f7c3df8ab4882f0ecc23c4411824215b21fcc5ef1b710efe1df86ec87930b5c16f86ed03b60efe18d89cd082e29921dec09901421a2a169cc43003502fe00e83c9047202fa166ccd7198224a2149c091011d0026336824f0aa6002470d41cd85260732137c5b5085e0efa120c2cd0ec108e6391836484030e140e7c42d077907362cc817b147905160e68201039d03be65e8515097e0514077417f95621e5c67684af094a2f3c2de411f92c6047c26e410f8a82043a08fc7b902fe23cc08f890912c602c436886230d9608e418d81da84730a2c0bd881b1c021d942718a051406104208fc9c312b6258c05886d1023e05fc4798869048216c4497826f03b6004c55882d311b608e44a684a50bda3a0c531423982c60a5c16f83f909fa13fc27087870fbe0ce419f83c91b820c2411c847c89c30de400e85330e5a1e8c5cf89ab1a9e2ce410c86de87f30b7c5e942d384de076c0bf82410b6200ac49780b112c61b443be8bb3127e17b44a6835d223509be058803f8da20adc04b803e84832bf4058411f82fe23cc602858312be256c1fc817f180a257c05888f30b3624bc57c88db19f217b449f87c312c501be138826f02d20b4c037811f020d02c67b0817f09c2076c06b8a4312be02c449f817f0a92236c15882408a93016c4b184e103b605fc68088f289c31ee427084138a82104a270c05b1486258c4af80b1127e270c2f2895d054a1c545c98437089625348af89fb0ded100e19d8694835f1dcc35740b188a606bc4b1840311b6016c41b85ed02fe23cc3e1829702c62b8c48480b103b5062e1cb908e81630a940bf88f311b60a5c2298c450bca257405882d70316059c60a440382fe0aac05e85ef12be16c405941af929a06bc497835d08a6258c2f68837138a15a4270895b07f3270c48442af8f7e2ba438341af929a114c02d8869035e256c4b188370a922c8c62386b912ba17fc7588d86835f114c25d8de3055e0a942f681ae855f378c2d584530d1a12ec2f686d5138606ba111c5ed166105fe11185ed02fd088e11188db00be16cc270422384463d142704223844624240658d5300520abc03b84e08447088c567895a84471384111894d0a6621a4368896300b63d841778d0305520c1418683f904fe16041bc8bbf03121a9c5cf8ae0844712944b185ef12be1b443db417f89c23d14111890902fe24fc27085b30da2258c02d8e9b10862fc402f8b3111b50fe633b892f107a) (q (ReplayFast.packedGroup 6 0x74c36b897a80a7006c1548197038e304c36a4047854a002400d89c3009217344a48983202e1c344ab8bcf033e09fc4f48305018221241b781ec805f00bc4bd403b92ea29b47158072805f25242f68b3f00a5009e02480090b9a25244b6801b0a6602c421d8e36801301244c180091936310c7af4009805e255c023800912da1294024816b0f6e23f42c18143004e31fc4c185b1007608544ba818518ee2b1201dc0490f6e050c63f87f70ffa2a845f88c8b0075011e0a188e5005e255c25280490f6e23f414b8c7f001225b44c18047164608544ba4047909a21443968bf116b61aea017c00912da00bc25789390b0201244c18533177e11ec863814311ca21cc02388fd0126062402c4093855211ec7974059801225b401784af1272160402485330fea372c2208c4312c5011e0b18581052e007428087db0e921ca43cf8d7f0186037c59c80b7017236ac0fb84c3036900be0248983001225b40b58649028623944398c7f0f6e23f42c18179005e011c3ed8a1f16461ae44ba91612195011e0a188e500921edc47e8297001225b42c18c7f130611ec43985290a5a138c20e803b1272431c00e85010e521e7c06f82931b5100ee0a1802711fa00244b6816b0b6239ac542834d0762357a017c7e90fe2287c2808bf11c8e0de4049400982d6050c47280491306169456788fd004e00242cd8939095e08044078ce7054a09ec48989571342249c01d802f0ce61134058819f1f4e15cc62a85ff1a8500be0a18acf004e23f4004859b127205ac2d284af19ce01244c188e5040231fc407828904f60a9448983b11342249c01d802f0122026c439847309c614a43ed87e700b2287c37a89751c8e1ad40738400805f19242cd816f01be03640d680b5005e35fc3ed8a1f1e9a1ae2017c95702de036405c80b7016a037c4d0892710e600bc426885110a61da45748bf10dea098c13382eb1c3a19bc176830d189e1632017c95710e61ae45cb830502fe0a1c29681a10fbe22b43b48ae9008e099c175852303860bb41bd802e82df1ca43968a1f0fbe07fa004c16b0286068c4e183b100121294225879502de154c1a68fee82df050c472816b001212942d28a510346009c696827b1272270c4898c7f0fe22a6456e809103650026024898302d6050c01d8c7f0c9205bc1c980090fd21fc450f8bf103ff2e5c72380938a5a35fc0bf403b99362d047af400990e6050c472816b0346009c024898318fe270c48982450762255c0b784af08a600240498a1f0726268449386490d6a391c0ff803b0072100422c41ff9c8e1ad45cb817f0a5a1f7c3b48b2104be0bb420085d482ff2aa40bf40938fb61d942968d7f1642097c131841d05da024c7358225069a159c2a9400987261924334866d0cde22840ff8553069a0fac7358009083a10d46fd41ff8fd21fc450f8a7917e22e5c2968d7f02ff0cec359416f828623940b589570092260c4e189130b4a268449381a30762091463f8873127211bc0b780b70f2a05fc334866f03fe1fa450f8a0714f22e5c70186de83ff050c472801d02d6270c48980491306268449381a30762091463f887306a2154c1e7835b00b225d42f482cb01362adc291417f82d6270c489814311ca01244c185a51342249c237879512ae31fc0d18245076224e40b780b910e605fc00e87f10fe62a644fe8bf10ea61dbc56e8d4f1afe36ac17b8b21045a08cc1ce417f828623944ab816b0b4a01244c18c7f1386068c12283b112262684493893902de02e423788730aa60d3402c8c9b12ea17a40bf8add0122026c23b840109c62b220bfc72b0e5e1ca45528a61143e097c17b83290d7105be00e89ab100a1cac394872d12c62a8450387df0bc6121c2968531072a154a0aec15d0d2905ae0b5816f11fa16b40248a8282df01240b5897b0286068c36a8ce7119905ae0b588fd0092260c4b6816f1ec205e44bd80b10afa14cc3a7814311ca21cc0bf827712ae2d8c55686df166d05fe3fd884f074505ae7cb816f009205ac59a416f988622f20b5c4a50f6d050e0a1805f0b662e5402486d48287012467686d50556050c0b5844d0cea05bc062895712da21b402489830b62431c3d3871512e905ae0bf83b11226050c155886d0966114c0b5844b1a46265c0628d13082a0a0c0d2c151114905ae0248f61016225b42bd88fd1306255c220816b0a3e24e20b5c049130621cc1c985b112f6328c0b5884c82ff050c4b680490556262c37380b102ce01b44f48e5712ae02d418284411f12213457484891726431a0a1cced10da01242d286d4812f0f3434a407f943e3c9203ec07f020901360248983009a2522029c5ed16e10136322882703b50126026804902fe014c3688a93143a188c365815100fa15d2029c17f00a625b40268049072601044bd857d028617fc3038609034a2e9425482a91f360a9404b892713823df465e81e71cb632741eb85da834b01240268053049625b44bd81430c12181c2ff857d072606942578f97150a009c04b8927138232f41c88b68834b0124026824b11ca255c020817f0bda25245c389130f2e0a94095414380a625b44bd857d02fe14cc0268049008217cc2f881ff0286255c12588e5052212bc7cb8c27150a009c5e8836f07762da47e0830506360692148c95710e617b44a48c2706fa2cc43ef87bf173e123c04e80950c05) (ReplayFast.packedGroup 6 0xea470f8bdb08a6006c25d811f00b6173427c86b9060a299401dc0b500763562026c4f91a0e2714533402d80b6114c2e684f9005a095415280730036047c0588b8518c6076c683804d14ce2b5435e80ad06220c4c56385291a6e0cec43788e102be17ec11240b18036020c1cb8d0a80e700b4486804583161c34000402d89f2114c02280b11082210c3df8bf101a20e94016849900e50346058883b143e21043df805b08a6173400d811f084210ec0688bdf0789034636a8d32816313e422985cd165d011602d84530b9a13e41548c63008a02c435781f9019a2f2400d811f01a224c449a890311aa18144dc8e6481a3016c229801b023e10ec2e684f901a221bc4b488e108421eec51787bf143e1f742558ad5172e056419d40d196e21f7c3df8ac7078903362f781388163210c5f880b102722dc468340b190862fc442087bf008a114c5e4801b00e7047c2108cff1cca2dc4481406f8102043407d404d909a1efc2f787a0809313e402d871f03b6114c2e684f91096294c26086af05ae21445f8884d0f7e2f9c1778b3112062354158806e805f14a40b184d2805b12a45dc4027921e2344481890509ca215a004c027009a23940048043005900260398027001210dc17390be805b009c02688e5096a01244c1802d001201cc4e189130aaa16c42e68949019a255c08589270c8a02c42f6802e819b013447283a500e500be1c9803b005e3c945cb8f511b3e144a026c049005a002403989c31226252402680b10bda325a039c0091292012400d80b10876009c01685b10b9a260c2f680cd12ae0344489803b00e6042444e40d1801225240668957003601242f680b1087625b42998027005a16c42e6898304aa034447e83b10b061cc41ab80df007601cc44e86b905561bc206fc94910e623944c9809f04a61eec3bc89e5140e0dfc78a812c81a300244a480cd12ae006c02485ed016210ec013802d0b6217344c1803b00e6227435c80b5060a0aa414040cd8012006c02485ed129202c421d802701a20334372804311c9033647e80d104aa002400d80490bda2524058843b12da14cc01385cd130641840668253172223944ba82ab0a490336068817b12da160c004801b009217b44a480b1087617344c18873019a1eec3e08a1f13ca1e3c4e58ad50d7213246af813b06ae04b2068c027095200b42d889ea819b009c01685b10012092c4c9402d804e00244a48049130625ec01684a9177225b400d83a3019a15f405885ed109a23f404183b10fda1dec6af40cd804e3324016c009005a01244c180270c8a014c041823080e721445f8884d004e00244a4802f0a5212d433188e480771f245748a2f109a2dcc22e83570d2100be42682af10a100b60168049130600242e68daf124e457c80b402d92ae25ec0248983109a213c5748817038600b4305837f07fe25b445e85eb11fa2fcc686402d801225244ab8049016221343df803b0b9a42fc017897b10e600b42f9822c805b00244a48957009202c442687bf0076173485f802f12f617cc016403b86be13b45b9402f90961f3c42687bf09e2117408684c8805b1e6c4ab80490162260c4268ae9198e02d40e188530dea002485f897b0b9a2524439802f005a2392017c7bf114202dc11b839d061a19fc22f80d1019a0cf2016c7ed009200244bd8027072617344a482ab096a00b44b6838119aa32c41ab853707622fcc2a9402d92f6260c7db857d0059009e0248009127200ec0588027005d01667238b970739009e02c80730056009c01d8939001225244e1896d0bda04944e2895680b3009c15580730056037c02c8045095a031468989971a460a0c5a18ddc80b3016401d800912921d9c49c89570bda2714245896d06de2caa039c059009200ec0588939001217ac4b6802f004e00ec49c8009129217b44e283f512ad009e02c80091292012401d80b108761d9c49c898310e623940148073122608ac2e4809f08be1eec3e087c513ca272c37a85eb12da009c13685330b02093c0ba817d04b2095c0a1818915b62b842ae83730c360fbc31b875d02ae0c3c11f833482870aa413f81cb060a3be204dc19102e501ce039809a81bf01240048939007600bc058409b854a24e40048949009200ec058843b0ece25b429985810a3a1f742f6809398fe14a202cc0091292012401d80b108761d9c49c898312ea29b404d88fd0b3601644b680df04560a9428e8c451096059c04940df8012252453680491272026c47e859b00b225b44c190910dde02cc4ab405980b224e40048949013623f42cd8a6d009200ec058843b122617b45ea409b921a0aa45368049127200242e68949130625b484885810dde255c04d80c50059026e49c896d0b0201244c190910136244c1548009129200ec058843b0ece2394014809f08be405c3dd87c10b6627944e58b7d058a09b204dc2a914da25d40048949009200ec058843b0ece24e44c1807312da42442c0851d0fee212c5be81890127309413f4073809200ec05889390012270c01740599386405a023c9490bda2f9a01dc939009200242e68949003619140ed80471226093402988fd0762166c02c897500e61fcc3b7803b074a38bc472403ba17e00ea02cc9390092002402988fd0b36011c1d8864503b6244c126801b12921d9c2e689830a7a432c14582d91e761ddc3c382c10e72))))) (q (q (q (ReplayFast.packedGroup 6 0x25844b281a1060a258c7b0813314f906864b28c55033e09fc4b181ad123a3ac40f481a0835b0a2408f89610cfa20ac41a80570dea24247e682a311e606a446d41ab8a7a18cc65740e981d206ac36280790f7106ae07483e70a7e31540cf82ff0a2903a60cf89630bca257407485c7081e2e720d0d0131fa5065e09e8d58830b06247804177933205be20882d482d704cc09a415f8bea11f20abc5f9045904ce08f896102660a6447941338512047c4b081330b2e15fc07fcaf7125e03fc4ad4133823e25840ab893f0bda04cc1448679105620a44198a53140e2fc414d8a6311b624740af86af1ec20c6c5ee82811bd225320afc3310a51055e099811f12c2018c14d88da82872b5434c4133823e25841478908822711a446d40d59b560352040cdaf05b20934147884d1096214c3b48a8f0eea1bd458b82610cf60b041a4833903e20cdc0d58113041604cc0408a8c8277047c4b085990afe23cc609895a826b047c33e8960825b19f4414869714f22ebc23e41099292296c4a340ed84fa306a06fc05d062903762998ae104321e2a06ac4330a5903463508b0113360bbc15f8e0104ce19bc26484c508d60434202806e80bf16cc02f40bd8cd614c45e640b189262ffc4568f7d076d02b64828bdd1279002e005800f0371028e11a88dc813318ec7be408d90662fc44148a1f1c7501be74d883b0f1e1a5c35c830f172e0bbc02c83651502111c264806f084a093c07d40739c8e28dc19d40538a662794503878f0a0239dc5b18f15098a0df4267402d8bde40a2013c5d91c26198200ac027005a00541d2804108a63202013c015005a009c1f3802d002a009c026c04d1a0a1b3a026c63d1fba0ae462a404993ba22c2013c015005a010408f84f9004e3b6416b864300922d241df8169195218cc62d4049805a0054321804107f1009e27c845310862fc4293841d002a00b42f7808d0da216946208a490971005601684f9002a1b44013884317e217bc046402780920054343802d0da2009c0268041023e1a6c27c8a3b1db2014c16b83be80a7010476c8bc105ae0c6c4d389cc802b00541528289005a01342298041023e10ec27c8073007e076c1a58a630a6635dc0684015805a009c0268453009212e434685b100e631140b38014809b012401684b5009a014c02083c905de240a029c027009212d4026892d1262032c0168041023e1a6c21d84f908a63b645e9884110761efc5748c230f1e116c6ac84711b8a13141ef8135017607bc390404d805a010408f84f917ce1efc42085ef027200fc0ed82df00823b5c08f4049809a00b4024804107f201041e4404d805a01340298edb157e0a940958ab0811b2cc44704053805a010408f869b08763b6441d873d009a1a6c21d84f91db220ec3c784c9011a131442087bf0dd6116c1a1803b079a1c5a026c04904aa01ca024c02d007e00b43688ab1223a076c020811f1aba310455c8bd10b620122013c02d0082047c0298027013235743688c41007e16c4558804d03b50266016802700e60a940518ab080e700b4020811f09f201cc058884080e71a6c597402780a600b425480730da21a1c04c8027014704ac41c4027805a010408f8453004e00b4020811f087617bc61b4099805a01cc34386d100a612a401486831a5501365e8804c80e700b4594800080a7114c02982350165014e0168d33055602f425680c500860004292873701da0eac16386c1093d013688e80498d3613e40248d9517a50126126869b087613e4229882505de1b941a7884110760afc46788d501321efc3c7817706b2081c22d402d88a6173402d8053023e00b4152825509f200bc35c86b5172e391c2ff80490fba14a46b4832b06ca3b6438d803a809310ec27c87cf139e00042628531103100be27c884d109621443df8bf10dd600ba01dc43b108220ec42187bf0f1e2fc422e84c91662347404080a2805b00ec02d8053023e00b422985cd09f2013442f8edb121603447a585f90bf608b4039857b0b62240c0248bbf00b101ce02d84530b9a01cc056861900b1034642088430f7e2fc45f38b3112061b84468404d89f2016c029811f0e3e114c2e6804c807713e402d8053023e1c7c01684530b9a169405686b91c8e0c14026855509f2016c029811f087600b4324803b16621f6c2f2852a807710ec468881d1a260a0401d8906815b114c2e684f9109621440248a5317e2092c580879880e7016c22985cd09f21ad4235885100920bbc5f8824b0f31014e0168453003619144e181db00a6035a026c43b09f2114c74d82ef107611ac50f878f172e391c26284c9080a0e74540806f069d00b60168073015a114c00d84bb023e016c2e68de517b601341c980d1172e0354420883b0f7e2ba453c84211cca3d44651851281ab13e458040d188a6006c42680b18f7e17bc21040ad80b6114c03980ad046219141fc40ad85521b540e34073805a114c2e684f900e6213442587bf14a61abc16b86ed0122106c22e407388a601cc02d85cd138d01ce152802d00b6114c2e684f90036047c03980830b1202c435c80ad060a24d443789690272238447c89532052395c49080dd188a0074280818901aa05d457540b188a6006c2e684f9109a212c6118a53035d02b635c86b5060a18145328931129e02d45348b7080e7114c00d811f005a13e45ed804d0086) (ReplayFast.packedGroup 6 0x114169803f03b600240ac80838bda1c7a024c4a5156101160418009008a270c5fb40458092270c04285ad008a0022042c9c30f2e012436a4083807e076c0b28085001217b400a89c3128a0b7c5318843108a2fc437a8b71125632c4041818b042502164e1808503cb02fc09c40858082020e0b289c3054a11ec04280830daa2c320b2c16508f62f3a026c3e70099074e2d28248838f1294506418b8b5a23dc014847482df00fc24e415990da12cc01f877d01561b9c01586ed1eee105a092c04101d200fc0ed8125121623740b1800909d2383a092c125120e23640b18041007e076c00489a31c1d049601f81db008203a4354812506f205644688a450011056602080e902c606fc0044125807e076c354890311aa0b640b18fcb001102fe2f780088167005423d803f03b623bc00d892b140a163c53188411086211439687a317e21bd405988d7003a107c0ac80be81d7002400a802b007e076c0b788ef003624ac5028a6310821cb43b487e5120a049415280eb11ae02d4061416f8896002438a8000805b0c2c016836080b3149c2948429075900fe01f8059188602b2097c12f060503460b6816f18e9016602c800880df085400040598002104c2a0867503d2336c7d3817714c900fe32280ad00de002401f805b00b2005447788650c8a03a42f6818b120a0a2c74d883b143e1e3c72480d0831702b4152818b095a03ac2468714831700fc3228059031602b45428ab10ca23ac20c5c18b001100fe0048015007e3162056c001001101be228871480b30aa40e38d15001200540e386450bda2194074869b05520adc01f894100b601bc05685f90d5e17ec179822d00b221344288ae917e214a40b188d707ea1b6c0e5c4bb21c5016651b8058815b210441d884315d2287c5f886b90a520c140b1828111ae02d466380ac80df1a6c1778b0108d62f4c41d861902c2287c037832d0d71071e004801518b1070e0ad830f067106ce0ed8924833b016c4c041358a6a17a441a86f510561f3c414816306720b7409984470e7a0af412883cf078e1332099c5e70595047e1478ea481ff17542fe86f302c2201c187830d1b820172075c8b5050503a64b180e912b603ac4108f6115ce04cc3338665023e2584434819d026a188c1c6895f0db20c7c2c289950d9a20c44148833106a026464887fb140e2fc437a894d05ae17dc66c80fe833b1aac075413b845a2c1a09ac0eb10423ac457340e981d603a47b040ff8a4e11fc1ff83a081d7047c4b081b31212258c52d811f12c206cc484828f12c606744ae85ef12be03fc48e80eb0d621b4c43484ff09fa04d409d8829151e287c7d985fb1c8e0c34112833b1a3618642ff895b036b14f46098f111e3a175c12380270cba169c733419d836624244b1811f12c203ac434828f0cfa20a450f8e47033906ce08f89610366236c14d8a090366236c0b1811f12c20a6c0758869143e391c0da830d12c619f44198835151e2fc437a8aab01ce0cec0dccc3b1afe08920dac6b901d506ce0d988f3023e258459e8829143e03fc48e80eb12c617948af895c8367095408f896112c604cc33e882b14a6018c4b185ed03661aba07fc0eb023e25840da8289053223cc70b811f12c219e408f8961168e2d8407f41b5823e258470c80ea83432f7415c80c50a2e1462089c59f037103ae089811f12c203ac46d8b9910662fc411141978cd6152c14f40eb92ca047c4b080eb0afe0682075c0eb0bf2258a075c965022624fc0da811f12c219e441588350dea070c0cb84bb087e19bc3ba80eb121221a40e3833916d61d0c161891d06362f720e3c30517b9065e0e18113023e258449f8679106a1bd44148a07105628bc0da80eb1212259408f8961199e21a407482a312b6065c4a6806d17ba062418282b91ffa0ce419b8b6b07f6056c0b0821108f9065e074895b023e2584667886913ea065c0e383051bd20a020e3c33716d63aac112833b1dba08447fe419782b6065c19c41c38266258a0dac11301d6258c0d9c0cb023e258449f88690266281433e82f105e620ac51785f905961c6c0d9845b1626118a0d9c133023e258433e882b05e221a417985f9044a0d5c2fc84651d3a0ebc52041ad9ae614a40108333037103ae4b185e5035a03ac4ae41af849e0f3a0d6c11f12c217b452d419d905620a45298a1f033a1ad20d0c0e912b505ae4148a1f10621fec30286bd0f8e1ad418280b50cca2c64142415587121f8a090ce5b1382079c7be411392c60004075c1210226047c4b08963026619f43d788350dea20a450389630266047c4b08113060a06844ad8715086e1dc42bf853302d638f448e824d12120b7c2e5833911b6055424186f709620a8c05a80ea82d70484089854103d241e431c85d88243044c18289650242258c0b58829143e457465241218342256c08f89611762044c1828965059a1ae2089c96302260484367862309b9048608f89610342256c2bf8963026619ec4148a1f1056294c43489651ec217e456a86b922be164c48e4113822631ac0c7814b020f04840834113835a17fc0d0895b123a06bc4af81b3071a02644a68963023e25842c28869026619f441588311052294c02b87fb140e126c4848aad0c7e0f3424180b7022506ce20c8d5b0a4106be31182150a3506b62a08cad0a8217640b681e5115222b20d0c0e9023e)) (q (ReplayFast.packedGroup 6 0x32fc01588e281bf00244bf892517ea238a06ac95712722fbc64140d19efa1b1463e40c981922d1a066c597180503262fc8114817b1f3c2648a53017a284c15e87d2817f086430f40ad8012010407489550882004c4bf8cbf098901de15385b5004a03ba035c06b0e8201ac034831b0082078c0bb406b801240fc020831b00d60344094807702e219d405680b501d202fc1518495138211b445680c708a21dc400088fd164e2cf205fc00900820c6c03580d1025202fc168828900ee05c433a80ad086e05a40ee80b50dfe04bc15a80c1018a038c7b3845114563e646168182817f010418d806b01a204a4144807702e219d40568169016a03a40a38f671f3211b44e08f7d08a202e40c18b270ee102b618d8b3b054e125421189c10082034403b817102d202b40638001005a405a05cc009207d02b600484851ecd01ae18d8287032201aa054c0ad12d901ae004831b05020a241438189008202a40b6806b05aa052c4e085ff207e2afc0c18f9310621fec2ae81d712d902a618d8c5480ef404c035c2cf020e0b52009c01319350186004867912fd004e05c806100d603a434d8f6100ee18cc4b68013071a0c7c056800900d63d84074869b05ae01dc319896d12fe188c58e8585071a04c443986a91ebe199c33280c1018e23944ab80a9106220a441a87fb140e1bd44fa8cd90676037c0ae8ec280c3002403580e90d363d8403b863312da25fc3118b1d0b0a004c2ff8289025206240308b7c817301ac074869b1ec201dc319896d00260e3418f82d1028e02b600485ff12fe0a04143828922d902a600480e90d3619f44bf409f80120fa2041c0090db23c3a03dc035102501de0358eb1002501ae02080e103d215042ec806b00820384081810100ee232426b854122723ba402588ad171a32d2035c06b008203844ef818f07aa3e9a035c04101c201ac1ea85cf0ba60b54662864080ef1344035c0411192038202fc29b11c9016e004897f051e244a022c00912fe26dc4ab404383ce0c5c7ca403f98fe151a016c00912fe1924472829b12ae21cc02080e9088231fc33e8b8f105220cc2738a0717e2120c6278c830a5a02dc1b7802912da2c141be842b079a1eca014c62913e5005e009801701d2006c014867d051e3b8a014c00911c624444bf828d17e9006e415883514a61bd45e08e850ca5005e480892714b606ca00ac447026500260228009002a02fc13b89448013005c01f81db005a017c1268009003603a425d86a90052011449e805b1256010c6c6405b928200fc0ed801b01d21aa41bc86e3101500a60168009003612ec074805f007e076c01488d9127a06f4146807a805300fc0ed805f05b200b4004801b01d21aa425d824d002a01144a288651282235c3718163051a03dc33887130e7e15f43b786f50ff61f7c1308cd90be60352004c02d008a002400a806b00be01dc02f803f03b6016c486810a8013017c016803f03b6378c00480e90082016c0228ddf11ad0026260802d0bda378c0168029001101ee12688d9013e0b64519405f805a005c0228904805b005400b805f1f2e2b3c03d8083120e243c4818587085200b402d8d99065d00b600b8015120e0104074802d0011020e00a8017007e076c33b80bf027223847548083033a01045f040838d460c2c681407b80be2b3c00a801712d2242c02f8f970cee01ec5678931010610a403b819c810700fc0ed86a311ba441c51a407b802a2e5432c893108521b5403bc03f03b601040748df90011017e0548015002e01041fc8008802b01dc02f801519de002402080e909d20aac014407780be005436885a519f234b46ae81d2802b00fc0ed801701ae016c0048015007e076c00b80770166241203bcacf00bf01dc04180ad00be016c00b803f001244740ed869d0f6e3e5c25280c910be242c4688903120e0f6418581630e0a0de44258851037e19bc222807b14a61dd45f880b905d204fc1618d170e1d032601f81db0167015c8b240ad810602a600b816e810701dc67c86d10152129404140a98da201dc67c8c410b6603ac041c01719da049203bc009002a005c482801b0bda00fc0ed8a6310821da433b871f033a00a401f81db0012015c3e4801b002a01dc25684b5039501de3688009002a00fc0ed838f1ddd012602080e8808b00540044017802e02b2015c2df029d005e0228017003600ac00485ed0053005401f81db14c6210c5f88b3111ad005e0158045007e005c2578215054a2ac454287150b6219cc797816d033617641928a65019204ac6ad4017809200ac01f8029054a1c5400b8167015100b62748c07037e058c470402980120124014803f03b6011402d8083185e2f6c0168059988603a2024c0490053011402c82a50052071c075402980b21b54015802901060a9403b4083808a016c01f81db00560b4c6d7800901d2011402d803f03b61e0c42986f510a22fc44268ae909d21c942208c1111da06a446a40598da20104074802b001213a401f81db0d3a28ec16f884317a62fc40b1805911c100ae041877d015602cc4c6802a816702ac25982b10ae21df401f83b31ce209cc7bb847881070ac404186db03c9020e041803f03b601040748045001217b400a89411256298c4208ae9182224f46c080b30b660332042c1610591020e042805b008a39b401f81db01e2020c004408580b6) (q (ReplayFast.packedGroup 6 0xa3c14d88d10182330c1448a4c8273162c07e83791052281c55d8dc70c32186c11c412f826604bc00b910122d204bc00b910122ce016a099cbb103c104c60cc8655028a3b9462b412f8002016a095c0c5054e0a0a093c5850ab90496009897b01a22f644b640098012370a084c0090211042e004839a820f002481e41018012049a07dc00906d503e600482ba81ef002484940f380121592077c009202903ae00488fa81c7002443840e1801225ca06fc00912f1036e00486d281a300244bf40c980121b6205fc009126d02b6004895480d3002448840658012238a028c00912d5010e00485c0807700244c2402f801225fc0098009128e13e400b819d0e3e06cc8af8009128e13e400b819d0e3e06cc425802f14a603a45808625122100ae7238b970675005e00485c30c92010407486230026038400b802b0bda010c01d887112fe25ac4aa894700a2271405185f9069a01945b9403b8d62207c02085ed002603a4034803b12ae25b44a480b1005a2d1c2da8025076901a6008886b10ca219c2bf8f4e807700ec4a0893d0dc6032201dca5b171e134c3ee882b0a52149c33e83310d5e210441d803b0f7e1e3c38b8fff098a1eac1f183431a79014600480410bda004c074864910e225fc4b58955128e17e405189c5126e16d40328fff06ae01a43ef87dd15d21f3c4fb85fb00a202b2034c00910e2149c598841d11c6134c01287c907860ee2032c7bb145e281c3ee89f70a4e17ec09d4043801201042f68013008621c44bf896b12aa251c47d85330b06129c5a78eb10365010e02080e90d623e4c2f680130cf220ac3e7881f098a0f047ac402b8012005c0708623008203a4021802b00ca01a44bf8cbf1d62037a034cb4710563ac407540658056010407480e1002e010c03280690012004c4bf909311c632fc0a74065801200ac02080e901c2005c02180130c4601944bf89552126244465f853308821abc4208ae90e7e3044126893703660a9c2da8025096203bc4e04065808203a4070801700862d1c4148a0700ca268c05f80b1198e009425880b5054e15aa05fc04109d203a205ec4e912250196015804101d2038400b80430c46019401284b11eb216d405e83f104dd02f61eb8f57039d019600980b114b6241c60889028057038400b86230c920194031802a8163431c06a402b808203a4311801701c2010c3248065005601a603484e9005901a600990cf00d22e3c46c4069971e216c29980c88057018c758802a80cb002402080e90086004c032897f12aa32fc00484410a6621c405880691d621f2405e8924816311042fc85fb01460894545868b06fa320c3e48ae914a61f3c3ef8a63099233a407d40a385e605845e94069998e11040448db70ec61e4c2644065808203a402185c31f2619e44158aa114de01944d184e900d1021e1be80bf155901a633c8829140e27dc22088350dea20c43fd8a61002623f427584e71906331c299829906fa38f404484bd027a2dac2ea40659f2619e44158aa114de20cc5f88829140e20c43fd8a610f9e01040748043002601944ab88fd0a52110464189f5198e33a4293829902c21314264837d010e0f7425e40659f26004c52b82d7038a3ac407840438012004c4b5886b12da253c274844114b62e3c48588dd00c623d47c98b3d14ae20ac41485fb0bf20bcc3e78a07044a04542648db70acd005e0218065002e0384324806880eb2dac06d4069808203a42e18069042a17b404982a100ea20ac33e8b470536028a03ac5ed0026294c03a8a630a661a2448c409392da15fc33c8833046a2fc404940698346004c02080e900d221cc493896d1226093416c857f0a660a3c363867b105620d455287750fa614ec37a8ea50876112422383cd0eae1d7c38b81d9041e058c07c4069808203a4071882b09d22e6452d823511a1010e00b86231382010c7be40658082005c032800912fe32fc004892514c6210c5f8823507b501960048623016201044bf8cbf0026270402080e91efa03440f38ec705ae176c07986af07822eec26540178c46005c034806521d903c60098f93171e44d4472865711a5037e004801301be244448989011f26330c32b40df8012006c5e088410ed22a3c06f89db1249037e7c99022803700244bf892719e623f200bc6231efa1b3c00b82b9001203843118383081e102c2df85db0cbe07ec3a240178c463df44e080171efa188c36780e1008203a415c80df0942006c10a85ec81bf188c3398cdb0bae077c204874480370c1405a80c504f2037c89a818300363e4c00980f101ee295c49340f1a26a060c4158a530ca620cc54c82d704e2058c88640178012188c7be86cf060a038402085bf0a823ac42ec816902da0ae46d085ed01e2031413c8c45002d037e00488fb11c60a5c06f40f7802644d433c8657106a31fc3c640f180821b3c15c8da10bda15ec182801301d214641418be9002e0a2460e80df148219e4048883504ea1bd416b8a5718fe0ce2070c6231d62188c29e85d902da0382075caa5210a038e529804101d603a2070c009173a14f402080e90c96171c606840f0af60e2c070897f124a32fc49b8a6310821efc5f385d1128d038607086791056294c07140eba23a284a071c0410ba217b45318919122e2fa406640e1808203a449c8b61105628bc2e8804680570024009897f124a) (ReplayFast.packedGroup 6 0x133a0bec5330afe19f44148a1f10562a8456a821906ca11540d7817d0d7d03f65b5833b0e2e19f44158a2f01fa15fc21c822507ca456c589419596aa456c0ca422182c20b7419c42198a6615fc33e8829143e2b5471e84670739084e27b870882ff062c06281cf0161041672387d302fe0224082852c818b01b4062818922e61282108ccdd1fe5003e008800d001e3d1c42f420d88c214ba105ca7110cd08262f98a2f1c8a391c53b839d08aa119c7f94207849e052c89f8552806b16a4013400588761a8433e8bd9105620a43fc87cf143e2ff472386b91c8a0012003c57b152e00ea002c035000e0012102caa1145e1f4c89f89e2834f3f34565814d034d01ee03d861c8407005c05c42018332171a0bac1ff0d29021668c8a9f0be605d40428609012107fe0b084eb0a5107ee1c38b5e800f001c1a2850a83ef039c11241f58c0208920f8c19b01d207be758810320090096153802483db042c0a2803a83230a840c841e798a2177a0c9c0ab032507962258cea83c30a6479888ea834b0a6447f40b582ee1dc4141827f016a0c146638bc50f222dec49d419386c609aa0c8c6750896018c0c88f2e82eb14cc3038a1082b7067c797413f8d42346a038c1a900e104d60db80d08267066c2ee40df8bde037a078c17109fe36ea072c53d0c6a06a42eb40d980d6249a06aca1f14f200aa061cfcd159616a43eb8374816306f40d288ac8153067c036409389f629fa004c0e100a200240c98b22812305840ad847c811f01a4144828b1a2a03aa033c00112ae0004024806700f225b44ba806b011e25242728049000201ac49389750bd2179c43980130cf23d3c41583570121023e02481c50dce02ac10281751eea02c480f84b1011d02463e780f51c7d019e000806700f315fc4b64067800219e44158aa114de239433c883317e220a45038049198e320c05b89750bce17a44b68601044a0df41e6402d805a405c0648b28805b00a40ef8649002e000403580b912ea21cc493896d0afe17a42f3809108a600b47be80791a4a18bc6d088e50d9e24e414d830518fe1a040728831106620d416e81950ff62a6437a82e30eba0cf438e80a7003a08fc309820d16f900b60ef8029002e000405c809108a625d42f385e912da21cc03586490092082419081cf1f7e239463f893311fa019c41980f115322fc4275802d05c6062438e8ffd084e18442c64091802e01ac024894901220ae403c8bdd09ca3efc07840918092252421d896d0afe005c035892710e625d40098abf07f601842728831106638f40498c0b0ff62fc412888fd1c46078203ccf7d057222b436780c7015100b603688e5053601241908fbf050e23f405a80c301b224e40488bbd08f6138c2728949094628aa014c07903be03540148a5d202d00a66eb830505722b4c5688415081a18f402480b9202e00043308029027e24e4123812b005a19e4101882b038a28bc02340d580f201ac009804903ca0ae4361853f1a0a02e480b80011c5a04cc4ba892710e629b44ab89390bd2179c095893301aa088433c844106e2094441583cd0f9e2c3c112402d80022394439806b124e25d480b80b90026012401689bd025604d45a841e583ca0f9c7298c9483cb077c03c819f21be3c6a0f1c95701a21fe44a44079802e032403c40bb87fe11041c0879b0f3a1eb439380bb1b6e132426386a507ba0f2a0f0c3571bd61c02082c1630209077e26a80171bc9077629c8edd20150216214864f03ba0ddc04241dd885207d4730839f07320fac3bf8a9e810b10a42968d190109076e2d389d283af005c00041d38b2e0e9a0aac5a9033205520e7c06d04522f720b5c01302d5028e27f80a281db09e407641cb89821422074c4df01d1071e26d80e88383141407441bf8a0e03a2081c10301d106f628880e883530f5407441a58a1a03a20cdc3d301d1062e22780e882ef11340744171802632220b7c013160105b62778558822b1a6c08a400b801616820b5ca2301a102c605880d081ab035406841658d3e16e2023c4c1008d01ce35080728213004c084415d801a0ef2019c0330dbd05663508e46829f00441aa414b802219fa0a3d075033905162d788de827f18ac37c41338c56303a098c5b51bf90446088819c825f3b9c068412b9e820342080ccb7033903f63c080e2804b00942d7813081833dfc0d2812a80e313640744041851e330c144829b11a204cc4838071018203f448180250082440409f81e1025e243c4c38d9913122f64639816b0d4602d40808901176e0a1209fc5af026212444eb404181fa240c66182890082242c2d78aef18ad010609980410dd2241c03882890aaa04bc48789891052281c816848281fb04cc483807101f904ce14d88d1046a330a07ec28901fa242c099882916c104ce23d8cc30512287c5038133090602d4526413399860a2433386e90082440465586b881fb11ec07e8c53105202d450f8a07050a2c1418286670dd21ae46b54071998606240cc81e100e2240c2c583790cf220c441487fb10b101c6661819903c20624097890f130e2624099883122021fec6cc807117b104ce02080e91986066414d88d1025e243c01281e1051226244158829106628bc5038bf1198e02d414083231bda12c448284e516ca070429440c1851e0a6c46880c105123f7c142813f051e0c6409983d8827f)))) (q (q (ReplayFast.packedGroup 6 0x42fc85430c66001c0188952817b075c00540a1801e002c0ef867b1056015c00080170c663ac4491400f8016077c4bd801714da003a040c82906d20362007c97b002e003c2a7822f01b1003e4bd801701b219ec414897b002e25d40248369088201344ab400b80163f6400585ef0006003c0bb800b137e30f2007c00b0bde004c005864910e604bc4c7813f0b7620a42ff81fd0c1a287c4ba800f010224e45d58abd09d604dc20140818a7a1a3a007c01322be426a005c0a10016003c4c1400b802602f400180a102ee002c040897b05de034c07d867b14b22a3c2718e191f66248c00083050332039478882870446145403840d392f616bc80b853d100217fc56c40c781ca30d2040c0bd00aa02f4050800b01b6034c06b80810b520664063862d02aa197412188ac818f040c06381bd063205040a940d78b522b5a069c013072627e441488331826287c5f889751c8e1ae435a83050c2a158c62b87b3054e00fa040c013124e432c04040bd8026028400580bd021625ec4378fd511f219ec0bd82ef105620a452c80010bf617e45528a0709c600cc7888e5f04be0b2c1118b1f035e37ec4a940bd81b602f4013c0010a7a18842ec85d70292169c7339157004d02f6009800b01b6035c493812b0cf620a44198bf101a624e450f8b970d6a391c41a86f5106229841d888730aaa02f408b807b01fe0fb46b44117802619ec4148a1f172e1ad4723883317e220ac552822b080200cc1d040d38026287c35a85ff0d720c142d3865d15e20752007c00302ee003a050c0d30142260c02a897c814319f405080d3001620ac4148a8f14a6015c50f8a0700aa004c2fd85a310de248c7d98159107217e4182830d1e2208b41ce819907f60a1c45686b5018e101c0e8411192a604260098a07143e11047928a791ea22e5c03d40a181a6002c33e801301b6045c2cb893912f615544148a1f0212056435a80a10bfe04440fd8956822f25ec2d4867b027e20a441985ff143e2fc432d810913fe1074050830517f2315c15388e481430fb40504111905211042e2852a821317a46098974814320d437a8829143e25ec0d180a105da045c107875b182605944ba40d38016034c4c188ff02123742069c00b01a600042fc81110216166473f85430cfa2174052811511e1044633d81099056294c274816e81a7002c09583b10cf6006c4158831105220cc5508aa50f9e298450f8bf101a602f482180a081a7004c1f583ed07c2154c33584c4817b23f409581eb0bd23c240c38975031205ca050c8730baa05941124033823604741334031822a19f2005c9130bde244c487800b0b320154474400b922a1554005800302ee244c007c9bf0001002e009867b1052287c723883317e2244c05e813f13fe179452c8b9700f60cac6de4003801603bc001894900163162001c0410006002c6f2800f0cfa164441581c914a605ba001c0410026002c09780611052287c415897b10e637940018049041241c2001c43b0005008e00981428017002c00fc02f0171002e00f89051292002c4958b611056015c48c8a8f1fd2005c4a5810909d23ecc18281ef031d007e020800b004619f44158a53003e13e40b7401f8cfa20c439a882b154a28bc43989390ece165c108801f03a6333c102866d0a6e047c0ae400f8cfa20ac5178aa50bf600c4550800f046d00c633680308047004c0ef891310be245448184f90cfa165c1ae80cd105620c44148833011a00042fd85f914b219ac21f843d145e1fec50f8bf10fd6118c6b481190d32130c4858c1311d1002e02080130016252448288650cfa3fa44158829151e005c5298a1f129617ec2fc8171045a391c7d9830d148e0e7456a89408017004c122867d1056002c02480170876000453687d300d60282005c67d10562a945298a2f048a002c01985fb029600045008031004500ce009867d1052287c4158aa5145e21cc4c1896d228a391c108817c8017004c33e882b154a294c5178245001617ec00080a5041600cc01882371f2204448208e9a806719f44158a2f014a082c529866d004708dc76681108017155433e8833153220ac5528a2f048a0e4c4398175001600cc0d180d3004623920bac5a70cfa20cc5f8882b145e20a41c986490cda19bc6678fe30026260c5038a1f12ae22745cb8bfd0209052e009867d1056294c6aa85fb145e19b4337824f040e052c2bf912b08b502861269068806319ac01840338026260c33e8829140e287c41590bf12ae22740f18b970fa62ff47a883470066144a018c537006205d2005c0130cfa20ac5528a0110622984517812b11fa0ec40e6825f08ae2e8c7188e35014214dc6678567001607cc0ae424583be244c5d6891484730a3403242178026186c10b420780262a845178a530fa617ec6aa8206827b004c6cb813d18a508160098204846f004c2fd88610bf208942328e3d049e052c12e8b1e846308c433c412d802619f44148a07143e3d44096423381ca125a118c4d3105508ae30a8d1a8453086433c4223831602c4038c071038e040c45641978876323a001c4e50be6000a0bac15d04c615140cb40bb88761aa4517845b06ae11744f88a070f9e03346f580bb0a6616740ba40bb929e320c6638e0b0ac202ea10cc4e508761a8441588291066023451787cf143e14ac5f8821308b613145cb8a370686) (q (ReplayFast.packedGroup 6 0x294c53787b5013220ac02bc5fb10662fc44148a1f10621fec25b804500ae44241d0401b80de068c33e882b14a61ed42bf8a530bde1ed45508a6f0036026649486471831023e2bf896e80df01bc439896d124e260c2bf867b106220a441a87fb143e1bd402282171a5e0e7403a819511c901de19d813680eb000c13286e680e313a407f406984aa000a02dc083023204b2020c0c90055002627984f5044a03d400440038082000a02ac4f9023900263aa80bc8007000c07740078b76057a001c0070006023c003805b000601546614003800e000c00b81df051e02e2001c04100060194034828d000d000e03a8041015a01440ce806901c6034400180bf0bf2002405980a3036603944268ae90bf62c1431f82248007000c0ce806901a2001c258828b01d604c403b80b30366050c072884b14a605bc27184e902ee01c2048c95712da24e409e813880eb01040348007000608e46928a4b082a0a2c06080ea80830104003405794a60ba46978022802b01145178957217e22746f38a390072084c2ab8104800f001c068801501bd00ae653831d20f2026407c4015800e080c00380ef002a036c00380d1033a01a4001802b00ae000c003819d01b6005403a802b8c92034407b806901c6114c02885830056213442588530ed2294c37a85fb0bf205c40a482e30a9e1d7438e825f04ce083c1278e068057014406880f7012201a200ac0db000e034407b819d00d2038c00a80ad0056014405280579096015c08381b3142a0382052c05101b6067403ac0d1188e36bc2ff81b3036a02e2015c533005621344258853173e294c37a8b630292070c1ce830d0c363b747b4401581b6001c034801500ea212c052407581a2015c03a40a5800e036c00a819d1b5e01d60d9804f8172029401ac6210a7a3c442eb804f1cce00d200ac007033a014400a80b901a203dc03480f11096294c0b784e309d201d2078c19d01230344071802b8bf217ec08d804519a200e40158091073a17fc112814901e2211420e86f505c105262fd85f902e208b200ac0d10bca00520a1c5e501c1004e009822a820b004c08240d5802603520a0c0131b2d00ae009802a8147004c0514137802606e2046c0130119014e00980528243004c5e9411f802605e208ec01314ad046e0098e468233004c722411780262ff2086c0131c7903fe0098a5881d3004c5cb40e58026457a06ec0130b3903660098a3a81af004c38240d38026346a05ec01303b102860098a768107004c7a54081802629e202ec0131b3901360098d68808b004c56a404380262aaa01cc0130d6900de00986b68067004c262403180261ae200ac01300d2034407181b300ae1fdc4258ad5042e34bc02e839d0eb2004c172824d0bf6002c0b884ff10761094501810d03b1002e2fd8156800f001c0198043002600cc0ef8049000e15fc299800b0cf620ac41488331542281c5f88a6f002a25ec2f9901701922ca45ed81ff190611041be87d3049e17c434540158afe001c005867b10562a8453780330002004c024857f0cf620ac529853310621fec27485f90bde43cc357811505ae254c09085ff071a06145be400b8066005c32485330afe077c02480070cf620ac418883515422a943fd86f514de00044ba80310bd219bc00a82ed02c2077412f833f02f6002c11f4015809215fc33d8533002e00c44ba85e9002900ce003803312ee004c0038033007619ec4158aa114de20a450f88310ff637948388ad51c8e00dc7db8d1a806f294c2fd81710d3100ce003803312da242c4b7804d147e25b4529805702de247c27184e900ea0002019c007000615fc33d882b1542294c53780331306245402b816f208a24a427184e903de05dc07481c7035200dc4568151031d00de415898300ae16544944033802615fc33d8829143e20c43fd8033122617ec723855b004500ce009857f0cf620a450f88310ff6085c56a8a07105619240198e47073a00dc0408957008a110c22283ee806f004c2bf867b1052287c41887fb042e2b54723833b0eb60e743ea8365106a1bd44158aa5154200dc01c82ed02c2083c0bd8d5f04be17f40d7834115850206009857f0cf620a450f88310ff6085c56a8e47073a1c6441a86f510562a9422980811d4a0bac1278e0701cd0206009857f0cf620a450f88310ff6085c56a8e47073a08b48ad801311ca15fc33d8829143e20c43fd82170a662b541ce871906ca20cc4158453010219bc50b81cd1ba60372040c013045a1f4c12781af029e292c1f0836f0e2100ce3248081002615fc33d882b154a0bd452c801b02f600ca040c57f0cf617ec4148a1f10621fec5478023061e3eca03ac22303de1652026c01310d6253c33e8829151e287c61d85f90bf62e5c112863f0026281c50f8f51043d011600985330fa6093c009898310e6255c0228f510901010e4b688c103ae25b200dc0130afe19ec4148a1f10621fec10b85f90bf620d437a801b026e0c3c7ad824100e9006e009857f15aa085c011805d05e61d843d28a58801f004c33d8829143e01cc11282f30db9002e223875e800f001c2f78007131e20c453086490016006c0074031810225d200dd017173a14f4319868f04020134719400f8c92077c47e83b10bc225d429e8633003606c40c485c70ae6010c1c290790105001e005800f014202f407d886f0092) (ReplayFast.packedGroup 6 0x23f409580571ba220ac4188829145e1fec04280151272011c00cc983143e046c4a48939140e032c00c8071217e255c44e81d3010203a403e407183162f2200cc0031306032c05240158006020c042894900c6015c47e8dd110662fc44148a07143e20c43fd882b130604ac3248009003225b4038817f19a20052042c08300c6000c02b88fd1ba220a450f898305461b9c0b38c150061008e4a081590045003e7c984ef09e621944778085128217ec08f800e80330064001408380c6032c00480db010639fc05e80af09d202a4000808f129500d601a8000815f018c04180ab800602ac73f82a30dce07140b482d702ce047405a84e3000211dc70a80ae8107018c32480cb00120e4c05d8875020223fc0a381a5105620c441985f9154228bc52987cf14c22fc4041804b018213a44ac85fb0a4e11040ff803307fa04ea041c5f910ea191c4a585fb01fe020c00582250df606b42a88465181502ee03180bb0179008e17980228183000c05587510a9a0d8c00082f90396048c8b540bb8006002406080bb0033169c00c40bb89d2032c7c980a90175030600182a30012071416b82f90326076c2718f930239006629f8019063211a205ec00100cf019c00440bb8cf220ac5508a6f1052287c41887fb1282046c2fd80a30045012e00180ab02ee3d240df81c12192012a047c035011d02ce274811c815310ec05440638136018a052c09102fe25b2031c00300c625244c18649014a08d44b6857f168e0504415882910660c3450f8a0717e20052052c003055a16a462b8acb0a7e03b2033c00303de019a04dc05f0001026600182ad0af60db462b819916ad017e00480030302026a02ac05500bd023e1b6867910562a845378829143e20c43fd892b0dc625042fd88470236028c34c406783d245ac2a0813305f1017e00481ef05a20c140a04055800619e44158a5300120b5c17c811d0c4e138c0f840098012023c02a804900be03ec052405f800600240478055009207b4052400980ce017c004406780ce0264085800900ae015402480a59802030204cc0090132019e02a804900ce029403d82db105628bc52980c10179029603380550092005c03d80a506da19e44158a2f000202f2052c2950005019e00180550092051403381ed0cf220ac414883314a62fc406080bb12f5019e0018055014a051403340a998160044118409980aa005c499408f83ae0156004808f00aa015c14c8db480ab002402a808f05360ea202ac003011e015411a80251f9a03ec18286791052287c04c89271bb2260a04cc0e10001023e001808f00120a2402a808b00ae069489a8099038a1b9c83e8f77033e076c05a836701e5026614c806e8117000c2d480971f9a2b2c3eb814d0716022a047c00300aa002404380a92269021e0618002810b0a644774057853223f202ac00900aa015c0d2406f975a23ba02bc0091f26078202ac05512da260c865857f02810156042805500ae023c2bf903280af19e44158a530f6a45c433c882b145e01bc02b4055810a002411a829b11ba234c46b82df0afe0152042c00900f60a6c46e88e71872234a03dc0630005016e47f829d11cd006e2fc811480130024059801a801300244c18e19124d013630b80368013002400040298322000a004c009005203ec33d882b14a6030402d4009810a005c02d85c30052037473f867b105620a43ba8a07009a21d4494893b12b2306416f85fb1c0613d4279822501320022026c02900b6037473f867b0c92170c00d855510662fc44148a1f13fe3c9410d84e90236013403d40858006006c60980a9005239fc33d882b14a6016c113808680b70214024802901f619ec4158a531052287c517801b0a7a0394075806f01e224a44918919123640842fd805a81e337c401480fb1f5903ae0bb89be81cb062c33a40e1834e000a042c01b0c420214014823281bf036c01340dd9826006a042c01b031626fa014c069003600a40428d710bde021470c897c817f17bc0e440b78bde04444be40b380d200a204bc0030542076a042c01b148e000200dc0bf003602cc04288e512da25ec2c28681009220cc5f88829140e21cc0168957198e320c0ff837d016e025a016c0690059021605f896d016625ec2c28873003601244ca882b106220a441988170e6a1fec5f880bb010a24e205dca07124e012406e894909ca029405d40dd8006012415180a50dce255c0b3902d198d036643782311289030627480d8817f02cc00d80490076429433d882b14a615ba059c01b00d200b405940bd808e24e2059c00300cf005c03340a58342000a043c4e90ca501c64a489830452183c09f406f8416219200dc01b12da249c4c1857f1f59006e00d806f12de21d44ac89290a6615fc33d8c19106220a43fd8a0707da17bc2f285fb00e2207c4a5850313ea002c112880d010e0372038c06f1252006c038409984a20f32038c00312de15fc33d882b14a617ec60c83ed106a1bd44148a0709c60b7c4ac887500e20ba46a481770016089439080990b96239c6e38f4906f224ea04cc307073a18fc4fa406f80de441c33e8829143e00c2037c57f0cf620a450f88310ff620ac55085fb14de046c01182f309fe03fa00dc06900de006c4b68927130625242bf8679105220d450f86f5155e34bc02290cb044203f200dc06f00363e4c0c1882b1542))) (q (ReplayFast.packedGroup 6 0x37c00380870115002e0008203000601ec06d8027000f00041018006801300045988064800f0004003800900a200040ce86490002000c00280ad088217e4274805d0146002c186861b19a2033c06b885105e204ec684400b8006110402e84e90bf2000c00285fb0742089406a87da8013000400f800100b202e2003c001000e08540174007800202e2002c00101c5000e06880018006000409780050002000c0958597012e24e2000c09b0006042c0eb80010136000c08080070b3201ba003c019000b001403c8002800b0004001805f1f25000e007901700060014472800b129219e44198bf11052281c00680490012001c09a84e50ac2255a007c0090176003600289830016252400188e5173220a450f800d12ea00544198bf1053621cc63f811b002617a40074015861a0132007c39d08c214a2006c0051306002c4a4800311ca2e644148a1f001a25ec00488350dea20cc5f8829b10e631fc0078015060a008447e8d0f05ae31aa00ac1190142046c1ce8037067a08ec326820c801f04944c1400d8c9200242e180050016252400188e5173220a450f8983043207bc006896d00620c14168808303364392006c0051306002c4a4800311ca2e644198bf11052287c63f8043023620d437a88310ff620ac517829b10e6085c19d839d08ce024c66781f68017002c80b8019000a002c007804912da14cc4bd800311ca0a6c4c7883317e220a450388310ff62984439800922b60054003800d12ae23f42208c8303fe331c12d89f706fa043404484bc802b002c80b400f92f6000c472829b131e20a450f89830e9e00e2005c009001601ac002800b12ea003c4c185e9000a000c472829b0cf620a450f815910662fc44398c7f185635fc2b181f4801f00440058009001e01ac001800511ca0a6c4c19091027d003e002800b00062394024898321220a6c069400b80320164002801713061924229800311ca25b414d867b106220a441987fb143e2a645f88217008a01cc38b87b300be23f44728c7f0c0200fc00e8068800b0024005800503560002005c001001e00542e1800b001e0054004800500ea040c18c82d105ae02fc08e4015802a000200cc0090fb2000c0f4819f02b6079c0b9807d1331005600a80050fb2170c00780050aaa19e405b8828802b03ac002400f801e0002008c1771791003e002800f0012036c01a853d0b4e0872007cc13000b0014016867910562a84537800f009217e42f789690a6604544a9400f83ae001600280008017004462f40058006001404d8679105620a44198835151e2a8450f8bf10dea29bc89a8003075241c40b1811b01ce010c03b8cd1023225a2002c5c30136000c002801500ce065c0058679002220a443288d7128223bc49e85f9001e014a005c0030136252c47f887512de239c02d895909de42e40dd8dd10a660d7c1ab809d012a20c441484c314c21fec5038f171e1627dc005839c802b00142e1809b000644d40c1882b106220a455087fb143e29bc00a800f01fe07e400880231295003e0078c16802b062c04d8003000a005447f88e70c8e2ef200ac055000b085404d80590b8619240019135030620a4002809b000644d40c1882b154229bc4198bf109d21c94299801a802310ec2778009056e19e408e8c0b10560bcc1788011145e1f3c76a83eb007a0b8c3d8873b00660d0c0b6400d8c920024031802902520c6c2988189013e17fc0934007802e0102002c94f021225ba001c015000604bc00a800312f621cc00482b7202e00344a48019000e10ec4c1802500ae23f433d85bb047a20a441a8a1f0dea04640ac833b0d2a13c475680cd060a00140528956804b000c0048015000e260c092814100430c1404240198006005480b800d129225ec43980cb0092260c012805711fa19ec11e88311052298450f81190032255c85f811702360d9419d86fd0d2a3abc1ae85510042044a00cc00300ae19ec41887fb1052012402380090a4a0062012c0030092260c00a9017001a25244bd8873034600ac4ab90bf00c220c441487fb143e045c08d811906ca0cec3a386951d5e1d9c012874f12da06345be402b8092011c001801500e2344c4b6830502d500360048003002a029c040800d000e260c03d80570cf6043c41485ff00fd003600480a70106000c00a80cb009203ac02581c120e202bc048400780d60c6c047838d013d000e01580030076001c036819709d2005400480c9001a41c40858679023a20a416b8b6680db0024001806d002a01d6063901680db0c64047403b800600540048085004a0264182831b028241c2015c009000601ec00a80c9014e001c006808305ae042c055811d09c602d2003c19f00d9000e001801501920024003800d8636108c5f2808f1a75001e00a9071000e2eb462f4007814e0b5c03d8007002a00ec05940078012012402580aa80070054064800900ea000c003802b0001001e27480150076032c8388c5f036e19e40a080a301b20474046800d061a0c9c2fb80068007005401d867910621fec0c580a90162000c46040158012005405dc01700d5000e0628002816b064c00140af83ca000a054c1cf0005029e0e28002814b2f74001406980d2029a047c469000502167e6800280db01b4001408385f2000a040c2fb000501f6134800280c70a8400140478546000a00ac0630106) (q (ReplayFast.packedGroup 1 0x41018001000600140ce800b00ca001c0b1800d015a028c00884e90882002409085f90fb60bc406a8224801b000400680db009e001a006c003000e) (ReplayFast.packedGroup 0 0x3000203ba001c001003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459143 : (runProg 6 (evenMask 217) (s2459143,get4 s2459143 0) p2459143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h47 h48 h50 h54 h58 h59 h64 h81 h91 h114 h122 h123 h125 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1257 81) 91) 121)
  have good : Claims4 f s2459143 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u70 Z1095 70),(R u7 Z1968 7),Z2807⟩,⟨⟨(R u1 Z373 1),Z3951,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R Z2192 u44 44) u47 47),(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨Z616,Z4049,Z616,Z616⟩,(R (R Z1531 u96 96) u126 126),Z2346,Z3373⟩,⟨⟨(R u81 Z873 81),Z4166,(R u81 Z873 81),(R u81 Z873 81)⟩,Z1769,(R u50 Z2650 50),Z3613⟩⟩,⟨⟨⟨Z163,Z3839,Z163,Z163⟩,(R u71 Z1144 71),(R u48 Z2019 48),Z2833⟩,⟨⟨Z440,Z3984,Z440,Z440⟩,(R u91 Z1403 91),(R Z2222 u123 123),(R u57 Z3117 57)⟩,⟨⟨(R u70 Z667 70),Z4085,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1578 91),(R Z2432 u112 112),Z3424⟩,⟨(R u91 Z942 91),(R Z1825 u44 44),Z2666,Z3653⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3876,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1193,(R u57 Z2076 57),Z2855⟩,⟨⟨(R u91 Z506 91),Z4008,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1450,Z2276,Z3245⟩,⟨⟨(R u71 Z717 71),Z4117,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u1 Z1644 1),(R u121 (R u81 Z2532 81) 121),Z3488⟩,⟨Z987,Z1852,(R Z2699 u114 114),Z3712⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3911,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1292 u58 58),(R Z2142 u58 58),(R Z2909 u118 118)⟩,⟨⟨Z557,Z4028,Z557,Z557⟩,Z1486,(R Z2328 u125 125),Z3320⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4137,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1715,(R Z2618 u59 59),Z3550⟩,⟨Z1039,(R u54 (R u6 Z1915 6) 54),(R u54 (R u50 Z2754 50) 54),Z3761⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3817,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1110,(R u71 Z1988 71),Z2813⟩,⟨⟨(R u1 Z382 1),Z3961,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1375,(R (R Z2196 u47 47) u59 59),Z3098⟩,⟨⟨Z633,Z4054,Z633,Z633⟩,(R u32 Z1537 32),(R (R Z2379 u112 112) u126 126),Z3380⟩,⟨Z898,Z1789,Z2654,Z3617⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3858,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u71 Z1153 71),(R u48 Z2028 48),Z2837⟩,⟨⟨Z460,Z3992,Z460,Z460⟩,(R u91 Z1410 91),Z2257,(R u57 Z3124 57)⟩,⟨⟨(R u70 Z674 70),Z4089,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1589 32),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3432⟩,⟨Z962,Z1833,Z2680,Z3660⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3881,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1213 u96 96),(R u57 Z2083 57),Z2859⟩,⟨⟨(R (R Z522 u67 67) u73 73),(R Z4012 u126 126),(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1457,(R Z2299 u47 47),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z726 71),(R Z4121 u126 126),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u1 Z1659 1),(R u54 (R u50 Z2548 50) 54),Z3508⟩,⟨Z995,(R Z1874 u5 5),(R u54 Z2710 54),Z3718⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3921,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1306,Z2156,(R u57 Z2925 57)⟩,⟨⟨Z575,Z4032,Z575,Z575⟩,Z1491,(R u48 Z2332 48),Z3327⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z4154,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,(R (R (R Z1743 u66 66) u97 97) u114 114),Z2624,Z3566⟩,⟨(R u81 Z1048 81),(R u6 Z1923 6),(R u54 (R u50 Z2760 50) 54),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3824,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1120 7),(R u71 Z1999 71),Z2818⟩,⟨⟨Z421,Z3973,Z421,Z421⟩,Z1389,Z2205,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u6 Z642 6),Z4060,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1549,Z2421,Z3386⟩,⟨(R u91 (R u81 Z926 81) 91),(R (R Z1798 u67 67) u97 97),(R u50 Z2658 50),Z3623⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3862,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1163,(R Z2059 u112 112),Z2841⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3996,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1417,Z2264,Z3211⟩,⟨⟨Z686,Z4107,Z686,Z686⟩,(R u32 Z1599 32),Z2488,Z3437⟩,⟨Z973,Z1839,Z2690,Z3670⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3885,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1235 57),(R (R Z2112 u73 73) u97 97),Z2890⟩,⟨⟨Z530,Z4016,Z530,Z530⟩,(R (R Z1477 u89 89) u125 125),Z2311,Z3295⟩,⟨⟨(R u71 Z732 71),Z4127,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u50 Z1696 50),(R u54 (R u50 Z2560 50) 54),Z3514⟩,⟨Z1003,Z1881,Z2739,Z3724⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3933,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1318 u89 89) u122 122),Z2165,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z579,Z4038,Z579,Z579⟩,(R u32 Z1496 32),Z2336,Z3335⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z4158,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,Z1748,(R Z2641 u123 123),Z3581⟩,⟨(R u6 Z1069 6),(R u70 Z1938 70),(R u54 (R u50 Z2765 50) 54),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1129 7),(R u71 Z2004 71),Z2823⟩,⟨⟨Z431,Z3980,Z431,Z431⟩,(R u32 Z1393 32),(R Z2217 u123 123),(R u57 Z3110 57)⟩,⟨⟨(R u6 Z650 6),Z4079,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1572 91),Z2427,Z3413⟩,⟨(R u91 Z933 91),(R Z1820 u44 44),(R u50 Z2662 50),Z3641⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3868,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u32 Z1174 32),(R u57 Z2067 57),Z2846⟩,⟨⟨Z481,Z4004,Z481,Z481⟩,Z1431,(R Z2271 u112 112),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨(R u7 Z697 7),(R Z4111 u126 126),(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R u32 Z1610 32) u64 64),(R u57 Z2499 57),Z3445⟩,⟨Z977,Z1848,(R Z2694 u114 114),Z3696⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3900,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1274,Z2135,Z2903⟩,⟨⟨(R Z550 u44 44),Z4022,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u32 Z1482 32),(R Z2323 u125 125),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨⟨(R u48 Z746 48),Z4131,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1704,Z2613,Z3524⟩,⟨(R (R Z1027 u5 5) u17 17),(R (R Z1901 u69 69) u97 97),(R (R Z2748 u118 118) u125 125),Z3756⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3940,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u91 Z1354 91),(R Z2169 u122 122),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z599,Z4044,Z599,Z599⟩,Z1512,(R u48 Z2341 48),Z3351⟩,⟨⟨(R u50 Z858 50),Z4162,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1754,(R Z2646 u123 123),Z3596⟩,⟨(R u54 (R u6 Z1077 6) 54),(R Z1952 u118 118),(R u54 (R u50 Z2770 50) 54),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u70 Z1097 70),(R u7 Z1971 7),Z2808⟩,⟨⟨(R u1 Z376 1),Z3955,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3095⟩,⟨⟨Z622,Z4051,Z622,Z622⟩,(R (R Z1533 u96 96) u126 126),Z2348,Z3375⟩,⟨⟨(R u81 Z876 81),(R Z4167 u126 126),(R u81 Z876 81),(R u81 Z876 81)⟩,Z1777,(R u50 Z2651 50),Z3614⟩⟩,⟨⟨⟨Z164,Z3840,Z164,Z164⟩,(R u71 Z1148 71),(R u48 Z2022 48),Z2834⟩,⟨⟨Z442,Z3987,Z442,Z442⟩,(R u91 Z1404 91),Z2251,(R u57 Z3118 57)⟩,⟨⟨(R u70 Z668 70),Z4086,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1579 91),(R Z2433 u112 112),Z3425⟩,⟨Z951,Z1828,Z2667,Z3654⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3878,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1196,(R u57 Z2078 57),Z2856⟩,⟨⟨Z507,Z4009,Z507,Z507⟩,Z1451,Z2283,Z3246⟩,⟨⟨(R u71 Z720 71),Z4118,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u1 Z1647 1),(R u54 (R u50 Z2542 50) 54),Z3491⟩,⟨Z989,Z1860,Z2700,Z3713⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3915,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1293 u58 58),(R (R Z2143 u44 44) u58 58),(R Z2911 u118 118)⟩,⟨⟨Z563,Z4029,Z563,Z563⟩,Z1487,Z2329,Z3321⟩,⟨⟨(R u48 (R u32 Z758 32) 48),(R Z4138 u126 126),(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1730,(R Z2620 u59 59),Z3557⟩,⟨(R u81 Z1041 81),(R u6 Z1918 6),(R u54 Z2755 54),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3818,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1113 7),(R u71 Z1991 71),Z2814⟩,⟨⟨(R u1 Z383 1),Z3967,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u32 Z1386 32),Z2198,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u6 Z635 6),Z4057,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1538 32),(R (R Z2381 u112 112) u126 126),Z3382⟩,⟨Z905,(R (R Z1794 u67 67) u97 97),Z2655,Z3618⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3859,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u71 Z1155 71),Z2034,Z2838⟩,⟨⟨Z463,Z3993,Z463,Z463⟩,(R u91 Z1411 91),Z2258,(R u54 Z3166 54)⟩,⟨⟨(R u70 Z676 70),Z4102,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1590 32),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3433⟩,⟨Z964,Z1835,Z2681,Z3661⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3882,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R Z1214 u96 96),(R u121 Z2093 121),(R u54 Z2862 54)⟩,⟨⟨Z527,Z4013,Z527,Z527⟩,Z1462,(R Z2300 u47 47),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4122,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1661,(R u50 Z2551 50),Z3509⟩,⟨Z998,(R Z1875 u5 5),Z2712,Z3719⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3927,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1307,Z2158,(R u57 Z2926 57)⟩,⟨⟨Z576,Z4034,Z576,Z576⟩,(R u32 Z1492 32),(R u48 Z2333 48),Z3328⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z4155,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,(R (R (R Z1744 u66 66) u97 97) u114 114),Z2627,Z3568⟩,⟨Z1057,(R u54 (R u6 Z1924 6) 54),(R u54 Z2761 54),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1124 7),(R u71 Z2000 71),Z2819⟩,⟨⟨Z424,(R Z3975 u126 126),Z424,Z424⟩,Z1390,Z2207,(R Z3103 u123 123)⟩,⟨⟨(R u6 Z644 6),(R Z4061 u126 126),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1550,Z2422,Z3388⟩,⟨(R u81 Z928 81),Z1799,(R u50 Z2659 50),Z3629⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3863,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u32 Z1168 32),(R Z2061 u112 112),Z2843⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3997,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1421,Z2265,Z3226⟩,⟨⟨(R u7 Z688 7),Z4108,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1601 32),(R u57 (R u50 Z2490 50) 57),Z3439⟩,⟨Z974,Z1841,Z2691,Z3689⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3886,(R u7 Z293 7),(R u7 Z293 7)⟩,(R (R Z1237 u17 17) u27 27),Z2117,Z2892⟩,⟨⟨Z532,Z4018,Z532,Z532⟩,(R (R Z1479 u89 89) u125 125),Z2315,(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨⟨Z735,Z4128,Z735,Z735⟩,Z1698,(R (R u50 Z2565 50) u58 58),Z3515⟩,⟨Z1004,Z1886,Z2742,Z3733⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3935 u126 126),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1319 u89 89) u122 122),(R Z2166 u122 122),(R u121 Z2942 121)⟩,⟨⟨Z580,Z4039,Z580,Z580⟩,(R u32 Z1497 32),Z2337,Z3337⟩,⟨⟨(R (R u81 Z840 81) u89 89),Z4159,(R (R u81 Z840 81) u89 89),(R (R u81 Z840 81) u89 89)⟩,Z1749,(R Z2642 u123 123),Z3589⟩,⟨(R u6 Z1071 6),(R u70 Z1940 70),(R u54 (R u50 Z2766 50) 54),Z3783⟩⟩⟩,⟨⟨⟨⟨Z141,Z3833,Z141,Z141⟩,(R u7 Z1130 7),Z2005,Z2824⟩,⟨⟨Z433,Z3981,Z433,Z433⟩,(R u32 Z1394 32),(R Z2219 u123 123),(R u57 Z3111 57)⟩,⟨⟨(R u6 Z651 6),Z4080,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1573 91),(R Z2429 u112 112),Z3415⟩,⟨(R u91 (R u81 Z935 81) 91),(R Z1821 u44 44),(R u50 Z2663 50),Z3644⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3873,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u32 Z1178 32),(R u57 Z2070 57),Z2847⟩,⟨⟨(R Z495 u27 27),Z4005,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1433,(R Z2272 u112 112),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4112,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2502 57),Z3446⟩,⟨Z980,Z1849,(R Z2695 u114 114),Z3707⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3903,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1275,(R (R Z2138 u44 44) u58 58),(R Z2906 u118 118)⟩,⟨⟨(R Z551 u44 44),Z4023,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u32 Z1483 32),(R Z2325 u125 125),Z3317⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4134,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u50 Z1705 50),(R Z2615 u59 59),Z3545⟩,⟨(R u81 Z1031 81),Z1905,(R (R Z2750 u118 118) u125 125),Z3758⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3943,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u91 Z1356 91),Z2170,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z601 u5 5),Z4045,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1513,(R u48 Z2342 48),Z3352⟩,⟨⟨(R u50 Z860 50),(R Z4163 u126 126),(R u50 Z860 50),(R u50 Z860 50)⟩,Z1757,Z2647,Z3598⟩,⟨(R u70 Z1086 70),Z1958,(R u54 (R u50 Z2771 50) 54),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3811,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u70 Z1100 70),(R u7 Z1974 7),Z2811⟩,⟨⟨(R u1 Z377 1),Z3957,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2194 u44 44) u59 59),Z3096⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z4052,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1534,Z2360,Z3376⟩,⟨Z882,Z1778,Z2652,Z3615⟩⟩,⟨⟨⟨Z187,Z3841,Z187,Z187⟩,(R u71 Z1150 71),Z2023,Z2835⟩,⟨⟨Z443,Z3988,Z443,Z443⟩,(R u91 Z1405 91),Z2252,(R u57 Z3122 57)⟩,⟨⟨(R u70 Z670 70),Z4087,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1584 u96 96),(R u48 Z2450 48),Z3427⟩,⟨Z952,Z1829,Z2678,Z3656⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3879,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1202,(R u57 Z2080 57),Z2857⟩,⟨⟨(R u91 Z510 91),Z4010,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1452,(R Z2297 u47 47),Z3247⟩,⟨⟨(R u71 Z721 71),Z4119,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u1 Z1653 1),(R u50 Z2545 50),Z3500⟩,⟨Z992,Z1866,(R u54 Z2703 54),Z3715⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3917,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1294 u58 58),Z2152,(R u57 Z2923 57)⟩,⟨⟨Z569,(R Z4030 u126 126),Z569,Z569⟩,Z1488,(R u48 Z2330 48),Z3322⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4139,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R (R Z1741 u66 66) u97 97),Z2621,Z3563⟩,⟨(R u81 Z1043 81),(R u6 Z1920 6),(R u54 (R u50 Z2758 50) 54),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3820,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1116 7),(R u71 Z1993 71),Z2815⟩,⟨⟨(R u1 Z385 1),Z3969,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u32 Z1387 32),Z2200,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u6 Z638 6),Z4058,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1543 32),Z2419,Z3384⟩,⟨(R (R Z919 u17 17) u27 27),(R (R Z1795 u67 67) u97 97),Z2656,Z3619⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3860,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1156 71),Z2043,Z2839⟩,⟨⟨Z466,Z3994,Z466,Z466⟩,Z1415,Z2259,(R u54 Z3178 54)⟩,⟨⟨(R u70 Z677 70),Z4103,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1593 32),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3434⟩,⟨Z970,Z1836,Z2682,Z3663⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3883,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1223 57),(R u121 Z2096 121),Z2869⟩,⟨⟨Z528,Z4014,Z528,Z528⟩,Z1468,(R Z2302 u47 47),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4123,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1693,(R u54 (R u50 Z2553 50) 54),Z3510⟩,⟨Z1001,(R Z1876 u5 5),Z2726,Z3721⟩⟩,⟨⟨⟨Z315,Z3929,Z315,Z315⟩,Z1312,Z2161,(R u57 Z2927 57)⟩,⟨⟨Z577,Z4036,Z577,Z577⟩,(R u32 Z1493 32),Z2334,Z3331⟩,⟨⟨(R u81 (R u65 Z830 65) 81),(R Z4156 u126 126),(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,(R (R Z1745 u66 66) u114 114),Z2630,Z3569⟩,⟨(R u6 Z1063 6),(R u54 (R u6 Z1925 6) 54),(R u54 Z2762 54),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3828,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1126 7),(R u71 Z2002 71),Z2820⟩,⟨⟨Z425,Z3977,Z425,Z425⟩,Z1391,Z2209,(R Z3104 u122 122)⟩,⟨⟨(R u6 Z647 6),Z4062,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1560 u27 27),Z2424,Z3390⟩,⟨(R u91 Z929 91),Z1800,(R u50 Z2660 50),Z3632⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3864,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1170,(R Z2063 u112 112),Z2844⟩,⟨⟨Z474,Z3998,Z474,Z474⟩,(R Z1427 u96 96),Z2269,(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4109,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1608 32),(R u57 (R u50 Z2493 50) 57),Z3441⟩,⟨Z975,Z1846,Z2692,Z3690⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3895,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1269,Z2124,Z2893⟩,⟨⟨Z539,Z4020,Z539,Z539⟩,(R (R Z1480 u89 89) u125 125),Z2317,(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨⟨Z739,Z4129,Z739,Z739⟩,(R u50 Z1699 50),Z2594,Z3517⟩,⟨Z1006,Z1892,Z2745,Z3735⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3937,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1320 u89 89) u122 122),(R Z2167 u122 122),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z590,Z4042,Z590,Z590⟩,Z1500,Z2339,Z3339⟩,⟨⟨Z845,(R Z4160 u126 126),Z845,Z845⟩,Z1751,(R Z2644 u123 123),Z3591⟩,⟨(R u54 (R u6 Z1073 6) 54),(R u70 Z1944 70),(R u54 Z2767 54),Z3784⟩⟩⟩,⟨⟨⟨⟨Z161,Z3835,Z161,Z161⟩,(R u71 Z1139 71),Z2011,Z2829⟩,⟨⟨Z434,Z3982,Z434,Z434⟩,Z1395,(R Z2220 u123 123),(R u57 Z3112 57)⟩,⟨⟨(R u6 Z653 6),Z4081,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1575,(R Z2430 u112 112),Z3417⟩,⟨(R u81 Z937 81),(R Z1823 u44 44),Z2664,Z3651⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3874,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 Z1181 32),(R u57 Z2072 57),Z2849⟩,⟨⟨(R Z498 u27 27),Z4006,(R Z498 u27 27),(R Z498 u27 27)⟩,Z1434,(R Z2274 u112 112),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4113,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R u32 Z1612 32) u64 64),(R u121 Z2525 121),Z3462⟩,⟨Z981,Z1850,(R Z2696 u114 114),Z3708⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3905,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1277,(R (R Z2140 u44 44) u58 58),(R Z2907 u118 118)⟩,⟨⟨(R Z552 u44 44),Z4026,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u32 Z1484 32),(R Z2326 u125 125),Z3318⟩,⟨⟨(R u32 Z751 32),Z4135,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u50 Z1707 50),(R Z2616 u59 59),Z3546⟩,⟨(R u81 Z1035 81),(R u6 Z1909 6),(R (R Z2751 u118 118) u125 125),Z3759⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3945,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u91 Z1365 91),Z2185,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z602 u5 5),(R Z4046 u126 126),(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1529 u96 96) u126 126),(R u48 Z2343 48),Z3353⟩,⟨⟨(R u50 Z863 50),Z4164,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1760,(R u50 Z2648 50),Z3602⟩,⟨(R u70 Z1089 70),(R u7 Z1962 7),(R u54 Z2777 54),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3816,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1105 u118 118),(R u7 Z1977 7),Z2812⟩,⟨⟨(R u1 Z379 1),Z3959,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3097⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4053,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R u32 Z1536 32),Z2362,Z3378⟩,⟨(R (R Z897 u66 66) u114 114),Z1780,Z2653,Z3616⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3854,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u71 Z1152 71),(R u48 Z2025 48),Z2836⟩,⟨⟨Z446,Z3991,Z446,Z446⟩,(R u91 Z1409 91),Z2253,(R u57 Z3123 57)⟩,⟨⟨(R u70 Z673 70),(R Z4088 u126 126),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1588 32),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3430⟩,⟨Z953,Z1832,Z2679,Z3658⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3880,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1210 u96 96),(R u57 Z2081 57),Z2858⟩,⟨⟨(R u91 Z519 91),(R Z4011 u126 126),(R u91 Z519 91),(R u91 Z519 91)⟩,Z1453,(R Z2298 u47 47),Z3257⟩,⟨⟨(R u71 Z723 71),Z4120,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u1 Z1656 1),(R u54 (R u50 Z2547 50) 54),Z3501⟩,⟨Z993,Z1869,(R u54 Z2707 54),Z3716⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3919,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1295 u58 58),Z2154,(R u57 Z2924 57)⟩,⟨⟨Z574,Z4031,Z574,Z574⟩,Z1490,(R u48 Z2331 48),Z3323⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z4153,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,(R (R (R Z1742 u66 66) u97 97) u114 114),Z2623,Z3564⟩,⟨Z1045,(R u54 (R u6 Z1921 6) 54),(R u54 (R u50 Z2759 50) 54),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3823,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1118 7),(R u71 Z1997 71),Z2817⟩,⟨⟨(R u1 Z386 1),Z3971,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u32 Z1388 32),Z2203,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u6 Z641 6),Z4059,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1544 32),Z2420,Z3385⟩,⟨(R u81 Z925 81),(R (R Z1796 u67 67) u97 97),Z2657,Z3620⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3861,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1158,Z2049,Z2840⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3995,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1416,Z2263,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4104,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1595 32),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3436⟩,⟨Z972,Z1837,Z2683,Z3665⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3884,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1226 57),(R u121 Z2102 121),(R Z2884 u64 64)⟩,⟨⟨Z529,Z4015,Z529,Z529⟩,(R (R Z1476 u89 89) u125 125),Z2306,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4126,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1695,(R u54 (R u50 Z2554 50) 54),Z3512⟩,⟨Z1002,Z1880,Z2738,Z3722⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3931,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1317 u89 89) u122 122),(R Z2164 u122 122),(R u57 Z2928 57)⟩,⟨⟨Z578,Z4037,Z578,Z578⟩,(R u32 Z1494 32),Z2335,Z3333⟩,⟨⟨(R u81 (R u65 Z834 65) 81),Z4157,(R u81 (R u65 Z834 65) 81),(R u81 (R u65 Z834 65) 81)⟩,Z1746,Z2633,Z3570⟩,⟨(R u54 (R u6 Z1067 6) 54),(R u70 Z1935 70),(R u54 (R u50 Z2764 50) 54),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1127 7),(R u71 Z2003 71),Z2821⟩,⟨⟨Z428,Z3979,Z428,Z428⟩,(R u32 Z1392 32),Z2214,(R u57 Z3106 57)⟩,⟨⟨(R u6 Z648 6),Z4078,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1571 91),Z2425,Z3412⟩,⟨Z931,Z1811,(R u50 Z2661 50),Z3635⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3866,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u32 Z1172 32),Z2064,Z2845⟩,⟨⟨Z478,Z4003,Z478,Z478⟩,Z1428,(R Z2270 u112 112),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4110,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R u32 Z1609 32) u64 64),(R u57 (R u50 Z2496 50) 57),Z3443⟩,⟨Z976,Z1847,Z2693,Z3692⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3899,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1271,Z2126,Z2902⟩,⟨⟨(R Z549 u44 44),Z4021,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1481,Z2320,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u32 Z745 32),(R Z4130 u126 126),(R u32 Z745 32),(R u32 Z745 32)⟩,(R u50 Z1701 50),Z2606,Z3521⟩,⟨Z1019,(R (R Z1900 u69 69) u97 97),(R (R Z2747 u118 118) u125 125),Z3739⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3939,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1321 u122 122),(R Z2168 u122 122),Z3052⟩,⟨⟨Z596,Z4043,Z596,Z596⟩,Z1506,(R u48 Z2340 48),Z3341⟩,⟨⟨Z856,Z4161,Z856,Z856⟩,Z1752,(R Z2645 u123 123),Z3593⟩,⟨(R u54 (R u6 Z1076 6) 54),(R u70 Z1949 70),(R u54 Z2768 54),Z3786⟩⟩⟩,⟨⟨⟨⟨Z162,Z3837,Z162,Z162⟩,(R u71 Z1142 71),(R u48 Z2016 48),Z2830⟩,⟨⟨Z437,Z3983,Z437,Z437⟩,(R Z1399 u27 27),(R Z2221 u123 123),(R u57 Z3116 57)⟩,⟨⟨(R u70 Z664 70),Z4084,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1576,(R Z2431 u112 112),Z3422⟩,⟨(R u91 (R u81 Z939 81) 91),(R Z1824 u44 44),Z2665,Z3652⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3875,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1186,(R u57 Z2074 57),Z2850⟩,⟨⟨(R Z500 u27 27),Z4007,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1438,(R Z2275 u112 112),(R (R Z3237 u47 47) u59 59)⟩,⟨⟨(R Z709 u47 47),Z4114,(R Z709 u47 47),(R Z709 u47 47)⟩,(R (R u32 Z1613 32) u64 64),(R u121 (R u81 Z2529 81) 121),Z3467⟩,⟨Z984,Z1851,(R Z2697 u114 114),Z3710⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3907,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1291 u58 58),(R (R Z2141 u44 44) u58 58),(R Z2908 u118 118)⟩,⟨⟨(R Z553 u44 44),Z4027,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u32 Z1485 32),(R Z2327 u125 125),Z3319⟩,⟨⟨(R u48 Z752 48),Z4136,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u50 Z1710 50),Z2617,Z3547⟩,⟨(R u81 Z1037 81),(R u6 Z1912 6),(R Z2752 u125 125),Z3760⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3947,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R (R Z2191 u44 44) u47 47) u59 59),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z610,Z4047,Z610,Z610⟩,(R (R Z1530 u96 96) u126 126),(R u48 Z2345 48),Z3372⟩,⟨⟨(R Z866 u17 17),(R Z4165 u126 126),(R Z866 u17 17),(R Z866 u17 17)⟩,Z1763,(R u50 Z2649 50),Z3611⟩,⟨(R u70 Z1091 70),(R u7 Z1965 7),Z2806,Z3792⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459143 ok2459143)
