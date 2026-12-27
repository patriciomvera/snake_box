import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2446443 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3473717) (lf 155655) (lf 155655)) (node (lf 99517413531813) (lf 117661166649416) (lf 99517413531813) (lf 99517413531813)) (lf 5839118407) (lf 1585320401457348640)) (node (node (lf 1302663) (lf 3318163) (lf 1302663) (lf 1302663)) (lf 12685025453) (lf 14832738501) (lf 16712016041)) (node (node (lf 84023517546408279781031942) (lf 14362001413) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103366241058964) (lf 118761551593620) (lf 1071986469257216176)) (node (node (lf 12684861589) (lf 15301640209) (lf 12684861589) (lf 12684861589)) (lf 12819325111) (lf 51133398294557) (lf 3547567))) (node (node (node (lf 1089541) (lf 3506491) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 125358687682646) (lf 96218610196643) (lf 96218610196643)) (lf 1477220814650114056) (lf 123709622460577)) (node (node (lf 1204243) (lf 3457383) (lf 1204243) (lf 1204243)) (lf 11879702699) (lf 14027448519) (lf 68726792478821)) (node (node (lf 31338296188951) (lf 1187975) (lf 31338296188951) (lf 31338296188951)) (lf 12282282134) (lf 118761685827734) (lf 2072795)) (node (node (lf 12819112095) (lf 123155503644696) (lf 12819112095) (lf 12819112095)) (lf 1153025970829394080) (lf 121510733455565) (lf 3326223))) (node (node (node (lf 1630343) (lf 3539273) (lf 1630343) (lf 1630343)) (node (lf 1044931881915957412) (lf 16644915306) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 58829979623499) (lf 1876069)) (node (node (lf 46730922074131) (lf 3539315) (lf 46730922074131) (lf 46730922074131)) (lf 11879686313) (lf 14027448521) (lf 15906676909)) (node (node (lf 972865490711117960) (lf 14362402902) (lf 972865490711117960) (lf 972865490711117960)) (lf 11584834534455803985946) (lf 136903762026697) (lf 141304224522429)) (node (node (lf 123705863954585) (lf 138549740404776) (lf 123705863954585) (lf 123705863954585)) (lf 46734412128323) (lf 6510338139) (lf 3195163))) (node (node (node (lf 1286289) (lf 3424597) (lf 1286289) (lf 1286289)) (lf 837765199746654370) (lf 5436448843) (lf 129757741613220)) (node (node (lf 117110136316053) (lf 1187845) (lf 117110136316053) (lf 117110136316053)) (lf 31339638579221) (lf 102157552558725185994768402) (lf 17248936173)) (node (node (lf 2214830107) (lf 11275477032) (lf 2214830107) (lf 2214830107)) (lf 16980091067) (lf 50033349713947) (lf 2105593)) (node (node (lf 11476983971) (lf 119858981978166) (lf 11476983971) (lf 11476983971)) (lf 125907840344261) (lf 123710025195679) (lf 3457321)))) (node (node (node (node (lf 548899) (lf 3408183) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 128656283091016) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 118211393167559) (lf 123710025212121)) (node (node (lf 1695903) (lf 3440993) (lf 1695903) (lf 1695903)) (lf 15906349229) (lf 1695823) (lf 1925227)) (node (node (lf 118208171548823) (lf 15033171973) (lf 118208171548823) (lf 118208171548823)) (lf 34638441930775) (lf 52232641470535) (lf 811091)) (node (node (lf 1302559) (lf 2031633) (lf 1302559) (lf 1302559)) (lf 12819292319) (lf 68725987057749) (lf 3227913))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 783718705347707014) (lf 123159932829786) (lf 783718705347707014) (lf 783718705347707014)) (lf 128107132035269) (lf 9445746397716005126304)) (node (node (lf 5570207763) (lf 3391851) (lf 5570207763) (lf 5570207763)) (lf 11745452199) (lf 16040714443) (lf 68726792478765)) (node (node (lf 10330428896601853558792) (lf 11275395112) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339772813337) (lf 119311441764553) (lf 1794235)) (node (node (lf 14966579355) (lf 138548666662936) (lf 14966579355) (lf 14966579355)) (lf 5033730115) (lf 139103322218709) (lf 3277077))) (node (node (node (lf 79791760605864921497911300) (lf 3260747) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1044931881915941000) (lf 12175328513094859710530) (lf 1603340847750594628)) (node (node (lf 46732801155093) (lf 3219847) (lf 46732801155093) (lf 46732801155093)) (lf 3691421747) (lf 15101206733) (lf 1957999)) (node (node (lf 50031738740763) (lf 15033491552) (lf 50031738740763) (lf 50031738740763)) (lf 1548349) (lf 123709622395033) (lf 901214)) (node (node (lf 15100813465) (lf 116560312827956) (lf 15100813465) (lf 15100813465)) (lf 55530505183301) (lf 6510338127) (lf 3178785))) (node (node (node (lf 1417373) (lf 3359063) (lf 1417373) (lf 1417373)) (lf 1417261) (lf 5436448837) (lf 196819964149830)) (node (node (lf 7822230218758660702340) (lf 11274616837) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 33538930286629) (lf 46734814781461) (lf 16040927409)) (node (node (lf 2214830101) (lf 12215001142) (lf 2214830101) (lf 2214830101)) (lf 12685058205) (lf 12765561280206010400794) (lf 3187075)) (node (node (lf 55528088969251) (lf 16644489270) (lf 55528088969251) (lf 55528088969251)) (lf 8412634141899923931268) (lf 122610245099679) (lf 3195179)))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 119860995244116) (lf 1368103) (lf 1368103)) (lf 963883583311200390) (lf 123710025179297)) (node (node (lf 139273) (lf 3391845) (lf 139273) (lf 139273)) (lf 3288719399) (lf 7449747535) (lf 59930564976683)) (node (node (lf 118209782210711) (lf 15704342533) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579666835947558) (lf 1540278906820018198) (lf 141303956185305)) (node (node (lf 2080595991) (lf 92369177608216) (lf 2080595991) (lf 2080595991)) (lf 12819341473) (lf 68725718556749) (lf 3260685))) (node (node (node (lf 1613957) (lf 3342661) (lf 1613957) (lf 1613957)) (node (lf 31338833158153) (lf 138553095848026) (lf 31338833158153) (lf 31338833158153)) (lf 8560262142083443769540) (lf 7181475939)) (node (node (lf 3422773267) (lf 3342701) (lf 3422773267) (lf 3422773267)) (lf 16040452263) (lf 8781650092566125297862) (lf 13429788191944845393964)) (node (node (lf 84122774184073) (lf 12214919222) (lf 84122774184073) (lf 84122774184073)) (lf 1531963) (lf 136904298930391) (lf 208915598770268)) (node (node (lf 8191210140627843104918) (lf 109962437656616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 6644392003) (lf 139103053717709) (lf 3277079))) (node (node (node (lf 7379454313395251101828) (lf 3211601) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 58827831894059) (lf 120410282221763) (lf 1603340847750348836)) (node (node (lf 83418980840616371454885892) (lf 3441021) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3959873587) (lf 6107603027) (lf 7449960527)) (node (node (lf 87421711769747) (lf 15704580202) (lf 87421711769747) (lf 87421711769747)) (lf 68723570860077) (lf 9150562459341049888920) (lf 7382745150)) (node (node (lf 6644080675) (lf 125356405981236) (lf 6644080675) (lf 6644080675)) (lf 97926681079912863791333380) (lf 52232909938719) (lf 3424547))) (node (node (node (lf 253969) (lf 3490135) (lf 253969) (lf 253969)) (lf 3288703013) (lf 7315497029) (lf 1612349146315407398)) (node (node (lf 47830433718291) (lf 12214255621) (lf 47830433718291) (lf 47830433718291)) (lf 11363464596172608782356) (lf 12544200348022960848916) (lf 17248919761)) (node (node (lf 6241361941) (lf 14227767313) (lf 6241361941) (lf 6241361941)) (lf 9298010295745849426076) (lf 999920078253801626) (lf 3260675)) (node (node (lf 55528894308389) (lf 117660227125306) (lf 55528894308389) (lf 55528894308389)) (lf 1630279) (lf 1008928926440472734) (lf 3457325)))) (node (node (node (node (lf 1335443) (lf 3277113) (lf 1335443) (lf 1335443)) (node (lf 3691323431) (lf 16644735060) (lf 3691323431) (lf 3691323431)) (lf 44535120437257) (lf 141302345474265)) (node (node (lf 1187977) (lf 3539301) (lf 1187977) (lf 1187977)) (lf 7449468971) (lf 6375989319) (lf 13355938164705535475754)) (node (node (lf 1253401) (lf 16912449541) (lf 1253401) (lf 1253401)) (lf 11437260579116744491030) (lf 119311441649815) (lf 16712007896)) (node (node (lf 6375596055) (lf 109961363914776) (lf 6375596055) (lf 6375596055)) (lf 17248526497) (lf 123709890978005) (lf 3211535))) (node (node (node (lf 581639) (lf 3408201) (lf 581639) (lf 581639)) (node (lf 10920724719606218145800) (lf 138553498501216) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 8560262142083443769480) (lf 811075)) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (lf 11879702701) (lf 12396576851988690042896) (lf 15906726061)) (node (node (lf 720660063086346376) (lf 13422878792) (lf 720660063086346376) (lf 720660063086346376)) (lf 34638576115739) (lf 136903762043033) (lf 17249050845)) (node (node (lf 10625473221738958618640) (lf 123156577386536) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 111063963566275) (lf 9298154428528259072156) (lf 3473689))) (node (node (node (lf 368669) (lf 3277139) (lf 368669) (lf 368669)) (lf 10994736881380318609451) (lf 129206509461699) (lf 130307497435301)) (node (node (lf 99516339626131) (lf 3383707) (lf 99516339626131) (lf 99516339626131)) (lf 3959840787) (lf 5839151171) (lf 16040943823)) (node (node (lf 120407060603027) (lf 16912539772) (lf 120407060603027) (lf 120407060603027)) (lf 11658617006051033448476) (lf 51133398278219) (lf 17249050849)) (node (node (lf 6644129827) (lf 102266795671606) (lf 6644129827) (lf 6644129827)) (lf 117111747289283) (lf 6376054815) (lf 3227943))) (node (node (node (lf 9961593105864873607174) (lf 3440987) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 90673421238059478307651620) (lf 14832738507) (lf 136904835899593)) (node (node (lf 47832446984211) (lf 13422362629) (lf 47832446984211) (lf 47832446984211)) (lf 103915996881045) (lf 119311307415701) (lf 17248886961)) (node (node (lf 12684861595) (lf 14630469649) (lf 12684861595) (lf 12684861595)) (lf 4228341791) (lf 68725987057755) (lf 3416479)) (node (node (lf 99517145063587) (lf 128655343566906) (lf 99517145063587) (lf 99517145063587)) (lf 47834058006599) (lf 53332690051105) (lf 3309873))))) (node (node (node (node (node (lf 548871) (lf 3506485) (lf 548871) (lf 548871)) (node (lf 125905692598437) (lf 119860189937736) (lf 125905692598437) (lf 125905692598437)) (lf 98530627489893313900199942) (lf 12986944728738600452128)) (node (node (lf 1433735) (lf 3342687) (lf 1433735) (lf 1433735)) (lf 15906250925) (lf 15906480325) (lf 15638012073)) (node (node (lf 100615582834835) (lf 14362386518) (lf 100615582834835) (lf 100615582834835)) (lf 103366241058964) (lf 120960574849172) (lf 1153052362329948336)) (node (node (lf 14832345237) (lf 15302008932) (lf 14832345237) (lf 14832345237)) (lf 12819325103) (lf 68725718605901) (lf 3383707))) (node (node (node (lf 73733) (lf 3522875) (lf 73733) (lf 73733)) (node (lf 100616656707747) (lf 128657222615126) (lf 100616656707747) (lf 100616656707747)) (lf 1477224663142154248) (lf 9445746397716005191888)) (node (node (lf 1543675923) (lf 3506535) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 14966989007) (lf 59930565189709)) (node (node (lf 31338296188949) (lf 10200743943) (lf 31338296188949) (lf 31338296188949)) (lf 104465886920854) (lf 999917878962077846) (lf 2072763)) (node (node (lf 14966595743) (lf 125354526933016) (lf 14966595743) (lf 14966595743)) (lf 140750240481440) (lf 139103053766869) (lf 3178773))) (node (node (node (lf 40134926082057) (lf 3162443) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 138554169589866) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 58829979639883) (lf 59930162520133)) (node (node (lf 46732801122323) (lf 3252619) (lf 46732801122323) (lf 46732801122323)) (lf 11879686313) (lf 15101206735) (lf 16980484301)) (node (node (lf 1269787) (lf 14630469639) (lf 1269787) (lf 1269787)) (lf 11584825526706189451290) (lf 119311307448473) (lf 139104127525053)) (node (node (lf 15100813471) (lf 100067638165556) (lf 15100813471) (lf 15100813471)) (lf 55530505150531) (lf 53332690001999) (lf 3244315))) (node (node (node (lf 1417361) (lf 3473749) (lf 1417361) (lf 1417361)) (lf 1053937981860438178) (lf 5167996997) (lf 1062977070777794724)) (node (node (lf 117110136348821) (lf 1089553) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834789) (lf 1744981) (lf 16040960209)) (node (node (lf 1946378261) (lf 12080021521) (lf 1946378261) (lf 1946378261)) (lf 103916399665325) (lf 12765570287955625001034) (lf 17249018081)) (node (node (lf 93469629776035) (lf 123157516910646) (lf 93469629776035) (lf 93469629776035)) (lf 125908377215173) (lf 123710025162959) (lf 3506473)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 16644636744) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 118211393151171) (lf 123710025212113)) (node (node (lf 1695919) (lf 3490145) (lf 1695919) (lf 1695919)) (lf 8707709976289488486564) (lf 5436465227) (lf 61030211084331)) (node (node (lf 118209782161559) (lf 15033475168) (lf 118209782161559) (lf 118209782161559)) (lf 31339772698647) (lf 52232641470487) (lf 811059)) (node (node (lf 2214846487) (lf 2031761) (lf 2214846487) (lf 2214846487)) (lf 105015911309487) (lf 53332555767837) (lf 3178765))) (node (node (node (lf 1122437) (lf 3547567) (lf 1122437) (lf 1122437)) (node (lf 819750800901554310) (lf 125358956118106) (lf 819750800901554310) (lf 819750800901554310)) (lf 128107668906181) (lf 9445746397715736690848)) (node (node (lf 1812127763) (lf 3441003) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 14966972615) (lf 68726792429645)) (node (node (lf 10330428900450345598984) (lf 12080021511) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339772715033) (lf 136903762043093) (lf 138554170359994)) (node (node (lf 12819095703) (lf 98967321215016) (lf 12819095703) (lf 12819095703)) (lf 6644342851) (lf 123709890928797) (lf 3162391))) (node (node (node (lf 110512261243017) (lf 3342667) (lf 110512261243017) (lf 110512261243017)) (lf 1400875) (lf 113813212455107) (lf 1603340847750594596)) (node (node (lf 46732801187861) (lf 3375485) (lf 46732801187861) (lf 46732801187861)) (lf 3959857203) (lf 15101206729) (lf 909419)) (node (node (lf 50031738707987) (lf 15301640199) (lf 50031738707987) (lf 50031738707987)) (lf 33539064504365) (lf 136904298930329) (lf 901182)) (node (node (lf 8264866511433774596240) (lf 117659824472116) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 55531042054213) (lf 6510338079) (lf 3211553))) (node (node (node (lf 1679517) (lf 3408215) (lf 1679517) (lf 1679517)) (lf 3020251173) (lf 6241787981) (lf 196819964149798)) (node (node (lf 7822230220957683957892) (lf 11275378728) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538930286613) (lf 1531274456545771588) (lf 17248919785)) (node (node (lf 4093911069) (lf 12482723857) (lf 4093911069) (lf 4093911069)) (lf 16980091061) (lf 12765570287405265141786) (lf 3195139)) (node (node (lf 55528894275619) (lf 138550679928886) (lf 55528894275619) (lf 55528894275619)) (lf 8412670170696942895236) (lf 1008928926708973774) (lf 3244331)))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 1204359) (lf 1204359)) (node (lf 30239321546787) (lf 123159530176596) (lf 30239321546787) (lf 30239321546787)) (lf 1646665) (lf 123710025113761)) (node (node (lf 270353) (lf 3424613) (lf 270353) (lf 270353)) (lf 7449485359) (lf 5302214727) (lf 61030076801099)) (node (node (lf 6715326495144419672198) (lf 15704563818) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437260579666835947542) (lf 1540282755446259734) (lf 140754200363224)) (node (node (lf 4228112411) (lf 98966247473176) (lf 4228112411) (lf 4228112411)) (lf 17248542909) (lf 68725718556701) (lf 3293453))) (node (node (node (lf 73735) (lf 3211591) (lf 73735) (lf 73735)) (node (lf 10920724719606218145828) (lf 125359358771296) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 7969930299079227113608) (lf 6778806339)) (node (node (lf 5570256915) (lf 3285391) (lf 5570256915) (lf 5570256915)) (lf 16040583343) (lf 1712209) (lf 15906726117)) (node (node (lf 119307280507029) (lf 12482723847) (lf 119307280507029) (lf 119307280507029)) (lf 34638710399019) (lf 123709622509721) (lf 208915598770236)) (node (node (lf 1318945) (lf 116559507521576) (lf 1318945) (lf 1318945)) (lf 13356277955) (lf 139103053717661) (lf 3375385))) (node (node (node (lf 237585) (lf 3244369) (lf 237585) (lf 237585)) (lf 58827831861283) (lf 129206375243971) (lf 130307766132933)) (node (node (lf 86321931657363) (lf 3473789) (lf 86321931657363) (lf 86321931657363)) (lf 3691405347) (lf 5704933443) (lf 7449960495)) (node (node (lf 102815008792731) (lf 2031623) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860061) (lf 9150593986187843141784) (lf 17249050873)) (node (node (lf 2886000675) (lf 128654940913716) (lf 2886000675) (lf 2886000675)) (lf 112713432342723) (lf 6376087631) (lf 3457315))) (node (node (node (lf 385041) (lf 3539287) (lf 385041) (lf 385041)) (lf 7315267629) (lf 7315628109) (lf 16712016101)) (node (node (lf 30238650343447) (lf 12214902838) (lf 30238650343447) (lf 30238650343447)) (lf 11363446580124630417428) (lf 1531274456545656852) (lf 17248919729)) (node (node (lf 85837127663781805736280084) (lf 14228267092) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1564735) (lf 1810525) (lf 3293443)) (node (node (lf 55528894341157) (lf 119859250413626) (lf 55528894341157) (lf 55528894341157)) (lf 43435608825923) (lf 1004422578034032798) (lf 3178801)))) (node (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (node (lf 3691307043) (lf 138552693194836) (lf 3691307043) (lf 3691307043)) (lf 1477224663142154308) (lf 123709890961569)) (node (node (lf 1319057) (lf 3359079) (lf 1319057) (lf 1319057)) (lf 4228243495) (lf 7449731143) (lf 13355938164155175485482)) (node (node (lf 18143619768341) (lf 16912523388) (lf 18143619768341) (lf 18143619768341)) (lf 105015642742935) (lf 122609976533143) (lf 140754200363224)) (node (node (lf 6375858207) (lf 116558433779736) (lf 6375858207) (lf 6375858207)) (lf 104466222547104) (lf 123709890977997) (lf 3244303))) (node (node (node (lf 1122439) (lf 3424585) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218129416) (lf 128658162139236) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 8560262142083443753096) (lf 811043)) (node (node (lf 84672462880915) (lf 3424627) (lf 84672462880915) (lf 84672462880915)) (lf 11879702697) (lf 12396644407632502292496) (lf 130307900350637)) (node (node (lf 972865490711134356) (lf 14227767303) (lf 972865490711134356) (lf 972865490711134356)) (lf 34638576050203) (lf 123709622493385) (lf 16980484317)) (node (node (lf 10625756950164884652048) (lf 125355600674856) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1613893) (lf 9298167940976408625308) (lf 3490073))) (node (node (node (lf 630813) (lf 3342675) (lf 630813) (lf 630813)) (lf 102816082665643) (lf 981897982156300482) (lf 129757943210180)) (node (node (lf 117110136283283) (lf 57349) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 5839151123) (lf 16040943791)) (node (node (lf 837756402579759250) (lf 10200743953) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685107381) (lf 51133398278171) (lf 2105597)) (node (node (lf 87650737709102135901454371) (lf 109963377180726) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 125907840311491) (lf 105784551419033653416149022) (lf 3375401))) (node (node (node (lf 1302673) (lf 3490139) (lf 1302673) (lf 1302673)) (lf 11611234469) (lf 14027432133) (lf 136904835899561)) (node (node (lf 47832447049751) (lf 13422862408) (lf 47832447049751) (lf 47832447049751)) (lf 12617949348) (lf 121510330671253) (lf 15638077617)) (node (node (lf 10805813397) (lf 14630920282) (lf 10805813397) (lf 10805813397)) (lf 4228309039) (lf 53332555816989) (lf 3449251)) (node (node (lf 125905424130211) (lf 16644522042) (lf 125905424130211) (lf 125905424130211)) (lf 5302198343) (lf 53332689952801) (lf 3375413))))) (node (node (node (node (node (lf 286739) (lf 3522869) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 123158724870216) (lf 125906229469349) (lf 125906229469349)) (lf 113812943986883) (lf 1585320401457250336)) (node (node (lf 1695879) (lf 3375457) (lf 1695879) (lf 1695879)) (lf 12684992677) (lf 15906611405) (lf 136904835670185)) (node (node (lf 118207768879251) (lf 14630469637) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 990910679573102740) (lf 1153052362061512880)) (node (node (lf 14832607389) (lf 15704342545) (lf 14832607389) (lf 14832607389)) (lf 12819325087) (lf 68725718605853) (lf 3178761))) (node (node (node (lf 172037) (lf 3277117) (lf 172037) (lf 172037)) (node (lf 100617059377319) (lf 16644751446) (lf 100617059377319) (lf 100617059377319)) (lf 1477224663142137864) (lf 8302034753247350751392)) (node (node (lf 1812111379) (lf 3539303) (lf 1812111379) (lf 1812111379)) (lf 12819243183) (lf 16040730831) (lf 59930565189677)) (node (node (lf 10330320810210796666888) (lf 10201653272) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104465886920854) (lf 122060220711062) (lf 1925339)) (node (node (lf 10671579287) (lf 128653061865496) (lf 10671579287) (lf 10671579287)) (lf 140750106263712) (lf 121510733455517) (lf 3195157))) (node (node (node (lf 79790579942186610048679940) (lf 3195211) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1044928033423917192) (lf 16913465468) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 58829979607107) (lf 59930162520101)) (node (node (lf 29139004497941) (lf 3449251) (lf 29139004497941) (lf 29139004497941)) (lf 1450157) (lf 123709085556937) (lf 16980484269)) (node (node (lf 32437673631771) (lf 14630838362) (lf 32437673631771) (lf 32437673631771)) (lf 12819341499) (lf 136903762026649) (lf 1153060608667254972)) (node (node (lf 10805813401) (lf 102266661453876) (lf 10805813401) (lf 10805813401)) (lf 55531042021443) (lf 6510338135) (lf 3277083))) (node (node (node (lf 1679505) (lf 3490133) (lf 1679505) (lf 1679505)) (lf 1053944579064430763) (lf 6241755211) (lf 7449894983)) (node (node (lf 6641530511650192507012) (lf 10200743941) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538661834773) (lf 51132995625029) (lf 17248936169)) (node (node (lf 4093878299) (lf 12080783412) (lf 4093878299) (lf 4093878299)) (lf 103916399665309) (lf 12765570287955625000986) (lf 2105569)) (node (node (lf 1351717) (lf 125356540198966) (lf 1351717) (lf 1351717)) (lf 125908377247941) (lf 123710025162911) (lf 3522857)))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 138551887888456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 927851487757353094) (lf 141302345490653)) (node (node (lf 927837191354318982) (lf 3514795) (lf 927837191354318982) (lf 927837191354318982)) (lf 1433647) (lf 5436465223) (lf 59930565173323)) (node (node (lf 100615985488019) (lf 15301640197) (lf 100615985488019) (lf 100615985488019)) (lf 34638307680279) (lf 1540282755446358086) (lf 679987)) (node (node (lf 4228128799) (lf 16912449553) (lf 4228128799) (lf 4228128799)) (lf 860289795624386718) (lf 68725987057741) (lf 3195149))) (node (node (node (lf 1220741) (lf 3178821) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 128657491050586) (lf 1384489) (lf 1384489)) (lf 128106595131529) (lf 9445746396616225063072)) (node (node (lf 3422740499) (lf 3457387) (lf 3422740499) (lf 3422740499)) (lf 16040452267) (lf 16040714439) (lf 68726792429613)) (node (node (lf 10330428900450345582600) (lf 12080701492) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 31339638497305) (lf 119311441764505) (lf 2072701)) (node (node (lf 14966579351) (lf 100066832859176) (lf 14966579351) (lf 14966579351)) (lf 5033746499) (lf 139103322218701) (lf 3211543))) (node (node (node (lf 6198790635083801870468) (lf 3359055) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 32438613270563) (lf 120410416455883) (lf 1603336999258325028)) (node (node (lf 83417800140907063963435012) (lf 3391869) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187619) (lf 8265082710607389065360) (lf 7449960527)) (node (node (lf 10404224882845128286226) (lf 15301927012) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33539064504349) (lf 136903761928345) (lf 770110)) (node (node (lf 1335331) (lf 119858847760436) (lf 1335331) (lf 1335331)) (lf 55531042086981) (lf 52232909938767) (lf 3277089))) (node (node (node (lf 1679533) (lf 3424599) (lf 1679533) (lf 1679533)) (lf 4094009387) (lf 7315529805) (lf 196819158614054)) (node (node (lf 1237015) (lf 12080021509) (lf 1237015) (lf 1237015)) (lf 31339638464533) (lf 1531274456545771540) (lf 15906709713)) (node (node (lf 6241394717) (lf 13422362641) (lf 6241394717) (lf 6241394717)) (lf 16980091053) (lf 14967087323) (lf 3219847)) (node (node (lf 29140078370853) (lf 109963645616186) (lf 29140078370853) (lf 29140078370853)) (lf 8412670172895966150788) (lf 1008928926708973726) (lf 3260715)))) (node (node (node (node (lf 1335431) (lf 3211577) (lf 1335431) (lf 1335431)) (node (lf 2751782947) (lf 125358553464916) (lf 2751782947) (lf 2751782947)) (lf 44535120453701) (lf 141302345490593)) (node (node (lf 401425) (lf 3457381) (lf 401425) (lf 401425)) (lf 3154468903) (lf 6375989323) (lf 61030076801067)) (node (node (lf 7895918115861830975622) (lf 2031621) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11437233557518980268054) (lf 12617996332616565440534) (lf 17181909224)) (node (node (lf 6375596059) (lf 100065759117336) (lf 6375596059) (lf 6375596059)) (lf 12819243169) (lf 105180088500219139439820828) (lf 3326221))) (node (node (node (lf 188423) (lf 3227975) (lf 188423) (lf 188423)) (node (lf 10920688686960707141640) (lf 128657893703776) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8560226109437932765320) (lf 6778806307)) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 53331750412361) (lf 16980484331)) (node (node (lf 119307817394327) (lf 12483354682) (lf 119307817394327) (lf 119307817394327)) (lf 34638710399003) (lf 136903762043081) (lf 208915598639164)) (node (node (lf 53328528793625) (lf 117659019165736) (lf 53328528793625) (lf 53328528793625)) (lf 13624713411) (lf 8265136760400524181660) (lf 3408153))) (node (node (node (lf 368657) (lf 3342673) (lf 368657) (lf 368657)) (lf 10994520702001000833058) (lf 129207314784459) (lf 130307766132901)) (node (node (lf 99516071190675) (lf 3506557) (lf 99516071190675) (lf 99516071190675)) (lf 3691405331) (lf 5704933395) (lf 909391)) (node (node (lf 120407194837147) (lf 2031751) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810925) (lf 9150593986187708924056) (lf 141304224751841)) (node (node (lf 3422871587) (lf 16644472884) (lf 3422871587) (lf 3422871587)) (lf 117111478853827) (lf 6376087583) (lf 3227941))) (node (node (node (lf 647185) (lf 3359067) (lf 647185) (lf 647185)) (lf 7315234853) (lf 14027432139) (lf 15638241481)) (node (node (lf 47830836387863) (lf 12482723845) (lf 47830836387863) (lf 47830836387863)) (lf 11363464594523139899412) (lf 121510599237829) (lf 15906513073)) (node (node (lf 10805813403) (lf 14362001425) (lf 10805813403) (lf 10805813403)) (lf 4228341815) (lf 53332555817045) (lf 3326211)) (node (node (lf 88255274378863047984037892) (lf 123157785346106) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 47833655337027) (lf 1843297) (lf 3211569)))) (node (node (node (node (lf 1597603) (lf 3391803) (lf 1597603) (lf 1597603)) (node (lf 3691372583) (lf 119861129461846) (lf 3691372583) (lf 3691372583)) (lf 12101424440460528091144) (lf 123709890896033)) (node (node (lf 1450129) (lf 3408231) (lf 1450129) (lf 1450129)) (lf 7449468967) (lf 100949364644900102929465414) (lf 1071986469458493610)) (node (node (lf 31337759301653) (lf 139271) (lf 31337759301653) (lf 31337759301653)) (lf 12752183462) (lf 122060287959238) (lf 140754200363224)) (node (node (lf 10805829787) (lf 117657945423896) (lf 10805829787) (lf 10805829787)) (lf 140750240579760) (lf 139103322218715) (lf 3260687))) (node (node (node (lf 1237127) (lf 3457353) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 16644866148) (lf 97318121824421) (lf 97318121824421)) (lf 1663051) (lf 7181459523)) (node (node (lf 1220629) (lf 3473779) (lf 1220629) (lf 1220629)) (lf 11879702697) (lf 114912858317001) (lf 16980484325)) (node (node (lf 972861642219094152) (lf 14228185172) (lf 972861642219094152) (lf 972861642219094152)) (lf 11584834534455804051498) (lf 136904298930389) (lf 16980484285)) (node (node (lf 10805829789) (lf 128654135607336) (lf 10805829789) (lf 10805829789)) (lf 46734143692867) (lf 1826911) (lf 3522841))) (node (node (node (lf 630829) (lf 3375445) (lf 630829) (lf 630829)) (lf 129204361732267) (lf 1053955576194228418) (lf 129757943210148)) (node (node (lf 99516339658901) (lf 1105925) (lf 99516339658901) (lf 99516339658901)) (lf 33538930286643) (lf 6107586627) (lf 131407344681134)) (node (node (lf 981871590655615122) (lf 10201735192) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685107373) (lf 52232909905995) (lf 17249050849)) (node (node (lf 11208532131) (lf 116560447045686) (lf 11208532131) (lf 11208532131)) (lf 125908377182403) (lf 123710025195735) (lf 3408169))) (node (node (node (lf 1433745) (lf 3277149) (lf 1433745) (lf 1433745)) (lf 15906218155) (lf 14832771277) (lf 128108474212521)) (node (node (lf 84022336846697872777953286) (lf 14227767301) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12617949332) (lf 120960776315076) (lf 1153052362330144976)) (node (node (lf 12684894365) (lf 15033171985) (lf 12684894365) (lf 12684894365)) (lf 4228309023) (lf 51133398294605) (lf 3482023)) (node (node (lf 99517413499043) (lf 138550948364346) (lf 99517413499043) (lf 99517413499043)) (lf 5839069255) (lf 53332555735073) (lf 3391797))))) (node (node (node (node (node (lf 548883) (lf 3359031) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 125357748158536) (lf 125906229502117) (lf 125906229502117)) (lf 118210990497987) (lf 1585320401323032608)) (node (node (lf 1433759) (lf 3408225) (lf 1433759) (lf 1433759)) (lf 15906218149) (lf 8707854109071898132676) (lf 1117020815994978472)) (node (node (lf 100615985504407) (lf 14630821978) (lf 100615985504407) (lf 100615985504407)) (lf 34638441930791) (lf 1761367) (lf 1153051262549885104)) (node (node (lf 8117414157133615939732) (lf 15704662122) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819292335) (lf 53332555767885) (lf 3211529))) (node (node (node (lf 303109) (lf 3277119) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 138552827412566) (lf 100617059360931) (lf 100617059360931)) (lf 128106595147973) (lf 9445746397716005191840)) (node (node (lf 3422724115) (lf 3359083) (lf 3422724115) (lf 3422724115)) (lf 16040468655) (lf 13893198023) (lf 68726792478797)) (node (node (lf 10330428900450345598996) (lf 11274616839) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 31339772813353) (lf 123709622509781) (lf 1925307)) (node (node (lf 12819095707) (lf 16644243480) (lf 12819095707) (lf 12819095707)) (lf 1597507) (lf 123709890928845) (lf 3227925))) (node (node (node (lf 79791760533807327459983364) (lf 3244363) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1044931881915957384) (lf 12175256455500821782594) (lf 59930162274341)) (node (node (lf 46731190542357) (lf 3187075) (lf 46731190542357) (lf 46731190542357)) (lf 1450153) (lf 14027432137) (lf 9298226494919463764140)) (node (node (lf 50031738724379) (lf 15033171975) (lf 50031738724379) (lf 50031738724379)) (lf 855787295844155546) (lf 136904298930377) (lf 7449862207)) (node (node (lf 15100813469) (lf 109963242962996) (lf 15100813469) (lf 15100813469)) (lf 46734412161093) (lf 53332690001951) (lf 3522845))) (node (node (node (lf 1679493) (lf 3539285) (lf 1679493) (lf 1679493)) (lf 1053944579064422562) (lf 7315497035) (lf 7449894951)) (node (node (lf 7822122132367603810436) (lf 10201636888) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 29140480991253) (lf 51132995624981) (lf 16040927441)) (node (node (lf 6241361947) (lf 12214255633) (lf 6241361947) (lf 6241361947)) (lf 12685058221) (lf 12765570287955624935450) (lf 3162371)) (node (node (lf 29139809902627) (lf 128655075131446) (lf 29139809902627) (lf 29139809902627)) (lf 7822338331541218279556) (lf 122610245099727) (lf 3162411)))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 117661971955796) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 963880284776317062) (lf 123710025212065)) (node (node (lf 1187857) (lf 3375461) (lf 1187857) (lf 1187857)) (lf 3288719403) (lf 6376005711) (lf 59930565173291)) (node (node (lf 118209782145171) (lf 15301910628) (lf 118209782145171) (lf 118209782145171)) (lf 30239992635415) (lf 1540282755446358038) (lf 203416228479026)) (node (node (lf 6375612447) (lf 16912621692) (lf 6375612447) (lf 6375612447)) (lf 12819341489) (lf 68725987057693) (lf 3244301))) (node (node (node (lf 1351813) (lf 3195205) (lf 1351813) (lf 1351813)) (node (lf 31338833174537) (lf 16644784218) (lf 31338833174537) (lf 31338833174537)) (lf 128107132035209) (lf 827491)) (node (node (lf 5570224147) (lf 3309933) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 16040845519) (lf 13429720636300764741676)) (node (node (lf 88520954929301) (lf 12214255623) (lf 88520954929301) (lf 88520954929301)) (lf 1405154423445192728) (lf 123709622509769) (lf 68726792364093)) (node (node (lf 14966841503) (lf 102265856147496) (lf 14966841503) (lf 14966841503)) (lf 6644359235) (lf 139103322218653) (lf 3227927))) (node (node (node (lf 7379382255801213173892) (lf 3178833) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 58827831877675) (lf 129206509478091) (lf 13134568224772871192612)) (node (node (lf 83418980732527781374738436) (lf 3416479) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3557187603) (lf 5839167571) (lf 7449960495)) (node (node (lf 10404368998033204142098) (lf 15704342535) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860085) (lf 8265118743802991411352) (lf 7382745150)) (node (node (lf 2885984291) (lf 123157382692916) (lf 2885984291) (lf 2885984291)) (lf 97926090784102505085681668) (lf 6376087639) (lf 3391779))) (node (node (node (lf 918828892453732484) (lf 3473751) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315234859) (lf 6241755205) (lf 196819963920422)) (node (node (lf 30238247673875) (lf 12080685108) (lf 30238247673875) (lf 30238247673875)) (lf 11363464596172608782372) (lf 1531270608053633044) (lf 15906709681)) (node (node (lf 4093878293) (lf 13422960712) (lf 4093878293) (lf 4093878293)) (lf 16980091037) (lf 14967070875) (lf 3227907)) (node (node (lf 55528357437477) (lf 116560715481146) (lf 55528357437477) (lf 55528357437477)) (lf 8412670172896167501956) (lf 1008928926708908190) (lf 3309867)))) (node (node (node (node (lf 1597575) (lf 3227961) (lf 1597575) (lf 1597575)) (node (lf 3154452519) (lf 128657088397396) (lf 3154452519) (lf 3154452519)) (lf 44535120453641) (lf 123709890961617)) (node (node (lf 663569) (lf 3506533) (lf 663569) (lf 663569)) (lf 4228243499) (lf 7449731147) (lf 13355938164705535475786)) (node (node (lf 7896026205551422750854) (lf 2031749) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437260579666835849238) (lf 122610110881943) (lf 17181909208)) (node (node (lf 4228112407) (lf 102264782405656) (lf 4228112407) (lf 4228112407)) (lf 12685025441) (lf 105181121517887267174711324) (lf 3162383))) (node (node (node (lf 319495) (lf 3375433) (lf 319495) (lf 319495)) (node (lf 10920724715757726105608) (lf 16644833376) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 8560262138234951729288) (lf 876643)) (node (node (lf 10403094675) (lf 3359091) (lf 10403094675) (lf 10403094675)) (lf 1369121227842879504) (lf 53331750395977) (lf 15906726093)) (node (node (lf 119307817394325) (lf 13422362631) (lf 119307817394325) (lf 119307817394325)) (lf 34638576115755) (lf 119311441666201) (lf 1711436585126035516)) (node (node (lf 53328528777241) (lf 119858042454056) (lf 53328528777241) (lf 53328528777241)) (lf 13624729795) (lf 9298167940976811278492) (lf 3424537))) (node (node (node (lf 630801) (lf 3227987) (lf 630801) (lf 630801)) (lf 10994736874783114616866) (lf 120410416439491) (lf 128108474179749)) (node (node (lf 117108257235091) (lf 3539325) (lf 117108257235091) (lf 117108257235091)) (lf 3959840803) (lf 6107619411) (lf 909359)) (node (node (lf 102814874558611) (lf 16912449543) (lf 102814874558611) (lf 102814874558611)) (lf 68723570810909) (lf 1794139) (lf 17249050873)) (node (node (lf 3422904355) (lf 138550545711156) (lf 3422904355) (lf 3422904355)) (lf 125907571876035) (lf 6376054863) (lf 3309861))) (node (node (node (lf 385055) (lf 3391835) (lf 385055) (lf 385055)) (lf 7315365933) (lf 13758980293) (lf 15638241449)) (node (node (lf 47832447000599) (lf 12483338298) (lf 47832447000599) (lf 47832447000599)) (lf 11363464596172608667668) (lf 121510599237781) (lf 17248886993)) (node (node (lf 10537361557) (lf 14362484822) (lf 10537361557) (lf 10537361557)) (lf 4228341807) (lf 53332555817037) (lf 3350935)) (node (node (lf 95119098552483) (lf 125356808634426) (lf 95119098552483) (lf 95119098552483)) (lf 4899528771) (lf 53332690051153) (lf 3244337)))) (node (node (node (node (lf 873787397950718084) (lf 3440955) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88858040197222780681601030) (lf 123159664394326) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12101424440460528091144) (lf 141302345474209)) (node (node (lf 1712273) (lf 3424615) (lf 1712273) (lf 1712273)) (lf 7449600047) (lf 14027448523) (lf 1941613)) (node (node (lf 18143619768329) (lf 1187847) (lf 18143619768329) (lf 18143619768329)) (lf 12752183446) (lf 122060287959190) (lf 2072811)) (node (node (lf 10805829783) (lf 119856968712216) (lf 10805829783) (lf 10805829783)) (lf 140750240579744) (lf 123709890977949) (lf 3293455))) (node (node (node (lf 1368199) (lf 3490121) (lf 1368199) (lf 1368199)) (node (lf 792726454291169416) (lf 138553766936676) (lf 792726454291169416) (lf 792726454291169416)) (lf 58829040083011) (lf 7181459491)) (node (node (lf 29138736029715) (lf 3506547) (lf 29138736029715) (lf 29138736029715)) (lf 1450159) (lf 14027448525) (lf 15906676941)) (node (node (lf 972865490711134344) (lf 14362001415) (lf 972865490711134344) (lf 972865490711134344)) (lf 11584834534455804051482) (lf 123709622493337) (lf 16980353213)) (node (node (lf 10805829785) (lf 16644374568) (lf 10805829785) (lf 10805829785)) (lf 55530236715075) (lf 53332690034775) (lf 3162395))) (node (node (node (lf 9887797121271134814212) (lf 3391829) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129204361715875) (lf 1679437) (lf 127558718357668)) (node (node (lf 117108525703317) (lf 1089543) (lf 117108525703317) (lf 117108525703317)) (lf 31339638579237) (lf 6107586579) (lf 16040960233)) (node (node (lf 1286173) (lf 11274616849) (lf 1286173) (lf 1286173)) (lf 12685107357) (lf 52232909905947) (lf 17249018081)) (node (node (lf 11476967587) (lf 117659958689846) (lf 11476967587) (lf 11476967587)) (lf 117111747322053) (lf 123710025195727) (lf 3424553))) (node (node (node (lf 1695889) (lf 3342685) (lf 1695889) (lf 1695889)) (lf 11879686309) (lf 15906513101) (lf 16712016073)) (node (node (lf 84023517438318590189256710) (lf 14228168788) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12148048020) (lf 120960776315028) (lf 1153052362330144944)) (node (node (lf 14832378013) (lf 15033573472) (lf 14832378013) (lf 14832378013)) (lf 11732412989545260630046) (lf 68725718605909) (lf 3514795)) (node (node (lf 125906229436579) (lf 116561655005256) (lf 125906229436579) (lf 125906229436579)) (lf 5839052867) (lf 1585320401457348688) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p2446443 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c3354baf813a02643408248975b1b74381478b8f16017a5d5c5bd0ea12ea62678ba7819213b25d2c3cb0c911da656886488ecf1da43b34ba38f0621a45d0c3fd0a192e7e3508730973b235456c84ec973703241784b998c621a845cbc3cb0c92292e5258892972b0f2c3248acf09d52e4e12782530aca158c0a3814b088a110452e4a638216298a5c8c0c903e20cb41794843918e210a5c7c3b508ee0fb25a4c4c916912b761b78adc971b121403785af0d8d2e2e24083e6971328cc2988a20970f2e1c502853114012e1e29a8547143d2e1624083ec9707026c04f897712fe14c43154b81865a010c0964b7f8e42229e2e08a2e8abb1cdc4658783114e22dc34b855d0e1d2df60e4813e96f715243154b5f86d60bf23fecb5f0ff92de6296852096ef178c3114b75858e0e725b9c1f916e308841224b6f84460c8241ec8b510792db62f184090a452dae1f1850496d30dd458c4b6592221a844864b3f922a2d9459f4aa5954a19a25b3c78310d214325b2c76112292d8e3c1889b0cd92cfe2fd88e516c6240438a8717167e218c3be8895104d2cfe2a28b3e96c717ec4728b618a721c5a5afc8cf0fb921b6462886c94f329e411b4b5b94ca1432598c8d910d12c8e29c8b5c956f2a3444748278ce62ada2fdc5fb12290dfe03c837f0f3a22cc4134b1d8c6e2c461fe8668960f081433b8af18d66197256bc7ab118e1f2254ec48f166123760148025160d220e1a482fa8f430d6c17d477f858e0e6a3bcc8830eef01e43bb87a08bf717ec3bf876111ba23b419688e90052009c38a8a9d0cf620e448687790c5e2b5a46ec0ed0bf603dc47887610e2e046457889090a7a23f418f8b43070e0c84588885f0ef220e446e4af9869e0cfa41fc89b11b220da3bfc0ed0bf603dc4788761107e1dfc4764acd899e2b323bfcb3d11ea0b2c013802505e61ff440187790efe20e44328b1c907f17ec07b88f101da1d8438b80230232009c18f8321070e08445a188e9046e1f8c3bf883f11b92bc658f831e95df0dcc18f4ab7969e24322fdc90101da17ec3b0871515de23b41968ab695df1c5408c868111d22be419588f08bf72404076876116ba14c4295890911fa17ec1b98af110be1de4577831f11e12bc6014802515e12bbe38a87dd004e008c5918237156f1a0447445fb8a62242429588fd0a6a23e4014802500462d6c57784f310be1de441c874d0b7a17ec55b841c96b700a4012802316b52d763b087168bfb17f42124b5b825a1ed43bc885f15e12d6633c871895cf03b45734b57876610323f2c6bf00dd1e063c087e48fbf23143ef4b558daa1d225a9cb470e692d465688a8a969f00a40138aae969b0f8c32d4b4b8d861c1a5a4c6bf0e0d2cae3618b2a968f1dec3ff4aa5954a228a5a2c77b10c12d0e3408714968318bc3344b1b8c5e19b246ec8dd0052008c01082290032077417d82ff06d22c6c0734a9d8052008c3428a9c967f2c4447e4b3d87020c7a59dc6d70e952ce60138025004604b417b8b37965e1ed259ac2af01192cce3028b3189221d22597c8cf0ff92cb62ee851e9123233c4484b2b8d8a01ba3ddc88d0f752ca633f8712964f1b2c3384b2587be13f23dfc8c70f7d2c8e340821911d12c8603c814f0f321f0646487c0963f0dcc58c4b1d8052008c588871711fa2c6e2a08a9c963317143a64b1786e61d3258ac2c707452c4e2e7874c962300a40128b0c961f0f940374b0d899e13ba3f0c77d0fc12c2e38787fb11b222da584c3d909f92c1e2c484f2960b1b542e487489607077c1314b01858e0e8257fc8cf11992bf62988a9495f714ac38c4af991ba0084190831f055e08a400c81dd05f60bfc1b4839301ce2bde295871695eb14d43894af394b21fea578c4f315df15d42c489050e422462576c77911392bae2e0874c95d317a42924ae78a3e2b962de874c95c70b1c1d24ae18e961e6436b8078900b1e044024adf858e091a56ec36d00dd2b6e2778ad98efe219256bc8910c992b563ab871695a71934568c4ef159f225445a8862959b13bc565c2f315932194563c88d10052b1641c8ac3919e217a560c2f30c9a2afe5378800957b1b543a54abb8c6e2ae63658668956f0fc42924ab5840a0bea559c5790e692ac61fd8668955f18bc32647d991861f62556c7570e292aae19e881b8f06206a554c027004a0bca553c67507c610ea552c42115471dfc41f4aa18ec21c5241ac8c310692a7e31b870e953b23e41fe84208b9b135c2e68a9b8802143254cc5290a412a5e26888fc952b1d7c38947ed91661fb2549c2cb069e0bba548c2c9064e0864179866d151f1fec546c8d911352a2e1e5864c951318bc3254a878a961c5a542c4d10e1d2a0e295851e9503197c32e84830d8201ba53fc65f0cba120c1f34a7d8c621a8434b4a7b91b2229a53cc89b01f723643ed40f981f603e45284a77862219ac4068a75916a2282539c0bd09d929c63248a6f8efa2252536c0f7062529ae10c831094cb29944344a6987fa2812533c7790ffa0bc2532c78310b9296e00581f314b5298e29b852094c31e6452fc05f0edb1db43c647678ece002a52ec00b14b7017c3b388c70f15296646c880694af210c463884e94ab0dd43a54a5387962812528c21b043a293e00580790ed623243cc4a4d8f3201e2525c7310ef71dec4684a4982161482523c0e10a01) (ReplayFast.packedGroup 6 0x321e2e5874c990b03141ab82f0990705c4178479380be22043c94c818b9e31fe26b850c98fb15e45084c7b8c421c1a23fc6ff08fe1c1263cc2c901ee0ca418a8bfd0a2531de298871698eb071c1d04c738c5e28523b5c76b00151db602f876d0fe931c605e82f0905f23244174c6f83be0832636c04b027131ae2bc873098d303dc4cd4c6783ca084412048cd919e23343994af5843618ec33546858d0a2bd2632c3d70cb5318e0ce81750395318650c8c5f8ec22d0a62ec67b0e29316e34087188e371a1438d445988b20ee262cc637142d315e26b8a1098ab1d94265870498a70f8432d4c51842203b419147e58d821f92627c71f142d31361688375067d309e46888890b1e309c39a4c4b86fa31262ec874c988f16cc2d8806e988b16b42d7806e8b87170c302848d0a19310e17f82fb0302039a620c389020e0c7a53fca7f187f00c432f4b958c5e2e5261ec8b90e1d30ee20a85fe94ef086431b8a76966b07ec32e4aa580862a92542c03f166921964328a85111a22fa61cc02d0062140261bc9ef13da27cc61ac4d100f930ce29a8b2897ef07c45f9c3cb00fd2fb659b82f0977f0b2c16489d8977b14ac27f4a71879629c4542498783e2261c6074b8392aa0232576cbbd17ee225255cc3fd0e1e2bb43344797918e1e5a538ca711179261e55f82ee88bb0ed422e489b945e1504501485f8cd22adc32447838e1e2fdc286473b805a00c4281460d80f203f43ce88b30f61182616582ee80ff13ac032cacf0c99018e39c850c80c31834390860d00c216644bf873b00ca01fc33989830e4a018a03fc7610b8a1822032c5730c1a1cec030859912fe0194339809f013a2fb43598bf280cb141c032896f131e260c3178725130e1a843c18ab880cb19fc03f4061931e1cec03d809f01360184032857312e616ec3af862b0a96151c4ae896f099e0ff444d8983013e027433987070e0a1a7c35986c9130e18dc42f88cf113a19a242fc85f119a22a445c84eb09da1cdc34c870f078e0ef40eb826d177d226e04f809d0c5e0f2c275885d10be2364467889b107219a421086c900862584340870490c323144304893918a224a39dc73b17051ede46287b698631b2c52a4b83931601ec61885f50ec62e0a618c9771316018403285bb185f14ac5ae483b918a20ea613c16b0c012f6e31b86cb18092046415881092430dcc3a5473b8e42183239cca7510dd01fe04f8099124201fc21c843b07aa1042306c7390c1a1c7c39d8bda9843027404d8c209767027c04e86c90e061ad45d947398e721836306807b013e026c0308065184e16da616c69f0d3930ae364874a98530dcc18e4c278eca18aa5a6c67516991d062e087488c1b01ec3a085f50c3218345c1898a958f219456382f096830ff45a0460d92f6173c3064c258cea1c1a3cdc79b00f1308e07b8bc298430dcc1d1460d8e821864306474192f6018403287410b6d307e1fe88a18a1a21bc45a88a10cd11d063a0897e983b01e43ce88b30f9a06e23a0c5c10e811d0e36487028e831d0c3a0809d01361d341b9839a8e87027c04e809b0e921d3436483730e861c0a60dc3750e99222e446888a9833232c39a4c178d3e19725e2c34f0e6922de59888848f07226c3c188cb0e6103ee387823701f622da03dc07b1789182604f809d0c113056070814080f701ec4c5460d813a026c58b83a28c133034382407b8c1201fc03d852b0e2e18342b685ee9827180439a8c1195fe221a5bcc10b16f1303e0f88a888c13019403086090ada16d2606c6c90e91302e34f8648981314d438c4c0781920bca602c2190cd51826304860d0e2e262a601c2190e1e19ac576caed1171202e462880a913f231444f4c0183e20bbc55f8a8a97ff042c09f4bfd90e222344074bfb977a0c4445c88cf10112fe63c188b70e1d2fde43588cf11712f8e26783fd0796143453284ea978b01fc03d856d0be51d0e3a183a0975f0d2439a4b5b96b62fba5d6c1f1155d21a64348783110a180244ac0f70a1d1df642e80f70f0621a4287407d879613aa031cbad175e261c318806312fe151c29e896f12e6133c1e58a8b111e22543c1877d10d222dc431870f09d615cc04f809d01361d7c38286290d9216f43a8850f06e60c34076831f12d1018e5d68641013e027403f807d0b8a2f8c04f809d00ca018c3a987490d8e1b243804bad975e261c318867f175a2f144b74bf5899e13aa579caf306252f16325888f0f06226c55c4bad930e027c04e807f00fa1a7c5e2871117592f163508bc50ea6263a5f9c98717e317145f44bef899e13b25f6c7010d922f825f5c5c117d31b2c3a44be78c62192a5d2cba507962b425f2c88f0c952f8e36e870495730ff455c4be18b8a1d225efcb450e6d2f763bd8bc0975f262c55081e513162ebc4b081f112ca190404e809b00ca018c38883a506d61b1c4c5871117b7027c04e807f00fa2eb23bdc77b11252f661e4864897af0efc1fa842097ab1a8439b4bd38b121cc25e8c7590e892f3e1b58300979b08643364bcb89a6135452e4bc986d60bea403c80711b21eca5e3c0bd05fd2f1604f809d0d3e1c1a5e1c3fd0a212f063508732977f247c470808f0182031c52e4bbd85a21c3a3b5c8c90ed529865308078977703dc2884bb981ee0c525dbc69b0d32119c2234bb5818a0bc2586c0c916192ece36589869763)) (q (ReplayFast.packedGroup 6 0x21ac657c50f183603b418f89ac95af13446568caf15ae3324435850f183603b418f89e295af13441658575199a21ac443850f0bfe180459f818b19a20c9c1968ad70aca21e4669c62f0fa12b5e0c58147029606e456b80fc99a318bc04b81f109a20b2c3e887d30e1e21e456c88050aca158c5f78609028e1184064834b199f06e43ba87cc999b134466448498372112442487cc995f07c42688903144e25dc4ba893f143e15d466488870e9a0de41bb8cb9065a32ba664c2cb1981105e1658cad145226dc5188a1d099e105c196899f0e2e15345018cc9199721ac5d04cc990b218c4663c71f1459105e26781f112f6241c4bc8943120a33143ee886b110e14342878c1b0e9a1d2407689e106f20ddc24d8777064621541088233046e0ad41d1839d03662b74302845f082e12e2662c2cb15862cbc42c82f30c1218cc31a80cb01860d2c3b3878b0b0e330e1e684ea998318bc42c4cbb995a32ea659c633196532fe491895b134232e44cf4cbb9432245448b898b146e26fc4a98989147a28bc4fd8a45144a32ec4ea4cbd8f9206e265dc2cb09a215d40f8874d0e920de41bb8caf065a32e4444888710c221b43e8885709da143431986350aca029424d8a4e997313442ba85ff0c022a743c887cd037205840b4856509da32de4308878995f1d3465b8889110e1ffc42b8caf0c1132de3a6837706f20b2c2ff8601153a06cc526839f108a0d2456e860908be1fec4158bf90ac618cc3188448996b1f045264cb38c6a293a658c4d70a1d32be19a8564995b32b451485cf143d32b62e085c514392dfe5bf8a3699570b441884c6f946e15e45174c3f894612ac21c4c3d81c60da417e4bb181ee144a5acc9e70d4227924acc1a3039525563f2806f07ca19824a8c9e9183627ea4a6c041007a14824a4c4ab0821251631b8bb0928318bc3508648927b18c43244939805e30fa2f6c02f005a0bfa2f5c5ed011217aa49ac1ad022924c61ef843281330264028492593ca233c4e148c391862494398492d8a02060c27e4929821e0c7a492c733069e273c2bc89cc919300644644913968e1cca46cc06b02b5233e0f88a929193036c463c2ff05fa0a1410548c391861cc2462c54116b1230e4fa857913e523060f78a88803f240c00f48bf91fe22fa45ec8f3117922ee48d88ba916b242c45a48b3922e22ca446c9131119220647d888090f723bc43d487791ce21da43ac90f10e921c6475887090b723dc42d4829920e20a201dc02b007502360178c6e80a300ac028404d80560132027c02b009d011e0488046808b0244022404981220122023c033008d01160198044809300cc0244017802e023200ac0150119004e009808c803f250400f48bf927a007a45ec931003d22ee4ac801e916b252400f48b392aa007a446c951003d220649c801e90f724b400f4877924a007a43ac94d003d21c6494801e90b724d400f4829928a007a041c083003d0206040801e8083010400f403f807e007a01dc03b003d0216042801e807b00f400f405f9052017a005c829001501e644080788ee722043b9479191661e423bac8b30ee91dc64598770909322cc424479f91861e7a3b7c8c30edd205e46188168fab230c3ea47af91861eba3d3c8c30f4d1e264618788908b232442247e991921fa23d2c8c90f491f9e46387e68f57231c3d547d1918a1f423cac8c50f2921664678c3c8f3b233c3ce4857919e21da40ec8cf1039127646c849c9057236443a4173905605ca411c82b10451ef641587bc909b223443d47f1911a21c213cc8b504f1076e45a81da8e1f230438747d3917e1c3a3e8c8bb0e1d1f3e45e870e89c3216427047c790b613823cfc85709c11276426849c84f31fc413c41db8fa6076a3cec7cf03b51e563e881da82e71f1c0b940798f3e01e23c8c79d00f1017e3ca805e8f1f1e3c02f47758f22017a005c77500151dce3b9800a8ee31dc4005476f8ede002a654c63114e1217e317885e81f300d407c4a51806e2942593c637164d03fe01a80fe856f025415b41b9812606e20ddc0930375033e01280ce81a3009406841f5804e07d2080c035020103f601a80fc843f00dc10f44038072100a1e8c02907a10f3e01483ce808f008c02340458046011225dc097097512e604b84b88093008c02440cd804a0332604c679181131be13d8c6e96af01045ab4b8b80622e2a5c2c031170910460208410881f0104207440d808210321f5c03107d5014601d8050899b027c26640e5805a0392074c02d01d1039e01680e681d700b4075404d80760132027c03b009d072e04d81ca822700f40894115807a045208bc03d022d0f9e01883e6841f00bc107422b807e08aa114c03f04510fb601883ec87d300c41f443ef80620fba106c02f0419082e017820a841300bc1044c638136318a22ec47708b92e3e0188b8e994f173c3a84ca5809604fa54fc6290c4607242a848b9919e22e454f4ca3838e0e92650c1c50749327e25784a30e09327637f84a50e0d22b645a88ac9937012c0a04c99840609223ffc8c50ffd32362e78a109153233c454479982ea0e7a3c6cc8f0da201e43cc88c90f1a323435486a700bd325e1eb83b8992b13243144c93817e049a648c6b70d7201ba3cbc79700f109f613e8262991f163c1ab8734991b1ccc398835706aa163402f4c8b853e0a741884c8986fa) (ReplayFast.packedGroup 6 0x2bdc513434b8696165e67c8a3e8697286c4e0834b065a33544d4434b9382286c68e8a2703e20b2c58c8b6906e627ac66a871713521504506804306960bcc40088030fc21eec11b8c5102510d2e50d8d1d144e33544d487170a8228340218b1906f20dcc0f88919131a255c06280bf06960d243048801165e1f8441e8cd1046e2f5c54e8d0e86970e7c1ce81b3056a08ec3ee87e3165e222c304834b12322634300860508d6017c43f85968bef0a64590411f823e33ac4eb411f8bee047c51b457d8c7e1dac6958a4c823f337c2fb8a13145213444dc8a390596047c6818cf516c22684064857d0ff62fe438f8637146915f626882cb0e3e28d42be84ed10ba34be31b8bf88afb0b2c178834d0baa174c2be897d1212251c16582f303da297c38f8a4d146a34ae1bb86d30e9533be0648cee9a070cb4677c7170a722682662c1f1198917de66f811f0bee33ba663c58b0b0e297a65fc2cb1a0532be17984e98e1213a432645f78bee286c5188a450b821d346978ac196c226a22fbc2cb197e17042e585c9142224144a18979145e2b045158cc7149a1e6c3cb882f0f5e2d844cf832d019217dc6578d2d174e07b44318867107a2014178834d0f161c5c29a8a03096f010c1e384b7084932be064832d059617e42c585870f160d2c0f682f70ff6200c5fc8ad90f7613bc5c083ab07a117de2e485cb0b8216f4165870909a613542fb8943120a1dac0f387c112f20b2c283832d01920bcc65787fb100614d440d8ad90f76280c2798b8100860f1c0db812914be053c080834b1899331e1bb874b0da6331a657c97912862414389851f0a3a19e407683f11406010c687866d02521ef445245f792f2250c48285bd0bee17e4273858b0b0e13946988d2b065a32bc17985351006280c3dd8b809a63079c0f68bca995f1c4c28f851d0cf203b41f88a03024e010c20e883d0f712b0656085c11a5607c4165832d019232bc1794ac18b820b2c5608d2b03e20cb406482f310062b6427983cb1866280a560c70909ce13945608d2b96c2267a66ccabf05e52b060f8832d158132fe66c874d06e60cc465f8a1912a234bc68289a6997f1d243a6837706f20b2c69584d10aea34bc38b8539197e1c7c4448887134a1f4442b86930ac534be2ba84d105960cb40648ba710ba219c41588050aca0cd41784d2d865a2b2e0648acb174d34ae3a48c4f8d96313a694c4d309aa1d9a03ec4d10aea01f2677c9c1136e17046774d2781922642692c6cb0e95348e26f876e9a431934526847114bd1ac6358805f1161347e38f8a3a8f3b094c3ce4d1d95ee291268dc52b0e25340605e850099bf340466f8a369a3314b468bc10b0a3d337e66f8d01114d345631e8d1389ba2162688c1b90c0d343e10b8215149d343629684fc99eb33d451c4cdf9a02337c5224d0b896e17fa684c1e50cb9341e32f865b050e0822682c10b063d340e1a581ed05dd340657b811e99ff137c26e8149149d33f640f887917260cf267dcbe9142d338e064857509d9047e08f8ce319f319cc38a4cf78c6e307a67ac71f17d228d2679c37514d533c61ba831299df1c7c5f489bc99db1c7c5044ceb939e273438f8beb13a533a63658a2299cb0f741dc411f995a047c6728a3e99cf18dc51d4ce58e921c7c534c6cb1475047e198811f14d2338e5228cad19bd33861bc837714c1337e3a486cb19bb1c7c5204a69995a29a4513871f19b72fa45114a6994d228c466cc71f17d228b2657ccb50ff529a626b8a69163e32bc4eb871f17d2274a66bc0ed063d33260a58a5c995f135c1658cc90c5e1f4c3f88cae9993332458c4cd58a8a1c5a664c1f10596135c271862f17f21f4c3c188850ff61fc4426850f167e065c65d803906ee1d2424d87910f2e1ea43e68cd50aca18040a38cc899ab0b2c2bd85770f160d2c17a860901460cb40674cd18fba221c11d8605199b0ad40d983a299930cd40dc832d0c1132ee04b80930c0929a651c89cf05961c7c51a86310f06124e38b854114d1047e08f8373092525ee5198a210b7e28aa416c97b002e004c00a8828875f0ebc27684eb01861054234882c9973217465ac62f17f130de1658858892732b43a6411f823e32ea20bc82b14f62e4c34c411f995a047c4fa89ef11ea24cc4b589f7138a27cc4f8857509a2105c561885709d62fbc2b28563078a032c0618493166222143a687490c02063424b829f196a0532249c50f0c5e064442c814d059a1dbc3e1441793de27d44f984d10aea25ac499886b110e143428785ff0c021d343a4848d03160a7c3bb879110aa1f1420b856510f2218461b84eb08260f3425c4417831602ac0b0814c823f32b408f89c9139e2744476892b12c627342ba84d1082e2b0c42b84eb0aca158c1e2814902961d343a483770672125c52688590c6a1daa20bc9c913961344435850f183603b418f89c2823f0b2c656811f142a283c50884d71982284426b886b0a1e306c076831f13b9047e65684171376252c4c08a33144228ac2ba84d7023e2b0c42b8bef0aca158c06480c3029232e4249482d87a220b431d876699732cc4442874d06ee32e2249c50d0a1e124c3a68c1b15af0ddc306411f89ae15d44c0894b0fba21ac443850f0c021d3460d80ed0366062c1bb89e519720e8c196811f06460ad41088238882f0b2c656841709a22b5c66089b509a2))) (q (q (ReplayFast.packedGroup 6 0x28ca02cc2cb11a2232c3ff87d110360cfc19e81d90d2a095c02c81ed029e359606182f49ac72af4669c2cb069e1e443cb87c519a62f1439985910b261e2c555ccbf04de2aac3fd4cd38596234446587ff103635a419f48dd85960d3c2c48bc51196206c19f833d0e961d3414c8d6b0b122f14465874d0b92172c3a5834f0596206c19e8299067e235444588d10ffe218457f855711ba1064669895f124e1e4452687c5029e032c17a84ed039e3312669c86108321d342e485cb0b7a1d2c14c8b190ffe155c1658d65064e0cb46b1895b1246334a6b1cd671ac535be06582f49acf10642ab8d671ada25d4669c791149a1f146694d6d8a72345a6b3cb61127d359643084190e9a172c2de874b05322c643ff8557059618246988cbf05e235a40f380c90f861f146b28d670fda14e412b8ae70a3e34dc085892f0edd35ae2e485cb137e35862ab8d609ad30b2c69882f10186053a6b0c589178a23443ff886105960d3c46e8953131229343e0841919a7053c06582f509da2b5e0f38cc48833135406184ec8203047c1bc837506ee358408089b908320cb44d08b6115ad2fbe53a87ce95af287c267897d1212251c165834f19f228cc0f88ad70b22164c5f788d10ffe21b43e882f50c6a18cc061876b0f5a293407e85d70a1d2fbe50f897d1212251c39986ad0f160ebc3cb4ad785962f1466988d0953718bc60044199372138c165834f0832268406482f10ff6200c4028ad911ae2f1439985910b261a7c54d8507099e2fe427783bb0c8628cc32d87170cf2153a54dc34f05960bc440187bb12fa242467c8a330d5a297c3e581bb170228145c38b28883326e44be8909128e0d3c67c8a33119e1fec4028b3111ae2f1439985910b261ab43c5879716c2287c26785d715350ebe2eb8b5482030ddc1ba83790aae0d3c2c48bc511a2232c46a88610f6e1ffc436881b11162b5c1d7892711d2257c16583c10f2e29343cd88130f821ebc19780c9174e0bd42798bef09aa33144da8101039e07ac1a189bb029e30240db89b10c0e106409243af924e23a44af837706f20b2c3048d3105e2030c06483af03d607cc1a54d3b8d5a1aac52e4ad79ad20cb42c48bc511aa222c46887ff10c2224c1bb837905960d3c46e83c115ae256c4918a4d19f2268c0f882f5018635aa56bc8cb11aa222c1e088d110da1ffc430889306ea0b2c1d781f11aa60bd40618d3b0b8a133c2878cbb006a2b5a6b5ccc109d21f4269dcb610e2e153450043af9a761714267850f0bfe14345fc8035075d34ee38a86731a7535a62c48bc511aa222c468886d0ffe21841bb837905960d3c55486091a6232fc17881e7018603246b485c5099e143c65d8035069535a66b28b611acf24fc4ba834a9acb256c491834a9ac72d844ef4d61937e28dc1bb837506f20dcc39683310b122f1446888d5113e222c6a5832d12a626244f489a71aba124630087490bfe06cc248839f07461e5c14087c906e2057c0dc4d5d86e616f42e28747144a042c191852504220fc43374d4b8b122f1446a888b11a21ffc430837706f20b2c1a786091a6232fc55482f103ce030c4a9898906970d2c1e0c5c91a950d2e3cb83c11499047e08f834b1ab9357e1e584209abb1c844eb4d5b818e03041e0c78b07821daa696c26f0685330631a86330ed519962e28d348697047c1a5872114710d2e08f834b1ab6270433289a9148a35746604cc589a613543b54cc181920b2c1968557148a330417888030f761fec40d88010fc226344ab8cc5067e0cf458c874d0e96065414c8a270b7a172452687c11a5a2e040938a0d01da14d428f4d2d832a06dc2fc814f09aa34b2666c0ab020133161b9832d0e2a19fc50680431702333411d45fd90061eec56c8801107a29bc06480430796354c2fe8b809983357419680c905960bcc40187bb10021f841a48cc11632289c19687170a6a28340218b81047606cc15a83a499830dcc1ba89eb073a0e7c15a81b3046631440934cb983c20982332c9c1198a0c9c5228cb9023226344ab82cb16c2199438b8715144e15342e284cf141a19cc51f81f105ea030c660886b0a1a143c1fc8b1915af0de456b4cb9998a291417582cb16c21c5c38a8a270a9a133c5068673147e0f2c65c84ee998b27045228cc51abb07c42cb4cc59aba33143044d5d948a19963fd8b3105962d8451385c5099e14343328748998b27046628a4495cf20245738312998b0d245b08a270b8a1d345b08a27099e24644c6895706e60dd41ce839f13d60ad438b8715026a19cc1918a3f042233143ee82329ab71c8408f4d598ff629645354b0b85e618c45854be58c622fe45f24d578c5e2a2a6aac3cb09dd354e1e584eb0e122a2a149c293053a08ca6a8c797149a1e2c66383cd09e50f0626983c109d5353e3e287ed1a9b1b2c12b4d4b953a17fa332c66517f1352620a86049a8f288c5b089a49a8b0b2c4c34d438d7a243a6a0c3cb09e534fe10889449a7b240c5b088e69a77268c69ccb61144134de269863d0fa134d6267850e9a67133c3e84d3185960d3406582f08697047c1a58d2b8e4229120d1c1a30741348600b8013007d34761788163067d340e34c84670d3533d65aa8a4c99d71f043f48257068602940a74cdf8d761982668c04308492c860f8862f181e1b5c690487f83e219421a5c11f0aae1c8450d834b0b8a) (ReplayFast.packedGroup 6 0x35d43d1832d1af60ddc1bc837305960d3c39683310e2e1c542a285411b22256c47289990b8a35c446888d50ffe21b444584910b1a163c6c78d7303da1e9417a80a3019d35c62e288e512b60ddc1bc82cb069e2f1464787330b1a366452f88dd0ffe21b43a48793115e17143c68d710d5d3666356867313451e8e599832d13362d843d18a0e8f571dec39947a38b8a25c447e83751af60ddc1bc837305960d3c39683311b32234446a87ff10da222c3a484910b1a163c6c781ed05ea028c06787a30f561e5c07e849b0a25028e05184db0a1d363e52f8d8f149936662e2897111fa35ec1bb8379069e2f1464787330b1a33d46cbc6ad1b2b33e450a4d7f8d9629026bac11f066201645998a1906ea27a419689a7189226244a9891506ee0de41b982cb069e1cb467588930ffe20ec4368d6911aa222c24885730b1a163c2e18d75083b303c20e4d69865a28641ba89e9134e31246b487488b870cb44d3898912a6245450c85c31aeb150c5058d730f4a297c6c281ed05e935ce3e58a4d037212d430245c3865a269c4c48953122a3414512841d03e21ab417a8a5f0eea1f2c52687a90372033c26d85c2883b28644c48953122a28f420e8d81017a13f450582f5077607b41188a5f084a12d45264d699312254c48a837706f235a26b8c1f10d5a0bd452f8775149a1ea424d80cf0146144a675c37513d2269c624898912a624541bb837911a235c2624c5bd0b8a34645124b3387e60dd41b98b330126024404a897112ce1c5c66a852b12b625d42e28cbb11121edc3ef812b18a208e2599c3730aae31243db87df166610fc01a8033006e04ac0d983a3056a08e221fc34f05961ffc17880bf190a18240f38cbf15520ddc1bc8d7511a6232c46a88ad1036222c21f874919d635cc3c583430fce35fc3cb4ceb8e920ddc1bc82cb069e16341e08a4d0d9633aa21fc37706f20b2c1a785c90e8e1e6c526876f14be33ac21f86a70c7a1a5a6bac34f05961ffc64288cf197e2aa41bb8379178a1ccc2c6878b0f261e5c45785c90e921e343574b338ffe0d3c16582f106ea155c59988d5111635ec6ba858f02d218042de85c51b06364e38b8d918a5615144ce4d759666235444588cb10361ffc65f82cb15520ddc1bc8d751b1f17241e08a9d0b1a333c3024d75869e1ffc30481e705960bc465f8791149a1ea467580cf015218dc3e84b33869e1ffc30481e705960bc465f8aa906ee0de45e28c8f0e6616346b9878b14be1dd43f387cb0f5206e4067800101521e5c3e885c919260d0c410888b1665324e34782569893155c40f88d1178a15cc67788010ff6200c3f08b310f7631246498039006a00cc49d8129025602f42fc8bbd0a2624fa649cd8d178a16341a78733191e155c6498d749b1b009401185fb025135d63a4855716aa0ddc1bc8791149a1f146ba4c9386ee0dd41bc82cb0b9217142fc8791149a2ce43e287b114be09bc1a1814f199a324a624cc491af724ec66a89229893155c67788010fc21fec4688bc50b1a0d3c3998c8f103e0ddc1bc8c491b1a23743a48d7b1aea33544724d75978a16341a78733191e0de41658a5f03da09bc1398343029e02cc6ba8bf89af7155c47e899b1af62d845074d8d86ee0de42e485c5149a363452f86a90e4a351a6c6c8e516c224026c1c9dd133635b45074cef91a22f142c68573069e1ccc647881f06ee0de41658aa90c1232fc1788d831ae6079c3c580bd12760d0c3f38bbd04ae24fc3458be087e7262467788d10ffe235444588cb1036234c456889f10da20ec1f94d8b87c6198a6c4c10b027935fe368825687e70d3c16582f106ea27a41f9858f190a05a44d38d5d0c010fce50c834f0c12079c16582f1197e2aa42ab8d7f0ae616341f94d7f86ea27a44a9837706f20b2c1a783c10f36293452f8ceb0d4e2fa44a985bd0b8a1d1c5128d19134e02fc3b7863d087e1a5a677cbc5191e15cc2c6898919de1ffc41d886d07e5107627f8a1887e726241658aa9197e1dd43d4834f05e202f452f88cf06ee0de450c8953147a29342e484ff0a060eec1f18a0b096a361405f80431afe0fcc20e4d859432033c4d380a9014614b42878a2499df0b2c6778d85004a008c2fd8aa91b0f200c3dd81289b0b254c1a78733178a1634647837706f236146b84cf594be33d26c2c37706f217245268a5f0d52358a6c1c81f178a1634647837706f20b2c1a78609197e35cc0f38a5f0f260d0c52687ef0b92095c3c6874899df360c67789a69b07254c48a8bc50b1a0d3c3998c8f0aae35ea6c0c3e309f935fe3048cbf1afb079c52e4d7b8b8a207c1bb83790596312446e8a5f197e09bc3fd83431662053c6bcc4db0156143a677ca2506ea0dcc6bc8cef1a0a24ba6bccd0511e135de1ee84fc9aeb199c1194d73859632fc1788775014a1f140a74cef86ea27a41bc837719de35c63a48d698f1a358e3928a4098e331c427f44e1800a002427048dd91121f2c46e8a4c99df16f468c8a18989322243e287bf0f221f242e488dd953a06e43024101831a180202cc11f020223744dc8a3700b233bc19689a116c2312450f4cef8e9a0b2c1a781950bb20cfc50f881f0ffe33bc1784059967628dc4dc897d1212251c2ab8d63065a26845b08a1f099e251c484897d069e1d2c55e879100f21e5c3e287ef00b22f1439985910b261e2c3568d6799f2)) (q (ReplayFast.packedGroup 6 0x1f242368d1080030004198811f0e5a002c1d889b912be249c4db85790b822bac5e2837306f20ddc46888d510c221b44458493136626fc66a89910e2e14ac30089b5024232c2249c5c109a22e9c24843b18016000419683b10c0628dc24989a08c072bac517899f0927124c3a643b180160cb400082cb023e0de41bb83b1128e24244be8a29146e268466a8493142615fc2688bc511a2232c3e8882b0ac615943a48497029629346608d668763002c19683270002047c1d884e30d2a180c6bd86930af22f1446a888b06ee0de41b9872d066232ec248469399aa267a301c00b064e0cb408f800107621a541bb837906e60cc43968c6f12a626245e288d5111612421d8c37706f20dcc198872d023610fc5e288d111962354415888b0c0617043a483b112e224ec24843b18b8221841bc82cb09a21f442b18565092e1a4c1d8814709d618042ff84691091180e4a18979133e1244249cb61195910fe2c48c7c82370ddc1bc82cb143228bc6378953131213442e08bc511a2232c46a87d11056222c2b185650e92125c34983b1028e1ddc3c8884b0f9a11240dc84610c05002e00082cb023e0d3c00589b912be23a449389b70af217045758bc506f20ddc46888cb11aa1ffc436882b111618241788749137e10fc4d98cd50e2e26442958601136a046c658443f89a2030c3e8856303a20642005c001023e002c5148a37087e284c38b852b195a287c26b8cf91466233c3fd849316cd10fe2bf87fd1789002e000811f00162bac5178aeb12f2250c48285f7087e35c44cf443f95d62c645b08a1c8017002c198837906ee229c21f8801100a20f446b88c3178a323c2398579120a250c4bc8cd5133e1c5c295889b143a010c0518a5f166d10fe00588a706ee0de4165834f1552182465f82f103ce10fc2bc85c1178a234446588d510da20ac4458cbd155602fc2e08cbb0c02247408d80390a262bdc49f4cbd978a235444584e31af605a665d83c10c021e5c0b48cbc887f138c4a1897919de335421f899e914f0ddc1bc837305960d3c3968331145e15e45e288d1119623543ff882b11162aa43048cbf05e2079c4a98989114e312655580bf123b17041e085ff149a297c3b5846109ba158a453c98912a61704248400b85960d3c0058aeb120a250c4bc8a110b122f14465881b067a1d2c3a68abd0532172c669434b914e1d32005cb83001628442bc8bc511a21ffc4678d9480170b2c1a78589178a234446588d50ffe20ac4458aa90c1234c465f82f103ce030c1a585c109a21d242b187d1092e1a4c1d88bed0892212c02f891d00152fb623085fe8697030c2c48bc511aa222c468886106ee0de44a1897906952e0e6a58a188323125c1d88a4e81570644055814e96730ff42114b37949a21f625a83f9084501660cb818d0255000602c8557023e00044dc8a1310fa0cb451b8af399aa268243eca1312fa242451b871719aa15044d08a05008616543fec8d10ffe233c6b3459585960d3c5e2873308e6028c08e816d02e2321459b812c823b16543ba887c814707b465f82730ffa08ea000c059023e028c00089b3023a1d32457c01510e104762e289b515ee26fa000c11d00020c9c19686950e991fb64c58d191a0a17a42f3838717051f5e00a88b28d2b17146c985f993d231244d34001823a155c165834f0bee000c00088d111961ffc40d8609197e0bc419f833d0e961d340f380a50532172c6a7814e80031d345e2857305960d3c2e285f90d2a00044b389750a562ef457380bd14cd1a5659f8aa915e623c2000c5cb069e1ccc3eb8bc50b1a17dc16588af0eea000401a892f0f8a0c4c0a78809103a0cfa2fccbc50bf217142de857305960d3c59c8695012225d468c8bbd1506256c05e80ed17da04aa34acbc50bf217142e585bd069e1ccc3eb858d0bee0b2c4578775000200d4019893f0f8a34640a78923067e04ac3db881e8bef0b2c1a78d1c8007155c165834f1b06234446587ff10362aa43048cbf05e20cfc19e8b190e961d340f380a50532172c0a787c30f8a1e9c3f680cf04ae1a543e8879f000626242fb4d8393121d3448a8d8296732ce44808d1911c9360e4a988ae823b286408e832d13362d8458c8a0e823b0b2c1a7811d13ba360c68ecc8f11a2232c3ff881b1a39360e3a6893b12e223f42ab82cb0b8a22bc2fb8a0f15fe266c6b9c53915cd047649d897111fa155c165811d155635c62fb874c9557323c5a38c848bef17242e582cb069e22bc46888cb0ffe206c178833f067a1d2c05f85f6915f17242e5834f178a1ccc2c687d714be1e4c52688af0e960b2c1a786d305320cf4357881f0ffe233a3ebc2cb1555047658c830515ca360a051c0590aae047c1bc8377014626cc4df87150e2e33542958541132226d44d885c50fae04742c78c8f036e2cce46a888b0c010476493895f1ae629342e288e905960d3c6b888d111aa1ffc436888b1a16297c08e82f503e62cca08ec11d1aeb0ff42894d0b8b1a342a3ebc5c5124e257c1658d730f2201e452687c50fae1fbc6ba8c850ffe309a6bac8e912be0b2c1a78d7111a2232c44987ff1036182417880bf029e0d0c0e7826b03ea095c52f83c9128135c6474895f069e2f14399858d1ae2297a6b9c5c516a935c63568b338ce626ea46ec7ad11ba2934436849b0f47144c28680af01f9028e02c811f1666) (ReplayFast.packedGroup 6 0x1d8c66a48e5804a008c59f8aa91b0e23926b0c12b0f7a21ca6aec5830b0a33826adc8cb1056158a6aac725145d35462778d4f95b21f4a6a6c1c90c4d352e21383b307d134c62cc84fe9a3b285c50484cf0ef303246aa45db8ef2176a688c7630e2d2e4651d89a51722285a566c32d01920f2c5664cf5959213ba678ca6f0f9d33be0198037129607c411b4ccd83920e7a03dcccd0136027c03d862c99d707242998bfe99a718c45fc4ccd8136027c31549078e42241a65ec46919c132ce11d823705220ada649c4d11171320e3178a3c98fb0b2c1a68d6e989314cc68b4b9b83a6095a000c0010ec22e6a608c6690e121432604c58f06a61cd25dac889184e342c3c54b9b80062752139c2b704e60d443994271847208dc13882b697071aa43994b678c7608543354b47876a11dc1f44b3396662f1259bc7890f1d2b9e2678ba095c3134427547ed87ea1fb256bc0bd0a052aae29484fc83b30764649491d83e2359466048dd8cba198433c83e691872d1c5e248a7865a2e6a424cb4705e11fb626c850c8b872d5c280441d804a009c17a43f3978a30442ff41b9899e14320b0c82b1109046e1fe8a2680bb0cb408f8cbf14bd000e00187610001000e02e89bf146e000c196832713d2058450c81b9145e046c57541b9946e16245e288d51116232c40d88d1113e1ffc430834f059606e43a6874b067e0cf455e85cb053235820dcc9a71312254c48a8a3705960de41bb8d5d02d20f0417a84ed15ae09320b0c9bf00ba000c193832d146e0d3c2fc81b918de05821a5c6b30cb506e64df805d00060c9c51b832d0bf20d3c1a58161978a234446588d50ffe206c445874d06ee0de43a4898912a60b2c0b483c10c020bd4126879703ce07b43f487c9037205846a68342869701744df8003064e27a419689a70ae61fb45128a370b1e16342fc874d06ee0de41b9874909c626244a98915069e0b2c6b48ceb11ba235444987ff107621b43d28a5f111607b42e182f51b0a1072001ca37137e0d3c1658003170628641a58589178a232c40d833f067a1d2c1f9874c800726244a98915146e26fc1a782cb000628bc63785c115d62f141bc837711a2232c46a87ff1056222c54982f1197e079c62481688bef1dac12643f3853235aa001c4e307e617dc27183f300051f362bd87cc8ffb13f46c083bb175a28f23e6c1470ac9017602e80008f2b1b2c521469380861082301c0ed025112de113831c892305dc05b80e48763086411c423185960d346414173876e129c206411f85960d345da405d8eb62912000c11f000201744e4823113aa273c4e685c10af2258c49588ed06621d343a4837906ee33e438b89d10a56272c26b817311861cd41d883530921124e1a8873304de0cf2126c37906ee2932118c001023e01744e48231139e09345f4891c8923258c49588ed0d5a33d213cc2d119e109362e28af7139508c600089d4845f1d341bb83790e6a1cc42ff83c106a211b4530405d80ba27544e684d1139e17042c48963125623b4198874d0e920de41bb8cf913a205cc461873504ee0ec41a9833514be1594526882b110a0f020b9c8d1119620ac2b2856302960ce424b8cb30fa101764ea89ab00ba12444e7858912c624ac24988d111a6235446b889310c220ec44583c102e62c643a5874d139633e42e586d713a21a543cb84b7109e016c06381b709e6181c1e584b882e716241e0886112c624ac476837306f20ddc5268173114e33e4300835113a206cc09181ef0d5a0e8c27682b5198a093413c417392560de44b183770f361ebc52687b710c2224c195858911da17143e6869306a6031c0db84ed02e61c243868cc5067633340928231045e1e52249c9cf13aa124c424874c892326ac4e7849113860dd4168899313aa162458c874b0e9a272c2de85390a3e03b430188d11016086418c46038e6a1cc41a88353155512464c989d509222c643a689cb0b7a35b2248c5890e5a0cc41b9837906ee124c46a888b092111d623a84cc80bb273c2c48963125623b44d589d500ba2b8446888d715fe224c43087b7101620ec58c874b0e9a2af44e585bd0b962cdc4c9860313860b441898cab15ce322c07782130a6a29343cd8cc50ede271c1de84ea8c07273c4e585cb0b12258c49589ab060a1b5c3cd87af19f2274434a87fd096f273c2e5858913562aac4b1892b11da1b5c526860314be274460484b7138d2cde6b6853913860b445734ae1939e275402e8ae10e9925964b28013002e005443d4ae1939e27542c4873506a60d44398805d0e962aae4e785c90b96258c49588ed0dae293452f86a7123b1c944e94849939e17242e585890e621cd41a9835112c624ac47683b10243297c570405d8b12258c49589ab0e5a0cc41b9837906ee124c46888d511ae224c43087b7111612441e08797109e21242ff88a7024201740f78d530971229e2c48601036e24ac4b183c1149a23b452f8d0b138e226e33f8714909324ac1bb837912c61e6c3d783750b1217143e686930ffb0d4c06381b702e6333409347cd82421a560f786ad15111a4e4958963149a16244768a5f07620484301ca4d14be1e5c6a883cd0182356c66081e90c9d12464b1892b13262d844e585c50921124e1bb83790b12258c49588ed0e6a1cc41a883530762297c5828a4c87631aac090ccf913a1002e1e087971b1e)))) (q (q (q (ReplayFast.packedGroup 6 0xdcc02880a300ba000413987fc81470004198805d0e5a10743b2807b06e6028c028c051134d028e000805d0eca01ec1a7837706f20b2c2fa8119009a028c06488a712a626243fd8803100a2cc43dd88d7178a157c2b9857f0b26282c5178b81036606ec31387c90b7a17743cb8a2507f206e2051c00100ba10743b2807b02320134196834f059628645538a0b0086028c46887ff10762a4c17881e7017a02fc2fb491b8ba62d522fbc98912a6245428083bb08420fec1fb85f68b2b135c48d40a38eca01ec08c804d14322a9c5bb87fb166224e41a787330eca01ec08c804d14322a9c50580431312254c48a832d0bea2894051859496ef2f141a78573065a2e4249ccbc50ae613fc27e818101ca02d428f85210bc62d5a2afc34f00022f1439985730d3e157a20ec05d069e0b2c000841d17ca2ddc49c8cb514792dde1b98b7692730d3c1bc82cb0bea032445387fb1006201456c88d7178a1ccc2c8869f12720eae3b2898912a6190420984cb0a5e19d451286fd099e1b242778bf90e920eac1e885d7105e09325f2c41d00ba0dcc0008be516ee09ce1a783770596229c48a8953131228f440282730eca235c2658bc50e6615cc2c885930d5a188c67085bd16a92f961b9800117ca2dde3b28b7697cb107402e834f06f20b2c00085f502320324453898b100a013446b8bc50e6615cc34f855f127324e4505441d80ba00045f2841c96170ddc1968a190a762c2a5f2c3730eca2ddc5cdca19065a0d3c2fa853b0a4e282c51280431736201446b87330146201446b87fb166226244a989150b2b2f14021832d0b292e6e021898912a62454196811f197e2e6c5f28bc497370d3c65f898912a624545cd873317cb234441d8be4973732fc4c48953122a11cc1d78ce0883b00043b28373083a2ddc3fec05d06ee0cb450c87fd16172c2c139c32d069e0b2c40087fb100a1f8440d88d7178a1ccc23989151312282c51e804303e22f043568237047609cc3f987f50fce297c0b38b9b06851ff63fe8c210ae623445e24c21865a1ffc585c8cf14791ff6585880114de1ff2585c32d16152e461658c70883b00043b28373083a2dde1cf81c9134d2c2e165834f18e1107648b8a1900021d9403d8119009a017420e880511ae2f142b9834f0e661a7c2af85f5141613fc05e834f100a235c3998bc506f224e22cac5950b9a357249cc989065a200c3dd8d8d008611cc5c0816d03761f2c0518a5e9233130c5bb45978a4215f62558b568abf1d9403d84cb0cea10e431687070dfa197425681c3057e0b1400a8208883b00043b2807b02320134196805d069e0dcc1658a93083a0bc40f281e7017a02fc2be8a191a62157c2cb84ff0a0215cc2d585a7178a01bc46582c50742183c30e8703123214742568b5692330b2c5988bf912322894517891b8b9e2e8248cca0312da24dc50086390b9a17da2cbc76500f61f942d58d668abf1d9403d834f059634c427f85730b56169c5e287e500de232c162881b07420a2c30e824b0e060d0c36487490abe28ba2bec76500f60de41b984cb0cea2a9c4b8893b0cba1a7c35987e51ace165c3998a170b3e071c2b988d11196284431587d1105616f431e85630e92125c2be4597927625c43b2807b06e61acc3f28d67142e167c0e38a110c5613742de876b0e921b44126405d85960004585875f12722b3450d805d069234442a585310a8e26a45138a0d0192229c267880315b213bc1e5859680bb24e43af8acd1436263c48c891b131a255c1b98d6d073e0e740d981c7058a01bc22f80c90e2e14c42a38a27141a2e043da8b2f00ba0ebc1264acd8a7a1c5a49cc375059624e46668d1106e6151c298854b069217d4390871f159a2e443fd880315b21eec61089a3133e26942688cd29843138c19680c9184233745fc86311a3a288a66ec709099e30045c34c2193ca281c0218603063d2e4627188a71722268c4cf89990c6207c454584d119e12b363af8cf892730b2c6668d110a8e14c42a5875f06e6308449c8cdd121e239c48188fb03e22b3266ec75f19ba361c3a24cdd8ebe2cac0e3839e927319cc49c4ccd9a2214f42988a0f0e421c7c5088cbd142d2c2e0008ccd161629141a482cb19ba34ba65ac32d114e1fec65a8709099e3004512852f141534be50c87210e3e28bc52084d11a5e269c2998cbd144934be4538d2f0ff533762938cdd0e4228945178cbd8b9e2fa2585cb0b14892f961fe842308422a7465e4b0b86e60b2c5f28b0b14312f963ac85270b5233743908a250e8a28bc26b869f0d7a28f40f88be49b0f186c1d082c5188935a62e78a20999b0dcc16580011ad2245c4c58a450eb22c2c56e85ad09921b0c6c34b0b8eb233344d380c9065a1c8438f8a2f148213446cd8a3d03e22c2a6cdc98b122e1d6435e8745188a3666162839c80a307241d1828106e206140c0862d0282132c0284d95899218b26c9c1c90281361e311862d0b7a0e5c6b74d678eca1f940e38d6692731d6435e87451272311416283a10c3a1c1a6c2c2c50741360e26885649ad30dd41b98001122e262c5228a1913d21d642d484ff1ad22b741b784c90c5a072418f8d71816a03926b4c7590e8a35a45954d6f981a1c0a6b6c9a90eca33326b5c2c50e052a9e2658aa69ad305ec6b3c3a10dea18b26b2c1cf04d6095a59fc1d103e9247648e8a4c9553) (ReplayFast.packedGroup 6 0xbc3d0887b1b3630e42a288770652242c29589030b8a150447d82c90ae62b2c43880211112234468583c10e6a2c645f083551b59008602185c501ee238c46f80210f6e202c41d886d025203cc18a841d10fa143c1fa80a90426293a005c00f001a00440178067122e1e8443d88f30592002c487802d10ee0ca4064802b121605a447d86790b7a21fc33d88710086086440380ed01ee007c298851e913310342508622900f04a4403831490ff05a42718011005e29fa33cc76302d223ec008800f001a3174438867315fa240c10c84e587fa31e20b4c031005e19e432f402b801e0034008802f00ce245c3d0887b005a21dc479800b121e00c4015858902d2007c27288810cf214d4331843b0de21c4a272c41309c60044017867314fd05a62e28d30805b245c47988df023234bc4858589005a153429c88fb1206133c2e28c8916320dec5d1885d110a05a4276402d922e1d84016400b801e0034008802f00ce245c3d0887b11e60b2447188df0042139444b889914de224456c888b100a234c5658871064e07c417982ef019603241aa88e71a5a23ec1e58d2f121616246448bf50e62002c00f837b1ae51396007800d002200bc03389170f4221ec47984e511ce34b447d887f11d534ee4858d2f8a96364a43fc3cb0592238c46f8021064e07c45458cf510fe18d431980cb018634ea696c54d179f1d8459444e591e6003c0068011005e019c48b87a110f61394475c8eb15971a046d444e58c5e032419482c9006200ac008800f001a07c410c8c0f15222a2c17986ad0d560fc444088010ff6200c3ff867f14ea29645fc888b086e19ac18884e5099e2e1c36a8dac94cf1b443cb490786fa0c4c0cc874c81e70df4079831291bb0ac411547c18cee198a0c8c723117502ae3ad8b7480cf019c006800f002222ca033c00d001e004405588bb11ee23cc5e7887b0f82242c48380670652299c00f8191117e07462958c3883230ca42e0837505a2238c46f80210aea13445d38acb10ba29644158bf90ea20c4c2b181d1191603cc077819080cf23cc006800f002202ac45d87c11216241c2e0875700ce00bc4738d3d005a15342a288fb11fe15d46968be311ba243a483c00d001e00440558907117534b62e28be31a85299e47b837505a21714697402d805a00ac0068b61028223be09e81bf022d1f06007800d00222f3c43d87c115aa34b447b837505a20044007800d0a62152c48188770b9e34ba055c8f711e602ac4778011001e003445987c1069e0dd41688011001e00346b685310a7a152c48188ff10ee03dc0648a669adb1d8c3e082d1069e00c40168011001e003438e8d6d0a0222fa6c9c02d0056364a3e0c02d00560ca447389170533152c6c940ab91ee23cc1ba82d111c6237c008800f001a242c2f6887b15d60d3c6d88bc514aa234446587ff1016206c6448b19157a0cfc19e8299149a1f0448b80ab06521d8469e40ab85e20c4c0b180aa87530ea4223482590220c522e3c4d11b6904062e3810086b31dd441283589b6b03242fb4bcf805a00bc5e748ef8bda23ba643c379190d36ce1128387064536b647188df00421d1c14f8c271b5a18026d8c011001e00342b985890e7622fa6d7caff1b5e1cc2272c70911c6237c01085910b261394324864d0d5a07a45e54daf9586216432184ea9b5b06345304dab83920e8a6d4c02b005e369e16382489b4b14c46884da38c5e08646558809101a22443f0883d14ea192411c84250cd61a7c15a84b30e85368631986350ecd17f60f885fd05e533d60f883cb15160bcc3848cf4975b0044007800d0d022eb44384d9f958e13ca6c4c02d005636226cec6290e221892489c91305e135b63398d6d121d366e29e8c389b1b0ff43e987f11775361e33680f51a1d35b6008800f001a1a0433f8871153623ea6b3c3cd078a29726aecbf9119534c6267889514ca2e9a697c011001e003407b8313101e1fc444a84d71a5b1c844144d1d8a4e13fa5f3c1f317cd33c607082fc99c701ac03486c699bb1444669c7390cd9333641f8422996b0ffc2008a4e98e322743364c218a222f9642c886a978713446714b9b91a21cca5c8c4cb08712dde1d98410961f21644044a678626299c4044b0b91261ffc3258ac98e160bba553ccf10c9122d64bf8015002622d252dc1eb14b524e63a58211185124761aa87fd8d5a1cca3e5c635059a21623e4c52b0a39195629384fc8bef0d3c2bf855f85e22b24276441d86260a6c18a43f589b20fd428843ab817e0b3c17841bb8ec233e2051c4ff0a020614587405d8caa195c243405180ba0d3c396837706ea0de41b982cb00020cc420e876500a2028c48a89171316254c4c489e9147a07c41d589a70a9214cc29f81c90132282c50c83a307960a0415f8371030204e40768107020606ec139888f0ff6122448e864c875728f41a782cb196a2c2a051c3310e5a1d941ba8373122e262c4f480a3134e1524299853f0392026450c83a305020afc1b88185030204e40768107020606ec4658bc50afe28bc13984c30bbe2a7a139c015002e00f20ddca19144a133c5058b311785028e4c48915069e0de416585f5065a2e6c06488a70ff6200c402881b15b21eec46b8bc50e6615fc2c885930d3e0eac5058043170204a40dd87c90f961efc52f80ab1a590146000833100ba1cb420e876500f6)) (q (ReplayFast.packedGroup 6 0x2b1c4b44de38b8215e42ff4de195862fd26efc10b064137761b98ae49b8b310c6e9801911cd244e1a789129b87032419482f0963f038417f498f869e1cca4bfc825114925de3178dc492e7077c105496f84460c724aec54301c2326a3fec01903ba310a14dc01d07d9027e1648314813b1b5c3a5829b11d5026e1a887fc80c3262c04f89730ec22bdc4bb806112fe027404d8b1f0745248600d80e4813f027c3b0809d013624841d1409f8c5e01844bf809f013a1b244ae898f0ec21c0c382869f0cfe37144b74bb38d4218c45e0864b0692079417d496183ba082a4aec7531765247e124824703ba083203dc5c514da2ff45d840618eca01844b9807b0a7a262a470c74d032e143a030c06111c2152c4c548e180f61d8c4c543d18b261cd21e3c591078e13aa047cdaf07a101863b2807b013e027404d80610c5216f43a486c90e0a262c6e1895d123e023c47085470ce61a044b7898312c200bc6edc3fd182220da030c061131537661bd874a9b8725dc4c5875f1b85375e5a2867a9bab18dc34c4dd385fe02d46214dd1836a18026e7c6a10c95373635587309b9708543b74dc98afe1cc26e3c4cf183d37162c48b969b8714c403d4dc185a22fba6dfc859101229b26dec141027e02d408b4b7781c213fa581c43916ee10ea150c38100d20bf40bb817b068e0e6c39382a116060bea6ddc2c70dfd36e64ec8bdb13f1239e47383209b6f006c0734d8785fe0bec0c08d869b6b0bfc17d865d0cbe06042418d87851201ba608ca8d1662304428685130daa1c2426c84db1b0d30465468b31182136c629584fc9b5b12140c2806e9a47137469141758ae21ca40ce817502b536a642b85631b061d3424b8193014a058c14f87910f3629343e2876f1982053416b88589593224c3ff8ac90c99366e128869a9b27132c29d86229b13149c28e4bd98d562f620dec7611afa0e7c0de806e9afb1d846cc49699a1617fc30084b502d6298245ec969002a004c00b88bc9ae71d6c16387069a87166468e4d3b89961d9431646518052009c3284d2f80be22c4357487792ba005400b801310ed09ce0c080e48017002c13940a38016028a690c00b1a41255600589548107002c04140818016020201ec00b007902160058084807f002c01f494d80162532020c00b0081311e0058c468fcb002c3f24c4580163112648c00b1921310e0058c42971b002c5c64b2b80162caa56ec00b15b92a060058a8080df002c0374c3989060fa25d6c17902b52b4613d82609597173c3a44a6582f60e8252dc17f0395245e2e08c1a921f082c17d4903879a0f1452d48c195122304481490b81ea17642874293842e0a4c335490383d2297247fc1eb059a0bca47dc0f7024d23de33f85ec91cf21fc18f48df81921be2461c547179d22ee088831e91331d8c566487b91862a4a438c04319a212342104785834a0452371c6e30c511be61e58ad119e917b62a3871283230ff426b85bf0a1900be1fe83cb0d2500460218d42801f17543a6400d86ae031417b400b805e0044007800d001634b4459400b8df200bc0058011001e003443b819110b62cf407688b30022003c00685ed179e21ec2a085470a6a23fc48589030b1219945328ba883231be401781910022003c00689170bda2f3c43d85410a8e14d4165834f11fe242c481858900591be6008800f001a22ec37c8aad11651be6017867f122d0a8e15183a2805f0044007800d005e22ca0e8c39f0df20e6a033c4d70f0900be69d88fb0322002c008800f001a17b443d8899005e22fc0e88c391596019c4388b3d000623da438c00f001a237a033c00b001a0c741908389022900be485802f121e003c00680110bda21ec1e58acb10e2239c5d6889715b213ac2ba858900ce20a244cc02f121e003c00680110bda21ec47d8d2f0ec621dc56688ff079603246b9889715b213cc277857309a2133c414801f0bba14c444c851c9ae70044006800f0bda21ec3b18acd11fe2eb6017890f07962eb267ac1f119ea1c2c5454d3b9542245a473c02f121e003c00680110bda21ec38684cf0042007c69d88e69adb084418e83731a491e162e7850e808b1e140224d4387ee108269ec0ed15dd23ae317866a83230044007800d032222fc4598011001e00342f6887b11d630e62a28c389a7734f400541918022003c00689170bda21ec0c888eb90ee0cb44754191832221ac48b800b0022003c0068d3b06e634bc4858b19003e34f629c8d889a77002c18f80ed0216240c3328d3a965b16245fa4191801e003400889170bda21ec017890f165a21c419681f111ce34bc001885b032234bc4858ac3112200bc4878d2d0b12354c47d4b2d9596245a57ec4cf0a212b1e0c6818f0e992af6064867a91e7042c59e48e3821614cc59648df8452021c08a487f855e08a2017c02f122d21f61588228907707241cd480781da2cf23dbc2d509aa2162246c48d0975123e303848f09711df61de8a5c806303dc69a402f806200bc339865e8e7715fc39a467b89a215fc2764679899e16f45d045fd8b122f122ebc52d0a01107624c866887eb07b46be42138bae0fe42864169878a1dba079c74d157a176a033c721117500b60648ac71751002e008800f001a019c0058190805713445d485cf0ef9008606485fc8017003c006801100ce245c479800b117e1cec007800d0022) (ReplayFast.packedGroup 6 0x3a8e50489bd14463a8c4d241f783ee3afe3398e6899ef133c67b4db99b7226ba23bc477076a0f9a755ce4d06013aa64fd89d505960cfa751c3fd0d2538366e9832083ef1ca40fb4e039c0627126eec5271cc92ef6449889f0c923a8a43fc0b511cd0a9615285708adf28f45208a4514162894216c6a11c190a960ad84fe83ef10b40fb88991cd107de6ee81f7071a022c15982a50ade1c0c3b08e6883ef10b40fb837315ca3774734867f0d021d845a3887f0e2e15c427c8bbc9ccb147c28e8dff021e102c0204ddd811237725decbbd0a8a0c8405c81148dcb00044fd456f885211ec266442d8e523aa4756842d171e07dc75581a711b210ac2b781a702b60e341b9868310fe399425886e50c46395475f4eab971e3aaa764c2cb1d8f0ff47284ec18eb61c0a0adc0b702b52be657c88230e1d3aa67348087171e0dcc33f8ea89d7f1a0c7604ea99d5223661f583ef00362362756c42908f60fba734c3731d3110b621383b307d507de39481f71bba00541558a85085a195c0f14ddd835e069c75f8570885b1c94043842d03ee006422e8ead0856377473485709d5b07dc22e8087003a006475683e89d7f1c9422e442d83ee10b43928eaf86e619fc74c4e898eca1c0a216c01d07d60f9c32b8477085a06bc0d38570885b005454282ab03c507de3948eaf1d7e10ac21683df0e4a0224045838d06e607da734c15b09fd07de045808909fe3b1473485e70bbe07dc7604e6989fe3b1474441f78032088c1908e6903ee392c08a4e898d063a247604ec59d72038c0fe806e82b705dc0ad4ebf8e523abc1b98ebf0cae0f9475c8ec50bbe1c9433b8ec09d8b1c9400c83730cee3b0426187650c5205d41ca8ec389521c0a734c1e31cd208fa760c0011a4a27e275fc0890e52007400c837307d201ac23b815b1d513ac61658af89d5f00747578eb1089a19d41f34ebd827a04fc0bd80ea9d7718dc3354eb99c9a0bea75bc9f1099e27ba75ac01d003215c40ad806b07ce3ace21584270a393ac63948eaf003a19d41f3808900323ab2757c72901122e3c00c801d07da3ab6035815b1d570dcc754cae50ae13a9e6738893113e19347514ea599ce3a7a751ca3b1442281c750c3fd15753a7e32689411d3b274c0f889bc9d3729a43a54e999afe1d2a74bcbe914813a56365874e9d27289c2e28a389d1b3a345104e9197d228ea673c62f19cd3a3e51285c5146d3a362e28a329d171664744c7651b253a1e1fe84cf08362a8c3e94e8580d601b41b84e1d8eca3872741c1b50c0206640954e81842e1b3c3354d958eca365273fc2bb1cfb0e1c1d14e7b80de39347194b7b89962dea73cc2d917f139de10083029ceb03842eb4cc9828e3322739c8d11c6139c62948e1e81cb140449680e49cdf0aec11f4e6d82220e241924e6b854a1c0a734c2c104c9399e1c48a85070e39966ff83209cc71f543c74e61802e004c00a801e9cbf112c258847b077112360c180e6884b108424684249cbb01bc1f284fc9cb7310c07380690415396657f8c6a9caf14fc71484fe9cab0bfc17e88c700ba3932729c099027d361e1038d870cc13946267878294cf1b4c5334cf78d9633da727c57f0ad139361b4836700dd392e06f806e98671d846194e498b563242723c1ff0cc1097e12f80148def1bdc3134e458b7a2fa2721c35f06ba01ba720c2c9117138fe2208a609c7b0e0418e41bd87fa1e0a030c061037936b60308dac9b0f01846c34db580c236d2005c0610015028e03080a292ab01844aa401580c20052009c0610025005e0308016988f018462347e580c21f92622c061188932460308c90971b01845c64b2b80c22caa56ec06115b92a060308a80809b0184026404f80c2013a037c06100dd38ee13b83588b4b01842d285a100dd38e60be8cf0828b1e3c0a2879a9b9f18c46e74e37850a08323ebc061002e1f5a71ac289050e0c0a719c0dd05f938c62c48b9e8dc71b8437148af80c2005c4574e2f816a044a716c3fb096a108a715c4ff0a0614ec1f44e2980c2169c2d5806e9c4f006419080b5118d216e03080150026005c42d465f80c20f8c6c0865b0cbe24b4242828700dd389639c8512876f129c1db845a9c47006c08a4e01834a3802710c6270de2189270fc4090a3937d63418df49c3b07243154e1b8d061c1a70cc2c50749385e03086ff0dfa0b142648c4515ba1d1224fc69f09661bf223ac49f08e90c661ba82d1063138560308613038e324438140b181620532709c3f1157538461e5885e9c1f0dd43a841d783ae095a706c3fd0d96217a705c6cb13a538261fe885e9c0f271416889c29c0b35743984e0393ee07c44d74925924a26b2700c0b902b537fe0308013001510fe21f8a130afe28a26fec225063937ee2088df9886e10e423d83ec9bef012c1244df58096091a6f9c2b1131537c6088851e931701844c5405185b60142010c32d004117de26885f680070b6c0014be78d4a2f9a028c22d00a12e5e3178b969207009c4814cb5807232d22fbc2cb0bed343e01b8d0e8b8f0b2c2e34c1d812630720ecc26f03b132e61548cb895a3077c5684d21886e128421d478581721e12542c0611509262e00a8d2093071ef4433406180c2260c0dd898a9bdf07941dd86629bdb0dd46554deb821e239a6f4c349017a0bf26f3c01903fe310a6f2cc0919c125a639a860104ee))) (q (q (ReplayFast.packedGroup 6 0x34d41868f0882ab01ec0e887210e4a1ca40fb83bb02aa056c33a83d307aa3acc3418f2d0dc9056e1da87250e52006c1d9815b07761c842b881750d0e0a947898ae90add0a965d6877e82b70ed400e87250e5215c41d9801b0cae0f7433b86e502b6021c789822915d20a920adcbad02b5055603d801b076a07440ba86f70856074403d801b076a05d453181f719ee3c5c23d81548def1bdc31241558d0e15c40aa806f05861d941d14cf78ae21ca40ba8cf694c707dc03d801b003a0ed41d981d10e4a1ca41eb83dd0cee15c40ba8a630a4a3c4c67bcbad0eca0e8437d862894c715c453180871e2608a4152c3250549298e5d68a9f0eca1bec1d041d18e420742214ca19099e28920e8c72900f610a479183bb0e4a33dc34186e507aa0f4c1d9801d03ee393479681d11dea298c463817b12b13cb66738ea71e4f079475c4f2380f61ca43928cf703ee1c943438f270bce17a479180169e4f0eec2b7442980f61ca4392801b03ee177c2f080171e4e10ac21485e10bba177c3b282bf1a761c0c0e48df3022a0c9477a4f2780f61ca43928cf703ee177c2f080170e4a1a1c791cdfd1de933de2de81f70cae0f5c1ee83db0cee33dc75c8f2c99ef33dc2f080170b7a0afc79386131e453c9e2f08f351c9a3c9a5dcc9dd1772266a79ac7650bbe0e8415f80169e6727240f889b2885b286c507842d13fd128e25184af0e053cc65208a4517ba28f267bc5bd0bce33da6e5cdcb0f1d2a7e3b28a9e9e5f1b2c60f4f1b9e12277a03dc72900f5376e4c2894f141224444d289bd1bb63a8a774c589142d2f765ee89409d4f28f43268ecb143229142c48a3680f71c8403d47119e26045203dcf2f00163c6c78181f70cfe3ba45a3806b090201ec7428b5d0e221514798839e80f719fc774806d0d020eec3b0871709f2151429582fd05fe0d240f28961063a1c9475389fd141a27044f58ed1144e26a451c83fd05a201ea753cea711a2339c779864d1782225c5518ea29de729a47794f3192b2318c2b84f2f9e3622640054f1b9e06002c33f83ea9d3727941ba8e9a80f70cac03d4f038ce6002a5c5c54b1a21007e7818a268017007c240800b0cae19d433b8b8b09f616644fd8eab0001384e709851c9d6b03dc13c401f803e1c9477a42a593f629044df8a1913d228941688bdb0c6e133c5f7401f801619dc33a8f1b0e4a195c0fb801f1d6a0a94372800b0e4a3c6c00f81f70cae19d433b8eb507ca3ae275aceb50b7a17747958f2d80022fa44fc4f2b9a0a371275ac3e700d611dc75a85711c021494192840d011608a200fc00b0e4a007c32b867707ca3ae47934f298a7e2dda00fc00b0cea1c9400f8e8f19ef29045058a1919ee2892596c6cb1486288c51a8b2d142d007e005867507ce11ec78d87250eca2a7c2de85df003d3c9e4fd8f25937e3a6402889d4803f007c15f8f23981a3a2200fc0150026007a790c51f1e3f12ac20642a58bba149c152845d094e147205cc0b900793c6e3928f1b1de93c7637d83a29e37022422e8f1303ee0c7a78cc9fd13ea16244f74f178eca3c42789c1ad1e253c562e289de9e2706942b84f118bc23c442b84edd9dba27d2788c19d0c513c3e06f8e569e1b00f401f83228f330a041b8425786860cfc14b825682f305e43cc4f0b87fa2f32784cba113b53c1e5078ba113fd29960c08a649e0b32ec4be4f03943e16245074efd85a227a277bc0b500793bce4fb8a5513c93b9e3bd898e9ce7080417d400b8e4a002a703c1c31a7535be1a783428603148405a894c82b7056c1804bbf977e381a113c31f063a00f41138dfe80171c840054b8f86ea2772005c1f707762e3c0058e7308521a0c6b78a3d148226fc52289e91dce25026b7c5e10bbe16f43b28d6f057e3bc66ff831e9ce72e3c00581f71ce63bd2776ced10e9d39ce2ef85e10d0e0c7c6fe8dfe80172e3c0fb800b08561a0c77a856d1dee0eec51e8a41148a28dc50c8eed1ce53b960f28dc480170eec3438ef5063e15bc28b85e70bd21034290810f1bfa002a768c9fd06ea27aa477cef906ea3bf2464c141119223ba5c7cb8f09022e1427d8ef11dca3b425c7c1f7171e1d947808ef31de93c0621584290c452e3e5c78ef49dff27f45218c3113d53bf677d89f69df33be44f24efb928227e277cc9e716b224f25c7cb8f1de610ac3418ef787be13fc372831f1d8a036c01e4b8f87da2e3c03585711c020c7c77a4ef3968e0fa42b8806b1de534fe69f831c9deb27ec4f483751d313bce700831e9de316645c24eef8032082a776c89312822902775c5df09613ba6339867f07d13b9e55b8bda9dcb19dc34183e89dc7288c2e28a349dc306ac6ff41f78e4a07da76fc00113ea27644d789c513da27c44cb84e5843217142724edd97c227c276dc9fb178a275276cc59f00dd3b5e50d84cf144d3b3e73585ba9d7f27ec4ea834f1d9d07de75f81f69dab28644fd8a41144a27542678bf50c6e0b2c6a74ecf943227ec4df89a713aa032419682cb1b3d39ae0c18e6a9d5f02247674e6b830a0c020fbc72503ed39a61598e6a83ef39a40fb8eaf1da713d45ae4ed18dca393417e4ecf81160e32766c75716c13b061628ec09d97225c56c8a1917ea2892757c1f709023abc1f741f78e4a07da446cc1b13c9007e45f801f111a33dc4404aa59482282c4df8a25134e18dc36583fd1549) (ReplayFast.packedGroup 6 0x1d94726839c82ab132422a40fd81fa109c341855712a6262451e8a0b148a18bc3928a410d421b2c5e589d50e5227ec152898f07920efc46888d3113e22b40aa86970e9612643f984469ce72f9c3bd891c97971b2c522872913f62ecc44e89450e9629541088373063a27a22e4c4f309d6032c5e541218b92172c6048de502410d8e1b18e729d17080475c4bbd923a1e2a571c76515c52aae0e483a48e23060c037430383060c0a213c721177a1bac07e8a3d0d0e29143928e970b7a3a7c6288e8f1556109c3884bbd8e42002c07e8a3d0d0e29143928e971d3e2aae2de8a411d163a3c5558573173e2bfc5de4e9f943203f451e8a4514821a844df872913f63a7c4ea8ee7181d3a7e48a8953131229043db89e911c72ecc47147b78d4218bc5ed889d11222bfc3db8941092a2e7c1e2859311813a7636a84010cd13a66108831c86831a5435683409cd71aac24a83418ef62f4a0ebc891103a1a543c98a5f0fde29340ca834103ae0cfa457c013115d39565aa8ce10e9912e642784b89c4b1b6c15f83831c2a0e8222ac6b700161152113c409080e399c49482269b9b085c36b88ea9b3711cc32444558d6e11542cd84869b0f00e401b866c87a30d5c1e84d858b1a3732605c3bb1816002a4b9c27b12e512561e686ab0c910ea624a83a89767224457f8bb29a071d940e48b7a99ef0d843a24ce5899614bc3114c518b32364a5dec6cb113a2aec3a483f10b7a1c42590c6d51641238e44e8d6d128922ce0f88dce8e2314a428e465381da0c8230bc6cb0b47234444f855592723aea199c407008103f639489fb0e4a194c33b8ef51e4a168c07e8c3d0b4a2ef4281806f12aa03840ff88e7116638042288ce50ae2146c38840fd8e4a1c8439489fb0cea3bd45208a451312254c48a8a1901fa28dc2c486cb0c6e1d243a58c870b920dcc1bb8555113a2bfc45483330e6903f632987250e5227ec33b86751dea3c942d183050eca314430b8e99144a0de41d780fc8c2f185c47185dd1bce18a447381c7021e01bc459845102e931463b284c90df6130c7268e670739176e733831e8b4701b46c34555863a08442de87250aae251433785a3130a253c50483f107f6288c28e85db1a0a17d42aa4bdd8d9627e25dec0db0a051086081803c83331ddc42a8420831f06640c74b83817e343a552c34f05960cf20c7c18f02551086210842308d212ea4b4c5d90ea103f65058a410d96289458e88a30fe2227456183fd12a624542fa80990aae2a9408c81c912d2286426788b90a220b5c076813905b202f407e84ef0f5a0ef43b54aa5941629043658a25163a228c551889d11520ff431b89bf1312254c4d38aa50086108c23484bb109e210c3cb83a91b3525a62cc8f2886670d441a983331a06338246cc37318a11fce422824c8ca7194c005411b823628323ebc4bf0e051b963a68d251dc5189631183990c49186600987d68c2f166c76c45bb8a663872216c383085910ae1aa8b8287df1d343a4829f1e0a253c4888a431412285c51a858912d22f4a1f6c4fd0a0603842a943b38f2e1fcc15b42678d9622820fbc9b9146a2f6c4f1415b9ad601ba0aacabb1481002e390800b02aa120446c800b02aa12040fb83ef0d061c94673815b1d661ca41dd82670b761b9475381e51cd5099e1dd81f700161c940aa857309020fb40ad83ef1d661a0c00e801b08563ab42cf8e1d01ce231c5228ecb1d4a28f20fbc1f702aa120400588d883ef1c84392800b0e523c0c32b815b02aa07dc33b83bb0ae60ecc00e848117ba167c03782671c9a3b52133c2c50eca0e84145861d04ce0ab46b543b389020ecc28e857307762f742cf86190c2e14cc5de806f1ad63934364874b1d7e275c4fe805113812f762408ecf0dc92ef62cf861b0c3236140374b2d936a288c4ef82191d752ba630e83a092b326cc10c89dc8b473aec33783fd141101ee2618eea8017002c76981548017055427a815b0902002c03d8d4b0a3915be020803d0a45002e0aa85a3077601ec392872900160f542b7407b87ba01ea46cc6730cfe0fba1dac3b5147515b658e83fd1c490ed674e807e861b1dec6e742a593aa29144fd834f1e61056e2b6815583ee01ec0aa87250e420a941da801d0e5215c400d817507660eec339867f0d022cb446c83ef1d5a021c789806d04522ba41058325177a19cc33f876119ee0bfc17d80bd0692339c77f89591d360c345ee8a23146a17140ad4cf79d0a0e7a5dec75f1e212cb61da8571003605d41ec8b2c975b15145bb4b2d8ec205e41cf83a3050201ba531cce717791bde7748a34854b1c84152442d857e0e82152c15503ee01ec00d801d076a1c9415287290d0219fc33983bb0ec21bdc75683ef0e2e10b418f831d1e26145c114808b0be110b6036820b19ce16f477f842d1caa0bec62180bd069214e44ac8e9b061a2f740ad8a2292b327e45ee89f6885b01ac2de8e85085a0e7c29c89588def1c5c2a2852b09f224d4463831f1dbd10b6673874914d23a7c44b8ad916590a96390807b0e4a07dc0aa87290ebe007400d82a50c221c5a152c5dd0ebe1a0433f86730b7a0eec44c8ead07de18b4036854b041624d4621831f1dfe2efc152430d885a285a152cce703a23a7c4478897151a2fe45518ea3085a133c4da8bdb13bd07465038a151d8e28820adc4cf09de21745988bf90e9a)) (q (ReplayFast.packedGroup 6 0xa9e15386dc94e71c3453982fc98031c944fc4bcb947e27ac4e08a0d0f4626a25e3c62f178d048609089f6889b276c4ef844d13c92f1e1e58b88975b1c8403d4b899a9e13aa5c3c327065a26525a8c2cb17dd2bbe465873695830abc1154a7d810e0e24114831c94c7166429e84fc91df333433448c99186283241fc0131dd51ede0f28bc680f71c9403d442387fa010c1968c11111e1f6c3fd8837181e08dc65f811f084611b46e5474781c21514464472f9c9a05d2285c75f0cfe1a0404c81c90a9604fc3158dbd03563c720ebc32d180105b6317868107fa049c1e584cf075e05b40eb89ab0596353c58641d7899e0f2c317802f107220dc4488ac3186e2a34598882717b219245fa892b12c62d046e68ba10b261cbc3a381d682db264c4c882cb03e22fe44478a8a824f18bc47e8971127626cc4e48f3313360b2c1a7832d130e182443d8d970d561fec401811d18222fe43dd80c502da142c09347a3879624e20bac3cb05fa0bec05e81e516a104864f889ef13da27d478c844c80f703f43b0812100f603f433f8175148628343ca8af71d26289c776856d01da168e57787508aab2ecc44e417581fa19fc339868100f604840ba8c2f107e15544fc8911129e26145118a350b8a2d543d18001175a288c2e283fd137a26144a78911134a376c60883c91196026c58c455581fa19fc03d8121185e20fc36580fd0ce61a0403d812102ea30bc76e86cb00022ecc471889d16822cb20baca3b0e2e14ac7468be8824301ec07e867319ce1a0433f812113fa290c50d8a0d0f2a05d474983ef9b8e289a0baca1b141a28fc1e589c102ea27ac49c8ac082eb28fc5068a1b16c200046e281e51516223c5468554824303f4339807b0d0223bc0ba890d1296260451d89f7146629a474d85a317a61a9c5e986a902422fa20bac0fd0ce61a0403d867f003e23bc0ba89b111f224dc4b68a09140a27b43508bd30f6e000446889db11262d846e281e51b9d05d607e86730d0201ec33f801f11de339c1e5850702ea27e4488894f130a26f451a8001068239ac38b85391a8e24e44f38dc503ca2a2c44b8a6f1116234c09083ee9273010c1ba832b1b4505d61e586a10d962504708888f112e29bc01c83f107f60fdc5468a7b1546234c28e894514fa1a645e9853903a626e448489f502ea2682477c9ef142e28544d98f1300022ecc44e8bdb128a24e44ee401f876a007c41fcf1708c32f2c3a4401f99ce007c5108a691d1a371a00fc3cb003e288c51a86f7089b17145f1401f8d421b2c5318e0911a2007c39843b59426283c7898be080f701ec07e88990bea19cc1da84610e2e0c742988b87171208445138a23141e33a41e5844d11d5118603d80fd0ce62264340867f18ee28045138a23141e288467483cb165a113655b8940876b01ec07e8673113217d467386810cfe1c5c298854b170e2e244f889b5144e288c480893f141e33a4791899d07961a84244894110be298c447889707ee22ac5468aa314fa2d9c0baccd11cf2118442784ba80f703f444c850701fa1a04339867f11de3c8c38b854b00f6290c50d8a0d147e27044d48795163a20fc017407b86e61d2c261850701fa19fc36483b50b3611346ce817500f6006c20748ef99ce23bc66b8a1b141a133c1fe8dc099af339c66b89b1141227fc4f68a07099e3834165831f063a271c5c58dd312c20d9c6be4e0d8d422fe445c888f113a373c607894503ca271c1088b8b1c19335e67383fd1d4a2c4444e88a311221fc475384cf19ae1442753ca17142a373c0f28f3317163712752c3fd19ce3c4c2678dc199ae3a6466e48ef99ce3c247528dc11da22c4444e8a75112223bc5c784cf07963a9c3e74b8f971e27ba791cce71e4628045138a23141e288467486a1079619244478a8d165a0e1c1c48e609e470dcc7338f0999ce3a943a54dc1936228244ff89ed13b6133c6e08bda9d4f279416889f69d4b3c4c78b8bdd0d96133c1fe89bd1e12279a1dac0fd1d5e2264261867319ce1a0433f8f13099e29a478b83cb076a15cc31186290a96071c1c8839500de3a24753869f1d4a2a9c3b48a6f11a6382c1728732876b0f2c5cc807f1e4e0ed278bc6cb14113c4e3658a169e2309fc14283a081f303e458d4f0d864e2752784c2d117de2f32699cd3314493c1610386609b3711bc6cd4f038c5e274277fc2c1073531c610c8637117231c277ac7f312d93bae00a801710e93ba67748a068def1bdc5214ee9942a2b9c5104ee7838e18a276fc105007938d63178a89120619222d2ce350b493b6674687489cdf08847374ed582f605f417e4ed38152033a767c3871bf93b2e3ad8745074a07145954e8b9d1601ba73ccd291cf21d9a763c3790ea13afe1b98750834706bc0d14eb3859218bc0f8832717b632bc44e4ead85962fe270ac2bf0db63852753c06d05fa3ae407380b503fa239a751c6c506da1d1245ac01711693a7e7218383074132be4488b2f195e216274bc01901cd03f639080fc925325bc4948f0c9bcb27d416589ce979728042e28a049673025c049860681fb03f43928e968f632fa450447a38ae6169413483fd0c5e2d543a4874d1836321c36b8b390f2221ac44387b11a1618043d181b719c12ce64488aff17b2026a3f9c09701222ce44ba449987fa2ec222ac1eb04ad109e17384ee8137026c6f242a5858e) (q (ReplayFast.packedGroup 6 0x11bc23485fe9487290c3188a3e9a57013421a4cdf840e337a688c6391db9341e29f8d4c99330b0464c42c3858608041244cfb85860924143870099af288c5048f0b13791e661cf879907452f2e0df839a9773290451e86a11489291e06b85008b4b15145bb80e10b4a1c662a28a4700161c6253fc97f07fa1c245dd497f87fa086419580f712fe2f321f3ca7f1a0e082403683e6975b396c463485b9772283a151c9d1059227920b6ce43073d055600f81210bba1ca45d64121803e230c00f875f0e5204845d6816d0b7a177c2f081bb054627c44f789ed10b627dc317815517ba371a5ccca21140e279478589ba841b1d7c340820d1afa013a4e2c877115e20fc73088811dd6335c4b2416d82da271215cc2b91d3d0fbe0e483ee82f705ec1d247b1809e092237bc2c91b85007e00f8c330e4a007c3948bad0b7a1d843908c5f16c206ec7688bcb19f61ec45f486f68f633bcc6958d110f622e641e589f9127226f2768c01f0ec22d843948bad0bd2179c38b8c7b0a2e3ade4c583209797286c5e589fc9cab032417a4c7b857e0e1c63d4e51913a2aea727c911129e26145304e31921a252c4c08a609bfb010401e85249b830ca460342bd857a08941234dbd9aae28fa6b1ce310ef625026a7c70d11bd34f635089d29a6304446ff4d2b93ca278c4ed8b5912ed34464cc89a51732268a1c5c38b1bf92dbe0858b6e803f1ca400f4c7b87460e740be81ca9093212439a4c539a9e2e9a600c62f02e9226e3b0889a82d321843e884eb05aa0b4c0b44bef85aa1dba5d7c3fd16b7133c5ad4a658d7e314a446c069040e2a02397c66100161972308c67306950ed60db860085472eb42f085df05461cbc1da42a38ec63444733831d0c220a8c778472f975a177c3b185e10b7a1cbc7308cdb02ab0afc36d8615074a39340aa847e8e5f2eb42ef88c30e4217842de872e8f2b39341d2472f8e5e18bc446472f899e306c4f589e5117a276c15f8ae7079621ac3978dc7112201ac26486c91df2324474443b58ec63bac15f83b51a22399c30883a2876b16f41da43ef8a9636f21dacc1b13b905b60dd8bad0bbe17842de8f0313a227244e587630bea155c3908a6517de275c4e38dc70d9605b438a401f803e289451b8bf11ac5007e00f81bb0e4a339a00fc7610e422eb42de83b503761c5433f8725003e28343ca83ee876b1c941da41d795862bfc5d78858824f3b440908a1913f6049c2f085df0c3203f40eb862f0c6e28f452088c98eca0afc35986db0dfd075e07e82cb144a34cc45588d10e4217842ef86190b7a29141a784cf186e21ac5738a0b113a254c4c489150eca0afc2658c550e0e1b2436d869f0ea2290439b86990b22164c1278e9d19c1049e0908e4f1a560486768812103ae049c31b8c00824f177c2f085bd0e421c2c16d862f024e232416d8a650376013c16d8a3f1442281c4d1834f15ce21ac59788a71a6226ea0ebced10242177c2f085bd03ae27bc42d8eb713e20b6c46489ed07fa39445df83871b81232616d8bee83af1c841658ed10242177c2f085bd05b6049c0eb8a27099e1f4c3f88ae711912fbe532867f17dd075e2f085df0b7a0b6c09382cb14ca075c69e84cf0fa61fc45738c7b0ce619fc5034c7b97de31ea69ec1bb144131ee267878307fa1c943d84bef8a8e132c62d804d160529963b18da30392152c6968681013236f40a0813f020637fc07582bf070e29920ebc34f059631ec340867f17de26744da81d714012fbe16584cf0f062fbc1fe899898f719041a782cb05b634f44ce88c31402013c1068c7a9a7b1d8c16584cf093e2fe44658bc507a224742c888c312da23e449b8e54824f3bac50d8557024e34d60dd8a14824f0afc3b188c3024e368c0e4854b0d020e8c04c83871b79049e32087630bea013c0938d318d0208361068c5a82433b4439085bd1e1227c475b89ef13ea3c6469889971a5a06ec0904d31974e34c442e89d916622c6469e8d349e130b6c776c76116860002775c013002e3baa440c013002e00544404eeb802a22fa76ec4d907fe1e0a768cbad1c9e1c845d68a450e4a3b426f7c0c9161a37bc17a4ed1975a28644fd82cb144a133c5fc88cb12a6262448a8a41069e1ccc1e88d25075e1aa43538ce09d8322b43e74e4f8c6e358a695ca191a5627ea5a5c4c7169538ce065858b09d934ae51b8a25099e35746954da989a236a23c6c6d30f1937ae00c8dea9c2b17d40014cbb86d238ca1b2c4d11c9d0a861b282a0845f32ec1174da9804a36a2460c651118108363b2820c8a17142c6d143b3812a0eca30ac6151c293a0631b8e809c2f1d9470b49138596244a751c6c51d8135be1658d6e88c71d6c75143a988c60ea26d6c2891b59357616585891aba2f12367c6cf043a3aea753c0a504ad3a966738858899b1c1c64e84cc9d370b2c5c44e8785e23ab43fd4c6998d2283a706cdb5040a376e1248245057608aa5dbc253176d2ebe5d78a729b6b07fc6da4dcb97e226922f6c7630bd9127e267862f093d368e3b18d7d8a961c7266bc4cf11bf0cb446f4c7b83ae26d25f7c0c9069e0b2c2678bf910ba232c3fd8b0d131e191c17a412793fe283c1fe8126841b0b1c123824903ba38dc10683a5050e31ea24fcbef093d33363af871498ef0a14037449f899e18bc3e78a6f07962d0474386490d92127a5d6cbad1541) (ReplayFast.packedGroup 6 0x20a6721838507411d5e06481f1064e0b246038abf19e91c7629c871c8c3328642bf8a2e8adf09344b48a4c8a8f26744da8a01141e237c510429f8e920a7c3a644e589ae2ae21f3c5cf1b8d099e2e782668207120c27e40638796266201dc6a70e6100ae1e08c1d0c01005e163868318a9004e0098618802b018c33740139316005c00a80130076010445787611d6e22f40158965154219fc339888110ea040c7308b6110622eb2081c62f0432005c00a801307fa2c6c45187f10b2a20a40aa8cd510ee25fc3868bba80831a0456f402b85b6005400b84e502aa20b401580411cc2173c3ab8e611102005400b8013117e3adc16d803b0c8227141f78103116901060158881002a005c00984e5117e055441684d1115e0b6c01d8dff008221d446f88770a723af2020c015002e0f9a015c4e502aa20b400a8017002622fc75b88bd008200ec2a38d2d116a17bc43b85750056398429a856e9163086419382c901ee29fc5fe809e89cb22bc75b88bd05921d8400b8015002620c466a8e6110ee20fc44084e5116a14f4389867310ea18bc4bf44e5907e22043b08cd510ee004c00a8017106239844578eb709ca22f241fc541179d06f62df81bc906314ac4a64757907e0f9e33983e68a8f151c33f8b908e37131449846af899610ca31ec4d90c7a2162346c47b090218a22dbc0c709d916966d48748886f0d2439d43658eae1692199ca751c2503362568438814f110c3668696811f1d8c2a3871a800f2bfc56184d10e761cc4275827702de11c43c5877500be1ea441888b106ca001c06682e5066610dc42c4007800e029c047436595861344275847110ae0f2c1de86af0666033405380a510b21a341b24333958613ac238841906661d9a2d2c5451c72169473a8b77090216da585cb0b1735165e43c88d10ac61594117859698db287c51385791439315e46380b517592f2e3a987451656038c17e4a479426294c2754105948e04145074b9f96b227aa5beca2b14621a845164b738cf613bc5b8ca0d079628fa541ca2b142228b45418a0296b7039c0c18744950718c45d24a47820a315a4aec9830259165e398873508ce059471d41138a4214740d6811281cb14ac07243e98ae636c2072c0e507d2165c54143e98a56044c04481ad16ae1f22089ce2f022613fc00d85b107d1039628080e5016a006c5418f1f0a4123762a28a468f6f081c03745f183ca0bda2a6c3f707f6293a1dac57b0769131e50a8a2b0aea28ca23fc43f146228e42ba8a1a886f368431e86ae86671f2c16686af057718fc42c423d962e0c72081c57517c503763db84ee807f00fc1b580dd0666150c2a482c70d061c845958ecb1ae611f42da403f807e02f434182c71bea0bf401f80bd05fe08f40818c6d01ba39dc1c88399063e0b0c158847e81ab0b1c6fa403f866614dc2a185490a9a00fc1f88a251432291451b8e8f0b122d6a01fc2bb01aa03740258683058e091c6fb81dd007d0aee06e84370576022c0818c6d0d060b1c161831f07220bf206ec10301ba071463644378206012c0df8139010e1a0c1638df705860be41c48bca8587012c77982468577012c16180d5002639dc15d8683048e37cc2638701090610d2161c68300962dc401fc04b058601bc02582c7098e37d421a83d3007d0cce081804b027a237465280d5037e0ccc2f88b7112ba2dcc3418b03086e11ec161806e96e71a0c0818ca5009604f406a88dd066617c40df8b7112ba010400b8db31606376c10084c700dd257629184070add17c6081804b027a0354341804b058e13041238df708720774202803e8667012c1998683187d0cce0818ca5037e012c09e80d516fa17c45b883330096040c65281bf16fa25725b8c1f91cde00524aec5210be1237606e851b838a326a081c683020510462028432825f041479284ec820b13442678a1c8207237402581030112042408381bf1c1a2574082801d1bf5041608188dd037e326c02581071bb606ac17c877e82072374025812f1e3a04146ff8409080a2e7c00c810304562b7a082c8dd1e3a012c15d8df7048e07e41128411020a101c28d8dfc825f237402580e101aa03740978b711dee2dcc21b8405080e37fc15e811696e300740fc8db516e200545cf84091bf12dce77b83d31c9a01bc1608f2291bb04d402582c70d0637d46fb81dd1e4639340fc88dd007a0f4c0258683098e2dcc21a48dd8096040c34184c716e607e421a8483058e1c0446e82469e4b10fc2ba8a309e473c8c123839b063608aa791c08b010e0aec1238a8507353c760258c9b087210dc0e2847b1cef393473b806e96e7012c78e81050812101c084803d16e637fa78ec04b058e091c6fb81dd0822310408182251bfe10145cf44118456022c0438410973f00f408b81f904460912208c4110036045a171c8911b9e07ac5f38aff0c622e7c5e08d9b05c60d5c42c878f1a46047278cc4a5095e18aa52ec0a702de297271cc0e30a8a38e40a04f0b89c60552489c9fb12262752775ceeb14313c26103865c9d6f37fc75b4ef98d4e1aa43c74ef39bee07741154ef1829e0d0a13dc27b04c52bf601c803515fa24fa775ca0b079628f2529ca1314a628ca76eca811da3080c0374e5b806a18320bec39d0746390c726828902fa0dc2576caed134d370e5098a0515ce287a6bec04b05793536101824088d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b741b5873f007a3b3427a8cad097e078c1088229003a0fac243843d041e099428b836d13a227dc16581d08a2f27b44e38b510cd50db61b68575186a32dc2b14265940a28a46f284e5143d083e6568ce709c63c5c7058bdd10ee0db461b857510d6370a0f1c31d06420e3c3a18652807b1c8427186ef04e62ab43408e13081e0dac1078add0e461c7c3a98db104ca1c5c0bd867f0a9e141c6f5842304220c7419081e31cda0dcc28b8519007a004c6158e5e8847138c6738423098e12c442c889d0cd6251478b8e0b1a8e26f40108a348963138c7378de50aea1b7a211cce709c621dc335889d15863a9452384eb0d62108a207c753155a1cf46d886ef0e2e138c390867f0d021d141cf83a507121bec374801311ca060c2da8479081e153c6f580e6881f1bbc3a987170e422ab433f86811d9a04cc2f588e70962007420748e58ea60e7c1b98aad0e7a1d142b986ef0e3e1c8c0bd87210cfe1a047098b5f0f3a3b3465688770ea11e7667384e30f3a21de6738f171c162f7453483cb1d351cf639e8c548ddf2ab43a9887716561cf43778ca290ef1d4c38b88750a621d543908aad0d021d1456e84c910ee36c46ce887f071237042f9487f863e0c746ed893490ef0e5c1c881c31d120c7c18e81150562376a43ac61b1bf11f6e2d68adc8f3b1d4443a879d0fa62e2456c86b114a51e767378de50b821b7e5018e5313991ac627183cb00c6280c5e189c68ca704d46a544f59882004a211c9d1059627da1b6ca2b143a26dc4e683cb11be07c44cf8aaf150e223c6568ba282f71c840bd81051d9a0db42688653155a19fc390817b0d02384c3a987230f450db6556872102f6384c211868106da07945e48f3286db05ec55686810e42194c4ac89dd0cfe13d41ec81050e121d4c5b0836d0656010c11b87db151a313c60246538e4205ec3a9810516c20db4556868107b219fc27a8e1308461c3438b85311bd6072c5fe832d11ca07c436f89711422284c26e86530e4205ec508893b12e22ab434083d91c26108c0f8832d0cfe13d438687090e5a22445978c0f0c9a0bbc17983c904ee031439189ef0e1a1c24358878f1a4608543ce4653865a010c3da87dd107208dc71682110ca62e0a36fc70d09a2008451445b190ee284227aca0309a227fa211ca2b09a228521ecc9b709a226ca1b6c99b09a2267a139c06d00d216d423141cb96be326c5ad8c4282f71d4c38b8bcb0e42347c44c87530e2e14ac656871f19aa1c8c556867f0d02384c1ec8a21140226d44ce8a231396010c674832d03e205ec1c4831d042229e475d417b9a3e22643a98cd5155a1a040e5827315ba0db423185030e8a01bc377817a86db311c52d836c84e71b0c2d887450a0609cc00c887e87b3135c26c84db1456280c4db8905139a267c4a1897913e607c421141cb9a3e22643a98cd518f6004c39087170a5617ac6568aad0cfe384c27a8b470dbe1d141b78add03960f6423d840f09621b243748d4b9d7e0e8a36fc6ed0d861b7c6a584b09c5f03d468741138a3a148408981ad1c5e140268fc721155a19fc340875319aa347c75e8c2f13963b2e38b8bcb86d60bf427b8bca9d7b1c3438484d7140626dc4cf897f13c1347e3a98cd50e3e1c84556867f1c260b6c0728d1f13be135c4f04d1f8e1a1c84556867f0d02347c75e8a01136a288c4ce81f1064e010c10c8a7917b53af626b8a03136e22c44cf4eb7955a0b2433f86811c261c8c38f8ce71d4a22746dc8cd79c32335a750c9b1174226d274ace1313a20a8c4f28d1f9c262ab434089bb064e086468f831106ea1c8c4fb4d1f9c262ab434089bb101a29d45ed8d1e9d17270c4d689dd132a237c4ed4e7d9cfa27823d1ca2b140626dc4cf89f314221e8c4f04e7d9456280c4db89cd133e1d5c5084bfd939a13444e445478a8e272a4fcc9e713f226f45fe89a49cef022404386dc9cdf26bc16589aa9cc31fec3044e5d937a26c475089b4817702ec040444d889a278a654ca35145228146548a129ca70b2c4f788df132d0436086803c9c330dd474a4d699ad228aa709c673155938360e48dff8eca0e9263dc08718f5299633a8a649bfb12141438c910fca1b1a6fdc9bd0d4226ea6fcc36d188937d66158e889bb700641144dd7839234ec729436d86da38626e0c745071e128a6d8c2bf1cf936a65fc888f10ba2a2c17684ee997707243ad836b074a32ec1628b2b188a344a6b9c1c90a9218b20eac63b10b20754336406380c6266a6adc5a917a1344e1b58bd097fb03dc195889517fa09e25adc2f916b5326e1b58b2b0dde05ec17e40b5891a006c05a8f210601036606c808097070cb40958129036a2e0a62ac6ef07492fee5088beb14252f7e29e8a948db71b6436d80128eab1d5454341a18342067c19243c38ed60f0c52f4bad85a22fea5cdc1af00252e462a280e102792b7e0aa8cac957f2224443886115fe2dcc6f4873a938b0b246e0412f90da21840828dc3025e3c1a4c5cdd71b9125a676a81ca8efb134433d84eb078e031c060877c92cb15e46ad8c6a929b1d9477343b78e4a0edc34e49318c72344a45fc3d5086122f67148e5c916b197432d820707ca01ba457c0e30b5613fa440c287041521de2e08a1290eb28cc2e08a2a906319ec2bf8bde905b0e140094083944a2b2c51740818102020a042cc3d1d15020e04280830025) (ReplayFast.packedGroup 6 0xff45aa80d110da227c28987ed01f1034601e89fd13ee165c4f8862f17c21b5c2e28b5507fa02844ec88f512d624cc4448c271a16322462f8a4d135e297c5e68ab70d2902862cb89f113ee00f44fe816909c618bc47a896b126622643b08c5f19aa20fc4fa89af132e27b42e2804307fa2f845aa8c110dae223c3d9883717b21a545eb80af184e2ed458c878f0f2e0dcc0c687a7031203d402c831f024a0cb4711811501420342057c86d113e14342898b1b015e38ba2cbcc2f02d105be1f88e450a3905a60aa89f302de27d44f7857502d227642f584d113ee18bc44d89ed079601fc0f2876116863714701416f82aa27cc46189ef13ee27b42d18da513e105a60aa89f30bd627dc4f7899702d236944f888c30b4627b20b4c30513ea15d42e084d10c5e23d44b589331912246c14f879b007a05a44fe888911a2309c0b78597177e314a2f5c1550bd627ba306c5bf17c517ae4f989f71a5a27b42d18b2313e1168e2e78be30afe00f44fe451783d6145c3e5416f8afe134416d88f512d61cd439886ab1c7605bc0b284ed10ba20ac6c185cf0b8227c46d289f483470b1c2658683002e1c1c35a86bd0d8a2cac5c6894d038e12bc0d183a10566004a2a7c5cb1ba1001e56180070cf5145e384870d195d0f0e660864b0c9207ac1e1419b832a066c754450b8a52197a263c1c30c5105762a1865e821f043408780ba81cf18bc073415792ba13b206dc02514b9029e31b80a68103036c040415182ae0202087c151010103ae087808081a7034c04040d781ae020205bc0b70101028605080808037006c07540e98036057200cc01901d112c600c815c822b006408a41178032045a246c9b70afe26ca226c1fb047e090433e804e8847037c2d58b6a881f28c451c85bf144d0fbe5c5899e87d716245d3415982b2020206ccdb501b20bf2141c52f16d905fe242839f073a05fc141806e861f1c2c1fe84d110d6227457385cd0a222c4433685d1015a0c3c14e860c86db026414c436587fa135c638426787fa135c107c63704cd067e07080991c72067c107874707ca33c463b82fe841f083c5b0419f9722151460a819f11ba39d408b427382922982132c0df0a09083e29c8b7706ca187c60a41f796a60bba0e8cbe9157616f41f887c883973c544f141bd8c0a22dc44a417b9372237c519411f9352286c50689d71382237c51f40fb90ca2f0a072c4431c7d00f639087530e2e00f4295853d195a2ab4391871f1c26339c66a80e502f619fc34080fb126e23e450389b112da33b45008999138e27b478b8ead11420cb43a8888f0ff6100465f811f181e1a8c67040fb99ce04cc0de80fb144229a460f41bd83a227c2099c9cb1c16307a07dc67f0d020b2c09a8bf915461fc44478ef517423a84413899d03e203ea01ec72301ca1d4c01e817b0e422ab433f8e13142a27fc50889c90c5e27bc1658133150e2d8450981bd141d04ce01e872313de03947098a15155a1a0479989c9136619fc4ff897111fa05ec4cd80fb865a010c165862f186e2fe43ee889d111e1fec11d8dcd0c9a32fc08f82b707921db2072c0e50ea61c5c3908aad0d02384c5af80fb06d6326c3a282fb10ea09cc4b083211c4e04cc0e541d197ba307a09ac2cb0fa5039e1fe8cd317410396072803d0e422ab433f86811c263b340738a1513fe28444d989dd141e18bc1fe8bcd11461fc40c887551425039e3a98cd481cb039407380fb8ea63b2a073c723007a05ec55686811c2628544d989dd133627bc4ac862f06562e3c5d640e58e462efc073803d02f62ab433f86810c5e03944ff89b3133627247998959065a03ea072c0e70c5e2efc0bd8721155a19fc70980e5026a276c4f089df07fa173c3c14135955a19fc70980e501ce18bc5df817b0d0204d44d889b51b1a264209acaad0cfe384c07280e70c5e2efc0bd8219026a28044e3899901ee0c9c5878314826b2ab433f8e1301ca039c3178bbf026a264c0d0c97f139504d6556867f1c260394073862f177e05ec39081f11d6e0c9c09a899f0b9e267209ac21901f7010c07d40e7807a2ab433f86811c2627444dd8a07142a27944d180e51162288201ec17b0e422ab433f86811c26138c01e80e7026a1c8c38f8bbf1d4a22740d08e7d03a214c456a41e38ef226420e8cce709c6151c5cc8e5d0b9e27e45ed8e8a834304d401e8aad0cfe1a0404c87531d9a07241f7854b0a1637e40d68dd6826b039c556803d09c605ec390867f0d02384c3a987230e3e2efc67388590fa6227456c813516c21e8c0fb85751d2a1ac45c44135955a1a0401e87230e3e384c673817b01ce2efc42c889d1b7221ac390867f195a335c78d40e7955a00f4271817b0e4219fc3408e130ea61c8c38f836b1936339c3a282fd0ae60bec38b80bd10ea13b4139885d04162a345fc80191b7212341688ecd089900f62718721155a1a0470987530e2e1bbc139803d026a0dac5af82fb1daa04dc77780e6826b1bbc38f87230ea605ec3908aad0cfe1a0470981a1041e04d20d0c03d0dde2ab4709871f19ce1c8c3a984e302f61c8433f86810a0e2d842118211063a06841b9839114b61e743a284c709621a7c3e98aa719522b643584135807a1bbc55687530e2e138c390867f195a153c09a85a2807b1bbc5568e130e3e339c39187530e2e138c0bd87210cfe1a046d8873d081e)) (q (ReplayFast.packedGroup 6 0x38245f08b1d07920efc4d0889d1146010c45487f111de1a5c2ca848b088e295c25d43e98d9611820e8c00713ca279c44c81d118be26b20e8c9e303a220fc1f489da83a322740e88bf113bd0fa64f18631125e259c4488aff07d219245ec873113be072c1df858f1182136c79740d1808603421f4c89115fe192439883bb07d1034644e80d087e72fc44f340cd819a1b7214ec4d70ba203d428741d7880e22fa0d2c5e31ce104862f28df0811f12b436e40618cda0a74334404180021ca4050400799ce1cb45dc87bd000e018435884f70c3e023c295853d024206941fe83f3014201045cf8381063e0c74076821119a6144a020c4f70c3e1cb45dc8007011e14ac09083fd0a8a013c2f580610d621ef44588c791bf60844020408f8e5a2d745dc4061800e1cb45dc8061107e187a030c72d17721d84030886f14ea1c543968bb9000e1b7c617812107fa339c34f86810cda37ec1088219173e12fc18e40618e5a2ee40038c2f02421ef434f8ba100c2135c2f5871916f901863968bb9000e30bc09083fd0f7a04640308bb1173d01863968bb9000e1ef43b0869f16861c5c25f831f0a5603b46ba8120800f1ef43968bb90ec21d4c329815516fa15fc003808f034a13dc30f84b514761bbc2f58b431bf6018402181d70f6a1f7441c8887113a3a0c71683b50cbe085c36782371dca2e7a0ebc72d1772001c329815516fa13442bf8ce703ad13de396889b177112d635089850d5a023c0d2872d1772194c0aa8b7d09a215fc3de876116ca1d4c5f183cb186a351c42e886315862184415883d110e2ed45a185630bfe210c6fd84b500221122047c72d1772194c0aa8b7d0afe1ef43a38da5118604845f1861e800f1ac4329872d177205545be84d10afe1ef4673869f011e069427b8dfb000e19fc30f8bf71d21001e3968bb902aa2df432987bd0ec22d9434f87490d921b2c37e894f130a12cc2bf8de31112221c4308bc3000d13de3b08681181a36ea047c6b10e5a2ee427b87c9011e083227bc72d17721d1c350865302aa2df42bf87611a5a13dc30f47c99bf61cb45dc87470ca605545be84d10bd6237c461861e8f7b1cb45dc87bd02aa2df42e085cf034a369409047bd8e5a2ee43de889903491ef63968bb90b8a30bc090413d81ae04f23cec537009635f45ff81bf1a2e30fc00947798eca0b1c2658e1a8edb35ac71447559c52341a3a9c6ab0d4e28ea306c6ff193a1b721f9ce150e5a183409086810d3e0b1c3b087071a3612cc32981550b122df42e083f28c1b17d430686810d3e1d2436487611b751d1e44c86530e5a05545be8ce71186187c53483e71b4a2882301c0a110ce2cf43de86028e87010c0ab473d8afe001a377c72d17721b7c0aa8b7d19ce194c53487611a5a187c1f38d388dbf1d8466a46b5858a38a215dc2d3057506960d28a328cbf197c51d86ad1c9d197e35486a11c61183628385c5034a3a32187ce4d071e1f5a030c061177106963508a34833f152469d41758bb22382090ca230d422882030c65f0242018408c8d2d0ec22d8430f8ce7034a2e7c0cf865302aa2df42bf8a8702aa041430682d101420d6c0ba8a73129626045108ac3061d18360828b890fa60f2c3f8860c834b1d845438cd5003e0694395465f824201846fd86b117721d8466a86531a5a187c5b08ce702aa2df4082857f17ee28ec510820f87fa083a329ca170d42285230fca090d42281a306c97b1dd104860308a3f02422ee22e6ce671a0904866968761141a2d8466a8121081f286c5b08a87144e103c2dfc47f17c513de5b08a871446183451a40618c3e2e7c27b85eb1bf60cb43588bb90d3e1d8438a8b5d0cfe339c25f831d063e084407680610b9a16fc4b0865318f60d6c6e286a10a56288c32f8a0880c301b41b380610d69194e27b8dfb0bd62ee4196861f173e1d8438a867f140e1ac434f84bf063e03b418e821119ce2d742e685bf12c231ec1ad8dc50a5621fc3298a208d6334f44e844bf870e0e2400983810ec212fc5ae44f78c3e2e7c34f89c113520cb44eb8bb90ec21c5c3588e6707120e0425fc6b50dbe0bec17f8eb91b8a0e3c25f84f709f23b0c24346df8416258419081150a56055439546b58ec201b41b382c51d720e940fe896911ce226462b46b1935227045dc8761065a275c35883671b311ac630f8b9f138226a45dc832d13ae0c7c076831d04221d8438a867f141a1c5c52185cd0b7e258463d835b1ba614ac513865f90fe194e1fe807b19ba135c5be461f8c3e270419589a88c3f37ec19585ea8b9b226418e89611b8916fe2e68dfb0bd60cac2df8b588bd7269435089a28b9b27044d4832b173e16fe18e896105f5168e3b28e4d073e0e740e382c500dd06961ad82a107022cf418e81a5068e0aa40f0827b0f4106962d181a50961168e05c81a501d110765aa86d50839165e36a8ab084b307243b28b1483b709640ed450d832e1d320d5c1ab0229064627789830251034674080d0814306ec05041698ce62a5207cc5790b7e21a40c840d187fa135c41c886b0a22173407a8198814305a406889f50a7a316c06889f5135e03e44fb8169014227642cb89f1007a27f431789ed07fa2f3444e88a311221fc42ca89f314c60eec3928efa81f303444fa81690a7a1d7c59440d182d2034441f89ec81a3165c4f885c5014227644fb88f512d6) (ReplayFast.packedGroup 6 0xcc44d381431432229c29589bf13d20b1c12482410e0e013c34f88e50e6e0c6c30c8283024d050e14080050596130c3b281e502e226fc0f88a3d0286177c25785e3145e1bf451284d711c1050e26187650286327433182c507ca38a44a6806e82e3130c3b282c70492327c382804f0db2069462888651481050e36087e51c52253209cc1390276152404c410d8392020c70640a9858e399c1d188e503861de400980a5809e0af2041c4c3193a1c1464f8dad0dc5001616580830f622bfc1a78735131e11cc59782f5004a0014320817110d22cbc165834f05ea2bfc39a8171131e1824140881d04de124c1a18193014a02a42bf8e55029e1f0c40b83750219033e3b28daa81532cbc165834f05ea207457f898f04de0d0c05284930e6a05c4304828114320dd405480cf0f4a2054086c051065d02a657f898f0d3e00141408b4d05962074249837513d20ddc597834f05ea09bc1a180a50286064c04180bd0c121ec408c832d009e26fc45f867703f6196c15e83dd10b218ec31c88df0176122408680128107001459782cb069e0bd457f8735131e182414087b1103a020c354826f0686156c6aa8a40810702a4273864102e215cc239869f017a00943ba8d2f0f521a24067811906520cb450c89e9137e0b1c33b850309fe0f741f283e3009e0af4124860d040607ec3b2806f18de154c0ac80eb0175001659782cb069e0bd457f873502e215cc4c78473017a009414087b1103a001c00284e712a628f450c891d03b20cfc67086d5091a155c6378d1d01051236582811c83b3156c6aa4005965e0b2c1a782f515fe1cd40b8898f08e6009414087b110b2001405f8953147a36845de40058596216457f898f000e1a24597834f05ea1cd40b88473004a1ec440e8005129634bc13784930686029431d86390ee21dcc3e287a90fde076439d80ce800b2bfc1a7873502e2263c23980250f622074165891d0f961dd43c987c50f521fbc00282570afe1232477c5f50239123657f83d1069e1cd44c7881d0596139c0618859029e064c24641d986ee0de40ec8ef0891b2a94758848d03b1225657f834f0e6a16144c784730f622074165889511dd23d66b28aa491df133442c463f8f622bfc1a7898f0e6a161477c84730f6220741a782cb0c7e225442c4869917234ba31fc63f0d5221a2472c39d1d0a05f2471c62f144123864328a4110b21acc64148df92a62454527486590ca28ba46ec6771b7509ce140891512a61ec440e8aa51d6209440a3827290cb219451248bf8cee369a434c81d1a2a1a3c43448958ab6348c0e78d6e90d333241a1486589ae22e2266c2751cc62192140c4cd11320a022a2c53d02d113a616d848b135a0ca44c844cd85022cbc1a784cd0ec206ec51984e90c1215145a189b88a8b0cb457944e983ca07c42a289b8899b2bfc4c7869f09d219cc68484e915fe0d3c39a8573131e1a7c1408b2f05960bd405e88c50a060f943398761099a0b1c00144e995fe0d3c39a8573131e11cc34f8c8f15660a043d88b2f0596001c34484e9145624343b08d2f04ea0bd405e850300161c52274caff131e001c344834f0e6a11cc6478ab305021ec448e84e9120a1e4c3ba87610fde1ea443481e503e215144db486989c62074597834f0596182417a8005065a2d0c4db44e995fe263c3928006891b01dc0a7428182aa0a021ecc99b07b20cb44d943d9869e0b2c1788a9305b6233c6938f3285032cbc57f834f05960a041ec8a11145612343b18b8b133e229c62e89b6891b1cb423f8bc487b30a0469a8aff069e1cea140caff069e0b2c3178859020a0a04508848d07b2316c00f8bc4891b2cbc44881f109d20bd2140caff178a1d842688105103a2cbc1a7872d05960b6c198847f0ab6007c19f8c5b06e63ccc24682810c120cb44cd47b190d225c444a89888a8b316c34082c70a8a15043d848958ec222645a1800291071fac12b487787fa1b2c47748758d3e263a434caff178a138c2bf897902aa2622432c645167d210e1f1853b0a0111be238846f0e6d20ee0218cd1084a11b423587368fdb0afc3b281c91c1a0e8c6d68e68869b0d3412b47d79cce20ea3e4c285030201ba3decd69134627940188a208efb1aac52584948ea713141f0843a8e8f323450747198ffa315a148c2910d561ab43c987f9056d1bde3928cac8ddf038405146cf958a3342010cd4f00411ac6386897e885f1c9c0504299838620a2140cda303920e8c1cf8e85050201bc0c281810c5a0a6421780988d43227458840f181ea03c452741b983723784435465f81922e92329cd6100cd03764488ac301ba193230fc89714de222c4698b191a16026a295c34f0ded007e2958531003e10fa2f5c10b024234646d985e30025028e17f820701460bf2002c0cf000a3a9a23dc06f1c52188c23d84fc8ba30acc770455989ae36fa0d0c9c3138e264c0d089aa89ef070c00944bf8e6e156434b44b58c5e0f2c56d813489172e1c4c9832b138511862bf877c87d32344644878c83a322645ae8c5f0a560fa40e889b9137a2fc44da43e994d23b620e8c6df11322d742958ce7107e001c0e8894f130a24445048a35134a288c2e283fd1822223c465864b181e1ccc0f2888313a507460e88b5d0a561b7c44c8c5f107e339c00383e908c2238c4e58001116602844478381151a34fa230c6cb07fa))) (q (q (ReplayFast.packedGroup 6 0x24dc13a893f12a60a040198039006d00d66c382a91296228c5518275127e254c1408033007200d43428937006f2bdc6af893a806b254c4958d870552252c44e8891114a0a0413a893f124e00d4497871706362bdc29a81e512762a2c49b4035850209d449f895316c2248c4088781006e00cc01a832b062a08dc16881e50f42028218dcb6115ee3712154c28119f2254a147c537149210242e642818ec2254a102cab50cee08141b48a8084eb0a044a184d704ea00dc019803511b600e44a9828f12ae173c28a886b10de2bfc42b883d14ea2c6c336866f129618dc364894f0d66196c1dd8165128e1d7c37e84b30996107c49b4165803e15e463587350ac6159413b846702ca34ba147c2811286135c01b803500721c7c4a7863719b90a064a9827505022f7c0aa4281806e00e4140886f14ea2c9c392894e8503251c2e280350072144a13ac037006a00e44a9828f129618bc58d889d114622443f8827512760a044a18c0b14c6251c2e28512850300e401b828f12962c6c45187f1006a0a02147c67312a50a0626b85cf0a2909d62838afc84e7252c317867f0d0224dc4938cef065a07c454587611af509be1698bee83f7159419a874c83db215c6c141e78596314a0e7c6831b7506f601e8a2e83472f141a788d10ffe395204bc5911985008e00f8023166e012200fc01f12be317c4c440958d7a2b746ad409385620b0a048c4c3193e188a03dcd4d0ea901d6261801280e7169c6ca40718ef2068c3618adc80af19dc5a440559bf234ea00fc989003e00f44c6405381922e0200fc7610126007c4b1889b12da014c77a8b61185e256c4b88155019225e45c089830cf5014e038807300aa01d40298057003e258c41c8841000a1e044b5807b12ce06ec1c0831d1c6208440e7407b812a024419383b0803f01ec4b380970376007a04bc093012e19fc2f68d2d18662f3c4be895b12ea15042e28155020a06f200fc07100e6015403a805300ae38c4317807b12ce08643b0896d03ce007c38b407b8ec21cb4038807300aa01d402980570e2a06ec5ae867f1c6225b431781ed0702007c4ba87f303ce0ff441b821116620c8464080ed12f2144c2de807a803f1cb46d28c2f003e25f44b88155167225e40fac4d1157d07b6038807300aa01d40298057037638c431787610e2a19fc4b6822d063a0c7c10881e71a0a30bc38c41e792ea1fcc1fe8b63106d05de17d82fd063a0c7c0ee822914fa3bdc15483470e5205dc07441d987aa13f20e7c1f1012a024411a417196ce085458d849b0805053e24786008287070c30e86db1d11049e0378e29164903f629f8533085102a62f28012800b0a044a980a9000a009c3d8881d15fe0d3c4c7873504ea11cc0938143154a073c07e822d03e234bc3478005004e2bfc4c7834f0e6a11cc13a87b10f160b2c16d863f10b2000469488ee81fb2bfc4c7834f0e6a11cc0028275004e1ec43c7828112a60b2c266889501fa21620a1c005004e2bfc4c7834f0e6a11cc13a87b10152049c3ba88190f520a0408c8b2f05960dd402884cd065e0bc442c84e71da5049e140881d069e1cb416582db0662057c2c78167146e0cfc3b281c906e61e6207ec00515fe263c13a834f0e6a11cc3d880270f261fbc3c787d50eea1f1440e82cb03ea2f0412b80b3029e01dc0c988f481532bfc140872d0152263c1a7873508e6001413a869f004e07943d8881d059631bc51b80fd0bfa323c50c87930fde049c4df84cd058e2164124804f1b1628f45dc81eb1782076412b412785b608b400040a9800a0a043d8834f0596050c05489a715fe07940f88a3d165e229c50c832d05e202f44218a0b00860eac6428127182e1cdc2b9858308d634745178a2502e229040d2c63710ed05c6359872e824f28640f881ed12a617d40138aff07ea24c4517811d1a861cdc512863d1a5d02a614089a70286049c39682db066226fc05489e9065205c2054c765015105c614089a7165e0d3c16582f101920eac64289530286049c2fa8005004e1ec440e8aff13d231341ba8aa5039e09ac0b88737034a1e3c08e87d50ede156c0fa863310b1069657f834f05961ec41408005024e050c59789a7190a0eac17880c9143220744f48c4d06ea2a940e7826b02e21cdc2b980bd05b60cc422f8583034a1f0c3f5814f00ee066c70c8d64834b254c01387d50ede07d41d386411c5505c64df82c712a61d940f2869f1b761de402782431be606240b886ab0cba28f20b8c0270eea1e3c26687c50ede216426e814e8287001401382810f62207457f8891069e0b2c4a989a701fa28bc0a189bf0cee1a0c51e8a0b03e607ac498862f10b22f646918cc90fd61e3c12b858517a9050e140800501fa28bc3d88b2f15fe0d3c16581f1065a28f464283ab0cea050c505846f0b06010c39b846d08ce05c41fd85d30daa127441b841e82e30a0400280fd165e0b2c1a781f1147a2bfc51787b1065a32141d581430b061cdc35381ed004e254c0f389310ede1fac40e825702921d9c427876b0cea282c021846f0bea093468788df154a0a3c11c87e3154620ea0a1c953004e24c41fa41278eca130c093828112a612240448005004e1ec457f834f131e1cd434f847304ea03f4517858519c209cc5208d2f0db607c438182c7137d049e2618765000a07941408b2f15fe0d3c39682cb05b6) (ReplayFast.packedGroup 6 0x11fc61a886314de1d846de893903ca1e844fe411b907e2834617811b13d606ec51f862f0dbe26a45138c5f13821ac418b411b8236226451c411b823630bc513411b837628fc28385c516ba150408d8b1906e60c7c076851310de29d474c8b1a88b32a7429a84b8880738a428243ef8fca2d321eac1dd045109fe0378e4d03060bf2020cadf0dee3b8c0208761168606ec13f81d11d1a15545ed4041995a317c020436d8fd2154a14cc0c301961e3a148c4750d3909fe4dc85c51369091e2058458848b037c28d41bd8b662caa02cc835080500d602580350026089402c806f07be10ec23e84fc827b041c6524035809600d40378d2107aa0164111842102790166122827f048d00d61ef84bd087500be517800d805e003451481bb14560db45088035139a369446181051802280a01ac059014206f4518834f0596317c4db81bb14560db4508800d1452230c5018a9b065a0fba017c1bb145600345148035113228444618a03079636940828a1d0ec62a1c4cf8c5f136e18bc01780dd107100d60068a290ec6317c4db81bb145627340f88291100229bc14c899f065a0db4508803511ee280a1b6c00d0fb10a660dd8a2b155234b45088d5714050a460de8a3100b202841658c5f136e06ec51581f1069200345148a9305ea0cb405e88c306da267a11dc75f11322a1c6e241779d12130c2648299002501663938723001a28a40dd8b7d00b227341ad88991b4a0bf44618105017a2a0a02cca2d037628ac3918a3118be26dc459888f151a2f6c4a289e1042238f2006c7a31422003436f899e801b06ec51581bd1462317c4db862f001a02843d18a110bea241441f8c2f1406287465683fd16aa1c5c30f88cb0d2a2f6460486390e9900363d18a1118be20fc00689cd185e0d6c50e879713c20e040bb400d8f46284441f8a0318be26dc3b08cd5133e010c0dd8a2b037a28c448281f1065a016444987df0ffe08dc11d800d0522303a02cc7a314221d8466a899f18be26dc19681bb145607c441f8a03008606f4518890511a224746478d8509361fd465987dd0fc622443dd8c2f143a2c645f080590c791e8e0de886910e628c42718c5f037628ac619876114062d843d189770e4e001a439c5f509c621a401e8a311646267c23f81bb1456317c4db8c3314060f2c01089cd1b8a0794557889714de2b6446984f31bd21cd2434c5f5143a32b444d8a03037a06ec51584e30bea16fa3cbc5070bea06ec5158cad0f2d1f6644c8a28843f14dc3ec821e90cb0cac5354845997221f434e41618f9a05841da484395ba2f42420c251049e039241dce23010120d641a853684570224043840d003a08aa412c0eb11cd20660408a7d1c45205e2c7860081c3038422447f3810213fa3eac2f90a05038642285528147038429680a28f6f1edc75c40e381c63c1403747cb8cea362a3e2c3e5090d1f0e0fc87a08f63001c39847a987622fe23d2c6a90d4e123a3cdc7cd01c915ee2b585670e3215ec24e4799937e3c344f4402b911200aa3cbc62f14061b7c1fe899f176221bc53a8c5f179a26da3c9c9cb09ae27323c8c9cb138e0c5c4c9416b82d6031c0ab478f8b06123a3c6c9b31336283c18b89fe8e1714d4247431787fa086407b832b17763374439870b104909be07b832b062d00ce019826e803f007c46f478b803e34ba3bbc01f199d1cf6019801f0e7903c6019801f01e103ce019801f01e5187e00f80330c3d0346019801f01a10a4600f829087d300cc00f83e881cb007c01980e48787007c01983c2815f007c057437f8066007c1bf456f803e00cc2b743f5803e00cc1fa454d8066007c2a644618066007c23040db8066007c06d45a58066007c2d247758066007c6b342e3803e00cc1714773803e3be23b8c01f1cb51dbe0198e788137007c019809a8ed7007c0198e3486b3007c1ac43b380660eca0ccc01f006606622e4c01f006617223b3c033003e3322397c033003e299a0a2c01f0066051238ec01f1c75105e019801f082d1c660198d228e2f007c0198c108e0b00cc00f89028dc7007c01988c08d1f007c5da4685803e32d2340c033198919be0198d288c7f007c663463d803e00cc590424d8066007c1264639803e00cc670411d803e0472319c033003e363a30cc033183908be019822e8c1300cc3b545fd803e00cc67e45ed8066007c67f45cd80661dba2c1c0330ecd154e019801f149914de019801f0f3514d600f80330f2d14ae019801f0eed1456019801f0f2101e6019801f00f1133600f879280bf007c02f449d803e1e3a24dc01f14bd123e00f878a891b007c6874473803e00cc3c6446f8066007c5c9446b803e2942080c175116e04021dbc69d08f20eda233c5491a5506ae19081ab063910a65188a3f143613445b8807e883f0c8418e8a8703550ec677e89fa866b1a0c21843159d2e36dc77b4273839214dc1398d3a853706fc084813a84170a6c10542a99dbe04ea015c033053e309c01542818a9207242b98d3a80ab152402a427581c233c41b38e5684e7132c70e87ed0153178c054405583921d7402a419f80ce0c2458940398392067a01bc2c5188900d60648cf48067254c14080330c5e33e44a5403392a60a0413a893f1b0e227445288910f020aa401a8033124e09cc677832d0e3a248a019cd870552252c4518aa312a60a0413a893f0d0a)) (q (ReplayFast.packedGroup 6 0x70c1cf446d8d56126a21dc0a91c3d04f604285a704761d946ca8623027a0e444b7824596121fca0dfc2f909fd04f604282c7073a399c08184a2806b150c122813d0a861a0c01a413d837e04f2174c64b05d21cca217c53f0bd50fce1638e0c83970e1c1d041258c5e2c6c030821e815f10bc0578899087502be21d80af107e276a057c9e3039610ec4f28c5f135a11b44ca88f1015e30bc4ef40af80860ff42e28be10e2e2d5436b888f110a1ecc41b869517ae1a4c05783bb0d1e2c6429a854f158e065c2b98ad70249072e21d8c5f135a11b44ca88f1118a276c23889df07fa11f44f181cb0e2e20dc34983bb0c220fca23ec545087511c63398afb087511b63b08cd508772774006842f807a27aa212c88911a2309c2ff87310e6a08bc236871c87971f442fe43599926286218dca970e310bfe0e4835b07021d941cf42a38ef209642a842778cea0f8c29d84cb047a10ec101804c847b14ec7148d80847713242618e670b4508360e481fb8eb637e20facea3188907be1638aaa82d707242d4853f00e6118c72584fe825f0e6c379839e81c300f46bf403b8b1a00ea043c5cd108d018e2e7862f151a2cc441587171b9a3a74485856307fe0382006c1bb09c605ac0978155001a15fc268875f150e2d0c0fa80870e2a2d746d2823b03de1a7c003806310f2234439d8349041a0bf40fd890e841b01b416285a3041a0dcc6fa41fb86921d7c3938e970142071c0c181fb074a16f437d8d9c84771d7c5438b4304760f54190841f18ad021e097875f1686138c0aa800d0afe021c11e86c90db60ac415987b1063a234444f8acb1b4a2cb211ec0870116138c0b5812f02aa00343af8a87168607d45ae8da5057e0834381869f03de08ec2ed81151101083631084c90f29018e006857f09a207d4271889310c221b441384ed09d61ef4031864307961ab406080c70fa2276c169877483df15fc26884e31b92262c468889310c221b427587bd00c60f141e683cb0182031c37189b083c7060c31641c18382041c09f417b8026130c2f185ba82d707d4097872d047a05ac0bd875f16863c2c00684d1041a078c50389a31376010c064832d0bee180c5b941e3841a3c2c006857f09a204bc3af8b4302f608f40fa84e303de2344449886103c609dc4cc8ba91b4a151a13bc1f11aa507be006857f03de1ec2106cf0b001a15fc268812f0ebe2d0c0bd823d03ea17d447689d1138e264c4d583cb008613ac4318861107a234466887b11b921cec23686ad084a214424d8353085d07be5e2842e82f72e2c097416b825e1d8c543823d03ea04bc106816b091613a44d5416b9e1600342bf84d103ea08f4097820d02d62344449886104ee05ec3178ba7134505ee2bf84d102f627444e38993135618d40f78d5284ef15fc268886102f6224c27187d105463a2c16482d3138e264c4d58a8b03df07bc230416b847a07d4097820d1e160bfc198800d0afe13446e4873b04ee0c6c23888ed13a2271c4c989ab0d56010c0b5835888e31ec434484e307a211c474582c917f21f3c387888f10ba29d4408890703c62d3c31e8c0488e32434151878b08e22e2218dc12f1e1600346e4873b04ee08f42bf87b10d1207d41068f0307a218bc31d890d140e268c4dd878b08c211c423686ce85ff00342bf84d103ea02845df82ff178a1cd46e488ed13a2271c4c989ab06a60d4435583cb008613345c48daf0ff219143ee8cb285ff2efc05088d105fe1ffc40587d1124a199c6f642ff91a21ffc52a8924847b19cc666812e83eb230c097417b80520094278412f897a0c140bd84e30b1206ec62f8155001a13442e0812f0002028424b88cb08f904be0bd84e3097a2a840aa800d0b8219fc62f876103761cb42c481f50c0206cc6d8812f07aa08f2097c17b09c612f45508155001a170433f8c5f0ec21cb417d82ff06360d2405e873b025e234224bc82b0e9a125c3a441938b8220ac3a6829f160a15940c9837e892f0a7c2b185650326125c1bf44bd8376226c0bd85891e16003426885c10a3623c44ed89e5097a2e5c42e8861184e2d5435586ad1056126c3a6829f0aca064c2a9451b82f617042c48c1b0142146c43088d108f9146e0bd85c1183602843a485890e4e3c5c61a8a68897b276c61a89e48973221c57f847d8e4e1ec20bdc89b037605ec5028a3309c6055421f847c82f72c8c0bd89cf09c6268450289090376317c5198a5302aa26e4006843f0c5e010c2688a4700fe2e5442e886303ca07a4355883d0f42109400880a10ede213a0bdc4e3097213440dd817a89730554006417b9342281462f817a88fb287c0208be288eb0d4c31c41e383c626c2221c72301b910a601e80dc823f1a5c34c8443088a11041288253049e103c5fc885d023e126c2c085b6823f093408f440f85b20cdc304811f8ea217542a940dd9136037208dc86b15862fd427683c50b49037606e847d141a046c0dd8a3f0ec2103a06ec11b143611f400684d10376037462f811e81bb317c23e800d141a046c50d8475037628fc5b884d10c5e03744358595144e37140f284291b4a11fa23ec11b02a911d608d815516ba11d42a585391d26046c51381bb147e28342df8a1a88eb283462f89c116ba27ac08d89a908ea14c45138ed7062d11d608d8155037628fc506811b143627ac62f89c113521d5c4eb8b71001a) (ReplayFast.packedGroup 6 0xae603682b88aa31aec7844547965637f22a2c571005d14f6575844287c72d341f18543125a1f9229ccbe903b900f676f803c8017002c6bf42a380160a8a1acc00b06b114c60058798898b002c747447f80161ea21d8c00b0761007e005801e81fb002c07e445f801625420cdc00b033510fe00589128853002c775441f80162ee21f6c00b1a650f6600583ec876b002c54f431b80163aa2189c00b1db50146005805085a3002c2fc427180162dfa11bc00b137d08be0058a36841f002c48a41dd801629020e8c00b13d106ee0058a448357002c5054195801628920b4c00b0aa105960058a1882ab002c4ea41378016269a099c00b14790416005868681cf170422140dd853e1dc2069c7270a3502c62b18569032a02c2068c6ab1cb225944438bec815b32c426b80ad1af21f4c4268564815f1a0c02585491605028600589e9144a2bb44fd4063898a10d2020c2cf08d100f606980ba801b324437e400b801a04dc050800b06ea30bc44c803d01ba01043a6400b801600f406e81bb001a1c940e8400b80162d740068899007a037461780410ec22d0c0dd82db00c604dc050802f015e1c2426b89011442287c6368d91026626d2057c00d001630bc0178b5d113200f406e804100c61b7c3b08b4303760b6c09b80a101a224045108a1f18da36444da88e3183610940b080af1126227c3e882710d2a2f6416b82d90356123c108858307ee2c6a068c02f0016003444c803d01ba30bc02080630dbe1d845a181bb0b2a083c4358aff10ae0344057827103560844073890d02ca28ca068c00d185e226401e80dd008215ea006c063082604dc05080d102d200f43b080dd16c205540068041005e11fc08288fd14263c1c435886d15fe215c44487cd045d05a60ee806301a2002c16d8137014223f4509899b007a1d840dd8b4301ba31cc50a89b302aa10fc01785b102672d54212889317b21a5409988d511161d341da8638826704dc050809b0e9903460318137014210a46d28b8b001a283c4cd8c5f136603440578b8f05a231a41958313101e1fc453f40d181a2002c62f8b8b199a111c3398c5681a3002c5c587631b4a1ff420f400b826e0284068815518be002c2a2800080171d8400581330e25002e068815518be04dc050813300161664000413381a2055462f8137014214f4000400b81a205543b08cd50e42018c20984ff09fa002c61c872519c62482068c0d10bea04dc77680a081a307740688133185e284a099c5310ec6151c54381dd133604dc0508429139200143ee834f05961d8c017806302d2316c6398a1513660f647998043065a1fec11b898717f208546cb831b0a71034601780630ec2117c06885771396274c3c985cf0c6e04ca068c02f0ec2117c0ee8a13139e287c51a8cd51342018c09b80a118be00f44dc80dd000a034222fc1dd08be15dc44c89c88aef00bc0ee8577026e0284214800510d616540314577959a283a22fc02f00c604dc05089cf143e1c7c26b80dd00820014665406380c6226c4ff81dd801a10a2031c83f00c630bc500406380c620fc44c8a0480c720fc2e2806317d233b2031c6df18be26c428380dd11f215dc18285f5026e02844cc81bb140e0744344800104e21c940d581dd005e3ae417d84d70af2117c1a48063183115de2bb80ae8af704dc60d80a08aef04dc5b480a08a830ff426b878289331d9c1b244438e4a00ba1b2c57b0aee159a13dc69910821a5a138c8c71032239a0d0c721005d06760218270826f1c9c2a0819d0e4603740208cdb03421d842a0819d0e4603740208137001a317c22180af0e4e09ec4de89b311d220fc66a89b113221264436832787d22f8213dc137088602bc193872301ba003416485410e4e086413d8155020a00bc50b8c5910b20d9440489ff1a5a216a13dc1a10ec21c9c66a8dcb107e110c057813703421c9c4588f1717c106863b0872301ba003462f819d088602bc09b82c90a821c9c50f8a35142626e431b883f19aa28144bf89a0826f04dc0cecb8b085200342218541015e22640aa8c61020a230c3c64137807a037400684430a821c9c0578c5f0ec204dc4e989c9135618dc41f8cd50f221c340d041378ec2317c2a087270f420d6c5ae81bb05fa25cc3728373073e0d1c0ce813683bf077c13d4137826e25a21b6c36d04a9155672c854a8a8330bc393803d0a8203722a5c729005d151e3b18af68a731fdc6594103890a040a287c4d717ca143a23cc48508f21a72221c443037614e4182872703a114e6393872301ba14e42a0c00d142e05546d28bfa8a73055429c87230a8203740068a0f0e8e152c2a389c88a97055439180dd001a15045078a1702aa00bc39180dd0a7200344d9830506621d7c47b8a8713fe266c021832d100e194c5658b130da61b440c6c18d06fd151e3af8a8711ee27fc50b84471e2603b42b6454181ba00345fd8a168a731c8c06e800d18c1146e05089fa88d31114220878e888f0c843fe88e6879f11a41e74087810e111a274c1eb0b99133616785cc83330dec59d40458a6a01140cc44bd8a7e1bba0ecc1d90fe5125e3b28c951085015e16380568917132c33a86fc817302e4192447d8eca11f456e85ad09921b0c31483970e0511f63b2847d09162cac37a8c74891713243b28e1710861bec574447d8eca07d43a2894d16550e0e1c1882c88e3)))) (q (q (q (ReplayFast.packedGroup 6 0x134403682c50b420cfc0d981c9026e0cac06383dd07bf132c61243dd826e05943a181aa867f1d9474f88290c1a05dc00986e7094618a2121c0070cee08cc055869f0eca0b1c3bc8b490c1a390c2168243038e3b4219eca8d1d75096e72684c90b75094619481368467002c2e2851a81c7207c07140f79a4a0772071c33f067a05240a3868b04a2123c3a885d30a690256293807b84ce0652013c5590156009c03d806b00da22f203dc0270d3e156403d83df0156025433082850f92100a04ac1dd0c6e1d940d581d1012a04dc13a81ef0cc2055411b853103ca038c0ca83fd1a022a42071c2c903ca072468685d71c5202f478882f306e6356204ac1dd0a0224b405e80e302aa0b2419486610532079411b82f3151e2f6a013c69f0ab201ec1ef81ab03a202ac0ee85270a7e065409b80951ab606ec35380f70466009a07bc3fd062e2eec11b886b040a39040aa40279ab606ec38684d709b2136c23a8503017a009c0718154804f03dc3b281ab0652009c3fd880314b21eec536812911f60dcc02181b3160208da013cc8505e60794013825a812b14fc09b8527032a025426b81a103760f74119c70d0e1214fc09b8527032a1d944bf8232812b14fc09b8527032a1d9404a83170467015c11b40958a7e04dc2938195012a390c72681bb0a360554002886b184501ee2ac83df03a202ac34f83e5012a06ec03d85270a7e065409b823307bb390c726851b02aa001419488091d6908ce0e8853f026e149c0ca84f907ca06ac1198eab02aa22c412dc243046d01ee2ac80ab07be1a7c03d83e50eca07440ee800b0466090c11b821917b62294408865d04f21174037828b04b613ec75581550a620b2453583730739096e3b283dd0386072409b832b1bda146c12d817700261b9c251862288bb071c2d583dd8742189c1b98baa84f31d9416286fb1c5225540e3862c84871d940f78677058e2374027860d0562090a119c3e50eca195c11982c711ba0a6430682b318e908ce32b81e507ca0f743b281d103ba08dc10c8bdb114a1e0411986ff0c1a0acc1ce4233856a0b14119806f01b214c203dc1dd015615641ef81d104f218dc03d427987ca3934721851b0eca077423a84ff1c3216f43128d070986124422e854480f70f9404a81bb1c9a0554721851b000a2274404876503a21a7c60d85bd0b9e065403d80ed0a460fc45ab8bcd095a237411b407b82aa1d940e8831904f2084429883290cee0b1c03d81368ab30f7c0e880ab0d3e107c67385a91ab61c8c0d0851b07620dd40b5884306d604dc2648155065215640ca8527022613f42be862487bf02ac34f853b0b72107c2d484fd07be210a2dcc23d015515d6532888d1cf5150626281ab0a8206522b1c67716690cee1bb82718a56007c4258bb6815707741178563001617140ee80ab04e22fa2055c0ab02ca08bc0ee81bb0d4e083c58286170b121cd41c98d24815702ac099822f03ba1a7c2ba81bb0d521a9c19d851b001616e433b8be10002065452a81d1014616c461e83658f6e0f942cf8e470a060d9441245c594aa07422dcc22f0cb60f942dc8001187a22d22dfc37514ed16e6107829902be126c6928b0504990cee0ee833b0a950db614b836c8b3b0f7432d4575834208bc5f581dc8ad7152c28d45638a362fa42e0854a8ac3146c165820502a91466165846889e3131429c44b18e4606ea212c5c10849108e13381aa87730f943ea895486cb29941ed8db708a235dc1ec83b90a32239a055c641083e02ac23443439d66074219dcbeb045d05c63ad8cf68157190420f8271015503963ff863f0936039463e81eb0d0104d62ce81710025039606588610ffe13c43238c7c81571a7c0ee86a50c82107c07280ab0c6208bc107800b034213442ba87d10ea221e41bb83790f36158a055c3310c82138c1d882cb02aa002c3ad836b05fa2f243a282710342060c258806d0ea20dcc18e80ab12c10396320841f02ca1c8c28d81a104e207743528631045e083c34f800b0b720d241b58155059638640e8875106e60ddc1bc8343026a1f4442688ab0f9a039434d833b0ad50d0e35286a30c62083c1a1889d1d3223aa1a1c85711520d0c2b0855b08450d0e42b881d06861a4412983648b73002c3ad8745188e0b141388ebf073912665f881dc88d31c8c28d44238d36158c12984dd09310fbe0a482d5828e1c2a15dc3ff078a06e2060c0c1005109de31b86cd156108f611e842307dd08f613b823d0d821f2a058c857057622e416a8469016106061d28181027516de1658e868b6b14bc0548e1f00250abe6ef82af1a0916ce0548c488237173c08d40b18e1a02c22abc5570be516c62ab872a8b4b155c2f745a18aae16e2258c5570b69116e2ab84b081d3155c07441598aae116a017c159005d115e22b802e8b3f1684017445188a200ba2cec5e9005d166e2f0802e8b33177c017458d8bba00ba2bdc59f005d15de2ce802e8ae3166c01744758b3200ba0b8c5e7005d03462c680d08237135c08d4009801205c21e1c6510785026e6c2809a87270d4423a41a38596068a086c76502190c3e1c9830e88cf1d6c6e041278a76049a14cc6771db9009601282988863119c21840f18bf603c21fac6830f39009e01383f4805300a43ba4543815237720ebc52903ad05fe6d6817e8847150c21140718eba01c22b4c53b0e35) (ReplayFast.packedGroup 6 0xd2427181910156009c34f86770cea08dc04c81ab19d604dc00c80430a3608cc73382550596032419688a710061eec0c5c0530252062c131c2370596229c40088ad14ea077431b81ab042e134426a84d304ee3a04005827084ab1d940aa823b1e560c7409583d48467146c09b81dd0c6e08dc1a48765098625343148391072e0c7c7448e0109521514268821702aa0dac2d8421781920cb42db42098362064405587650d3e107c099836106d62b7424b851b02aa13240e48623026e14bc06481ab096a07ee26881a08363138c0c880ab0eca1a7c0fd84c3041206c41da8629083e0e441cb8add169611f478084a9090d082634f80ab03f608240ca8185001608a410b87db083d08a62618765193a1bf416382c5095a01bc2b884810b9e10c46e381aa842f133c33a81ab16220f9c44e85711c86393428d8c3702a9082631b81dc83f707740efc63702f306540ef84cf02f1077e055816503be0dac726836906ce107c2d383b883bf05940fd851b015606540aa81df0b5206920efc15502ca07ec28d869f0156009c0c8819503be210c0d241df83be3a120fdc19101561d94721835d0b4e1d5400c41df9cce1d9423e8add03be1b720d2c00b0156107c0dd823d000a1a840d5417989c606540c8802701561a7c0bc815506d608ec726841f001606940d8c7650c520ed41cb8c24834b1d940ee85710b9e03a45a482a70df905e60ca8349032202ac0ee869f02f2146c7218361083e015c0058237034a04dc00c80c9065a15cc2b884811752173c43380e9100a17c433141a589921d940e48b7b0c5206ac1f3857082f30b6c0ca8349004e399c0c880ab0eca1a7c19882cb1d5a21743fd81a5083e07ec09b81c91b5636c4162801306e2041c0bc81b083f737bc4538677046d069627183490eca2b7426485ad0c52188c0e482a3026e229c11b41918156009c34f8191083e339c0d241cd9cce0e820d2c765039a06940d08133032a135c0fd8e670aae06b418f41fb826e1c8c28d87650986128c25782c703ea08dc689874502aa0d2475681f1065a39820d2c7230a3606842de876519760724620815503f636c416580a900260654233831f01da143a0c8c0ab004e1a7c0c881a503c31d940e6c0a9070e0afc0e6884303bf1324095831c839b183c39f83a0806f1d94265867514ca1c1c01b8842834b1d940d0819509ae002c2de81dd01d2385c0d48e770aad064605581bb032219d433b8237039a06942c68027070e0afc0678137035616f43b2869f03c204ac11d860b02aa0cb40ef41e1804e064433a81cd070e0c720efc155001604dc0ee86a70d5202ac10780190a3600142e3889d0ea2059455d82770a4e0fc431c8d1d0a42057c6b841a5801606ac0558027070e0afc0678137008607742de87650d3e06540d2856d096603b40958322839b07740d580ab015206540e6801304ce16620e6c2670b350646013869f01561d940d4819100260afc38386131b6106a626184af0df906460ee87650b36179473b81950916108a0bbc7650e8a06ec28d81dd041e05dc1b98e670986253431487b703660e540aa8c9d000a19dc33a87b5113a3aec55d823703561d445b38217065a010c5c0818f017e15320bbc76502ee1d9423841878b2a06520bbc0130986253405ccd9900dd006600c854a80af1d9402b40198d3e05c4013800b083e02ac05c801882a7108c0ca40b98eca02e433b82c71d9e183205cce43099205c405b815503761d9409b8237065a02e471e812b015218a431181b30a5e149c0d5816500860324268857f02ad04ae15f82b10e0502e6721876503ba065426b85cf01720afc5a480e98cea03a205cc0b702aa04dc11b832d1c8613243b281dd025618a40d981c3072e02e408a8b3c82570e0443f40198156009c1c0876500320e7205cc23702e206ec1c0876502ee004c25284af193a08a43118675064a06ac07682670086065409585270f6a05945618abc803302ac013869f02e2107c05b81bb00160e040ee820f058e0b1415f80b902be1dcc00c820904c619741a386fb0452253419280a90f09006605c81c7057e02dc1c081dd041e073438c81910026054c1a3818703be006432e866109f209e20c8c765098625342de80a9095e065424580e98c6e307c0d540b9816e055409b82c7046e0cb415f82c507021d9403784c914ca06ac02180b901d20d1c22d81a9098d03a609b81df03c22554330832502ca0eec07680c909a2064205cc20904c619841a3822907b602e205bc3810eca0d6c15087a1073e0e7417e820703fe070c15f8263068e152c07480b6804f08cc013854a8473010c19582388487130c2cc8628818f05543b281d10a620ca433b82c7026e32741c1825881630a3412a4027846612c40ee8027046605943548243018e083c3d287bf03ba074419884d10afe08dc1078bdb01622272063c00b01561d941218237004e05942bf81dd0d52001c39684d104660744107869f02be18dc19f806f0992031c1ee867517b6300c0d5889d05920b4c1f38ac302aa0654230835b026e10b405485ba87bb13240ee86370eca08dc268820f0e0e1bf415f8e77002612bc256868d086206ac1f38c0317b60654169889d0b762b0c2308136818f13243b2823702ca06cc0e181c9026e013419580c707ba19d41f0848b0e0e018c15f84ad00250cfe0af876502ca)) (q (ReplayFast.packedGroup 6 0x5541638179045e06ac09983c901c606ec107869f02320d241cc87330e9a033c46888d506120dec1be86b7112621b4445851303ba30ec5f3858f0c650616298815f029a07441638179045e038c0dd81ab0d3e06141a4873311a22354436888b031606542628b1906e60c2458a8513036635220c5c53102be05341638179085236b41dd8d0c830b14c40af82c7073a32841b98c9101ed038e1638b2b0eb6038a0bcc04b0d06247c143824882ef057c0bb81bb029a339c0ee815502661a7c0ae8e5082ef06f4686415f83a209440aa415d91222bfc17441578fca07141af812e829b07442988155065204dc16387e50d7e1acc0e280cf01ed03a61608289155501a60348f0e81c70dbc65040cf86e60dd41cd8e430a3503361ae835f117902de3b28add06de0d8459587db09923abc7348b9b092d024e06a8683058e024a055c67d02b9022e33e850a80f71734429405d865a344c0aa4053994e0652021c5cf15cd009e03680690b41006605581910086059400c85a91c52107c1628053019e017403d800b004d01ee11e85ab0b4e1edc293851f1b1235c42e140278156010c0b280191c520b1401385a9083e16ac23a81dd0d3e065426b85cf01d202dc1428a8080bb02ac0218165003238a42d4841f047a06ac23a81910eca077434f84c31ad612b46c4807a80a7010c0b280ab003216a420f823d0356009c2d585a70f6e05540ee81bb0d4e38a4162826908ea1d94107869f06e60e04733851b193a002c002834f059619dc44e80e30c6e1d4411b866916ce3a043e885d509be153200cc04302ca06440558765004e1a7c68381370032014c02e83871cce0e441ca84c31ab63a2420f86c909521f140bb405d8156014c0e38765008605940c88d930356077402e84630342025423d405d81561d9402181650322364c20f805d0a4e14743118d770986103202ec05d0156014c0e187650116004c05cc2bf0739022e0ca805d03ba02ac20f8053038618dc021816503221d9468380190a36009c04581a502aa0bec5ba82fd07aa07fc41d832280bb077434f80ab083e014c0dd8637038e010c0b281910eca341c00c851b1b2606ac1cb805d0c463a2429386c9032a2c4444e800502aa39341b383b880bb0774055841f00a618dc3b2804302ca06446c984c30c4205e46bb840d0a39014e0218165032202ac3b28d070032009c0ee869f0c52189c24b84c30a4e107c00581df0eca18a42618e670992341c09b83a1057e05da021c19101561d9401381850086014c31484c31cce0e7a029c1850d3e02ac3b280430e8a107c0c88027038e072409b80190a36014c1c38e67072a18342618e890cee19d4254818b02aa0bec02e87b680a7071c271876500a6055411d8b750f6e095453283b480a7077431b81c9026e071c0d987650e8a06ec2718005069e1ed405c8623029a08dc02981ab019a06542678216829b082415140b9838e1d9426480b8808706140558765004e07742b980430aee31142d685af058a05341ce8637039204dc2718381070e146c0ab815516be2f2410087b71d2e0f5462b832082af13440f3414d8156010c62282c5030a37fa05bc7650e0e327430e81cc808706ec20f8185032202ac3b280270d3e05340d5815f016e010c383860d0c3a072a021c5730eca0b1c1628099033633ac0218136816f15cc3b28677013233ac09b818f058a066c021c04302aa02dc2d8404389a208dc0d5804301920cb40c5851b0702055c0d9839e831f19dc11b81ab013233ac09b804309c61d940ee80b501920cb40c5851b07020e840d9861b025a0ccc3dc418b846e0cb406481ab008606ec002834f0f6a062a05ac155074a0bec0ff82fd0c3602d20afc1dd0c6e06540c7815f03621b243748b11113a08a41c0851b04ce00142b8857b0f6e0552114c765073906c63b28d6b04ce066e2b8857b00dd063e3b284c90986187473383a1058a063c037415f832a0ff426781dd0c6e15cc3b287070dfa0b1c15f86c9162222744518ac30fe22fd428883bb01da198c1ea815f0452063e133857a82bf399c192414d883e0644055876503ba1a7c265867509161c1c15f80cd032a1b7468181370d921a7c3bc84cb0c6e06ec35386a90ae6083c24484ad086208a41dd815f0af62fd43d2849b0b9e21743df8b3110561d4414e80ad1b0609340a640cd8cea1d942658707057e1de4681804d091614bc0664185832202ac3b280270d3e06c40cd87db083e061426586750a5e1c1c1cb862a830b0614104823700161f6c0dd8349035602646758137008608cc1ae83670a3605540028263065a1ed41bc818f0ea108ce271818504120264675813700161f6c0dd857303ba01bc2b882331b8a05541b880c91c7a19ec108833d10b908ce104823309a2082413c83810b6109e611b81ab013233ac09b804309c61d9412a83a301920cb40d9815684670afc1c783d50639082662486770ef2015c0278c9900dd066e10481b1032202ac3b280270d3e08cc0cd8c49058e09c63bc804f057a1832119c387071e18320cdc209004e06c405587650d3e066c37e86ff09860afc45d801283371a7c055802709c606c412a82db046e002c10483490eca39dc11982bf0562033c3838e3d026e132c28d80c9065a0b2c17887fb04c6206c0cd8ec6846706c40c8802701561a7c0098d05003208ca104c2090362) (ReplayFast.packedGroup 6 0x7ec0b2407180ba06ac09980550d961a2400c8637041e1c8c0d0851b012a139426f84dd09fa06541dd885f127a0fc41fd888f0a3a044c54685bd01523b3c4a28751046e0de4246405d835604cc3658689003218dc55c8aa7032a0eec32a8428806f015409b86890032132c0678037165639144a6403780e208dc3ac8d130e8a05c401b805d02aa0d2428d8d450265033e02a8071009a08dc26587590d961a2400c8637041e15dc2d48c450fb607d40b282c50d8a39dc26880370266033c30d80e30dba0a34156828b03ca2a244478a8d14f62fe455d8b670d2e375405383ad01c1038e099816509a21b2c34480190c6e083c24484ad08660eec5c2893d154e0e9c4478a8d14f637345b38dd501c3103c23440cf89960e841b98e6900263c64297805280ab033c02a81aa819f1d6431b80e115ba07bc11b816b02ca0724365820d0e8a033c35e86f5098604cc65d87d706860552067c629019e18b2070c16b02ca07243ac86c3099216b46ca84971a2635cc0b885330b7a05540d5851b1d920652067c5bd0a66371c0ca40c7845e1c7c0d080e10e8102de393894503b9016600c81dd00162fa431b8ebb1576107434b8dd50b960a541d6805880d3001c117813303ba0c345e9404580de39ec17e816903c500ae11f82410d06013a00dc01b008a13140158be900c3110c0ee40458056006c0ca806902be14c40e4877907e609641a480b7037601142b9819b08ea0a140b2806117ea2184468873700ef110c00c406187761f0421440458a62057c1f981c90056096405b81bb02aa01dc721851b000a2274435883900d21de40d587650bea006c0ca811903a208b406388dd02660ff458d862f00c20c2c2cb80450bb2144a063c53102be0fcc0e4802b04b202dc03b8e431d5e0dcc3b280690ef21b241598751002616f40d386271a0e18a42a280fd0dce11dc063862f0cb604ca063c6c90a62057c1f981c90056096405b81bb02aa01dc721851b000a227403487790356006c0ca81d105920ff4610830b0ce101de3b285711d0a090c1c1402b8a6201a40af802b03761d6c06780770392038c1f94077803600ac0dd871f03ba18dc0e8815505921502015c01b03a2057c08c80770a36031c0ca802b10da067a063c15f0a620fcc1a28258805706542e7822f0af232240154077803606540e885cf1835006e0bb8531058e0744034815f018e1c7c0dd80e907e609641a4801b0266043474484c90986390c22181ab0c5e055428d8005113a165c40483730a0e0b241078119022e062c40f88211046224c3e8884d11ae2f642688165031201dc36b812e831313742838119031e06440c485d500260aac34e843d168e159c2b98d0c832311ac29b83190f5e03fa0c7c149028e156c2a987370d5a126a0c5c1550a36001444e85971012083c18d8aa50292092c097869d0dae056429b83a70f5e11ac07f8318822f137c0a58af8821b14cc12c83f3058e1b6c36c85d10bca0e1414d85230b763a143e4822b0dce090200dc53304b21d940e482c70cee237408b88c9021a1b6c2e880a90536148c0c0801b081903a606380e903a1061635681f30c9504c66c2877b17b1045e33b811681d303a411740c783a2002c063813081c702dc12c40c78962002c00c81dd02aa01a40e880e302660574063822e82bb1d042a540e38c6e057444e80e282ef057c0e88273045e03a4005874114aa15aa074c72701d1053600280d28263295428d412f95ea19ac334821d0a99045e2ce8b3501ae0aa2071cebb060e1d2a067c093039d01a6298815f00d208bc16381d101c61adc64881c5019e14f2071c53102be038c034822f025e06ec0a68155041e04cc34f811903a2077449e889714de224c44588d307d224746c28c8f0e960dec1be863281d3146c48b844280d304bc298815f01c606ec0e881550592053416381330eca072412c8e0d01d236b40348165022e03f40988c9106e2339c1c18b890afe090a098c15f0a62053409981d102aa0b2409782c702f2038c706876501d201a40b281170a6606546d681c9037606ac1af851b000a21ac33c86290dda127a08bc2c71c1a36b43b280e904b2072434f8d951c4218b403781af09861bb40c08a85048238dc08b858d09a218bc5534069839214fc039806900dd04be298815f029a0b1c0bc83bb085204bc3b281c91c1a14fc07480731b5a0994037412f8a62057c0a681d102aa0b1c0bc8429045e06ac09983c90776038c0dd820f023204bc0c58131030a32440ee8e7302ee105461d8c890c0a163c3bb418580d60714067874c82630534298815f058e05e4214812f030a1bac37886e1045e0eec2de85c102620fc42218176826314b4291892d0206175c037813119f5062e0a6853102be0b1c0bc8429025e14b40e88155045e06ac09983c90776038c0dd820f0d3e221c57f88a9123a1cc46478c6b1912017c2b9884b0a0a037c64881dd19ce11cc3a483a90d2d04be298815f029a07440aa82c702f208bc0d581330792038c0dd820f032a13140978889110e21b457f8c4b123a323c58c829f09360c242a983f90a2504be26281950a62057c0a681d102aa0b241638179045e06ac09983bf0792038c0dd820f0d3e04bc0d981c5102e32440ee8ce7064e39cc3e88893093a136c274864a825f13140c58b17025d062e2628195030a14c40af814d03a2))) (q (q (ReplayFast.packedGroup 6 0x39ac2c4820f0042012c0248bc701fe123c09b866f11e607ac43d851a8097021c02d8136804308bc11b80030042146c4798136804705940048022808f23cc001851a804700dc20981bb045e16240aa8133041e011c11b8683058e01fc0e88023026e024c0ba804b01aa0b0c6fb8701123e088456081e51c6e12cc77f887b0366146c25c8606804704cc317822f0192008c034c037037608bc2c482c910920d541a78049026618bc1078e6b033201a4096848f0d1207ac47f821b0fce076c400407f80fe055207fc037037608bc2c480c901f621241a7856a81fb00dc1638683037616240aa81330e1a0b2c16682cf0a3603f41f584eb1c6604dc014804b04d2247a07ec30510ba064c2a5407f806e083c0dd8133045e104c02382370c5e01941fa813700b6012407d844300d1016e01b862f0376162438682cb059a0b3c0af851b110e22741c083c10a9e02740b88928808f18bc2c4834103e239ac02d8049195e127424d87dd110e22743c487f510a20a4c1e08cb3029e154c0da804680b71c3416682cf00b600a403f4069806e06ec1178589026600640ee8ce700d2358c70284d50e09027e3b281c91b6216ca043c2cb0592146c47981d080eb0b1c00b876501de00ac112843b1be5017e3b283810ef2005c163831d02fe03bc0488df2801304cc317816502aa00240d5842900ea017c00d8da9099e13440ca858d1892110c043405f806e18bc0dd820f0bea017c26a84d3013e03f40f585cd01fe07cc0968591093903fe1ab85931b3d03f666c8a8a813f00dc2fa820f0376017c26884cf032a163426984d50192139c09b80fd1a2e07445cb80258192032c35686ab093600943d685170436202404f8311032e03fa02fc62f022e2f1c0d38bf9154e354441c889d0b22223c35680c30b2e2a2c0f5805e80eb18bc0b2807502f31c3416f82e115a501d631781650e1a045c44e859710720b240e882cb0a3605e437c8ba515a608dc34f801903ca0e0412c807482f300dc16782cd0e1a18bc0b281bb041e17d406582e705ca2fcc564859111a2247402f400982ca05540998009003605e40c284cf09a206542978121023e0644203840901d6004c1c384b6830b00dc317815503762fe44478185034906c61c0851a834b00dc0dd81650c5e2fe442e8097111e216444e87dd00360c142098155034a13b42b9862f007204dc19682370d061de400b82c70d3e1b243258c6711d50696317820f0196032406182ed093619343c387f5102a00a4023832f1b9a085415b823482f300dc16e82e105be0b3c166870d0c5e05940dd8ad302f200a435687ab0ed505e601b870d05c206c40dd4175858e05e2004c00902c9016e166870d00b60f442c980cb02ea06f2004c155026601940d28008825b13543378029091e13cc5678494801300dc0aa81bb039600dc0dd8155001201261ab859301962122004c0370eca14bc28384cb082618bc0dd820f039a134426a84d30b1a3394681862b0ae604dc0d9877d0192126c24e87871066173428b87b5113a04b40048048839b00dc209862f0376083c42c8bf90f6a227444787fb083a027424a849b0f0e154c5638273026e0324603812d03e201220bac3570b2605d427641a5806e055409981bb034a072e35681c586aa07cc58541a5826618bc0aa81a500c906f65a285c8834b00dc16782cd0e1a06ec13981370192069401481b187a2164c5ce41a5834a13ba0d3c3570b26032c2af417590ce218440288d105ee191c39b4065806e0654267862f0376083c1d7815f10d622740ba809d0a6a01941f68bf911a2223c48e83d1092a123a032c4cf0c5e083c16482cd059e1a1400f8511024a0f143b881f100ca2c320d2c76910c61a7c53787790c9a07c411b415f91222b0c57f851710b224741e8815e80bf017c24788550b0612ec1df83f70835068629784cb19ca18b430a80a880eb1d9416380ef00561b6c11280751d11067e7568aee8323163428f40c786be064201bc037018d01560ee800b0c6e01520a5c14b0292007a094c5cf0a1d021e673820f026605540d58165085200640ee8137001624f432f80c91c22223c44b84d509a60fec5468a7b15b2251434c86971a82074c2328086806f1c7c01b81dc81df070c1c483a28047032416487d30e1e314c56c87bb100a161c2c584ef138a07cc382802301de04a20c8c3830741063e6db882483170f042ff860108b2016c30c4189855e0f546ef41779d821a620b8c3a7003d05ae5ca81aa82d30abc09a415f859e00a4213864c825f1634624411f8b1a147208bc891158621642138a8a82270b34266410d85961c643b387eb069a1272074c24500dd038e228808081c3002c5a040cf839214fc03940b580721ad46d5407196ce007a02ec70d0672159202ac16509a21a2400c820f0f9e1f443a888ad10f20de434c827b0b0211ba022c1d11c1e146a01bc7590d961a2400c8637041e015409b8037035601142b985770b5231143ed8165058a13445ca81330e46146c08f83e7115606543e882cb016901163ac846300ba01c459586c306de071c28c81550e460ec41d2823b057e253461e80a9008901c6689817102aa0b2c28d405d8356015409b87590d9618dc02e87230d7a068428d88431a261d14264805702aa0d2411b832d09ca16fc0ca81d103c21894293816509a2085a02ec05d00e2) (ReplayFast.packedGroup 6 0xff410981a70886077400c800b0c6e2c9c0bb8bf9052a093c42e856f078e126a079c7650cee0b1c07780c280ef05942c6850702aa146c09685f501e607446248137019201dc21f40f3800a2024165837514aa241c64580f281a704b41a782cb01a603fc0ca81dd0032133c31b83ed0b6e23440648737050204da07fc7650cea132c35980c307be070c2cd82c5033618a2069c7650b1a3394069857b0fc9034e3b2858d19ca0f7c162819a80c300ec007823d01fe152c28d812d02aa06ac0ca800507fa227455d806081871acc034403b8076030c000815502ca08bc0968589046e034c0ee801900162f4c3a588d111a6218444f88ad083237545828be9052e172c1bf8071059234da061c03b02ca08bc0ae822f025a16240aa800f0cee146c18982cb069e21ec46888d31092079445680c3190e2c1457881dd001618dc5f58d251a6e0cea080cac30afe2ea439e403b801e055401d80010a360574117403b845e040401d819501771c9c24c403b82020cc4117820f025a138c283805f03a21c9c0ee801900161d0431b82c9160a3224692817106f6145401d88d111a61ffc3e888ad09c21a641b6826b06aa0bba01dcc8f007602ea080c2c70cee08bc096851b000a221c0808195022b2fc45f081dd0d921acc38084b31bc6110a080c51b025a321c582834f0ac2138c28380e703ba0064005863717d22fac692898f14aa0dcc1bb88d103a20b4429587ff0fa224a41d583a70f8d039e33b86b30b3a039c0b140bb8856123a032c3810cee055c59a859d0842035c05d865b02a20f9414c405f870219dc4798929071625bc393859d04fa1f941af877f18c60d1a01bcdf3006d016e29d805e80a30e040e480cf02d9011e02383810202102c4944037858e399c6d5802b06460e7407781151c6d003e007819500a200dc0058aca806f00dc3b2800909c6055410785f5026604b40ee82e3113a11d40ee80e117d201940d54051801e0654004803702660554344876500a2034c09681c50c5e083c1658005069e263c44e8b0b11a2232c74e809d03d6224c3e8881b00b6192426c84db03560f242e687eb028a095a028c1330d12065409686ad0d56014439385cf0c5e04b4107851b02fa1d242c28b130daa18e2028c12d02661aac356862f006e17d40aa800909c6152c28d82cb000a227474e809d02ce08dc0f888cf00a221ec3fd874d023a2fe4284866c82cf04cc0968155001200dc2a5851b000a227404e862f1d3a20e435586ad0d3e17d427182c70ef206ac5a083fd0d9219b474484b3023a21ec323841a823b04b40aa851b069e0b2c107811d0462059c3fd881b17f235bc18d84d909b6074c1bc801e801f003c0048037026603f62718155041e17d409681dd05c62274293816f1575003e0078009006e055407f813301a61a24096820f0c5e0b2c002834f131e227458588d11196107404e81f303d6224c3e8881b02f2366c07e400f801200dc096813301fe1aac356868902aa18bc007872702fb0554096820f0a360c4c165887b11a2232c0f587d1103603f2007c133025a1aac356820f0b0a0434069862f000a227420e809d0c72003c2a941798596381438c85ed110505d648e8d85191e126a0aec727001605720b8c72f1bb214d20b1c74d18360dcc49481d082032cf47678d30806f04cc0808008804f00dc013415f806e16c20a7c0370b41050e01b817c825b00dc0dd411f806e0dc208bc0370d8d040601b822f02aa06ec080801903ba002c3a0856b0c5e0b2c002834f14aa261c44e8b0b083a251404e8c8703d6087a080c22f09c61a2439380370c5e05540dd820f0a360b2c002834f113a107404e8c870a6e01e42a987a70fde040408b8733087e2c2c46888cb1aca1f4440d8d6f02c63b4a08bc34f05961ab40868c8f0b1e232c42481f71036058c22a4101806e06ec0aa851b069e083c080810d0e6610fc58588d1017e07cc44983c2821b1ab42364101869e0b2c2c780c51091024e3bc8e49012503fe23a87650a4e03542c686270c46341c6c981c709862d5c20689210a0903f626e810c804b149c64885ab038e0d7c0128e20808f149c767804681f7002406382c7085e0394015817303ca02346168a8881cb149c28e80a90c2a39fa06ac527023d031e3b281a11c921de2049c53b002e381c36d407f820a01a63b286db0dfa1bfc261802080b31d9402c40658b7a364a02dc4d709b2136c23a86091b260934572404b834238a42d386b9058a012c0a188290db501660d08e490097132c3b681a08093340c01c80b51c52399c35c82c50945011e054851c804b1d9471280a88047071c0634021857e004a004c0370046006c18281bb02ca0024117858902aa04cc107862f008e06ac214897702f236a401286ad0d5613542698021045a012409b832f11e6205428d831301ca2342024c0370c5e2c140dd85890192350442e886315862a345378887013a2a2c2a781eb003d011e004802300360c14117816502aa04cc012804907ea011a024c507082604cc317801b02aa04dc196823701fa03ec2218037037616243d888d111a6227c4568058804b00dc31781bb045e16242628195099e0ebc6ae874d053e04041bf4023806e00241178165004606ac0dd858902aa04cc107897700ca141c02481d105922f1c26a84d3004a01a2024c037037608bc4bb86ad0c5e)) (q (ReplayFast.packedGroup 6 0x8e09984e3041e04b4016862f059600141a78d11110e1d345aa824d013620bc46883cf11261ffc3e884db0c1207ac32782f5018a0432000c035000613140ca822f02aa003c00d8001035600bc1178499023208bc096802302ca16245d7872716320ebc17580cb0a360de41bb86191825000601a800302aa00ec000851b0e4e13c201dc41302321314117812d015605942c48be903ba1c9c28d829f007500d608c8003098a06541178155041e04b4099803503560ff45828be10dae00f4117812d001e006c182832f045a000428d854b01f20634589403d9026205429a817511a221b42868512806b0654004822f001e006c01a802f800200b605d851a80470f8c0328677058e1acc1a5859d0cba158c1f2842101ae080c14c8db304c2043c36d829100c1000e0018155001e006c3b2809f026e0cb411b82c701de008c33b80f300ae01c4017802d009e059415e8c99019202a4009806f0082130c0cd894c804704cc007801b013e055409b832d046e002409680fd001e006c04f8009008e146c002889d007a013c011403d8a4e132c0638779007a01d419a8483050e045a017c4cb0a5e1de401e80750cb20cd2016c677047a02942a140238eca0b1c07786db01ca0fc40b98b1b042203ec11f8a6f011a234c43a869c8007003c00d8155005a000c09b832d046e008c017805f010e3182017c22f005a000c01185c1025a15e40aa800f026e0cb411b851b062623443a4886100162f0c07381648047003c00d8155026e0cb411b82c700e219dc117812d0a96146c01781650b12068c0f2802b049208940278135007a149408880eb0026115c011402f825a321c582834f059604dc28384e301ce022c0ee8019009e18dc6928733117e0dcc1bb88d103ca24a429b87ff0fa20bd41d380bf0f3d000e0168155001e006c0178119045e0c14479851b00062bac116837706f20cbc5828535102500be47982af0a3600bc001402d845e0554096800f00360024099862f019a04dc1968237013a1704059802d03562c1409880d317d202ba069c5c1025a15e409b8155041e146c1898aeb05960d3c59988d106ee0de40db81230ffe14d424781f305e900b6341803d0a52075c54c851d098200b2059c92902c606c204ec155001e04dc196823709c608bc107812d0a0e006c18280d3035615ac3178b05059600141a7889d013a321c2a985150fd205d446888cb0ffe1f4440d84e1024a087c2a68945017e02cc17a81f304ad034e01e85290a3a3b3c09a40cd9a322de425580cd0b4a06bc68240cd82d23462038c2230899018635986db0e0100f620384091cce24a201dc005110e2ccc563818a805f2dbc1638677021604d42928d051cce12b420584a10e021f94017803c805b04442d24023880e325a007c02d00c200ec0078023032a033405b8071035502de0b28155016e19d426587650072034c1c287271cee05fc37e40d39a0600e433a81950b9e1d940618557001606a43a8837302fd03360308023005a00ec007823d03560654038c267015d008e01d8155005a0184007802302ca01c405bc137010f03243938041825a19ec42e8a7b09a2083c0ee8019001618dc4188bf90d2e0d541ab82cd008101c6043807106b202be39381dc80e3227447980d303a208dc10c80b68047003c01d8061005a008c3b28155041e04b429380cd0e4e077400c800b0c6e01c42b985ab1c5205443f282c5074a183c089889d015d044e134863715fe2cbc45487371baa1a5c1ab824b08821114145849d0226079432b8d0105e501c629380cd017201c2057c0af0cd102e62f281c30eca149c03986270d6a20a2057c3f11b1101c63b2891900260e0c05c402382ae01c401182730099008e08e852f047a19d4265876508721d4c204814f00260afc01140898eca340c0e4842d015101c608e852f047a1d9402b82c7002e053c0e38f19004500b628d812d02aa0014435807100c200ec007802d0356061c0e18765025a001440482cb0bca02240a285330b7604240ac862709920b1c0c0814e811317940e187650a4e0484039862703a216ac6798299046d00b60e187650a3604b40aa834f05960224007823d02ae05940ca857f005a04dc01c8d03015e009c0d681af02720e7c0c1811e82af070c3b284cb0bca14bc31540718a36003c01d806102aa05740d5812d000a21ac404834f059601c40b2857f008606540a281590cee055a0acc237013233cc67581d0828b059409685c7026d01c6007803b00c205540ae81ab025a0014435818700761d94007806102aa05740d5812d000a22741a782cb028a15cc0a88677046e05640ee8019001618dc74082771576157439b83f70ea223441bc87d109be01c20acc5ab0fca38a429387650db635ac261860b002609741db851c828b149c096834f0596347427e8d77123202f41f2840d02b20bc40a288010ff61ffc0ee8019001622b44688637097e3ab20aec12d069e0b2c33a823d02ca15fc0abc0c303ba006400580550c6e15720a8ce29058a16ac3f2859d0e0e3274305840d1b11051635986db0d3a097c180411d8a5e132c3b28d3b0c46071c05487e5057e0f7a069c76500ae390c0f740618a960182057c4cb015d01de3b28d03039200e42cc859b03360ae4009406180c200ec007812d041e05540b2851b05960014435889d01a606ac03b8195099e) (q (ReplayFast.packedGroup 6 0xfc11b804b02320a3c0ca811b075e19940568c8701b9012e11785c1026e012c3a4403f841e04b4117816500da06ac26885c10af204cc317803f0006034409b88610fa201c40b0867b15c20b6416b83c50182173476786ad108e01ac4b28489089101b6096820f026601f402ec8610005001604d822f0b8201b422f812d046e146c11785c10af204cc3178077026e001405481950692135c55988d111961f44415805d163101de3a0804b825a146c2e0857902661b5402586ad0d561d34107812d0c720e4c0db8c12809704b410786d70daa04cc2e085790c5e31ac46888cb112620ac643874d15120174025853680db026c11785c10a72117c28d806d00e304b4107822f0b8215e4099862f032a135c00183af10da1f4463f80ad05ae0ffc304824d163101b604286b700da0b1c0388ecf00d61b64227869d15a201da04dc54b0136146c0e88375088603da04dc12d0266110c0ee800b013622746b688ea8123021c048818e80ff02fc04285a70191012e0f4871917f1009601280b900fe1d9402540019c8e0002065cb07000103261228000818f08ec00040c585fe0002061c275000102fe3e180008177337c00040b784fe000205ac7b7000102ce06c8000815f081400040ab8aa20002054ccf1000102961878000814722bc0004085810a000204ec363000100fe01f800081372ecc00040939c9a0002048cde70001023e6e98000811b0a84000408b987a0002043c2fd0001020e1ad800081031b6c6488702806f00dc0004039800208ec29d80391c52169c1b385a31d720bf473381fd09f61044040403980021d946c98039003a25242b48e4d1d8a0bf2039c00104ea009c13f402d800239341528ae31d5e0acc27b402b8002027c026802f0a5e055c11386af0056009c2408e4d029e082c181402b800214bc0ab8227013e0134357876519ca24640548e67096e168c1e988248047000404182c70eca149c457802d004600ac7578a85038601cc0424083800214cc0e4825907e6020c0d7838d1c9a13243f68d948107000412d83f280f7399c27a85db096e108203bccb9005501d633a8c6480e30004296808516ee120473a406b9a62176a034c4bd000101862c283530e6d016e0e48533027d011e030804700b5017e000823b040a19d402f804d00d201ac1b480d90b460f5c7338405086901a6000820500be013433a823b0eca1f943db848b07be0f8415f84350696023a010c0010eca08ec61e87e50f6e0f942d38e470a06121c040844b0cc2399c17c839f073a070c010406380c60196000876500d6071c2bd85a30486399a031c001040a017c02684430cea08ec3b287e50f6e0f7c245857107c20afc0318487094e1b72030c001047630f423a87e50f6e0f94723848701c6140a02fc0010cea15d202dc001187a1f943db83e50b3e2d341ec40578cea055c06140518002081411d809f1bce111c6e288250222057c35980c30db6195c74482470041013e00082050b1a04bc11d84471b8a379c4128207033625343db8e0108a21512004c2fb0001000e0018008809300041028c3d0f6e1f9403683e51c8e20940af803588a6091c4228034808f0004102803d187a1f941b240418002149c45788bd00da1eda01ec0a3000100ee2de83b48073000429d81d8806f14ec09e401183d2004403d8870800f000411d876501de1a7c00386db0e0500d6733831c805f1d940008527115e04840178e67070e178c48c8e6508f6169c0fe8eb8805f000411d8527115e0c742d1806d020611ec09580a8805b000410081f91c5203a2011c001058e09d429382a516ea2c5426485a7020606fc0e189191d1237cc015401b827a0002007c52708ea13f42c68765123203546c98b56801315e421240058002062458f400385b60006007801b000205540118137065a08dc1638765000603cc02b867704e21d943f28143038e399c04183a4800700040aa80230006065409681330c5e00240d5802d03ba0384133889d0a96001428d402d832a0554096814d10d6165422140098012055400781370eca0cb411b82c7032a083c096801b0126005c3bc853b0d06016c0ee851b05960d3c01680910ae611d40bf84d70b9e0dcc1e5402d801e1d9400d82c701de00da011c003032a003c00d8001005a008c0178099006a059426781ab07fa0554096803903ba0064005863715762ae444e82dd119900e60b28155007221ac02184428073083c0968005020215aa01ac765039236c429f80cf0382050400980df09863c643f2815a805f003c00d8001005a000c0ca8155025a08f401c81650ae6133c017851b069e00d40ee80190c6e067a01ac6750a9200e411e81c9018603fc083802702762994388402f800200b411e8003016e01da016c0010392008c3b28003032a0554096800f00360024099853f00a2146c002889d005a06ac04c810501c207040a0806901be3242016c765016a340c01683730b7a002c3a8402d8eca0122011c765058e003c00d825903de07247338083098619dc004853f1e3218b46d68e888003000c0078155045e06542628001026e0cb411b80230cee0b1c117812d005a001428d872700321552016c195045e04b4443811480470554007820f025a006c004813300460ff45f08b550dae00b457f800502ea146c2a9854b036a03e2016c86b113a144c58d88d90e99) (ReplayFast.packedGroup 6 0x7000607740008cbd032900060968007000600640058741045e077431b8005015e08dc00481650afe1344000800d03a2300c5ed82d3113a2b0c57f88a90e6e1a6434b826d0882111406d867a801b020c04680c5012100260028007000607740058741045e08f4020815280071c9c000c0090a36001c0028001032a173c00181dd001601543a083b1045e017c2114003800e00040ca85cf000a02bc11b800902ca134428d86b300061d94006800f03560ff400a821104321d4461481d0801f0014359867514ca01d40558093016601ba006c12d0b9e15fc26886c90daa1b5c24581ab00860ff4435886f0372215c53a83bd1b0607540a54003801e0032000c12d041e001c004816509a2146c002800103ba006400586370e8208bc02883b108fe01143e888cb0baa22ac030827a800300140578237000e00240b2851b0002014402b81d1076206ac04c820f025a08641ba84d1000604dc1958865175a202431d8ac315fe20742498460800704b43b281c900b603b4084831902f6202415f8aff086e0e92000c20f025a001435980af000e00240b2857f09a2146c11785c10006218433d84eb017a0eec05d80010022306c0e84011810e209401a8092801f04b4107822f02ca15fc33a834b0776017457040098022001c0028009001e06540ee8741045e08f421140118016003e00286b3169a001c004819509ae00343598b4d0356032c11b8069004204dc18b81d0801b04b410781950b9e135c0d5822f007e2e82004c51b000e00140248041007a07441178009026d001e2a5800f0886077431b800b0032146c006822f000e30c40e84007800e06540b284cf000a019403180c7016a06ac2b8803b183d003e221800b000a146c02385c4800f152c00380050a36110c0ee801900160034117804f0b890036107812d0c6e05942c48bd30e96234c4568699160a094c19b824d0d023812003c005001e00f41178007026d002600280af046e0cac10c837519561d2c406800b0daa1b5c3f086b3190e2d3403c81ab0ff20672003c005008e152c0968005015e08dc0e8832b0432146c1d8837519561d2c404880d00161b5436b8aff103a1f843598493190e2d341d9823903550016099809b000a1d940038011046e00240b2800d032a173c39381dd0016004c09b801703a22f6c39c8030802f020c0468087062a2cf2009c08303923afc1cf400d825a026c004816509a215fc0998005000e004400687270032006a006c12d041e05942688133046e020c198862f0996055c044852f009a1c9c0ee8019001600ac0e88bdb18062274169889111521a544a0869907760f14219803308121fac0588012801304b4099809b000a001c0088237066218bc06181370012065426b85cf001a074410c872703ba00640058bdb1806227445282d3112222a440886950d32029c137837d06d900260968133046e020c012802f03ba07445ed889d1122373c0f28008802304b404187650e4e2b8c0f78b7503ba006400581c706e60e0c00881650afe134400d801700a5006e0b58164802f178c3b28779050633942a3808e8023027403f81270a4e054a003c12d041e001404d81330c5e146c00d81650afe13440038237002206542e78be30356007400f8017076211fc02283ed111e1b5436b88790d2a12541f78d82803f04b40ca85cf02660594268857f0c5e04dc15d802311421004013801f0f9e04a453a8b6701e1009e1bb874e804704b410781950b9e04cc2bf82bb09a218bc36a86d7003e0fb45fc8129171221e444780f5079a360c34a82d4803f04b42e7857f05b20b5c078801f00ce05240f6886a802f132c3b28d73004e005a00ec20f025a04cc0b284d10afe18bc0ee801900aa002c20b82d905ae223c4658695128201840144017802e310436d4017802e1adc05b40178eca07246d8807308f209845688cb9003a01ec00480a50639004600382370136006c0b284d10a360014099862f002207441d88375043221645d6880906560c6409b80ed04e6026402d4011825a083c099823702ca13442bf85f50c5e00ac04f81ab085204dc01c8bf315c22e5416c88630d5620f40084007841e04b404d801b02ca13442bf851b000a1d94099862f058e008c0ca85cf17c600dc0d5800701de005c36486db0576077402a841705b20b5c42e88cb0b9a025c39b806106a21272011c12d02ca13442bf87650266008c1d880370b7a00e400b877919ca1214016403982ca2f1c0d54037825a083c26881330c5e0ec43e888790afe146c0228d830d921b5436b81470292005c2a981ab021a29c2011c12d058e05943b28133000e03bc76785b502d5006e28d8005013604cc31780c3026e008c0ca84d70b9e006c11b800d03a20ec41ba832b1b7d003609980c3009a06543b2862f018e022c01c81ab020a307c364800d0015006e04d8023032a173c26b8005018604cc31780a1058e1d94063801b01de00dc04581ab010202540ee4023800a030c09b851b0eca04cc317802f0a4e07441d880a306ea008c11b821910ca20343f08a7517b630140ee86c9192201640d5810504720ad437f4023805e008a002c09b045e170429c8727000900fe4368002800b04b4099809b045e15e42e085390d1218bc28d800502ca117c60d806d0356)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446443 : (runProg 6 (evenMask 217) (s2446443,get4 s2446443 0) p2446443).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h51 h52 h58 h59 h61 h63 h64 h92 h96 h115 h120 h122 h125 h188 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446443 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3568,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z882,Z4103,Z882,Z882⟩,(R u51 Z1763 51),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 Z308 71),Z3756,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1097 70),(R u70 Z1949 70),(R u120 Z2691 120)⟩,⟨⟨Z500,Z3919,Z500,Z500⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2167 u105 105) u122 122),(R u120 Z2908 120)⟩,⟨⟨(R u70 Z676 70),Z4001,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1561 96),Z2336,Z3339⟩⟩,⟨⟨⟨Z35,Z3595,Z35,Z35⟩,⟨Z925,Z4125,Z925,Z925⟩,(R (R Z1823 u44 44) u52 52),Z2479⟩,⟨⟨Z368,Z3789,Z368,Z368⟩,(R u71 Z1139 71),(R u71 Z1991 71),Z2758⟩,⟨⟨Z533,Z3942,Z533,Z533⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R (R Z2220 u105 105) u123 123),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u71 Z720 71),Z4024,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1637 96),Z2360,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3660,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z999 u92 92),(R Z4159 u60 60),(R Z999 u92 92),(R Z999 u92 92)⟩,Z1860,Z2541⟩,⟨⟨Z425,Z3841,Z425,Z425⟩,(R u96 Z1200 96),(R u120 Z2043 120),(R u120 Z2792 120)⟩,⟨⟨(R Z579 u92 92),Z3960,(R Z579 u92 92),(R Z579 u92 92)⟩,(R Z1452 u61 61),Z2263,Z3200⟩,⟨⟨Z772,Z4046,Z772,Z772⟩,Z1698,(R u63 Z2385 63),Z3443⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3710,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1051 u69 69),(R u6 Z1909 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z463,Z3900,Z463,Z463⟩,Z1272,Z2086,(R u120 Z2887 120)⟩,⟨⟨(R u6 Z635 6),Z3982,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 Z1511 96),Z2294,(R u120 (R u96 Z3308 96) 120)⟩,⟨⟨(R u65 Z830 65),Z4068,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1731,Z2412,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3574,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,Z4108,Z892,Z892⟩,Z1777,Z2462⟩,⟨⟨(R u71 Z312 71),Z3760,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1103 70),Z1958,Z2700⟩,⟨⟨Z507,Z3923,Z507,Z507⟩,Z1328,Z2181,(R u57 Z2926 57)⟩,⟨⟨Z686,(R Z4009 u60 60),Z686,Z686⟩,(R u96 Z1566 96),Z2341,Z3353⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3613,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z947 u115 115),Z4132,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1837,Z2485⟩,⟨⟨(R u1 Z377 1),Z3803,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1148 71),(R u71 Z2000 71),Z2762⟩,⟨⟨(R Z551 u44 44),Z3946,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1378,Z2251,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u71 Z727 71),Z4030,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u1 Z1647 1),Z2367,Z3417⟩⟩,⟨⟨⟨Z164,Z3666,Z164,Z164⟩,(R Z1003 u92 92),(R Z1875 u5 5),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z437,Z3868,Z437,Z437⟩,(R u57 Z1220 57),(R u120 Z2051 120),Z2806⟩,⟨⟨Z596,Z3964,Z596,Z596⟩,Z1481,Z2267,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u96 Z784 96),Z4052,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1705,(R u63 Z2390 63),Z3469⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3716,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1057,(R u6 Z1918 6),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z471,Z3905,Z471,Z471⟩,Z1280,Z2126,(R u120 Z2892 120)⟩,⟨⟨(R u6 Z644 6),Z3986,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1519 96),(R Z2301 u61 61),Z3318⟩,⟨⟨Z849,(R Z4074 u60 60),Z849,Z849⟩,Z1742,Z2421,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z4114,Z898,Z898⟩,(R Z1798 u115 115),Z2468⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3776,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1116 7),(R u7 Z1968 7),Z2710⟩,⟨⟨Z519,Z3929,Z519,Z519⟩,(R Z1344 u59 59),(R (R Z2194 u44 44) u59 59),Z3095⟩,⟨⟨(R u7 Z697 7),Z4015,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1616 96),Z2346,Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3641,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z965,Z4138,Z965,Z965⟩,Z1846,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z385 1),Z3817,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1155 71),Z2005,(R Z2777 u56 56)⟩,⟨⟨Z555,Z3950,Z555,Z555⟩,Z1428,Z2255,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z735,Z4036,Z735,Z735⟩,(R u1 Z1659 1),Z2372,Z3427⟩⟩,⟨⟨⟨Z190,Z3690,Z190,Z190⟩,Z1019,Z1883,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z446,Z3876,Z446,Z446⟩,(R u57 Z1229 57),(R u57 Z2070 57),(R u63 Z2820 63)⟩,⟨⟨Z607,Z3970,Z607,Z607⟩,Z1490,Z2273,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩,⟨⟨(R u1 Z802 1),Z4056,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1716,Z2395,Z3481⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3722,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1069 6),(R u6 Z1924 6),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z478,Z3909,Z478,Z478⟩,(R Z1292 u58 58),(R Z2142 u58 58),(R u120 Z2899 120)⟩,⟨⟨(R u6 Z651 6),Z3993,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1532,(R Z2324 u105 105),Z3323⟩,⟨⟨Z860,Z4080,Z860,Z860⟩,Z1746,(R Z2433 u127 127),Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3585,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u51 Z907 51),(R Z4120 u60 60),(R u51 Z907 51),(R u51 Z907 51)⟩,Z1812,Z2473⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3783,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1126 7),(R u7 Z1976 7),(R Z2722 u61 61)⟩,⟨⟨Z527,Z3935,Z527,Z527⟩,(R Z1348 u59 59),Z2205,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u7 Z704 7),Z4020,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1629 96),Z2356,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3653,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z976 u52 52),Z4145,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1850,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u65 Z405 65),Z3835,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u96 Z1191 96),(R Z2034 u56 56),(R u120 Z2783 120)⟩,⟨⟨(R Z574 u92 92),Z3956,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1440,Z2259,(R u125 Z3187 125)⟩,⟨⟨(R Z760 u32 32),Z4040,(R Z760 u32 32),(R Z760 u32 32)⟩,(R (R Z1687 u105 105) u113 113),Z2380,Z3436⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3703,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1028 u5 5),Z1890,Z2586⟩,⟨⟨Z453,Z3881,Z453,Z453⟩,(R u57 Z1235 57),(R u57 Z2078 57),(R u120 Z2835 120)⟩,⟨⟨Z613,Z3976,Z613,Z613⟩,(R Z1502 u32 32),Z2281,(R u120 Z3304 120)⟩,⟨⟨(R u1 Z811 1),Z4063,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1724,(R u63 Z2401 63),Z3501⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3737,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1079,(R u70 Z1940 70),Z2687⟩,⟨⟨Z490,Z3915,Z490,Z490⟩,Z1312,Z2158,(R u120 Z2903 120)⟩,⟨⟨(R u70 Z667 70),Z3997,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u63 Z1550 63),Z2332,Z3331⟩,⟨⟨Z873,Z4085,Z873,Z873⟩,Z1751,Z2439,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3569,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z884,Z4104,Z884,Z884⟩,Z1768,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z309 71),Z3757,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1099 70),(R u70 Z1950 70),(R u120 Z2692 120)⟩,⟨⟨Z503,Z3920,Z503,Z503⟩,(R (R Z1321 u92 92) u122 122),(R (R Z2168 u105 105) u122 122),(R u120 Z2909 120)⟩,⟨⟨(R u70 Z677 70),Z4002,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1562 96),Z2337,Z3341⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3596,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z926,Z4127,Z926,Z926⟩,(R (R Z1824 u44 44) u52 52),Z2482⟩,⟨⟨(R u1 Z370 1),Z3791,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1142 71),(R u71 Z1993 71),Z2759⟩,⟨⟨Z539,Z3943,Z539,Z539⟩,(R (R Z1373 u92 92) u123 123),(R Z2221 u123 123),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u71 Z721 71),Z4025,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 (R Z1638 u92 92) 96),Z2361,Z3412⟩⟩,⟨⟨⟨Z161,Z3661,Z161,Z161⟩,⟨Z1000,Z4160,Z1000,Z1000⟩,Z1866,Z2547⟩,⟨⟨Z431,Z3854,Z431,Z431⟩,(R u120 Z1202 120),(R u120 Z2045 120),(R u120 Z2793 120)⟩,⟨⟨Z580,Z3961,Z580,Z580⟩,(R Z1453 u61 61),Z2264,Z3204⟩,⟨⟨(R u96 Z775 96),Z4048,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1699,Z2387,Z3445⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3712,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1053 u69 69),(R u6 Z1912 6),(R Z2593 u122 122)⟩,⟨⟨Z466,Z3901,Z466,Z466⟩,Z1274,Z2117,(R u120 Z2888 120)⟩,⟨⟨(R u6 Z638 6),Z3983,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1512,(R Z2297 u61 61),(R u96 Z3309 96)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4069,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1733,Z2413,Z3514⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3575,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,(R Z4110 u60 60),Z894,Z894⟩,Z1783,Z2463⟩,⟨⟨(R u71 Z313 71),Z3762,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1105,(R u7 Z1962 7),Z2704⟩,⟨⟨Z510,Z3924,Z510,Z510⟩,Z1330,Z2183,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z691 7),(R Z4010 u60 60),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1571,Z2342,Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3620,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z950 u115 115),Z4133,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1839,Z2486⟩,⟨⟨(R u1 Z379 1),Z3805,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1150 71),(R u71 Z2002 71),Z2770⟩,⟨⟨(R Z552 u44 44),Z3947,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1383,Z2252,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u71 Z729 71),Z4032,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u1 Z1650 1),Z2368,Z3422⟩⟩,⟨⟨⟨Z187,Z3670,Z187,Z187⟩,Z1004,Z1879,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z440,Z3873,Z440,Z440⟩,(R u57 Z1223 57),(R u120 Z2054 120),(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨Z599,Z3965,Z599,Z599⟩,Z1486,Z2268,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z787,Z4053,Z787,Z787⟩,Z1707,(R u63 Z2392 63),Z3470⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3718,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1063 6),(R u6 Z1920 6),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z472,Z3906,Z472,Z472⟩,Z1281,(R (R Z2138 u44 44) u58 58),(R u120 Z2896 120)⟩,⟨⟨(R u6 Z647 6),Z3987,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1520 96),(R Z2302 u61 61),Z3319⟩,⟨⟨Z854,Z4075,Z854,Z854⟩,Z1743,(R Z2429 u127 127),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z900,Z4115,Z900,Z900⟩,Z1799,Z2470⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3778,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1120 7),(R u7 Z1971 7),Z2712⟩,⟨⟨Z521,Z3930,Z521,Z521⟩,(R Z1345 u59 59),(R (R Z2195 u44 44) u59 59),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 Z700 7),Z4016,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1617 96),Z2348,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3644,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z973 u52 52),Z4140,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1847,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z386 1),Z3823,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1156 71),Z2011,(R u120 Z2780 120)⟩,⟨⟨Z557,Z3951,Z557,Z557⟩,Z1430,Z2256,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z739,Z4037,Z739,Z739⟩,(R u65 Z1670 65),Z2374,Z3432⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3691,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1022,Z1884,Z2579⟩,⟨⟨Z448,Z3877,Z448,Z448⟩,(R u57 Z1231 57),(R u57 Z2072 57),(R u63 Z2821 63)⟩,⟨⟨Z609,(R Z3973 u60 60),Z609,Z609⟩,Z1491,Z2274,(R u120 Z3301 120)⟩,⟨⟨(R u1 Z804 1),Z4058,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1720,(R u63 Z2396 63),Z3483⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3724,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1073 6),(R u6 Z1925 6),(R u120 Z2684 120)⟩,⟨⟨Z480,Z3910,Z480,Z480⟩,(R Z1293 u58 58),(R (R Z2143 u44 44) u58 58),(R u120 Z2900 120)⟩,⟨⟨Z656,Z3994,Z656,Z656⟩,Z1534,Z2329,Z3325⟩,⟨⟨Z863,Z4081,Z863,Z863⟩,Z1747,(R Z2434 u127 127),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u51 Z913 51),Z4121,(R u51 Z913 51),(R u51 Z913 51)⟩,(R (R Z1820 u44 44) u52 52),Z2474⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3784,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1127 7),(R u7 Z1977 7),(R Z2726 u61 61)⟩,⟨⟨Z528,Z3936,Z528,Z528⟩,Z1365,Z2214,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R u7 Z706 7),Z4021,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 (R Z1634 u92 92) 96),Z2357,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3654,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z977 u52 52),Z4148,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1851,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3837,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u96 Z1194 96),(R Z2035 u56 56),Z2786⟩,⟨⟨(R Z576 u92 92),Z3957,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1442,Z2260,(R u125 Z3192 125)⟩,⟨⟨(R Z763 u32 32),Z4041,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1693,Z2381,Z3437⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3706,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1032,(R Z1900 u69 69),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z457,Z3895,Z457,Z457⟩,Z1269,(R u57 Z2080 57),(R u120 Z2836 120)⟩,⟨⟨(R Z627 u69 69),Z3979,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1508 96),Z2283,(R u120 (R u96 Z3305 96) 120)⟩,⟨⟨Z814,Z4065,Z814,Z814⟩,Z1725,Z2404,Z3508⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3739,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1089 70),(R u70 Z1944 70),Z2688⟩,⟨⟨Z493,Z3916,Z493,Z493⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2161,(R u120 Z2904 120)⟩,⟨⟨(R u70 Z670 70),Z3998,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u63 Z1552 63),Z2333,Z3333⟩,⟨⟨Z875,(R Z4087 u60 60),Z875,Z875⟩,(R u51 Z1752 51),Z2444,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3570,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z4105,Z886,Z886⟩,Z1773,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z310 71),Z3758,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1100 70),(R u70 Z1951 70),Z2693⟩,⟨⟨Z504,Z3921,Z504,Z504⟩,Z1322,(R Z2169 u122 122),(R u120 Z2910 120)⟩,⟨⟨(R u70 Z679 70),Z4005,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1563 96),Z2339,Z3351⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3602,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z929,(R Z4129 u60 60),Z929,Z929⟩,(R (R Z1825 u44 44) u52 52),Z2483⟩,⟨⟨(R u1 Z373 1),Z3792,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1144 71),(R u71 Z1994 71),Z2760⟩,⟨⟨(R Z549 u44 44),Z3944,(R Z549 u44 44),(R Z549 u44 44)⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u71 Z723 71),Z4027,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 (R Z1639 u92 92) 96),Z2362,Z3413⟩⟩,⟨⟨⟨Z162,Z3663,Z162,Z162⟩,⟨(R Z1001 u92 92),(R Z4165 u60 60),(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1869,Z2548⟩,⟨⟨Z433,Z3861,Z433,Z433⟩,(R u120 (R u96 Z1204 96) 120),Z2048,(R u120 Z2794 120)⟩,⟨⟨Z583,Z3962,Z583,Z583⟩,(R u125 Z1458 125),Z2265,(R Z3210 u122 122)⟩,⟨⟨(R u96 Z777 96),Z4049,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1701,(R u63 Z2388 63),Z3446⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3713,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1054 u69 69),(R u6 Z1914 6),(R u51 Z2606 51)⟩,⟨⟨Z468,Z3903,Z468,Z468⟩,Z1275,Z2122,(R u120 Z2890 120)⟩,⟨⟨(R u6 Z641 6),Z3984,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1513,(R Z2299 u61 61),(R u120 (R u96 Z3310 96) 120)⟩,⟨⟨Z845,Z4070,Z845,Z845⟩,Z1736,Z2415,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z896,Z4111,Z896,Z896⟩,(R Z1795 u115 115),Z2464⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3763,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1110,(R u7 Z1965 7),Z2706⟩,⟨⟨Z512,Z3925,Z512,Z512⟩,Z1334,(R (R Z2191 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z694 7),Z4011,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1586 u127 127),Z2343,Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3632,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,Z4135,Z951,Z951⟩,Z1841,Z2487⟩,⟨⟨(R u1 Z382 1),Z3806,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1152 71),(R u71 Z2003 71),Z2771⟩,⟨⟨(R Z553 u44 44),Z3948,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1389,Z2253,Z3158⟩,⟨⟨(R u71 Z730 71),Z4033,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u1 Z1653 1),Z2369,Z3424⟩⟩,⟨⟨⟨Z188,Z3680,Z188,Z188⟩,Z1009,Z1880,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z442,Z3874,Z442,Z442⟩,(R u57 Z1225 57),Z2059,(R u51 Z2818 51)⟩,⟨⟨(R Z601 u5 5),Z3966,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1487,Z2269,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z792,Z4054,Z792,Z792⟩,Z1710,Z2393,Z3472⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3719,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1065 6),(R u6 Z1921 6),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z474,Z3907,Z474,Z474⟩,Z1283,(R (R Z2140 u44 44) u58 58),(R u120 Z2897 120)⟩,⟨⟨(R u6 Z648 6),Z3991,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 Z1522 96),(R u125 Z2305 125),Z3320⟩,⟨⟨Z856,Z4078,Z856,Z856⟩,Z1744,(R Z2431 u127 127),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3582,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u51 Z902 51),Z4116,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1800,Z2471⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3780,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1122 7),(R u7 Z1973 7),Z2713⟩,⟨⟨Z522,(R Z3933 u60 60),Z522,Z522⟩,(R Z1346 u59 59),(R Z2196 u59 59),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u7 Z701 7),Z4017,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1621 96),Z2351,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3645,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z974 u52 52),Z4142,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1848,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z396 65),Z3830,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1163,Z2016,(R u120 Z2781 120)⟩,⟨⟨Z560,Z3952,Z560,Z560⟩,Z1431,Z2257,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z746,Z4038,Z746,Z746⟩,(R u65 Z1673 65),Z2377,Z3433⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3696,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1025 u5 5),Z1886,Z2580⟩,⟨⟨Z450,Z3878,Z450,Z450⟩,(R u57 Z1232 57),(R u57 Z2074 57),(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨Z610,(R Z3974 u60 60),Z610,Z610⟩,Z1499,Z2275,Z3302⟩,⟨⟨(R u1 Z806 1),(R Z4060 u60 60),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1721,(R u63 Z2398 63),Z3491⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3733,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1076 6),(R u70 Z1935 70),(R u120 Z2685 120)⟩,⟨⟨Z481,Z3911,Z481,Z481⟩,(R Z1294 u58 58),Z2154,(R u120 Z2901 120)⟩,⟨⟨(R u70 Z661 70),Z3995,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u63 Z1547 63),Z2330,Z3327⟩,⟨⟨Z868,Z4082,Z868,Z868⟩,Z1748,Z2435,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3591,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u51 Z916 51),Z4123,(R u51 Z916 51),(R u51 Z916 51)⟩,(R Z1821 u44 44),Z2476⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3786,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1129 7),Z1979,(R Z2749 u113 113)⟩,⟨⟨Z530,Z3939,Z530,Z530⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),(R (R Z2217 u105 105) u123 123),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u71 Z714 71),Z4022,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 (R Z1635 u92 92) 96),Z2358,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3656,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z978,(R Z4150 u60 60),Z978,Z978⟩,Z1852,(R u57 Z2505 57)⟩,⟨⟨Z421,Z3839,Z421,Z421⟩,(R u120 Z1196 120),Z2038,(R u120 Z2790 120)⟩,⟨⟨(R Z577 u92 92),Z3958,(R Z577 u92 92),(R Z577 u92 92)⟩,(R Z1450 u61 61),Z2261,(R u125 Z3193 125)⟩,⟨⟨(R u96 Z768 96),Z4043,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1695,Z2382,Z3439⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3707,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1034,(R Z1901 u69 69),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z459,Z3896,Z459,Z459⟩,Z1270,(R u57 Z2081 57),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R Z628 u69 69),Z3980,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1509 96),Z2287,(R u96 Z3306 96)⟩,⟨⟨(R u65 Z821 65),Z4066,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1727,Z2409,Z3509⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3746,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1093 70),(R u70 Z1946 70),Z2689⟩,⟨⟨Z495,Z3917,Z495,Z495⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R Z2164 u105 105) u122 122),(R u120 Z2906 120)⟩,⟨⟨(R u70 Z673 70),Z3999,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u63 Z1553 63),Z2334,Z3335⟩,⟨⟨Z876,Z4088,Z876,Z876⟩,(R u51 Z1754 51),Z2450,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3572,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z4106,Z889,Z889⟩,Z1774,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z311 71),Z3759,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1102 70),Z1952,(R Z2697 u115 115)⟩,⟨⟨Z506,Z3922,Z506,Z506⟩,Z1327,Z2170,(R u120 Z2911 120)⟩,⟨⟨Z682,Z4006,Z682,Z682⟩,(R u96 Z1565 96),Z2340,Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3610,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,Z4130,Z935,Z935⟩,Z1828,Z2484⟩,⟨⟨(R u1 Z376 1),Z3801,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1146 71),(R u71 Z1997 71),Z2761⟩,⟨⟨(R Z550 u44 44),Z3945,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1377,Z2250,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u71 Z726 71),(R Z4029 u60 60),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1640,Z2366,Z3415⟩⟩,⟨⟨⟨Z163,Z3665,Z163,Z163⟩,(R Z1002 u92 92),(R Z1874 u5 5),Z2560⟩,⟨⟨Z434,Z3866,Z434,Z434⟩,(R u120 (R u96 Z1207 96) 120),(R u120 Z2049 120),Z2804⟩,⟨⟨Z590,Z3963,Z590,Z590⟩,(R Z1475 u89 89),Z2266,(R u63 Z3231 63)⟩,⟨⟨(R u96 Z781 96),Z4051,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1704,Z2389,Z3458⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3715,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1056 u69 69),(R u6 Z1915 6),(R u51 Z2607 51)⟩,⟨⟨Z469,Z3904,Z469,Z469⟩,Z1277,Z2124,(R u120 Z2891 120)⟩,⟨⟨(R u6 Z642 6),Z3985,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1518 96),(R Z2300 u61 61),Z3317⟩,⟨⟨Z847,Z4072,Z847,Z847⟩,Z1741,Z2419,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z4113,Z897,Z897⟩,(R Z1796 u115 115),Z2465⟩,⟨⟨Z315,Z3775,Z315,Z315⟩,(R u7 Z1113 7),(R u7 Z1967 7),Z2707⟩,⟨⟨Z516,Z3926,Z516,Z516⟩,Z1336,(R (R Z2193 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z695 7),Z4012,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1615 96),Z2345,Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3633,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z959,(R Z4137 u60 60),Z959,Z959⟩,Z1844,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u1 Z383 1),Z3816,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1153 71),(R u71 Z2004 71),(R Z2776 u56 56)⟩,⟨⟨Z554,Z3949,Z554,Z554⟩,(R (R Z1400 u32 32) u60 60),Z2254,Z3178⟩,⟨⟨(R u71 Z732 71),Z4034,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u1 Z1656 1),Z2371,Z3425⟩⟩,⟨⟨⟨Z189,Z3689,Z189,Z189⟩,Z1013,Z1881,(R Z2566 u58 58)⟩,⟨⟨Z443,Z3875,Z443,Z443⟩,(R u57 Z1226 57),(R u57 Z2067 57),(R u51 Z2819 51)⟩,⟨⟨(R Z602 u5 5),Z3969,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1488,Z2271,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨⟨(R u1 Z798 1),Z4055,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1715,(R u63 Z2394 63),Z3479⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3721,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1067 6),(R u6 Z1923 6),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z477,Z3908,Z477,Z477⟩,(R Z1291 u58 58),(R (R Z2141 u44 44) u58 58),(R u120 Z2898 120)⟩,⟨⟨(R u6 Z650 6),Z3992,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1523 96),(R u125 Z2318 125),Z3321⟩,⟨⟨Z858,Z4079,Z858,Z858⟩,Z1745,(R Z2432 u127 127),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3583,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u51 Z905 51),Z4118,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1806,Z2472⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3782,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1124 7),(R u7 Z1974 7),(R Z2721 u61 61)⟩,⟨⟨Z526,(R Z3934 u60 60),Z526,Z526⟩,(R Z1347 u59 59),Z2203,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u7 Z703 7),Z4018,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1627 96),Z2354,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3652,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z975 u52 52),(R Z4144 u60 60),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1849,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u65 Z399 65),Z3833,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1187 u32 32) u56 56),Z2022,(R u120 Z2782 120)⟩,⟨⟨Z566,Z3955,Z566,Z566⟩,Z1439,Z2258,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z752,Z4039,Z752,Z752⟩,(R u65 Z1679 65),Z2379,Z3434⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3701,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1027 u5 5),Z1889,Z2583⟩,⟨⟨Z451,Z3879,Z451,Z451⟩,(R u57 Z1234 57),(R u57 Z2076 57),(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨Z612,Z3975,Z612,Z612⟩,Z1500,Z2276,(R u96 Z3303 96)⟩,⟨⟨(R u1 Z809 1),Z4061,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1722,(R u63 Z2399 63),Z3495⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3735,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1077 6),(R u70 Z1938 70),(R u120 Z2686 120)⟩,⟨⟨Z484,Z3912,Z484,Z484⟩,(R Z1295 u58 58),Z2156,(R u120 Z2902 120)⟩,⟨⟨(R u70 Z664 70),Z3996,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u63 Z1549 63),Z2331,Z3328⟩,⟨⟨Z872,Z4083,Z872,Z872⟩,(R u51 Z1749 51),Z2437,Z3547⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3593,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z919,Z4124,Z919,Z919⟩,(R Z1822 u52 52),Z2477⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3787,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1130 7),(R u71 Z1988 71),Z2753⟩,⟨⟨Z532,Z3940,Z532,Z532⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),(R (R Z2219 u105 105) u123 123),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u71 Z717 71),Z4023,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 (R Z1636 u92 92) 96),Z2359,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3658,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z998 u92 92),Z4151,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1858,(R u57 Z2506 57)⟩,⟨⟨Z424,Z3840,Z424,Z424⟩,(R u120 (R u96 Z1198 96) 120),(R u120 Z2040 120),(R u120 Z2791 120)⟩,⟨⟨(R Z578 u92 92),Z3959,(R Z578 u92 92),(R Z578 u92 92)⟩,(R Z1451 u61 61),Z2262,(R u125 Z3194 125)⟩,⟨⟨(R u96 Z771 96),(R Z4045 u60 60),(R u96 Z771 96),(R u96 Z771 96)⟩,Z1696,Z2383,Z3441⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3708,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1043,Z1905,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z460,Z3897,Z460,Z460⟩,Z1271,(R u57 Z2083 57),(R u120 Z2886 120)⟩,⟨⟨Z633,Z3981,Z633,Z633⟩,(R u96 Z1510 96),Z2289,(R u120 Z3307 120)⟩,⟨⟨(R u65 Z824 65),Z4067,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1730,Z2410,Z3510⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3749,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1095 70),(R u70 Z1947 70),(R u120 Z2690 120)⟩,⟨⟨Z496,Z3918,Z496,Z496⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R Z2166 u105 105) u122 122),(R u120 Z2907 120)⟩,⟨⟨(R u70 Z674 70),Z4000,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1555 u32 32),Z2335,Z3337⟩,⟨⟨Z880,Z4102,Z880,Z880⟩,(R u51 Z1760 51),(R (R Z2456 u44 44) u64 64),Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446443 ok2446443)
