import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2466228 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141304224751857) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 10201653272) (lf 6644097059) (lf 6644097059)) (lf 68723570810909) (lf 1540278906820018198)) (node (node (lf 385041) (lf 3211553) (lf 385041) (lf 385041)) (node (lf 101716705222821) (lf 15704719384) (lf 101716705222821) (lf 101716705222821)) (lf 5033746499) (lf 1859683)) (node (node (lf 99516339658901) (lf 3490121) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 131955757547606) (lf 12819226795) (lf 12819226795)) (lf 12101424440460528091144) (lf 1071986469458690250)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571364) (lf 14966972619) (lf 132507192074417))) (node (node (node (lf 1597603) (lf 3260675) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 14630838362) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472877) (lf 12765570287955625001034)) (node (node (lf 927837191354318982) (lf 3260715) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1342097980676988962) (lf 102266661453876) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 46734412128323) (lf 59930162274341)) (node (node (lf 5838725143) (lf 3539285) (lf 5838725143) (lf 5838725143)) (node (lf 91882494649641645491191824) (lf 138554572243056) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1044949476249731208) (lf 132507057873125)) (node (node (lf 6241624093) (lf 3539325) (lf 6241624093) (lf 6241624093)) (lf 136901614280857) (lf 16174948559) (lf 811091))) (node (node (node (lf 1122439) (lf 3244301) (lf 1122439) (lf 1122439)) (node (lf 125905692598437) (lf 12080783412) (lf 125905692598437) (lf 125905692598437)) (lf 1581121) (lf 68725718605901)) (node (node (lf 3422740499) (lf 3506487) (lf 3422740499) (lf 3422740499)) (node (lf 3020251173) (lf 125356808634426) (lf 3020251173) (lf 3020251173)) (lf 117111747322053) (lf 1062977070777794724)) (node (node (lf 1261021641035644936) (lf 3318163) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 434227) (lf 1679437) (lf 9298240007368016167116)) (node (node (lf 10805829787) (lf 10200743941) (lf 10805829787) (lf 10805829787)) (lf 1414163272302936090) (lf 102157552558725185994768402) (lf 3080313))) (node (node (node (lf 237573) (lf 3162391) (lf 237573) (lf 237573)) (node (lf 385063) (lf 1917073) (lf 385063) (lf 385063)) (lf 106115557105825) (lf 14967070879)) (node (node (lf 29138736029715) (lf 3359043) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 119860189937736) (lf 12684992677) (lf 12684992677)) (lf 5839118407) (lf 136905372803241)) (node (node (lf 828750302635262088) (lf 3195245) (lf 828750302635262088) (lf 828750302635262088)) (lf 33538661834789) (lf 1062963875027697860) (lf 131957436268750)) (node (node (lf 10805829789) (lf 14630469637) (lf 10805829789) (lf 10805829789)) (lf 855786745484361882) (lf 1531274456545771540) (lf 208915598770236)))) (node (node (node (node (lf 286739) (lf 141304224686273) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 12080701492) (lf 11208532131) (lf 11208532131)) (lf 106115557187765) (lf 1108007568553951430)) (node (node (lf 647199) (lf 3178789) (lf 647199) (lf 647199)) (node (lf 128104447385737) (lf 98967321215016) (lf 128104447385737) (lf 128104447385737)) (lf 13356277955) (lf 811075)) (node (node (lf 6641530511650192507012) (lf 3244363) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040583343) (lf 15705260122) (lf 16040583343) (lf 16040583343)) (lf 114912455614661) (lf 1071985919098699946)) (node (node (lf 837756402579759250) (lf 3449251) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163456660) (lf 16040845519) (lf 132507057856689))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 55528894308389) (lf 1917063) (lf 55528894308389) (lf 55528894308389)) (lf 7084401006900703232156) (lf 122610245066955)) (node (node (lf 401425) (lf 3244337) (lf 401425) (lf 401425)) (node (lf 129204361732267) (lf 117659824472116) (lf 129204361732267) (lf 129204361732267)) (lf 55530505183301) (lf 13134568224772871192612)) (node (node (lf 118208171532435) (lf 3473751) (lf 118208171532435) (lf 118208171532435)) (lf 132503030849705) (lf 120410416455883) (lf 139104127639781)) (node (node (lf 10805813397) (lf 3441023) (lf 10805813397) (lf 10805813397)) (lf 136901614182553) (lf 16174948553) (lf 2023651))) (node (node (node (lf 1122313) (lf 3162383) (lf 1122313) (lf 1122313)) (node (lf 8412490009117514285188) (lf 12886089792) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441187618913386528) (lf 12839352759550854397980)) (node (node (lf 82814444134824463330082835) (lf 3440955) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094042157) (lf 138550948364346) (lf 4094042157) (lf 4094042157)) (lf 7822338331541218279556) (lf 196819964149830)) (node (node (lf 84122774184073) (lf 3391845) (lf 84122774184073) (lf 84122774184073)) (lf 483379) (lf 5436448837) (lf 9298226494919463764140)) (node (node (lf 10671579287) (lf 12080021509) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 14295916691) (lf 141303956299961))) (node (node (node (lf 630813) (lf 3375385) (lf 630813) (lf 630813)) (node (lf 95668720124038) (lf 16644186232) (lf 95668720124038) (lf 95668720124038)) (lf 141300197695665) (lf 122610245099679)) (node (node (lf 46731190542357) (lf 3178821) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 136352864600136) (lf 1433647) (lf 1433647)) (lf 118211393167559) (lf 1117024664621449384)) (node (node (lf 50031738724379) (lf 3285391) (lf 50031738724379) (lf 50031738724379)) (lf 1387141674136125476) (lf 6376005711) (lf 1974385)) (node (node (lf 106113677893785) (lf 1916933) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311931) (lf 117112149942421) (lf 17181941996)))) (node (node (node (node (lf 1204357) (lf 17249018049) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 12886007872) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 1108007568553853078)) (node (node (lf 1433745) (lf 3375401) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 116559507521576) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624729795) (lf 15369789603)) (node (node (lf 7822230220957885309060) (lf 3244369) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62125695688745) (lf 15705342052) (lf 62125695688745) (lf 62125695688745)) (lf 128107132035269) (lf 62129722662957)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (lf 170427658059798) (lf 62127843418185) (lf 141303419314353))) (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (node (lf 88255274414894044026257412) (lf 16644104312) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9298010295745849426076) (lf 122060489244874)) (node (node (lf 1450129) (lf 3424565) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 131953475846196) (lf 102816082649251) (lf 102816082649251)) (lf 97926681079912863791333380) (lf 130307766132933)) (node (node (lf 963857191810515078) (lf 3391835) (lf 963857191810515078) (lf 963857191810515078)) (lf 132504104607917) (lf 129207314784459) (lf 139104127639725)) (node (node (lf 1302559) (lf 57349) (lf 1302559) (lf 1302559)) (lf 1116994424494424216) (lf 6107603027) (lf 1859763))) (node (node (node (lf 79791760605864921497911300) (lf 3293455) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 14228267092) (lf 1368103) (lf 1368103)) (lf 106115691421857) (lf 52232909938719)) (node (node (lf 14161191059) (lf 3277117) (lf 14161191059) (lf 14161191059)) (node (lf 7315365933) (lf 119859653066816) (lf 7315365933) (lf 7315365933)) (lf 8412670172896167501956) (lf 1612349146315407398)) (node (node (lf 101715631349909) (lf 3539301) (lf 101715631349909) (lf 101715631349909)) (lf 3959840787) (lf 7315497029) (lf 7584211023)) (node (node (lf 14966579351) (lf 12885426181) (lf 14966579351) (lf 14966579351)) (lf 105015911276715) (lf 14698569923) (lf 1153058410315186360))) (node (node (node (lf 1286277) (lf 3490073) (lf 1286277) (lf 1286277)) (node (lf 26940786647049) (lf 98966247473176) (lf 26940786647049) (lf 26940786647049)) (lf 9445602264933595545760) (lf 17248805025)) (node (node (lf 83418980732527781374738436) (lf 3162439) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 125358553464916) (lf 3154468903) (lf 3154468903)) (lf 963883583378350214) (lf 131407546245347)) (node (node (lf 10404224882845128286226) (lf 3457393) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1387141674136010772) (lf 6375989319) (lf 1657386792662171696)) (node (node (lf 7084274890716363292816) (lf 16643981317) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570860077) (lf 117112082825364) (lf 16980476092)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 14228185172) (lf 15235113123) (lf 15235113123)) (lf 139100906021021) (lf 52233044189211)) (node (node (lf 1695879) (lf 3522857) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 15704850472) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8338874188302428700867) (lf 1876069)) (node (node (lf 2080579607) (lf 3391829) (lf 2080579607) (lf 2080579607)) (node (lf 62126769446957) (lf 16108044400) (lf 62126769446957) (lf 62126769446957)) (lf 936859236700815496) (lf 68726792429613)) (node (node (lf 4093911069) (lf 3416479) (lf 4093911069) (lf 4093911069)) (lf 106115288703129) (lf 14027448525) (lf 8892402629997261095088))) (node (node (node (lf 73735) (lf 3211529) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 10201735192) (lf 99517413499043) (lf 99517413499043)) (lf 105565935583406) (lf 999919527894007962)) (node (node (lf 1812111379) (lf 3359031) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 109963645616186) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907571876035) (lf 1062977070778040516)) (node (node (lf 18143619768329) (lf 3277149) (lf 18143619768329) (lf 18143619768329)) (lf 8855301943827497320592) (lf 129207314768067) (lf 139104396091597)) (node (node (lf 2080595991) (lf 139269) (lf 2080595991) (lf 2080595991)) (lf 33539064422427) (lf 5839151171) (lf 16645021910))) (node (node (node (lf 7379454313395251101828) (lf 3178773) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154452519) (lf 14630920282) (lf 3154452519) (lf 3154452519)) (lf 141300197744825) (lf 6376054815)) (node (node (lf 12013756563) (lf 3440961) (lf 12013756563) (lf 12013756563)) (node (lf 15906218155) (lf 136352327729216) (lf 15906218155) (lf 15906218155)) (lf 47834058006599) (lf 136904835899593)) (node (node (lf 720660063086346376) (lf 3457383) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550824099) (lf 15906480331) (lf 909391)) (node (node (lf 35736342749209) (lf 14227767301) (lf 35736342749209) (lf 35736342749209)) (lf 855787295844221098) (lf 51132995624981) (lf 140754200363192))) (node (node (node (lf 1679517) (lf 3244315) (lf 1679517) (lf 1679517)) (node (lf 1333091880732508168) (lf 116558433779736) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 1597507) (lf 17181687968)) (node (node (lf 117108257235091) (lf 3375433) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 138552693194836) (lf 11879702695) (lf 11879702695)) (lf 40136939708425) (lf 131407411962059)) (node (node (lf 120407194837147) (lf 3424627) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447589) (lf 14027448519) (lf 141303419363565)) (node (node (lf 3422855203) (lf 1187847) (lf 3422855203) (lf 3422855203)) (lf 68723839311925) (lf 52232641470487) (lf 3129438))))) (node (node (node (node (node (lf 286725) (lf 17249050873) (lf 286725) (lf 286725)) (node (lf 3422904355) (lf 11274616839) (lf 3422904355) (lf 3422904355)) (lf 95507501207548606221221916) (lf 1540282755446259734)) (node (node (lf 647185) (lf 3244321) (lf 647185) (lf 647185)) (node (lf 97318121808009) (lf 131951596797976) (lf 97318121808009) (lf 97318121808009)) (lf 5570617411) (lf 827491)) (node (node (lf 117108525703317) (lf 3539273) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 136353804124246) (lf 16040452267) (lf 16040452267)) (lf 1477220814650114056) (lf 1071986469458690218)) (node (node (lf 120407194820755) (lf 3375481) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163571348) (lf 16040714443) (lf 132507191877809))) (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275619) (lf 15301640199) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472861) (lf 12765570287955625000986)) (node (node (lf 1187857) (lf 3309867) (lf 1187857) (lf 1187857)) (node (lf 1342104577880981547) (lf 105565196386356) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 55530505150531) (lf 1603340847750594628)) (node (node (lf 84023517438318590189256710) (lf 3359063) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783085) (lf 138555109113976) (lf 106114751783085) (lf 106114751783085)) (lf 1663051) (lf 139104396091627)) (node (node (lf 10805813403) (lf 3359103) (lf 10805813403) (lf 10805813403)) (lf 106115288604825) (lf 14027432137) (lf 811059))) (node (node (node (lf 1237127) (lf 3260685) (lf 1237127) (lf 1237127)) (node (lf 125906229469349) (lf 12482723857) (lf 125906229469349) (lf 125906229469349)) (lf 35738221944865) (lf 68725718605853)) (node (node (lf 5570224147) (lf 3522871) (lf 5570224147) (lf 5570224147)) (node (lf 4094009387) (lf 15704997946) (lf 4094009387) (lf 4094009387)) (lf 125907840344261) (lf 7449894951)) (node (node (lf 1261025489527685128) (lf 3342687) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 3959857203) (lf 5167996997) (lf 9298240007368016167084)) (node (node (lf 10805829783) (lf 10201636888) (lf 10805829783) (lf 10805829783)) (lf 11584825526706189451290) (lf 14430150867) (lf 3080313))) (node (node (node (lf 368645) (lf 3211543) (lf 368645) (lf 368645)) (node (lf 96218610196643) (lf 16107044881) (lf 96218610196643) (lf 96218610196643)) (lf 141300197728433) (lf 14967038159)) (node (node (lf 46730922074131) (lf 3391811) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 125357748158536) (lf 15906218149) (lf 15906218149)) (lf 98530627489893313900199942) (lf 132506789159081)) (node (node (lf 1269787) (lf 3244397) (lf 1269787) (lf 1269787)) (lf 33538661834773) (lf 1695823) (lf 131957436268718)) (node (node (lf 106113677910169) (lf 14630821978) (lf 106113677910169) (lf 106113677910169)) (lf 1548349) (lf 1531270608053633044) (lf 208915598639164)))) (node (node (node (node (lf 548883) (lf 17249050817) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 12482723847) (lf 11476967587) (lf 11476967587)) (lf 106115557187757) (lf 999917328870719638)) (node (node (lf 647215) (lf 3195173) (lf 647215) (lf 647215)) (node (lf 101716705222793) (lf 102265856147496) (lf 101716705222793) (lf 101716705222793)) (lf 13624713411) (lf 811043)) (node (node (lf 7822122132367603810436) (lf 3342667) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8781505959783715651750) (lf 131956025983066) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147973) (lf 1941613)) (node (node (lf 981871590655615122) (lf 3473785) (lf 981871590655615122) (lf 981871590655615122)) (lf 3422871575) (lf 8781650092566125297862) (lf 141303419347153))) (node (node (node (lf 303109) (lf 3416479) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 16107044871) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401697964) (lf 122610245066907)) (node (node (lf 663569) (lf 3309873) (lf 663569) (lf 663569)) (node (lf 102815948431523) (lf 119858847760436) (lf 102815948431523) (lf 102815948431523)) (lf 55531042054213) (lf 1603340847750348836)) (node (node (lf 711652314142883974) (lf 3490135) (lf 711652314142883974) (lf 711652314142883974)) (lf 132504104607919) (lf 129206509478091) (lf 130307900350669)) (node (node (lf 12684894365) (lf 3473791) (lf 12684894365) (lf 12684894365)) (lf 864792845361676440) (lf 8855378520966094717072) (lf 2023635))) (node (node (node (lf 40134926082057) (lf 3211535) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526037914533249156) (lf 13422362641) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 175926222913568) (lf 12839492372788972978204)) (node (node (lf 10134659219) (lf 3522875) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 109964048269376) (lf 7315267629) (lf 7315267629)) (lf 8412634141899923931268) (lf 196819964149798)) (node (node (lf 101715094462613) (lf 3424613) (lf 101715094462613) (lf 101715094462613)) (lf 417827) (lf 6241787981) (lf 9298240007367613317292)) (node (node (lf 12819095707) (lf 12080685108) (lf 12819095707) (lf 12819095707)) (lf 103916399648939) (lf 14698602707) (lf 136905775456441))) (node (node (node (lf 630829) (lf 3408153) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 16912449553) (lf 1384489) (lf 1384489)) (lf 141300197630113) (lf 1004422578034032798)) (node (node (lf 46732801155093) (lf 3195205) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 138551887888456) (lf 3288719403) (lf 3288719403)) (lf 118211393151171) (lf 1080992018976014504)) (node (node (lf 32437673615379) (lf 3375473) (lf 32437673615379) (lf 32437673615379)) (lf 1387141674136125460) (lf 7449747535) (lf 62129856946225)) (node (node (lf 10805813401) (lf 1917061) (lf 10805813401) (lf 10805813401)) (lf 33539064504365) (lf 14295908548) (lf 140754468831420)))) (node (node (node (node (lf 1335429) (lf 17248952513) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 13422362631) (lf 12013854883) (lf 12013854883)) (lf 103916399665309) (lf 9076798001593970114710)) (node (node (lf 1695889) (lf 3408169) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123428) (lf 117659019165736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14161600707) (lf 15772442819)) (node (node (lf 1237015) (lf 3342673) (lf 1237015) (lf 1237015)) (node (lf 62126769446959) (lf 131956697071716) (lf 62126769446959) (lf 62126769446959)) (lf 128106595131529) (lf 68727060930637)) (node (node (lf 4093878299) (lf 3219847) (lf 4093878299) (lf 4093878299)) (lf 20804059158) (lf 12396576851988690042896) (lf 132506789224625))) (node (node (node (lf 1351813) (lf 3547567) (lf 1351813) (lf 1351813)) (node (lf 95119098552483) (lf 16912449543) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808193998979228) (lf 122060489244826)) (node (node (lf 1712273) (lf 3473717) (lf 1712273) (lf 1712273)) (node (lf 129204361715875) (lf 136351522422836) (lf 129204361715875) (lf 129204361715875)) (lf 97926681115943859833552900) (lf 130307766132901)) (node (node (lf 1253401) (lf 3440987) (lf 1253401) (lf 1253401)) (lf 132504104607913) (lf 120410416439491) (lf 139104396091621)) (node (node (lf 2214846491) (lf 1105925) (lf 2214846491) (lf 2214846491)) (lf 1116998273120665752) (lf 5704933443) (lf 1728691))) (node (node (node (lf 110512261243017) (lf 3326223) (lf 110512261243017) (lf 110512261243017)) (node (lf 2751782947) (lf 14362001425) (lf 2751782947) (lf 2751782947)) (lf 141300197744829) (lf 6376087631)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 125357211287616) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 136905372803301)) (node (node (lf 101715094446217) (lf 3359079) (lf 101715094446217) (lf 101715094446217)) (lf 12550840499) (lf 7315628109) (lf 7584210991)) (node (node (lf 14966841503) (lf 12885991488) (lf 14966841503) (lf 14966841503)) (lf 105015911276699) (lf 14698569875) (lf 140754200477880))) (node (node (node (lf 1417349) (lf 3522841) (lf 1417349) (lf 1417349)) (node (lf 1333091880732508196) (lf 102264782405656) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 9445602264933595480224) (lf 17248690337)) (node (node (lf 83418980840616371454885892) (lf 3211591) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468971) (lf 15705210964) (lf 7449468971) (lf 7449468971)) (lf 963883583311200390) (lf 131407546245323)) (node (node (lf 10404368998033204142098) (lf 3482023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447603) (lf 7449731143) (lf 1657386792661942320)) (node (node (lf 1335331) (lf 16644087928) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 117112082825364) (lf 140754468831420)))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 14362001415) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557138605) (lf 51133398278171)) (node (node (lf 1433759) (lf 3162411) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 131952670539816) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1613893) (lf 59930162520133)) (node (node (lf 47830836387863) (lf 3424597) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446953) (lf 16644915320) (lf 62126769446953) (lf 62126769446953)) (lf 8560226109437932765320) (lf 13429734148748914294828)) (node (node (lf 6241394717) (lf 3441021) (lf 6241394717) (lf 6241394717)) (lf 136902151184565) (lf 132505178595533) (lf 9445818464107209818288))) (node (node (node (lf 188423) (lf 3227913) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 11274616849) (lf 125905692565667) (lf 125905692565667)) (lf 105565935583390) (lf 51133398294605)) (node (node (lf 3422724115) (lf 3408183) (lf 3422724115) (lf 3422724115)) (node (lf 1053937981860438178) (lf 116560715481146) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 1062977070778040484)) (node (node (lf 18143619751945) (lf 3342685) (lf 18143619751945) (lf 18143619751945)) (lf 8855301943827497287824) (lf 981897982156300482) (lf 139104396091565)) (node (node (lf 6375596059) (lf 1187845) (lf 6375596059) (lf 6375596059)) (lf 11584825526706189451290) (lf 5839151123) (lf 2039929))) (node (node (node (lf 237585) (lf 3195157) (lf 237585) (lf 237585)) (node (lf 335911) (lf 15301640209) (lf 335911) (lf 335911)) (lf 106115691323553) (lf 12913148743045081579550)) (node (node (lf 14161240211) (lf 3473729) (lf 14161240211) (lf 14161240211)) (node (lf 11879686309) (lf 138551351017536) (lf 11879686309) (lf 11879686309)) (lf 5302198343) (lf 136904835899561)) (node (node (lf 828750302635278484) (lf 3506535) (lf 828750302635278484) (lf 828750302635278484)) (lf 12550824083) (lf 14027432133) (lf 909359)) (node (node (lf 35736342732825) (lf 14228168788) (lf 35736342732825) (lf 35736342732825)) (lf 855787295844221082) (lf 46734814781461) (lf 2072701))) (node (node (node (lf 1679533) (lf 3277083) (lf 1679533) (lf 1679533)) (node (lf 1333091880732491784) (lf 117657945423896) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 4765294659) (lf 140752388227232)) (node (node (lf 99516339626131) (lf 3408201) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 119861129461846) (lf 12819243183) (lf 12819243183)) (lf 44535120437257) (lf 131407411962027)) (node (node (lf 102814874558611) (lf 3473779) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447573) (lf 14966989007) (lf 132507192107217)) (node (node (lf 6644080675) (lf 1105937) (lf 6644080675) (lf 6644080675)) (lf 68723839311917) (lf 52232641372183) (lf 25636487262))))) (node (node (node (node (node (lf 548869) (lf 141304224751809) (lf 548869) (lf 548869)) (node (lf 6644129827) (lf 11275395112) (lf 6644129827) (lf 6644129827)) (lf 95509714830349899919622172) (lf 12617996332616565440534)) (node (node (lf 647175) (lf 3277089) (lf 647175) (lf 647175)) (node (lf 128104984289445) (lf 136349643374616) (lf 128104984289445) (lf 128104984289445)) (lf 6644392003) (lf 6778806339)) (node (node (lf 117110136316053) (lf 3162443) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226791) (lf 138552827412566) (lf 12819226791) (lf 12819226791)) (lf 1477224663142154248) (lf 1071986469458493610)) (node (node (lf 120409073901723) (lf 3408249) (lf 120409073901723) (lf 120409073901723)) (lf 828761849185206420) (lf 14966972615) (lf 141303419347177))) (node (node (node (lf 1089541) (lf 3293443) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 15301927012) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971885) (lf 12765561280206010400794)) (node (node (lf 139273) (lf 3178801) (lf 139273) (lf 139273)) (node (lf 96218878664867) (lf 109963242962996) (lf 96218878664867) (lf 96218878664867)) (lf 55531042021443) (lf 1603340847750594596)) (node (node (lf 118207768879251) (lf 3408215) (lf 118207768879251) (lf 118207768879251)) (lf 132503030849709) (lf 1486230763086635074) (lf 132507057873101)) (node (node (lf 10537361557) (lf 3383707) (lf 10537361557) (lf 10537361557)) (lf 136902151184553) (lf 132505178579145) (lf 679987))) (node (node (node (lf 1368199) (lf 3293453) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 12483436602) (lf 125906229502117) (lf 125906229502117)) (lf 175926223011888) (lf 68725718556749)) (node (node (lf 3422773267) (lf 3359035) (lf 3422773267) (lf 3422773267)) (node (lf 7315234859) (lf 131953878499386) (lf 7315234859) (lf 7315234859)) (lf 125908377215173) (lf 6644359207)) (node (node (lf 1261025489527668744) (lf 3514795) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 3557187619) (lf 6241755211) (lf 8855504637150434525356)) (node (node (lf 12819112095) (lf 11274616837) (lf 12819112095) (lf 12819112095)) (lf 1414162721943142426) (lf 14698586323) (lf 3080313))) (node (node (node (lf 630789) (lf 3227927) (lf 630789) (lf 630789)) (node (lf 92370185240710) (lf 16107315312) (lf 92370185240710) (lf 92370185240710)) (lf 141300197728417) (lf 14967038111)) (node (node (lf 46732801122323) (lf 3457347) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 15705112648) (lf 15906349229) (lf 15906349229)) (lf 113812943986883) (lf 136904835670185)) (node (node (lf 32437673631771) (lf 3309933) (lf 32437673631771) (lf 32437673631771)) (lf 29140480991253) (lf 5436465227) (lf 131957436039342)) (node (node (lf 10805829785) (lf 15301640197) (lf 10805829785) (lf 10805829785)) (lf 35738222026805) (lf 12544200348022960848916) (lf 1711436585126035516)))) (node (node (node (node (lf 548899) (lf 17249018097) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 12483354682) (lf 12013838499) (lf 12013838499)) (lf 106115557187741) (lf 1108007568553951382)) (node (node (lf 9961593105864873607174) (lf 3227941) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521225897) (lf 105564391079976) (lf 128105521225897) (lf 128105521225897)) (lf 14161584323) (lf 15772459235)) (node (node (lf 7822230218758660702340) (lf 3178833) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1450033) (lf 136354072559706) (lf 1450033) (lf 1450033)) (lf 128107132035271) (lf 68727060930661)) (node (node (lf 1286173) (lf 3506553) (lf 1286173) (lf 1286173)) (lf 20804157478) (lf 1712209) (lf 132507057660081))) (node (node (node (lf 565253) (lf 3449251) (lf 565253) (lf 565253)) (node (lf 88253503491431971867082756) (lf 16107233392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298023808194401697948) (lf 122610245001371)) (node (node (lf 1187977) (lf 3375413) (lf 1187977) (lf 1187977)) (node (lf 129204227498147) (lf 125356405981236) (lf 129204227498147) (lf 129204227498147)) (lf 55531042086981) (lf 128108474425541)) (node (node (lf 963853893275631750) (lf 3539287) (lf 963853893275631750) (lf 963853893275631750)) (lf 106114751766697) (lf 120410282221763) (lf 130307900350637)) (node (node (lf 12684861589) (lf 3506559) (lf 12684861589) (lf 12684861589)) (lf 1116998273120764072) (lf 1728595) (lf 2023603))) (node (node (node (lf 79790579942186610048679940) (lf 3244303) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 13422960712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441187618913386528) (lf 1826911)) (node (node (lf 10403094675) (lf 3178813) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 116561118134336) (lf 4094009381) (lf 4094009381)) (lf 8412670170696942895236) (lf 196819158614054)) (node (node (lf 101715631349911) (lf 3457381) (lf 101715631349911) (lf 101715631349911)) (lf 417811) (lf 7315529805) (lf 1957999)) (node (node (lf 14966579355) (lf 12482723845) (lf 14966579355) (lf 14966579355)) (lf 103916399648923) (lf 14430134467) (lf 141303956185273))) (node (node (node (lf 9887797121271134814212) (lf 3424537) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 16912621692) (lf 26940786663461) (lf 26940786663461)) (lf 7121298999747529801888) (lf 17248805073)) (node (node (lf 46732801187861) (lf 3227973) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 117661971955796) (lf 3288719399) (lf 3288719399)) (lf 927851487757353094) (lf 1117020815994978472)) (node (node (lf 50031738740763) (lf 3408241) (lf 50031738740763) (lf 50031738740763)) (lf 1387137825643986964) (lf 5302214727) (lf 62129722499121)) (node (node (lf 12953329821) (lf 16107044869) (lf 12953329821) (lf 12953329821)) (lf 33539064504349) (lf 117112082825364) (lf 17181941948)))) (node (node (node (node (lf 1597573) (lf 1157563659344281792) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 13422878792) (lf 15235080355) (lf 15235080355)) (lf 139100906021045) (lf 1794139)) (node (node (lf 1302663) (lf 3424553) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 119858042454056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235342531) (lf 15772442787)) (node (node (lf 1677910035) (lf 3277139) (lf 1677910035) (lf 1677910035)) (node (lf 35737416605737) (lf 136354743648356) (lf 35737416605737) (lf 35737416605737)) (lf 128107132035209) (lf 68727060930605)) (node (node (lf 6241361947) (lf 3375485) (lf 6241361947) (lf 6241361947)) (lf 170427658059798) (lf 12396716465226540220432) (lf 9445818464107210014928))) (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 16912539772) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405487) (lf 122060489179290)) (node (node (lf 1204243) (lf 3506485) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 138550545711156) (lf 129205167055019) (lf 129205167055019)) (lf 112713432342723) (lf 128108474179749)) (node (node (lf 18143619768341) (lf 3178845) (lf 18143619768341) (lf 18143619768341)) (lf 7084346957107568115856) (lf 129206509461699) (lf 132507057823949)) (node (node (lf 2214846487) (lf 1089543) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 5704933395) (lf 135255098540210))) (node (node (node (lf 6198790635083801870468) (lf 3391763) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2751782947) (lf 14362484822) (lf 2751782947) (lf 2751782947)) (lf 106115691389105) (lf 6376087583)) (node (node (lf 12013723795) (lf 3375425) (lf 12013723795) (lf 12013723795)) (node (lf 11611234469) (lf 15705047104) (lf 11611234469) (lf 11611234469)) (lf 47833655337027) (lf 132506789388489)) (node (node (lf 101715631349897) (lf 3408231) (lf 101715631349897) (lf 101715631349897)) (lf 12148170915) (lf 14027432139) (lf 7584211023)) (node (node (lf 8191210140627843104918) (lf 13422362629) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911211163) (lf 1744981) (lf 136905708339384))) (node (node (node (lf 1679493) (lf 3162395) (lf 1679493) (lf 1679493)) (node (lf 10920688686960707141640) (lf 105563317338136) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 9445602264933327044768) (lf 17181688016)) (node (node (lf 86321931657363) (lf 3227975) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 131955623329876) (lf 7449468967) (lf 7449468967)) (lf 1646665) (lf 131407546245291)) (node (node (lf 10404369013426501156891) (lf 3359091) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103915996995733) (lf 7449862223) (lf 1657386792527724592)) (node (node (lf 2617548835) (lf 16912449541) (lf 2617548835) (lf 2617548835)) (lf 35738221977645) (lf 14295793812) (lf 25636487262)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 14362402902) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 51133398212635)) (node (node (lf 1695903) (lf 3195179) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 136350717116456) (lf 1400875) (lf 1400875)) (lf 46734143692867) (lf 59930162520101)) (node (node (lf 5838675991) (lf 3473749) (lf 5838675991) (lf 5838675991)) (node (lf 91880723694654925561987088) (lf 16913350780) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1044945627757707400) (lf 13429788193594314162220)) (node (node (lf 4093878293) (lf 3473789) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 14027448521) (lf 9445818464106941382832))) (node (node (node (lf 319495) (lf 3178765) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 11275477032) (lf 125906229436579) (lf 125906229436579)) (lf 105565935485086) (lf 68725718605909)) (node (node (lf 5570207763) (lf 3424567) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 117660227125306) (lf 1417261) (lf 1417261)) (lf 125907840311491) (lf 1044961022799544484)) (node (node (lf 10330320810210796666888) (lf 3162463) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8855301943827363070096) (lf 1053955576194228418) (lf 139104127590605)) (node (node (lf 6375596055) (lf 1089553) (lf 6375596055) (lf 6375596055)) (lf 1414163272303001642) (lf 6107586627) (lf 3080313))) (node (node (node (lf 368657) (lf 3227925) (lf 368657) (lf 368657)) (node (lf 3154436131) (lf 15302008932) (lf 3154436131) (lf 3154436131)) (lf 141300197744801) (lf 14967070935)) (node (node (lf 7748434236364146507923) (lf 3522881) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685025453) (lf 116561655005256) (lf 12685025453) (lf 12685025453)) (lf 5839069255) (lf 128108474212521)) (node (node (lf 828746454143238280) (lf 3539303) (lf 828746454143238280) (lf 828746454143238280)) (lf 837768498751226002) (lf 15906513101) (lf 132507192090831)) (node (node (lf 10625473221738958618640) (lf 14362001413) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855787295844155546) (lf 51132995510293) (lf 68726792364093))) (node (node (node (lf 918828892453732484) (lf 3522847) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402149) (lf 119856968712216) (lf 128104447402149) (lf 128104447402149)) (lf 5033730115) (lf 140752388227232)) (node (node (lf 117108525670547) (lf 3424585) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 125358687682646) (lf 16040468655) (lf 16040468655)) (lf 1477224663142154308) (lf 131407411765419)) (node (node (lf 120407060603027) (lf 3506547) (lf 120407060603027) (lf 120407060603027)) (lf 101716973625493) (lf 16040730831) (lf 141303419363561)) (node (node (lf 2886000675) (lf 1187975) (lf 2886000675) (lf 2886000675)) (lf 68723839311901) (lf 1540282755446358086) (lf 25636487262))))) (node (node (node (node (node (lf 286727) (lf 17249050865) (lf 286727) (lf 286727)) (node (lf 87650737709102135901454371) (lf 12080021511) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 95509714816837451367415836) (lf 122609976533143)) (node (node (lf 385055) (lf 3391779) (lf 385055) (lf 385055)) (node (lf 128105521160357) (lf 138548666662936) (lf 128105521160357) (lf 128105521160357)) (lf 97322144410151951708749891) (lf 6778806307)) (node (node (lf 117110136348821) (lf 3195211) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452263) (lf 125358956118106) (lf 16040452263) (lf 16040452263)) (lf 1477224663142137864) (lf 1062978719843958954)) (node (node (lf 120409073868947) (lf 3424633) (lf 120409073868947) (lf 120409073868947)) (lf 846776247694688404) (lf 16040714439) (lf 132507057856721))) (node (node (node (lf 73733) (lf 3326211) (lf 73733) (lf 73733)) (node (lf 55528357437477) (lf 1916935) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971869) (lf 12765570287405265141786)) (node (node (lf 270353) (lf 3211569) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 116560312827956) (lf 102816082665643) (lf 102816082665643)) (lf 46734412161093) (lf 1603336999258325028)) (node (node (lf 118208171548823) (lf 3424599) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783081) (lf 1486237360290627659) (lf 132507057873069)) (node (node (lf 12684861595) (lf 3408255) (lf 12684861595) (lf 12684861595)) (lf 136902151184537) (lf 16174948557) (lf 203416228479026))) (node (node (node (lf 1630343) (lf 3326221) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 12885426193) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 175926223011872) (lf 68725718556701)) (node (node (lf 5570256915) (lf 3391803) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 136351925076026) (lf 3288703013) (lf 3288703013)) (lf 125908377247941) (lf 7449665575)) (node (node (lf 88520954929301) (lf 3375461) (lf 88520954929301) (lf 88520954929301)) (lf 3557187603) (lf 7315497035) (lf 9298240007368015970476)) (node (node (lf 14966595743) (lf 11275378728) (lf 14966595743) (lf 14966595743)) (lf 105016045559979) (lf 14295916739) (lf 141303956300009))) (node (node (node (lf 368669) (lf 3277079) (lf 368669) (lf 368669)) (node (lf 95668787273862) (lf 16643981329) (lf 95668787273862) (lf 95668787273862)) (lf 106115288670369) (lf 122610245099727)) (node (node (lf 29139004497941) (lf 3490115) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 131954818023496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118210990497987) (lf 1117024664621449416)) (node (node (lf 50029859676187) (lf 3342701) (lf 50029859676187) (lf 50029859676187)) (lf 33538661720085) (lf 5436465223) (lf 131407344681134)) (node (node (lf 12953329823) (lf 15301910628) (lf 12953329823) (lf 12953329823)) (lf 35738222026797) (lf 1531274456545656852) (lf 141304224653501)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303956250817) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235063971) (lf 12885426183) (lf 15235063971) (lf 15235063971)) (lf 139101174472891) (lf 1108003719927611542)) (node (node (lf 1302673) (lf 3309861) (lf 1302673) (lf 1302673)) (node (lf 128104984289417) (lf 109962437656616) (lf 128104984289417) (lf 128104984289417)) (lf 15235326147) (lf 15369789635)) (node (node (lf 7822230220957683957892) (lf 3211601) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416622121) (lf 138553095848026) (lf 35737416622121) (lf 35737416622121)) (lf 114912455614601) (lf 62129722662989)) (node (node (lf 2214830107) (lf 3539321) (lf 2214830107) (lf 2214830107)) (lf 20804157462) (lf 62127843434569) (lf 141303419314385))) (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 16643981319) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808194401632412) (lf 120410684874907)) (node (node (lf 1319057) (lf 3391797) (lf 1319057) (lf 1319057)) (node (lf 129205167038635) (lf 15704948788) (lf 129205167038635) (lf 129205167038635)) (lf 97926090784102505085681668) (lf 125909316706469)) (node (node (lf 963857191877664902) (lf 3359067) (lf 963857191877664902) (lf 963857191877664902)) (lf 132503030833321) (lf 129206375243971) (lf 139104127639757)) (node (node (lf 846764701413228692) (lf 3539327) (lf 846764701413228692) (lf 846764701413228692)) (lf 1116998273120764056) (lf 5839167571) (lf 1859795))) (node (node (node (lf 79791760533807327459983364) (lf 3260687) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113757855876) (lf 14227767313) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691421881) (lf 6376087639)) (node (node (lf 12013707411) (lf 3195197) (lf 12013707411) (lf 12013707411)) (node (lf 7315234853) (lf 117660629778496) (lf 7315234853) (lf 7315234853)) (lf 8412670172895966150788) (lf 196819963920422)) (node (node (lf 88520954912905) (lf 3506533) (lf 88520954912905) (lf 88520954912905)) (lf 3959840803) (lf 6241755205) (lf 925807)) (node (node (lf 12819095703) (lf 12483338298) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 14430134419) (lf 140754200477928))) (node (node (node (lf 1286289) (lf 3473689) (lf 1286289) (lf 1286289)) (node (lf 26940786663433) (lf 92369177608216) (lf 26940786663433) (lf 26940786663433)) (lf 9445602264933595545776) (lf 14966988961)) (node (node (lf 83417800140907063963435012) (lf 3342661) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449485359) (lf 119860995244116) (lf 7449485359) (lf 7449485359)) (lf 963880284776317062) (lf 1117024664621220008)) (node (node (lf 50031738707987) (lf 3441009) (lf 50031738707987) (lf 50031738707987)) (lf 11363464594523139899412) (lf 6375989323) (lf 1657386792662171728)) (node (node (lf 12953329817) (lf 16107217008) (lf 12953329817) (lf 12953329817)) (lf 68723570860085) (lf 14295908500) (lf 140754468831420)))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 14227767303) (lf 12013887651) (lf 12013887651)) (lf 139100906021037) (lf 52233044189267)) (node (node (lf 1433735) (lf 3457321) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 125355600674856) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14161633475) (lf 1053967672365564066)) (node (node (lf 47830433718291) (lf 3375445) (lf 47830433718291) (lf 47830433718291)) (node (lf 62125695672361) (lf 138553766936676) (lf 62125695672361) (lf 62125695672361)) (lf 1044949476249747652) (lf 68726792429645)) (node (node (lf 2214830101) (lf 3391869) (lf 2214830101) (lf 2214830101)) (lf 106115288703145) (lf 114912858317001) (lf 9445818464107210014896))) (node (node (node (lf 1105927) (lf 3178761) (lf 1105927) (lf 1105927)) (node (lf 125905424130211) (lf 10200743953) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405471) (lf 120410617757850)) (node (node (lf 1543675923) (lf 3522869) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 105565599039546) (lf 129205167022243) (lf 129205167022243)) (lf 117111478853827) (lf 130307497435301)) (node (node (lf 13745439023113) (lf 3195229) (lf 13745439023113) (lf 13745439023113)) (lf 8855234388183685070992) (lf 129207314800843) (lf 132507057823917)) (node (node (lf 6375612447) (lf 1106053) (lf 6375612447) (lf 6375612447)) (lf 33539064487963) (lf 6107619411) (lf 16712130775))) (node (node (node (lf 7379382255801213173892) (lf 3522835) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154452519) (lf 14630469649) (lf 3154452519) (lf 3154452519)) (lf 106115691389089) (lf 6376054863)) (node (node (lf 14161207443) (lf 3408193) (lf 14161207443) (lf 14161207443)) (node (lf 12684992683) (lf 131954281152576) (lf 12684992683) (lf 12684992683)) (lf 4899528771) (lf 132506789388457)) (node (node (lf 6789122479188201341064) (lf 3424615) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12148170899) (lf 13758980293) (lf 7584210991)) (node (node (lf 1318945) (lf 13422862408) (lf 1318945) (lf 1318945)) (lf 102816351084699) (lf 51132995625029) (lf 1153058410315186360))) (node (node (node (lf 1417373) (lf 3195163) (lf 1417373) (lf 1417373)) (node (lf 1333088032240467976) (lf 109961363914776) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 9445602263833815416992) (lf 14899871904)) (node (node (lf 99516071190675) (lf 3342663) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 136353669906516) (lf 11879702699) (lf 11879702699)) (lf 44535120453701) (lf 130307900137643)) (node (node (lf 102815008792731) (lf 3391859) (lf 102815008792731) (lf 102815008792731)) (lf 99517816152213) (lf 14027448523) (lf 132507192107241)) (node (node (lf 2885984291) (lf 16912523388) (lf 2885984291) (lf 2885984291)) (lf 35738221977629) (lf 1761367) (lf 3129454)))) (node (node (node (node (lf 1597587) (lf 3227907) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 14630469639) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472885) (lf 52232909905947)) (node (node (lf 1695919) (lf 3244331) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 138549740404776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530236715075) (lf 55531981545509)) (node (node (lf 5838659603) (lf 3490133) (lf 5838659603) (lf 5838659603)) (node (lf 91882494582086001678942224) (lf 136355548954736) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1044949476249747592) (lf 13429788191944442740780)) (node (node (lf 6241361941) (lf 3506557) (lf 6241361941) (lf 6241361941)) (lf 136901614280873) (lf 132505178595529) (lf 9445818463007429755056))) (node (node (node (lf 581639) (lf 3195149) (lf 581639) (lf 581639)) (node (lf 99517413531813) (lf 12080021521) (lf 99517413531813) (lf 99517413531813)) (lf 105015844126878) (lf 51133398294557)) (node (node (lf 1812127763) (lf 3473719) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 119859250413626) (lf 3288703019) (lf 3288703019)) (lf 125908377182403) (lf 1062975421309026468)) (node (node (lf 1261025489527685140) (lf 3277151) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1466419) (lf 1053962173398221003) (lf 139104127590573)) (node (node (lf 10551960966121102983190) (lf 1187973) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 1414163272303001626) (lf 6107586579) (lf 3080313))) (node (node (node (lf 630801) (lf 3277077) (lf 630801) (lf 630801)) (node (lf 319523) (lf 1916945) (lf 319523) (lf 319523)) (lf 106115557171361) (lf 14967070927)) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 117661166649416) (lf 15906250925) (lf 15906250925)) (lf 5839052867) (lf 136905372803273)) (node (node (lf 828750302635278472) (lf 3178861) (lf 828750302635278472) (lf 828750302635278472)) (lf 1482805) (lf 15906480325) (lf 132507192090799)) (node (node (lf 10625612834976808796176) (lf 14362386518) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 846779546229620890) (lf 1531274456545771588) (lf 208915598770268))) (node (node (node (lf 253969) (lf 3178785) (lf 253969) (lf 253969)) (node (lf 128105521160359) (lf 125354526933016) (lf 128105521160359) (lf 128105521160359)) (lf 6644342851) (lf 17181573280)) (node (node (lf 117110136283283) (lf 3457353) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 15705227350) (lf 11745452199) (lf 11745452199)) (lf 12101424440460528091144) (lf 129207851638955)) (node (node (lf 120409073885339) (lf 3539315) (lf 120409073885339) (lf 120409073885339)) (lf 103915996881045) (lf 13893198023) (lf 132507192074449)) (node (node (lf 3422871587) (lf 10200743943) (lf 3422871587) (lf 3422871587)) (lf 68723570810925) (lf 1540282755446358038) (lf 25636487262))))))
set_option maxRecDepth 524288 in
private def p2466228 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x11d263ec02b00520fe41b888ad115e31f44584897912e111441788da990300b40148c7698ff245c48c891b18fb20d4415882d1346235c4cd87f7088a1dac3f04c7b84861b7435d4c7993162e043654c778b5e178a63ac3e90fc531ce417889698e31e9c45689a512e931be25d85ea98db1cfc03e4c6b874a1f42634c8ad106a268c3fa4c67915e20ac449827698cb19343fa4c638f861f8c630c98518bf26644cb4c5d8f6e312640887ce97732ed4456429f93ba31244f8829f02262ee262dc02d00522eea62cc80d18271fdc3a789ec9773304c5dc89c4989722e441a8c4a98af0e6c3e84bb98f6e00b40158029004e09dc4488893106a20ac45c895312320e343d187a50d9a178c5dc4c55805600a41a0836d071a314e5a388ac98271edc016802b18261e8c1a089c918021b6c37089e513da1a9c628c74f12921b2c627c82b12a9304e3db802b00520e3445c8835115a0db44e48c010dca1b6c4ea89e50d06304a624c29f03723122626c64d0c192f365e682769897224413b4c4980c2000461e834902e221dc40e884b185b26e44d887c1130620d44d187f90fee15d46164c47805a00a44c18985106a20ac4d189190bc631164ec8c438b8631063068c3f8c9a1fe261ec38d18772f6c45c4c39866611da14fc11d053d30de2e28632986b2e1c1b44c3387ca0ef2618c5390c7130be4258c2d8eb6023245bc833116d30ae1d28333053130a63db8bb6984f178c612cc211231308e41a89a30fed30864158c1f930a1f02210c42100f9305e5f487c08e3f1f0c4c28999115e0db214fc9dd04b627140dc811307160a7c4f8871f0dca1b6c4ea89e50d06305a60ec5e3183720c448f4c19900a1f4a60bc7b71825305640187d2982700b401580270d4e251c4a48835105625d447d87a70a0616b4608c4d30c1d303e2f18c0d929a25cc48e4c0b923e30264a288b48e3f1c7c4e883a51805301e47d8c0593322462601c7b70fa930061cf87d497ff1fdc5fac3f9173d231635388a196e222ca38fc7b70faa1f3c1cf8803101a27244fa89ed07f20ee63a78b9f0fed0a7e09988a104c20a7c4ea802d004e1f0c4c1898b106a20bc4d188ff0a061b1c3fb429f97ea27940328061137200044d884f50f86260c4c38835105a23144d1896f053e2f8404688491096206440e890d12be21dc2c98171077a0f8c22183e913ea0ee403280630e3e1dd25f0c7590fed0ee64f688070e661faa14fc29f07721f0c4c3882d11b2018c4dc8be1103222945fe831f08892ff63a78bfb8f8a2fb63fb8be993062ed64d289a2914327444e28061137200ac014800113622ed44e6817110ee20744258be90f8609845fa8985131602344f2882b105e22bc47f836d114227244ea839708122fea5f4c9b913622fa4130808c976b27444e28251137626cc0158029004a2fb45da87c31306261441a882b118a22bc1de836d07c627241cb8bf513ca090c5fd8057052d2fd63418bf497f726cc012824307021ec41ab83550d7a12e40114bb5938a01844dc89b117d209840468bb510912fe638689e4977327642698bb897ef2ea44c14bf5805a00ac5f9c6a717e32e243e14bef930e26244b74bed85e201844dc8bb517c1208e411817297d7136c3644be9805a00ac3e18985131620ac417894911fe22844ea86dd13ca2f9e34186a697c3018c0018be097cb23fc4b9898a97c720645f0c89b05412f7e1de8bdd906a23125edc83513061f0a5ecc34317af00ac014836c979b2f3444b4bd5898a14825e9c36d13912f462818901906224025e7c8ff179b20bc4c587c297971ca43f54bc989c217f42ba86c8978f249c5e2c98913512f0e1cd880f0fa12f06332867c91eb21344c088f4977b02345de884a977f1f0c4f84bbd903a22741504bbb8b62178a5dcc5c30c1d2e1e3e18b87115d2ed640c887f03bd228601680271769208e43d882311420a825dbc80d0f9d2ed628185670a0d0a7e0318061000600040b8829f10f62ece4b488a097630d0c1f78368975f1a242dc87a6975b0d0412d836d17571b344568ba9934a254a5d3c7ab0bdd2e9625586a697471a0c3524ba18b8618325cfc341134626a441a882d115a235445e836b088e04d41c74b9d8d7a1aec2af873700f92e6e35e86bb0abe13225cac58717292e6615b8708972f08741c34b95861202825c9c55905b201f25c8c2b107c12e3e2ac8636971b15643f44b8b8f660f343194b8992922e1e4cc8984970b048408f8b38970722fc5c0c97312b12dfe06f85e096fb087435f4b7b81aa1ed25bcc0df06d92dde1ed81d30c652dd60c3863296e710dc1ed4b71905e25325b7c11d071d2db625585de96d7096c1c64b6996c2248a5b3c82b115e0daa5b2c82b123217825b1c0e50bc12d8641a891696bf1afc35c86db048d2d2e007822b16952d7620c8b4296b70d641ad802296b31c0c38482e50ab201f25abc30504352d56425883f80da207441f4b53902e003a5a8c6930a721c1a5a7c0ed169b003c5a5c06d102e264441e4b4993062d1e4d288b8968b21244c8890c96871cc4397807c96830d4c20483da967f1c3459ec3f90fc12cee272853309312ce612f8261166f003c046881b1326212a59ac84b01192cce3ef8b31905a266a597c7a70f7e25d44d28982965b123c2458700965717342e78022965308d41c24b27820a17c2592c2430d79) (ReplayFast.packedGroup 6 0x4140ae4d1f8f5e17c268ec6630ce9346e0f7815a9a3312e435e4d178f3e345617e87949a1b34344ec4d1384c60a5a688cc990f7923fe4b988fe9a1f1c2c35c4d0d984a3202685c67102bd20ae41589e51292336a684c4c50be9341e3a78c449a0b0e843e94d0387421f42680cc050bcd33fe3ef8c7d976a265262ac74f1845253636c8ba0905f27c463e882e90db20d44a986cc905f21b44e48065138200ac0148c5506820db445788b3105620bc449894d0fb2336c4f286db17a2271262ac3a9138a096c62a4c7d93e221b44e48811100620344e889f518fa27b267ec82b115e2ec2678c9a5128d2f46015802719f9249e5e385fc92332624493486d99e201944e083a10056009c43689d117a21f646568cfb13b2320448c891d105620bc449894d19b6279436d89c519fb096c13b4c5996d217f2609c9a512452f465e8886d99e221b403289c107421f643e98cfb13b2320448b891d106a20bc4d1894d198e304a436ccf110da01944e083a10faa33ec4ec8c8118b2245a67dc105174d33c64ee87b700ca27041d087d319e22f4267cc31b04f533c64ee87b700ca27041d087d310da1f52672cba9128d331e3698ba0997b25343fb882f135521b60158027197a271443689ed063609ec4488c59906a268c62c486d8056009c43686d304ee33c44f24cbd8db6279466d8ce518b1019608e8064988f090c36b86ba919f264c4674c4589ba1b22621c68d0f6930e6015802906821c7a616c2430dae26c634687210d750a7e2b48cbc80cb044c14f89f1023226c403249b9872e320a4a1c397187101964a187ab13ba01944dc802d0052009c3e08c2d1306262c4c68849106a20bc4188819134623fc438890d0fee1fe40a2874f0eb219340eb89ed0b2a182c33e84d30b52331a49ec9911279250e3e08985105624644c18835134622e44ee8c4718861e944ec8c5b128526c662289b099870d4c20483809363009c014829f13e21f044c6883110e205144c188351346274408c80611372077c409887f13da206442487f7137226c46614cb9872e0ccc2364c45853e27c408c8113188a27d43e08983106a268c4038c12928726e44d887f70ff20e342ba865b05ea214e4a18829811a20a44294c45804e00a44f887c1131a20c4438814503ae262c41788ff130a20ac48c8983106a268c3ed844113ba01944dc802d102a1da45fd87f9188a19342ba87ab0c16134c6168849103224342ca84ff13aa16a433b4c459972311214fc11d053d33de1f783be99eb254c4d288f8996f1ec43814c7f8b9632da5d0ccdb13c920b63d285e2853f044c4ee829f1742276441689d50f6e32e40168029004e2464415886b11f6051428381d70b1a19fa416c7b710592e863db85c31742183c32684d318fd329e24484ec98ff00b40138ca7105b1f3c37289c504b620b214fc29f17a320444e84b2b86820db214fc9dd0f6e0a7c0898bd113b2200c40689f513da32e448b8835134624bc4d9802518fe1fe43fb83e90c9a1d344e6860d13d216b43d785cb165627845cc863d0a46189265cc02d005232e25e8c9dd0f6e044c2e18ba10c1e19342698cf513aa00b40138bd10ff133d632685c3005a00ac3fc89a3106a251c401880d13ea27b42f584c513ca1a0c38686a899e710543f84cf19992336a677c18707c133b639a807c99d7107c3f64ce98c9a322a44cc8331131339e3ac87f4912b262444a4ce5976a251a671c8ad06d933864d18835128e1a9a66fcc0f17490a7e08e829e99bb1c2c3f04cdb805a00ac5f34cd9898a1ae266bc7350f3d32be39c8cae99ab2cc44584cd39662246a668c74f199f1a0c3644ccd8d061b32665c6830e9e1b2a664ccb11125331e27f89d4998b0c140504cc38eaa1d5c0464b6196c2268a660c4d30d91207664a88d6853f277440e829f13a132fe418898d0f8132f62b587f499770e943e94cad87361f4a64ac999115d2efe3268877982e1fd214fc29f022600a40138cad192a0514434886f10e220d44178831134623fc4c68877177d32e62f18c5b0b5a278465bc65d0c1921de43b89d50f6e00b401387f90c9a184465ac4d30a0521de3db8876992b0a7c0898c9499671edc3e94cb193322522657c73b00f932b614f8029004e05144388831131a20445df4cab931a32a64a28870994f1fe44ea8bd197a226b264ac02d0052009c0a2886910d621c441a882b106222e44d18919131a3252652c7b71741207640e89dc905b1f4c3e786df105a304a651c74f0fed32865e987be993f1b7c3e7482d8056009c4d189a9106a20b444888bd04ee0e344e28341073e272264ec4c10bd5326e45c89a511a921de43b87ce993320b44c34875932221d25e9c98713122362436c6e110d921de372886d84b62712425c6e51801207614f8113005a00a4013814510d221ac4388835105620c445c89a31232263464a886d105a23644348835134606e41c58bd313ea01844dc80011362111c22583e905da05c443b881d10962f840464c9787c61fb264ac7f9071a1f0432687a513e2178c3db8ba113b1323e1a983da97a721c4418898d191e1f044f887b717a5324e0468173109632464c9887697a721ac41588af005600a43e9825b138a0e7c5e94c8f90062efa14fc11d053d32363868ba299171f045f487f8991317f42b987f4990f1d543fa4c85906a268c3fc4c838666)) (q (ReplayFast.packedGroup 6 0x3b2c57a83330dc611bc14d82990812102c104824c9daf014c50c8a5113b6103c2378471064e0cb40f480a100fa13a42cb85190abe1fba765c70d1d953b567608ed39d9a3b464098af49d9f0da410e82929d9b2ff457b4e3f86b638fa765c74f1d8d3b2627386089d8f1ef4762c683130a262c4cc8973129225c44ac86a50ee21b2c10e830d1d8709441484ec195da3ace3db8eb29d77134c75d4ebf83ce06140ea4ebd80a63492755ceab0d913aee2c685189d731b843e84eb78db61f4275ac70d0fc137766ee89529d671b943ea4eb1881210340874eaf8a6a1262756c5b715dd3aae3d086009d53204c2d4879c9d4f26a43fa4ea58ee21f8462f896c9d47130c35c4dc587c20f640d38b5899db1c2c38147438e6e33b23a0c74100f61d0a06dc0db1b8923c64c888f09d431a943558685095d3a7e4c489570d953a761a483be9d3701e403b87449d3317143f68c37087718c417281a7171a01f221cc43b013610e274bc4dd0f7a365c3014e958cb21fe26f0cde10fed3a4e3d18e4b0fed3a463678e4f9c9e255a747c5670bf93a3603c807b08512fde3df8bf70d993a2e1c28381035a042a744cac307d22b525cdcb9b1d0f00d435e49058d062412742c34907193a0e3708d8092ef25dc3d34e81846e1aea73fc6d30f9d33160228cc49cfb1edc64f4e7b8da61b0273cc5c30bdd39d61148e751b8539de0e78612892f18cc31a84970a7933266648276989f13743d38c4f0d9121264c888489ceb22841b44e73891614f2672c6c919ca1a8a738c031035a32ba6d1c7a71b4617f2737c031006a17ca736c34306d139ae2ef8c0d0d4d39a671d85fc9ccf096c3678b830719399618d87749be71a0c6f94e6386fa1af24cfc25b0d9d20c60758831133d248e4d289230c012cce3868b329237262448d4b338956177c599891a9cc326244a54e4b9c9626aa72fc229175939764078cac9cb71bfc31c4e598e9e299272bc3411ca634fa47ec98911f9395661d83929ca7266c728cdad071d230e46f88c29c9f2624726c9a90fed392e5c086c89c931bfc1f04e4781b20622722c6830e1a352a721c74d0e05390625585e69c7f034c1ed4e3d89ba17f43648e3b970224a25edcbdb12a538e6341874f178b1e9c3fa8bc512f138de6688dab0ff138d66d587f4934726544d289a31bd138ce3a786c89c631d343fb4e2f86a6310a716cc751c5731544ca4e29984231d25eac6d917a9389e2db8d469c4b32fc2fe4e23930e26244d48ca29c4302cc057867c97ab02cc0568bd49c3f134c2fe4e1d93561dcc70dc97312e1386640187ce9c2f0d5c3da4cd98daa3362604c5c30c11247e48f8c0906d538562558e13984a177a708c917134a248c3278d929c1f13746674e0d8e9e1374705c9270fe9382608e8d931b4a0e3a703c6d50f3d38163d1838c975f2ebc701c38f170a0e32426c84d0119380626e86009bff1d3443b4dfd8e9a1e6a6fdcdaf071d37e646b84469bef308469f4df582260e3a6f9c70d0d4537c605780ad074237626f7c5b71b2537b638586ba9bd70fbc3f14de98e9e1fd26a8c7bf0e1a3542610cc21132d379e6d586ce9bcb1a0c6b74de3934222dc1b44de18ede377e4d18ddd934a25aa6edc7650e01376608281609baf31f43f14dd58fbe31f43fa4dd39aa21efa6e8c74f10ed2e6634a8b989823044c6084dcf86820da26e6c3e31b971c2c3f54d8989a636226b8c0df1ae1372607f83869b8f0eb408283b29b8b1a5c3da4dc384522e8a678ccf11171370637d83e09b7f1d343fa4dbd84da1dc26ddc70b0d4523d627188f5011936e6075836c9b6f096c3654db584b61e9c3658c4f989e25da6d9c7f91b630e346d7c9a91b5b262445e4dab935236a64c489569b4f08a41b488a1174935066a087c29b4b24ac4a288c094c31a345304697803a007c34b4da3924a26644bb4da18b5e13742558b698bfa2da42ef4d9f87c61f8a418c831123e35fa62ccc591afd36761148be69b370c6c13c4d998b5e32fc2ff4d979826260a6cac5af1b2704742ff4d9186820daa65fccbf125520d648b811d106a248c2ff4d859b0a0daa6c7c31b0ee136361f183689b1716bc2ef4d898e9a1b226c3cc53071d361660988ac9b07174c0c44d81873e1f426bfc5af0bc135f65f886a491bb26bc2238833906623726bdc11d1af30d241c74b319662252a6bbc4a90d4535d62dc88189ae7201c3f44d71893617ca6b7c25b0d9935b62d985b5169935ae25686a29ad3050c6b3c8b9134a21a26b2c9f91376028c07180e91699358e30084f9028135860ed80e7027d206e4c9881a96ab2d540464d5f823a18026aec11d0721356e1a0838e9ab3039c1b54c7781d631da6abc3e5088d35561a183e506d120f641e806c9aa7193433d4d519666261a6a7c5af1a9b03ac2f04d4b89561a8a6a4c34710312d4e60786a2903320645a94d4789ba17f26a2c7bd01d635066a0898c9a87267c6a0cc1b0bc134fe1fc87e29a7b03ac1b5490589561a8c60685de90132644482442d8916155c267442b885a01dc215473b90121cea69dc7e31a73308c4ca4cd78b4e335a69bc0d50255108621184209a6b15742ad86b89a6334c4699c73d0fd134c663687e89a5f07b433c4d2d8fd21cf439f8d2c8e771fa439d87391a5b01f4695c4230fd934a602581449a4f0e8c692c1ef02bd348e20f83829a43) (ReplayFast.packedGroup 6 0xaea755c4dd1d553c5e2ab86be9da33b3476844b38a0a141c23d84b29e2b10043f14f1385ea0e32788c0e708020daa787c19f06d52116036894110893b364a98ecc9e1b193c2db85fc9e171e843514f0987c63c1e61087e09e0b34444b74f038c9a19da77fc7b307b53b6e1d287d892d71e5c2ae879c92a70e9440887d9074a20447748af91dfe2bb40248add0db61b845788af509ba33444aa8953133226944cb896b1db53c061a0811d072236943014eff90220e946594ee9881e1fb2758c1ed08e538fe3418af0809332dc02483a51dd132de3a6874f15ea2d6e19986e31d51206e40d800e91db32dc1ec4871930223b2231c2ed0719012652889db08c621c436e8ed5154e0d0471f832d1dfe1ea43ec8af70f8626144cc88af00920f8c206836900fa087426186bc80932d6c7588a79023a21c476a8aa70682118c36e8e3f065a3bfc3ec8af70f86260c4d288b9072209443d687a9064e29444ed847107b60f640eb81a3009201f414b84c3046e1ae439582ba9dff3ac453c8b5b10e2118c75b8af71daa2a9c3e1811d06823b7a71fc8711daa2a9c7588a7916b6047436e846308de11d41f181d71c7e01243ec8af680931f0c65580489d9f0f8c1ec4ec381be0daa5bcc46f16f20a6a75ec7a51b2521c64388b5b1d7a3b3a475c99311d53af62318dca8fdf1c2c38687ef15f1372e37287d890e32bc4231887106662bd475e8dca8fdf103c3f74dcb9b962bda75ec4630fad21c65ad8eb114f20474231846f08ea0f8c20481d7154e0d043eb8af70f8626144c1898d133226944a288af117221c41b48391009208747614eb19d7a118c02989db03de058475884709dfb03340d2810e9de3082c126446396b620442318ecf8bee1ee2231c46306662bd44088ecc9d8b084c10883d888d7014c0af446396b611ac36e8ed5154e0d0423183e310223b1271fc34105360a6410e825106d2314c1c8446388d63b5455383410dba118c5ad846d03ae204457b87bd130626344d28945117221c4024829904a20e4408e8ebd14f111ae5ad8af108d638fc1f18409154e0d043ea8ec595ee1ef44c289831332269445788b906d23b3c10e825105360e440298ec1823a29e271fcaf108d62d6c23681d710222bdc3de898d128a21c402482991da209443de898b12e6256466548a9978e364a235c6e50dc62bdc57a87bd130a26644cb846b07c6103c75a8af888d72d6c3728af70f7a26344a288710dc62bd423681d71d820126024805314f204740a1446396b617dc50c88a908d61eb477884631c7e3b12778c7a90dba286452889db1de21034205807d09861ae43958af29df7014c290446b91523b5455386dd02262d6c2fb8a191df6118c71f812d00a611aa77dc8a91daa2a9c1a086dd02262d6c2fb8a190faa2bdc3df8985130626644d288af11720e4412882991d9e014c23681c3025d3b1e63e87e091532d6c2fb8a191d8e118c71f8131039222a43d683da91533b1c2318a1916b617dc71f813103922d04553812d00a62bc4454811308d71f542354ef59332265c3f04eb181963ac2778c46d1c7e070c0984ecb86820e42763ced115e21a0c4548b5b0bee28643a7881115ee202c57c870d1d8e04b4097801d01361ef4134898b16e23bc2763c0531d8d22a637286e315ea22a41478ec09d8b04c40e483da9d832bdc3a787bd10163b143868af891531b9457b86e315ea2d6c2fb8a190e9e202c57c88a90e1a04bc0e881c30f7a3b1428a867691531b9457b86e315ea110452789d900a622a43df4b5b95da3b2c76086dd1daa300c5538af706822d6c3df89851332265c4578ef508de0ccc77ccbfd15e93bde12f868b0d953bd652889db07c6103c206840b06d22be403e821d09861f84779c70b0d812d6e36e8c0315ee1efc4c3898913522d6c1998eef99462bd25adc6dd18062bdc3df8987131226a4768874f14a2276c3fa864d16b61034232840b00fa3b9e2d1867696b711b40f381ed13b628645ad8a5107b20f6c76b87ab0c1613a405082b515e53b5e63f860d0b9e062a760caed14a2276c5788ec11dce2bdc6e587bf15ea261419986e3133211bc4cb83e3081e10342058af900fa16943f0870b0f3d372e3a787bf130a262c4cc8973132e25c476b8af9081e11bc1868dcb0ee13b9e3db87d78dca1f5a760cec115ee3bbc7738ed0968b2d140464ee78f7e262c4b9895912e226144cc894915e21a0c3a78ccb04a23bc41868ee70ee13bc65788293043a1a94773c70d1dcd3bbe3718eed9d9a2bd2775c2b707b13ba65fd8af69dcf202c57c4b5b8f5a2d6a772c7ab0c152d6e3d98b5b1dc7139c3074ee186a60f62454c74f0d0613d4135898513163b144cc89730e1e1c444a4897112b2332c668825104c2134c148821d0d4e126c23d84af0a3223b42c689810ee622a418e4ecb95da044c76586dd1daa2a9c1a08c0315ee1efc76fc9831dbb269445c838e96f30f8c10e836888d72bdc3df8341130a260c4cc89a5115e22e41c8825105320a5c235821d16f2058276cc4b90d713b3e1f184631d9d3b561218cc29d9728645788ec115ee3b5476587bf130a262c4cc8973132e25c476c8af91db62bd419986e308de0f8c3f0870b0b521e7a76dc74f1dad3b6620784711c7e070c0954ed78e1a1dc43f0830d07c611ba765ced515e23b0457b8aed13b6049c0298ed715f2))) (q (q (ReplayFast.packedGroup 6 0x14e424c49b78db21f524d9c70105b21c224d2c2d5048d26661a4825b071a326c2224993844e2e8a4c8c80b1a61008e4f780229303277c4c0497f93b625fa4bec9d312f925ee4fb897a92f327cc4bc497793d625da4bac9d712e925ce4e5897292d3270c4b4496193ce25824a2c9c7128925064e78940926f278c49b40a1937e0282498c9bf126124be4de892e808300bc0204037936a00da469c02511a526260198eb881630bdc0584059805e016202ac02f00a9015e0178056809f0294027404d814a0132028c0a500a1013e01c804e809b00e4026405180720142050c9b70141006e00d80a0803300640504017802e0282011ca2d0045260650e802292ff2864011497d9422008a4bdca35004525e6518802292ef28a40114975942a008a4b9ca09004525a6500802292c328940114945940a008a4a0ca0d004524de5108022926327f4011492f93f6008a04bc0970045025604a8022808f011c0114045808a008a020c041004500de01b802291a726cc01140998132008a021c043004501b6469806c801f234c007408d92820232412c9411049210e4b48842904f25a4413482192d2208240fc981103d22364c0888c90cb2604432485d9302217241dc981107524ae4c98960922b264c49b49079326241a44ec9931139222e4c9888a90b7264c42d489b9322226a430c99110c1221e4c4888691cf26644bb485593322152103c999040d03264cc80c891cb266449848c79332231a43ec9a510f9213e4d2884e91bf269449741bf91be06fa423c8df108d232e46f88ca90e7237c4394851928a2142471c9451255121e4b984868f4f25fc3d348e192fa1e9a443c9790f4d21f64ba87a690af25ec3d345c1922a1702243c8e5090d2156471848690a3239c243484f91c2121a103c887040d06fe43e81be81932154064484790ae0322046c8510119210e427808c80db211c0364841908201b2413c84300d9003e413800e904b209400748219042003a40fc81f001d33963418ce4970b00ec5c24b39807a2ce206dc0d901b5205e015881697ef1a0c5fb4b798d1a2de2778c3a91b9531ae36d8c6a9ddb0ea42354ed5901634ba091c03b02450c860548320863f02a418f41df814e077a0eec0a703b903c601480f081e700a4079431d81520c72118c02b046108b6015822c845f00ac11744e3807e138a258c02d096112be01684ae8b2702ac2c9404f804e013a026c02700991656055859480a3009c02840ef805203ba769c6d918053ae616a8ef091730e6c66140b1816222e2739c3971da9329e0238ca69a6f010c69b44f3808e13ca277c04709dd13c602384f089db011c27644cd806a133202cc04100b116ae05985aa821300c4084410d80620432085c0310215043e018810e866f02c419b433581620cd219dc0b106750cf6058833c83e302bc0f840558082015202bc04100ad2e560238b948257010c095412f808604ba096c0430259099e02282668263010c09844c9806a1322088c03102210ce60588338849f00cc1274265808a0992134c04504d1133e01a84ce899700d426544d1806a1342126c033049909260198248849700cc12542478066091a65bc0311df92ebe2ab8e72885b00d4216494b8db61f5240bc6830d121a2c007822f102e264444448b985a60ce227bc07b0865012602484f715ee2ebc1cb8aa7074629e422c894b1432294421a84370142158c2d088b8975f13dc57b894b1da63ae24c3c5370c61252e27b8eec917b165c28c44f7874a13dc3f7c80f0dc21f6227bc81109ee012457a874f0f6e2bb450c8a51086a10dc0508563149e276450b87f7135226244a588bd12f21fbc5538341175d1fbe1d28ed519862bc410e86830fde1a924b8c5790ce925266ef87f689ef13dc76980491432294421a84370142158c2d0897115ee3ae41d1839714f22a9c45ccbfb06820ccc52789d9142e1d3465b879d0f361efc56e86d70e1626144c3898315e226644c489a50d0625244d488b90d461fe41c6838f093e06f408a8b389d7328645288049086a10dc05085a106663ae45fd8a5113b61d3478e879a9d7310340f6847692e30e9475c49578b1215ec3ce47d78f2e15f43cf44f795ea3bb476983a509ee1f5c56e44f79da60e9475b8af10fde1a0c3a787f7135226ac4c489731296255c4b886a319a213dc3b74ed390223b4a791c0530a3d3c8602981609e3f0da4458c98911613c6e3278aee9da3068c2384ecd854e0c2a5bcc72b0e02155c35c4997839a0f6a4a9c5b715d901264cb8ecd15ea254c57b80490f82261c4c489a91da229444ed87f50c9a2de4206845f081601f42d3867a96f301247668af506663b4450c8a5113b611cc0f681e71e362de478ec95915e53c6e50c8a5115e61d7c3ae80a096f31e6c3cb85a70b420a1c03e80a1054e0b9a4cbced1132e3ba457c49978e9a3b3457a833312a62bdc3e089851332265c7688a5113b62de41f1840d08161f8403e870b0b4e1e6a5bcc74d1d9a2bd41998ed114a2276c23981ed15e625643cd88ed0b4e0abc03e49598e4a1c9c03e48af855e0f62024ced112a62bdc0248a1914a2276c7668af5066611bc23a83e30812103c206840b03de2a9c57c807d00ae0d043df85a7130a262c4cc8973132e22bc4ac87e106d22de4385821d0dae1e6c1488af10e9a094434e86ca909321240464f1985b2) (ReplayFast.packedGroup 6 0x772867c87b11461a345a887070a62430c10e836f01ca17640b98887010e433610282a0a0c30d0c30c8e79077e037c83050cb91620daa81bc229206e4082864cbe10fee087c0dd82f31779431e2ab8636a18b317c45d50c38d761afc36c84c8a18333546f550bf99aa0daa725c75909b6392c67350bd8b7217f285dcc95203142e662f9018a16f0c5c38a8770a16b00a4015836ea167246430250b192ca1c6a857cc1311f142b62d785fca1570f947ca50a98d06221a853cf310c6d429673c9093186d425e84b8630a1471c8435c50a1934a1c1a84fc1b5071d42763e08b22a1371a543da45458c46151431350998096140a84bc1cd0c6d42564218884a12706940668108a12306942f9508f918e235a846c25b0f7e2d24742508986864222649c34306d60efc1de80e50376324a845c7290fe142261f68f0ea10f154c41f5085843e0db2841c7290d7d35661a183ed1ab1420683e83bca0ff2e04367507d853a1c0a003c007054141ee1f887e1058a0ef283cc719132541de07e81aea0eb0ef41e0835102e530f612d8c3ca0e7290400b801b003225ca838c9851306231c5da83bf20df18643fc506d8b8617c2835cc7d0ff141a63a78af4a0cf06e405f8172a0cb13744cf506386860fbc6f587e10aa62f7c82e8195033e0efc830c36b20bf22c4464505d8c92209c49c505b833e41665c3836aa0af00644a250558436026c1335053803225e26c3c82f1b0e2f5a5efc34317bd3dee7bd80f0a0a307dc16082a0a09f1a3435f504d81be39e2825c029004e01940a050498a0e292a823c4c50bd541167368fa92087087c5a65041897e17aa81fc3431f520dac41380b9207b21ec0b9503b9d8617ba2e0c009001a170281ccb871f5140de072836ea0670d0c1f7903517c226a44d388b118be231c7f48fa91bd60efc322903310ea20f281ac34307de210c424887b206a37ac3f086450c8e20f45efcfa9058a2f7c45650358686266c4ca88b117ba0efc819c3431fd20dac072817296c716d45b150319702215a817c6831b4d322632b8c88a05b15cc2fe49278cae249c67344a19092128459a502b8e9e2ac2814c1131bf5409e0748144a04b1a0c5d25023816e0e3a250c83d0942206a810c6870d0a206a80fc5b30b6a206a80ec68d0d753e6612d8f990fed406e10882b8a03322ec4d3838f0ff231360898c4ca02f21f44a386a4a02b12ac2f15013877e40460b18632a01f12ac2ef87a11749403617782f504e5402e3e08985180a35042f38fc1095a20f2250c5b30942177a432c38f1e26219409150098b5a21f2803c0e50bc540167f78a54a00712ac35550018db21f3a7ffc68d13d53ff64ef8ff913853fee091838e9ff30e9c6594ff793ce1ca44f54ff5903a0daa7f9c6951fe30ab43814fef8b5e17fa7f6c11d14dd3fae2d788869fd30d0c1f68fe781da0daa7f2c01b002e01127f1c04b04f13f86346872d0d7d3f7e02585069f7708a43418dc30eb63eea7eec229170e39b27edc2290d553f663a78b2099270bcc649443b8fda1fa421d86329faf16045d74fd59f960efa74cc7ed0fd20b942e28e6f1d323f4c0d6807d171a18dc0668f309fa717142f74fd184b636ca7e7c68b166d3f3631d8f609f97232c4d74fa986863ea27e4c36d1f8f1e842ed86a69f8b314c4fe4fc391420db27e0c5b30b6a20627dfc64d022632927dec5bf103d3eee3538b350aa220fa7dcc71d00da259a7dbc7b70f9d3ed61148d71996232543538d7106d93ece2de88e69f63096412a8b369f5f08746aa4fad8d7a1ae417182469f572a747ca8b1e9f530fac7d3c22506d13e9639487e89f4716fc2de816d166d26b647189ad0ff13e865e387f49f3f20cc4d74f9d8ff23e6e12d8f999b5e3a127cbc6d30d753e5618d84449f270e9c3ec4f9190ba21e27c7c9a70fe93e362c6874d0f293e2e3e08b0c9f13171c25f84989f0f279c52e8f6916213e164f98a691ed22c6a7c1c0f11042217a7c0c9a91eff0d244434f7d82de2d327bdc85d10813de62a9883c9eef0d044734a5994b2006c00b8019126d3dd645689fc93330c6c4cc4f738962003c4774f7191860e327b7c34911cd3db61a188e69ed70e9c3e94f698fd21fb42118b4290cb21944264f6791ce269a7b2cb8d0932157c3f44f63934e1fe27b0c4ad0bbd3d7e3418db49ebb149440f89089eb71a0c4734f59920e14924fec3e513f93d5e15487049eab15ec2c2851e9ea73ce424a860e9ea30adc6e24f4f820e10741c14f4d823a180a7a5c04b04f53d263a1807d1e8f131c35f4f4586060c1c10d4f43856e25643814f4192b21c0279fc09f0b023cf638489b305713cee2c2858109313ce602380430c1d3cde0e8812e9e6b16142794f33813a1614095860e9e6307340c44d319a622c62743c0331d0d3cbe34a8f2d86aa1ed2795c77d0f0a1c02794c5c70d261ed2793c4c10a313c9625b85189e3b07440984efd86aa1ed410783809d730e0c1c483550491016605680589a631c345884c9b823a29f251ac6930d2a008a518c3570b921ed2516c33705be0b4c3814a29891612ec50a4a09803a0d5c5044a259bd61f7c3868aac944333543f04a1d80f2062250cc03300620e2250ac70113661d2a508c6bf134b082c4d24a0d84522ec2504c0ff140b0e141c182e1049128062e285390a62132c2f549fd868627ee114836893ef)) (q (ReplayFast.packedGroup 6 0x5828a8c65319cd453e01880350be945362d08d1ca293183c880c585194d433e24d85eaa0c7140c50950498156029482450618e661fa281fc723163540de3278afc99c721f467150358b4e19fa819c7331ae53f562d886229c430cc43cd4e0b900e1fb2045ce21000e2a6c0458e0b153a328c2ea89c514760fbc1a189a9134e22c462f88c71bd61f8487c83bd077e18f432286470e161c3414e8a95104e211454b90cf1531382e0458c8b1842280c4e28a3b07de0d0c6f590f90c8a191c41f8d11119226a41df912d17c206ec59a420581d64162045ca03138a28ec102808b1b0f269c6514205938a28ec1f783430ff226a44d388b118be231c6f587e121f20ef41df87130e1a0654422905d111e186c4438205045e0da25efc75509b2382a5dec1fb045d001e7108bbd1f3a001c5ef493fa06e2cd2045c3ef0686317c4638deb0fc243e48a483bf0e2602160ca905c800f452c8308d8707de0d0c042906320c2361c00388ad0115001e6f5864721f2191442288a307de18f41a18bdd176a40d41de912d000d022e8308deb0c8e43e46c38645104e24fc1f7863d010a0d0c1b585d9220240fc7ea865b077e00fc01d88c912321802042c089010a022c3299032a0c3361c8a590609b0f1eec1a18d869bdb08746f6514b8e9e2524897506187de0d0c8a5906120c7266c4ca88b11b5a2f745da8bb11f520ef41df912d043e06ec15088a3011a00ec1c7506187de37ac831864f2292285c8308a1aa297194c5f08c7d20c543260758140a07320447b54bdf9f3a298c4f68a2b20720fbc1a190c907de0d0c6f587e10c8a191c5ef8845107e259438d8a0d115a2f745da83bd077e1fdc5f0911183760bcc59a504581ca411281cca6314560fbc1a190392193266c4ca88b117ba2ed45d88fa9219140e657a8a6313da0fbc6f590630c9e41845804ffb90e624b25dece211ff640e45fe8a67145e27c41f783432222194c32a9149133626544588bdd176a2ec47d483bd225a087c5de51498caa194c1f783431bd643e430c86410c860efc41f88cb166a26bc8965111a0722ff45338a2f13e20fbc1a18b0d2222266c4ca88b1206a0dac57b80df1fa5444681c8bfd14ce28bc4f883ef068637ac3f090630e26191c81a88ad1faa44060dd81bd077e39444644fd587de0d0c819903f1faa44b281ac3ef06862f745da83bf225a2f840dd9034a16b1c343b7503987de2c7c4f68a631fba1f0481c898518be32546f587e12112154c858c84521613fee71083ef068644443fc89a9134e22544588c9918be231c6f587e121f20ef41df8713032a0d0c1f790b517620dac3df821f14ce20fc41e8827121e226c42f82a1010e022c188910105e240fc2c982790c7a012c7fd513f932a237c310510b919626827fdc16f02d203c2710ce2122162a7c89f8ffaa28f178c8a0cc1b11c144fe3268803076a450489f514583de19e27fdd141151a0f941a187f9134e231c1df89af106626a46d688b106d6111c8a280df032202e40d98a931cf22a4407581dd10fe21847fd5145a2822a341f283430ff2269c46383bf077a26bc41989a91162280c1b58e6d088e037c05c82c103ae450c54885af102e221a8a1c8030bea17bc33f86790f5615ec2ad87cf0a2216aa8a0c803138e28f47b48a98a27316bc548510b9c420d0c7ce9139228228cc5358b2115b60f948854c5598aa22b28a0c8030c9a0ed489fc6790fd21fb40d5913d85ca10a289cd13d22722c8289ed139221d40560759014a27706f4429c8530cb544e67cd8ca2a21f204488751378cf219fc2bd85aaa20b36a448c9104a26b302c2f1513390223e92696c811224a1b643e787a91d0e34b2887ca6513de3da458c4e219c422a745fe8a9a9f57037c2f14e219c420d0c7d5510ba21e42aa710d10b1c42427488bc9831f0b2d1c8754e21a22e38847c24f8796e2215a710ce211f0d44c61148276a25f02ac0548772a25b1d5c3fb4c6d8e7a31b2710c64d1c42108e21189eb1a5944ae0d4867ea253129c27e442388461a343948033006a1afa893c031006a17d44ed5125815e02cc33f49e39daa00444f185cb223a18cc0f38188a24700fc01d8600a243212441b804ea23f09ec13b82ed0641447632e8678a237164c88cc06d12252646313862102de05a431d8b4c88472f2c2118990a22f322c7c24f879f0e325c7ee511583ce11ca885c34322163eae88a911717fa28bc5338fab15b1445e1a18b1f1456298c56b83e50f7e26144c18c95118e2ed47d490c91aa94456888911319162b62889d0ab1f3e1fe2888cc8b163d3eae7d583e5221f236446b88d51162231c5da8fa91cda43261df90c9077944364fe8b06a217202c711cb211c464272884c0eb0bc5441e2e290469f572b641f28faaa20b1374881c6c90f4217f2880c7570622387287fc3f30fc543f638a90fb862e1dd287cc3f121ef1c543f04dbd99961c346de8ba2a1eb0bbc17a8278a1e70b3c3f050f187e21f82877c27904ee0b1c1904e1d9c3a1fda876c7f7135236a44cf50eb84b63a12874c68b04aa1b2a873c5eb21cb122c750c557099523ae475883f044e3a827f8c7a91fe1438e1f18e9ca1c3424c2f950df85420ef268fc6d9098a347c35e50dd9076210286dd0af09f943662d885dea17b135485e50d7898a434a86ac0df0be5434e2e185eaa1a302dc0915095a12a) (q (ReplayFast.packedGroup 6 0x3ac908520f89ea27ec8e487b1002a004c03a80110066430c36d86d30e1625140119213241e0dcc3d687b3002a3fe4799cf330c1a182469b809d09d93cce3d687b3002a0044799866509da34dc307520f802a004c008920f1289484e408920f93a60fe4906c31b23bf1d3c75251d7802a004c00884ab0bce24744908b71116e0db411489c70dc239140114bab9b7a008a4fdc7b11d0e279c8e489db0f5a0cfc01a802f002a004c00889fb0a3a1f54269868323ae03ac4e183a9074e25144e9822907f2096c5d58368a3af1a0c00a80130022475c72f8944a3af0dcc8e489db0f5a0cfc3d98015002600441d483a513a60fe41b588b11336483c8eb49fb8f623a1c4f391c913b61eb44eb84ab13f622cc45a8b711836477c90689c70faa48461b991c913b61eb43d98015002600441d485e7241f18f449b865d0c66457c306520d8f623a1c4f391c913b6275c25582290d4e47f63d085e2a3bf275c4fd88b1133622cc5b887b11d0e279c8e489db09561eb419f89bd136a00540098025002203ac07280ed13861f541d383a913a625141fc91d71fb6369c32287190d0a1a1c5a649fb8f623a1c4f391c913b61eb419f8015002600448ef80eb13861f541d383a913a625141fc89faa3bf0dcc19f8015002600441b583f918ba25f21b9c7ad067e0054009801113be47244ed91df12e647f44b4920d13ce0dcc4f7880d0f9e03ac00a801300221b7c37089d7128a08a4905836ca41b004c008801523be25cc8e489db23fa25a407589df0b5e1ec401a80330d7a1b6436d89d7128a012c26e811d1abe3fec0a0520b89ba012c07585af116622b445a88ff182632a42828d471a521634904c64d03ae19da510ca2106d548064cd87e086e7004400a801306e636f44bd51fd8026004400a91df12e647244ed837312f61eb419f8031005e01d490283a713a60fe48fe87cf240e008c90081d702b23c74098867d013a16ac80091eca40f1b4c8f089e6a40348140098011002a477c4b9837312f60e9c4e983f9075225148e4833f0f6201d4019831b089a236446b88b118be0da41149200a3fb004c008801523be25cc1b9897b240a0e9c4e983f9075225143d8880d0f9a008c74389e70e1a47f2902c011006200bc901c16123eb05740f28130a3e347d404551df86e600c401791f11386477c1d09152a3e3277c1a989cf2392276c0088013002a0dcc4bd833f00e601c408e91f1102220344e9842f00460fa450c838f073e36b44a288d91f2947c619f89df023a47c41c788c3002a004c008839f128a1eb42d787a70f9e1a0c4f386d92376275a900c9e719ba430a8ffc8e111c6357a8fac6db23db36f44f343738f5a200c3e988030fda0f8c3f4870b0f6639bc4ed89df067e0054009801106e625cc8fa864d23da279c6c289c3075239d44a24d858b5e03ac6c28d92a3fb08a418d917d11b211128fac0110026200c3f6837306ba00548fa8b8b126d47d60098011002a200c3f6837312e60cfc1f187b31cde276c4ef91ed13ce47d44a2822906d247ee45691f9976a47de32787f8a3eb16bc19f8015002600441d489690c9e38228f9cf350a3147b63d891eca3e31eb43e951eba3d6279a3b6c76d04f547be47389251b2547b600a8075006647ae34c8ff7218547a612d8944a3cf1b3408d8fb0a3cb1c3401151e39816177a8f0c0150026004437086df128a40bc4eb51df80e601c41a983a1085e28628eec4ad23b712945a651d9863625128ebc0150026004463a894106a634fc4b951d58e161c348e9c6bf13cd474643e8994a39f160431b51cd93960d4c4a051cb8026004420f840f06b947263d98e6ea38f1cb4395807ca38b096c3448391023e207a8e1c1050705470603c80770e9146fe30091bd9c761b328ddc25b2373047426e8d5f236f24b48dac8c3072546ce36f8520a15f13740258d5f215e1412249c4930af213ca8d8c4df09c22cda8d7c425084e01f28d6ce990fda46ae3f484170832157c03e519785c2465a8d4c17f0c6d469e2d780eb123e178a8d2c5a90a3d468e24484f2a34316a433f519f9336467673086a2a337239c45d48c5868223141b451998e9a1e5a8cbc1a70865465616c83dea3270e3c5b3cb67117546463d683db07c20b5c219518f87b60b5c1f04c518d06370c12d8c50a31b0fa44cc518b9e0a1dba8c4c1c10ced461e12186baa30b1a043d790cf0d45394e1a08e531679460e6c78cb112d923ae2c988eb121d46061fe81db089945fe3f087df07fa0fec2a5911aa2fb3984458917b8d4a45e63d18368940317147e99093140218da8bbc7fb1bbe363a8a1c7e90fda0b948a1807d0aba19d433f845f22eb071c0f85143835606b48a15173895616c47c3cf870d4545c6121872d0e560e041c281ad00f945be3438345110d2d2e1118b4aa2db0ffc38c87e0a2d71a1c1a288e69b7b1d3c3fb874f0d061c344d489a7135639846d48c5f1c362e8c3518cdb199636f43ef87e1225e1dc416681f50a9e0bb40d0883f108a229c447831d167a08b28b4cb4710fa0e3c1c68689022a459e08c8b38a2cb0fbc31e916386d6302c2f051618732330a8afc1c9025513562dc84d50c014576070834706d5456e1fc88b11cc20dc41b480e701c21e8c1a286a50d4e1c5c38c849f1699456635986b50ac13cf63d88f3ca2af130486951558032006c021515383de) (ReplayFast.packedGroup 6 0x16bc919404f8f6200d4019922f009e005400980112452260c5a38bb5131623fc4c28cb1067e1ecc4de89b5006a00c491b838f071a176c3fc87f717c206f47898b351ffa48ce2f9897e9ffb2d1c1c68015002600448f489bd136a0054009802500220e744b4825f203e45a22edd2330bb6013c03983ad23920a3437189db13ae12ac34186a30e161e6c2c684fd0d8e3ff291bc5db13a648a44c18b47246e263c4198bb5067e00bc019838f071a096c4e38295061a112c0eb8113002a004c00887ad0f6600c4017815912d204746208980a46f0cfc91ac251071948ce914900b8e9a2fb27fec4d3168e2ed400a801300221eb419f87b3071e1ff4089864d0bf6184c4c045db809e0054009801100e625e419f87b30f6226f44da8035004a00cc73789db1ffa25ec3e089851306301462f8c95246e1afc4f385db138e0e5c1d1897312d245b40758f1106da48d411186452015176e4f380150026004403989790f82260c5a38985192a3014658833f0bb621f48e592330c8e19143438685067e26f44da80250fba1c6434e869b107a0da42f188191396038c1cc89c2a397317c8e587de8bb70054009801100e625e43e08983168e261464a8c5f180a32c419f89bd136a009491d87df0fc61c6438b92390d42176c1b689cb06a6273c1f9900b04a63a1291cc7a1137a26d401285e70d4e067491c523b8f4226f44da80250c8a191c2eb86a30d4e1c6491cc2211ad948de91b922d13cd48de00a8013002201cc4bc897b0e163c1c3e0898518be1f7c0d0864513062d1c64a8c0519620cfc91a9233128948d64de89b5002a004c0128011072e0e8c4b9896922da03ac41e836d04463f0443e869f0bc548ce19f923313960d4c87589cea4673f6c11492318bba0db28e5cc0511ce1a6c2ef4ffd9ffa472a027c015002600443d9804f23c339bc4bf4e879c861fda50cc2571669013e0098011002a4784914898b1702261465887b1005e00cc743804f0dae0ccc37189e70522275c12884ab0d061b2c35189770e9a1c2c38182ff04d1013e0098011002a28644b99229130a325419f87b1006a00cc4a2804f07c60da4114922f93ce1afc916c72113d5013e0098011002a28644b991e1245226144c58c731d0e2514027898d1952325419f847703ae48b44b480eb1a520db44ba82290daa279a916d1e10026004400a8a1912e648a44c2898b18e63a1c4a2922b009f325462f8c05196200540098011067e1ec44de89b5006a0094019830d0f121afc4f3822906d20db413d83e301d603940768fc70fd625ec8b688e722d61a148108819107220f40278645201d3a1e0098011002a28644b991e12452261464a833f0f6200c40178e8713ce48844a2822906da03ac8a989c2a45707bc23b5221805e00cc9105229802a004c0088073243f1ef44bc51e1802a004c0088a1912e6274c90f83e307f247844bd5227845235f2912c1d3039a0f72911c1cf02ad487e0098011002a28644b989d3002a004c008807312f20cfc10289c3002a004c008807312f20cfc018802f0f82260c4c78b4710660e3c223811303ae055a50cc3531432273c1f1921f13a6486c8e489db002a004c008807312f20cfc4de89b5004a1f044c28983131e30144638bb5168e20cc74e83bd0fee2f84742838f088e11140dd82f303fa02fc0c782bf166a20fc2508c910c76419a90fd21d002a004c008807312f228641f18353139e107c4bd921f183d4886199829aa43f005400980110f66317c46387e31d3a058c737863313b618f449b521d8c9a486e00a8013002201cc459cc8b12f101ce45989cb0f5a0054009801100e625f41b9c811195901ce45989cb06e628641a987ad00e601c42208c15085d3cce7e08889045937f6341825b1d0a22ec45f8cb118e623fc5c086a304f2141c365870b061a16346fe4373a4361f3445989cb002a004c00883a106e6008c45989cb0736274c00a801300220e7c4a2831b24360e844b4833f04b60e3445f8c73170209e402589750db2332c4f3437386e61eb43d980151cfa3cca90dc8b313960d4c4e7839b13a60dcc3d6833f0f661ec400a801300223a1c3e789e7100620344bd802307d21c344fdcef5203122ce00a8013002227ec4bd88031165485e3428687103122ce3d688b30f9d484e114913491670044009801513f625ec8e487b100ea00cc45991eaa397472c3f5513589562e941b687a1226947863f58ffd8e4627aa459c8b313ae47244ed84ab0022004c00a89fb12f64784341921312d203ac90b8ffd0d45486648f85e6a42f0cfc4a888b7242b325c1b552138f5a48461d487d2a3c322cc4eb91c913b60044009801513f625ec19f8945045247844a888b7241f325c1b451e189563f6c7fec70b0fd122ce0088013002a27ec4bd833f0db21b9436f89e7128a008c1148ffd12a2370c38587eb07c60da48e588b304b6274c639831b04e53ff61b991c913b617dc19f8899116e0db40758ffd13a60c6c8ebc25b04e527ee00a8013002227ec8eb89750db21b7c5d589e6a3af483c4f391d7002a004c008880d1755475e1b991c913b6483c4f384ab13f617dc3d6833f002a004c00887d323c20fe44be8ffd074a03ac4a291d704521f747e186aaa3c347244ed920f13ce27ec19f91e1002a004c00880232392276c90789e7095613d44fd86eb1c8a0ea44a789691836))))) (q (q (q (ReplayFast.packedGroup 6 0xa54754830704d1030e01a80150026004401980231aa2279c3df898518be1f7c4bb870b209d02f605e89e7245a490a05ec341137a00943df89851316260c6588c5f192a23fc5da8b470fc61f7c8b684010e161c5c41e8e310f36163434188e7017a0db411186a109fa26d401284d71032030c1c740bd8d062d1c1a089b5004a02f41b386a7093e206412f838ca48700d401986d70d81310638f8011002600544bd840f188148a62e285f29883004400980151dbe25ea202c40511a3209c4684c3b980a16c42f1869f11cd278e1d192288e3f273c62089e30e3e270c00a8013002225e461d81ef069200c4017838f0226056238fc71f224d3a3e32788c111c6364a38fc011002600544bd89791d1e25cc1a48035006603ac61d838d24861c7c4f387330d821b5c8f45243802a004c008921592f23de65fe80228e3f1c7c12889bd136a00bc012803303ea08ac11489c706660a5437187c313ae261425586831962301464a85e30bce1a8c7f48fc11ef1278e0088013002a31044f1897aa267170c73750718d06368a4f1c9cf0692278c0098011002a3a3c4b99127100a40244b480eb20e221f44569214a0e3004c008801512ee44cc34189e6a0130e9c91449e3a24e201400a8013002216bc2d88981126e19744f14c41939e40244e59071188227ca838d00913960d244de89b50f8226144c18c5f118e2ed45a387f70ff22f841c7838d1e2606f404688a320e1490632287dea0e30d2483d804f00620054009801100660e141c3839707c625141de82530541402600a8013002240248388978a47f453c4bf507187de0d244de89b5004a3c1c3e089851306317c64a88c7176a37ac83d87f70ff22f8483890890aa6324c82e5237823a47c60759192a01320441af8349002a004c00891f1074a25140038015002600441d28945074e25a41a49009002a004c008894510220d7c1a4803518ba1f3c4ef87a9023a3eb41c789e7240f22ec64a8a0ca0130fbc01a8031002a004c00886d3240e279c4bf8a0d0be21a0c80488aca3e30fbc01a8031002a004c00887d923e2481c4bf85f10f561f4a8f8c35f002a004c00891f1004548a6018802f22a548761788848a3ab0e142278386a3a7230c1c851cd88ae19e28e4c82711a2100a620c04f006200cc6204c7984b631e43df4e8f809e00c4019841f070d31061cd83848bb710241ec404fa43a0cfc00a8013002248a44c18b47071e044c3d687b3009e48da1f3c7550cae1ff2027c013002a0044027897d067e48a44c18b47071e04744e18113006200bc0f78158809f0cfc00a8013002248a44c18b47071e044c90e898f1066261460291c913b6013c1f3923b23aa2602039c44b03321112027c33f002a004c008804f004648a44c58e1b13062d1c2ed8e8f243a0e3c8e691c913b6261465880730f6226f44da80350066474c3b7923f166a27ac8e98c41136a00946b5d0211ad5474e00a80130022013c01187b1006a00cc385870f23a50f9e19f80150026004402780232452262c70d8983168e176c747921d071e47341f389bd136a009441e8849247e2fb4914523f802a004c008804f0eaa008a747c3131e261dca2edd22913062d1c19f838d04c2487419f8015002600449148983168e0e3c08987ad0f6648dc90e833f2452260c5a3838f239a47244ed83e7131e20cc6098985180a26f44da80250bb648ec91e883d109215a4747523d8a92152c6c5523ba466111c0cd81971afd48ce0d0819d1afd47563d687b30c19473608987ad0f6600540098011024248da1f3c01500260044914898f1066013c011831907ce11124f5c9e71fee1afa1f3c015002600441f383f5239911a61898f130ee101ce0088015002625ec9148983176a27ac61f8011002a004c919894123aa48a44c28c5f2392276c3ef863d126e1ecc3198631030a14dc0508013002a00440398979009e008c8ea923312820d4c4b99229130a317c59e897d247a07bc91d87df2392276c31e89370f6618cc1eb83d313062d1c19f8031005e05840ac867708d2044c2c68391231609443a6830a97bf195c5ef523d802200540099233128247244ed91d52452261462f87df0c7a24dc3d98633030a260c5a387ad067e01c44b4915f16de48f291dc011002a004c919894106a625cc8e489db23aa013c0119229130a317c3ef863d126e1ecc319818507a61f841f18b3d12fa2634654898b1c361eb4038914512d2457c075923b03ae04fc08e923d9dae260291dc4730cf60c342c687749dbf202c3f64c419dbe004400a8013023e260408987ad0f6648a44c18bb518813b7e914833f1dbd48e6072836aa46f18344c05233802a004c0089229130a317c8ea87df0f6639bc4ed86450fc206844c18b47176a231c0278023067e26f44da802520f61fe48968be1071e20fc0de8b34a3ab00540098011009e008c3d89111806a00cc8ea404f802a004c008804f2222201c4bd521b9e262cd28f0c22b07ea0da2888c7b3002a004c00891e1243648a44c7883313062d1c5da8985118e325462f804f1026274c00a801300220cfc4de89b5004a44444a0835312e60fe469f8b3d071e0e341b48447033619143fb8be1036a0bd41678b54a22326f44da802507d21fdc63a907b17c20efc1de84470336191441f9110a45f3c4c3fb4ffd856a1c0a2edc7b3006a00c400a80130022) (ReplayFast.packedGroup 6 0x5640eb8c97088d01d605e89d308d2270c008801500261c7c4c08341006200bc03a8803100e25e401187bf1316260c4c78b81168e20cc1c7811302b2075c22383e3014216b45ca40a18c16134c3f88cd11fed01d605e89d308d2270c008801500261c7c4c08341006200bc03a87ab0f6e25e43df898b1306263c5c08b4710660e3c4bb811302b2182c0eb84d3088e0f8c3f58bcb0e46279c668802280eb11a44e18011002a004c38f8981068201d4089838f117e230c5c0898f01421824269921f009e005400980110fa60ea43da89450d0235ba050c34100ea044c1c788bb0f5e16b44738683006a00cc4f54075925611a44e18011002a004c38f8981006200bc0ac815d18fe183430881e50f5e16b403a8971014101d60088015002611a44e1871f13020d0403a809f0a7626fc4bc87bf172b26144c188e7176a2d1c3fb86c3071926fe04f835f002a004c00883a9128a26fc003894112ee0ad438449bf9cfa13b2495c0bd13a611a44e18011002a004c38f8981009e01c4018802f0e9a26fc0ac8c7f0c2224ac0eb81e50316161c05083030fee0f844d789cf1066355a4dfc34102260e3c6d689a91c6124fe184843c925726fc018802f02b218440f28b948e3f3ffc00a8013002211a44e1871f0bee48141d48945229e276c2d78341017a274c8f5897b24ae1fdc5f08e95125649641c6492b937a26d459a892b07f2009445d8dad18be325447388d9167a1f8c1b4893f224e1dac16786450e35496600a8013002211a44e185f7240a0ea48f4525787f20d044d489af24ab22c46d6883306d20e341369126a4a718f4327906b1a7d47ae00a8013002211a44e1871f0bee48141d48945229e276c2d7834100ea00cc12d838d1176239c340868323d53ffe00a8013002211a44e1871f0bee48141d48945068202f44e9830f04ae0e346d688d91ffe111291fc64f1b65449e1fc8444a08708948214fe787ee3f9a6b5c7c117a6111a45ac65709b217f238fd14f13b60054009801112f211a44e18341017a274c4de89b5006200bc01287c1130a260c4c78cb1180a2ed45a38833071e48ec089811f024205640eb844708960f8c1fc83f508c625ec3f688070fe2008c38583e7166a20fc6b58ff688d3004400a8013017a274c1a0871f12f211a44bd88b5247d30ee252881e88d3004400a8013017a274c38f89790682449c1f180310fda1fc4403870b00461efc4c2898b1306325470d8bb5168e11a41c78ef3023a260473c89db01d60db461d9251937a26d48f8c7f917c2214a61dcc3b1fed449e1a0801500260044102923e916b0fe4102471f86821c7c4ef811d23e2200c89380eb24a236141b5864d116a32a409f81d70cf1494605e8fff13a5358e07585af234e0dac45688b5182632a46b151f18022004c00a91f112f5492e37083aa923f03ac48f8d4ea3e302f44e983f90e3e277c08e8341006a00c42fa91f113b51c7e89989db01d61edc1a080bd13a61c7c7ff90bb06d549263e987cf0db60eaa7ffc015002600441f183f912f6373640187ec8e3f44cc4ed871f01d61edc0998341017a0d7c00a8013002216b42e589370c7a25ec40187d30f9e1fb41d583e30db61b941b589e713ae22d42558c1c8e3f02f44e980110026005438f897b07f20d04075836b1162266c69f471f8f6e04cc1a080bd06be200c89387d30f9e03ac1d586db0dca279c4eb84ab0d06179c48e892116e222dc3518dcd06d502f600a801300221c7c05e89f31ffe25ec910c40f100a1fb2708c5b11c22353a7ffc013002200547ff923ea0131b7c5d54fff8026004400a80330e3e02f44f988b912e60d0491089e7201225a407588112492275c925864d1ffe1b6c4a2804b04b64934089811d13021edc00a8611249f25c4276524d8282359c1c84fff902249242ea801500663ffc5cd524b902249244eb8015002600449258c6b128a493462e89df1e03096c26e8f00a49b00540098011249631ac4a283410da6008c3a7825b1b621fd2925c035002a004c00880330f521edc35e89df0db613744a2825b1e01492601a80330db2490e35e87a90f9d402605e900913e548860098011002a00cc38f80bd13e622e44b983412486254445b9221128a08a41b680eb2491488600a801300220e949108baaa48702f44f99243249340244e15247901e1b7c3ec52438026004400a80330e3e02f44f988b9248625ca922c8110fb1490e6de89ef2486271c1d292218dc24882921cdbd13de1a0c0758035005e0054009801104522eb45d284d312ea1b7c28e40bd8e3e013c0188033017a272c2048386817b00540098011017a48d64a2921b8f7e260c5a391ed86822daa89ac38f1fb706f43fc4c418e2e3f6c4f1c54f0fbd030e05c8170817b02f462080c313ae0d0400a80130022278c4b487c1130a32c46028c5f192a3c448f689ef0666486c4f3916d247e26f44da80250c8a03ac89a84ab107a088c7e085e2a4371f044c18b47068200bc01986d7246a0a528f6c3410f82260c5a38ef3130a32547888bb518be26f44da802521ee453c4ed8645107e1fdc3aa921aa1ef0ffc87b4ef382320e3a061c0150026004406180231de61b748f64ef3806a00bc01985210b1a36f43a789e71de6462a916c7c11b2e1802061c6e3006a00bc2d48520817b310401780150026004401980c30666204c05e89750dc6)) (q (ReplayFast.packedGroup 6 0xf7c3168706a3cf1f7c3f1871307e620f22fecba91826440c2fe86030eb21e842dc85bb23cd440e5d48c1322054a561cf83a100a94a4e206817f035d4a4634886be9f7b16f47de528f8346062a946c1a303114a2e331858aa5131fb43f48419195d47ae8f58b42a50f17cc35b8386a50b39844589283a2f21a9a940c5a90ce935de38b8d76a4ff1edc1b9527d8fee2f844de82ef166949ee2d488130cfd49e6016802b0d5549de027834b103d49d607f81070315473e2e291cf186d49ce51c80190036005c4b45071868241c2938c3410719124e29084930a3949be068810ca4db06b4084526ba1d62af2934c38501a23a2a8d6c31916a9004600891aca35700448d551af802246ba8aac01122a931b60088c6ca38f00448e35171802245c28a1c011228510ee008843a9fcb00447f24f4980223d227b4c0111ed13d0e0088f429ea300447a840978022025a7a0c0111e810256008809480870044021409980220262022c01100893ce60088f38808f00440234f5380223d4a3a1c0110e8537160088dc492b300444ac4e8b80223a2a657c011195d108600884208e77004439d4b9380222e4a5cec01117392d7e0088b5e80fb004403e4b5980222d625a1c01116852d760088b5ca4cf157c265526581be42ba931c64f0fe9498634186a2a4bf155c29d525d85ba0ce292dc1a70311496616a82b8a4a306a42395243868230d28fed1fd12f22fec391921f8e9e008a909c383070e0e7c12452058b5e38228fec01112622d0c40191eb884e1fb28a7c011229d47a632c87fc969712b42528b4a90a32f2426f852710a13ec63419133132647a47d851118c0215c42ff49939746264c8884fb19f622cd413982cb107d47a612c900d0d95004e2ff8013027d453e4058f68a267089c888c22116994306111834506d942be08e813e981f03ac60750838dc22eda814d0c1176100ce02580331fbd3ffe0e4818a8ef71dec33d4c0f8956303c4f74ff787ea08ac1b84fef82363fba0dfc16d037d3fbe3288fee9f4f1a8c7b8c5470a4d39be26e84ab2131325e70d8d8e9397012c4e54bcb87fa190c3f14b958caa1fe2073c40101ce0dc24f9c65719cd275e2db89d693df08a490987a31749279e186879893bf127c34286a693b70c3422249d78c9e17fa4e9c29f0b29273e41b804c9397135c28149c78b5e18024e1c631137f162438049bd836e1fe24dacc5f11ad26460f38676817b07fc0fa836880eb0bb422240718d1a420a027c34d0b6a239a01ac5070067140c2b38594806302dc5a6402f893a2d32012c4ab23fa352a00ac5af2375004e0eb8d5280230044009801500ea272c0178349128226444bd804f006200cc1c2838707c600940118071006a1f82038c0bd13a601d44e5899b1342326441987c1088a27cc18d839f138d009603a89cb009e00c4019838707c602f44e98011002600540178349128226444bd834b069a1e8c4de89b5004a01c43f1899b132a26846d48c99176a20cc3e08be10fee1fe4223844513e60bbc32681b703ae20344df8b350cfa206c2d486cd09ae275a038c0751396013c0188033070e0f8c1c28011002600540178349128226444bd914f13b618f449b89c313e60e7c1d0880d128a25a412d80710c9a19743fc89df135204746d6839280e30054008801312d20d244a087a5017a01c433c867503e216342d4818513ae18cc85785cb1301270e0088013002a01d44e5802f069225044c8897b229e276c3228647017a274c4de89b5004a1f044c28983131e317c5da88330fc21fdc5f087f9088e111417781b705962d524c8c04f006200cc20a83868c3b04741c9450d894a177a01ac70d222225dc34689e6805f01d44e580bd13a6013c018801500260044019802f117622fc6d688c3196230145c088d9131e1f044f98385070e0e7c1d083e3128a25a42238445061e0c6c18a81d903b627bc4df880d006a279c34186cd0c3a14344bf461d937a26d401286cd0d9615cc59a883f095a2f9c35182210aa6407c2ef4035806a00cc36992428a1b00540088013226639bc4ef87ab09ba1f3c36f8974805f00540098011005e236464c921f137e0e32231c63d0fc500be1c6802f137e27ca017c7bb071e0e344e18251022601d44e580bd13a6013c4de89b5006200bc00a8013004a00440198385070e0f8c223844503ae06d4186846302b21f144b483b3130a047409a8295180a231c47289812266276c5e5897b082a273c28685ad0b9617842f1893711ce0efc1de820108fe186430e82bf1321143689989db002a004c008850d126e16c45ca450d806a00cc32e8c7f223a182c33b87a9100e1f9c28686bf0dcd2f2e92889eb8b6218f42f049c3802a004c00889a91932487c4dfc0751396013c0188015002600440198385073e47a24b8c3f51f4d211e1fa83690e3f0b1c222446981ca211a050c5710d9101d605e89d30022004c00a807512f60fe423489c30e3e0d044de89b5006200bc050838f022605640eb844711b223544588bb506d61fdc5f09135016e2192050c3f9137a26d401288bb1b5a317c64a88d913522cf469f8369224e111c3fc87f717c20b3c2a9819b05de06dc5aa407588d2270c1a08031005e01d432680a10ce21fe4814815892571e9c12d8f70814301d432680bd13a611a44e18341006200bc3fc89a9135e36b4419838f0226) (q (ReplayFast.packedGroup 6 0x87424d86c0a67f007411e8e8aa67b0fe46e7533b86b21ed299ccc051b154cde1b48371068e03c299ac0e106d94cce10e9242a66326941ec532f8be60ddc3da532d803a0422633c04b18ce36e2995c6d317854ca610e86bca64f0fbc510532587d23e52991cb9f0ff14c86082931f873a0e1298ec3ef0fc14c6e12183970701474e8e9895ca633203c7c9531798be2cf298ac5af16654c4e80182710a0d4c46105824891a323442034cc199821462987c21d261b179c985c0df07114c2615b8702a60b04141c34a65980a32c453252e3803a043a955c39d020a3c82628c70d18a1449608c81429e170fec3f04e598d0e07d43524e3386b20f626f8c9850d06378e65886a29897312c1c84cb586822dba5eacf6b195a04225bec4cb14db007c0844a699ff204aa532cf0b0bbd29862d7887c94bb0b2c168844c94ab0b2418f4a518d061b2a526c24f043529261f1821d07012916388883c94731a0c47ec25b1c9e1b2a09cc3f91bc62cf2059c25b1d3d02be24884ec811f1c8c3f4406fa5c629b40378a51224a023c52692ab14d220345ea8a651b7a2972049c70b16f902460cd8446811f38cc72c92e314da29245308a4507d201bc52880b3015e19dc326808f14aa434c2e1849b0ff20d244d489af116236b447e8833260a0e3c2238113027232d4307408f94c2291452480af016601bc52886770c9a4b8c53687f9135236b44588093011e17dc3358fd301be0fa4048834914720dac8394a399be22dbc51c4e59a24a02cc05792ab14d220343db867714ca2954326874f2605298605780b30cee193472c8a6114aa4c0e3fa91051351298605780b300de29449558a690cee19349718a6d1cb22924048808f012639e406f87f5135222c4981806f14a21edc2e18a61260f0d4c3da530581260244047806f14a228e46f8907314aa39e41a08ec2a60741cc85bc3f91b21396689290b71cb14c062db864f1a8d435686a836aa5ff190c320883e945312fc51452fd8eca1c0a802c01d031101be0378a4994924aac892881114d129061fe8a3d8c8e1f8a056c3fb0f823c1c4c782cb10661132051c645094e177a037c0b3015e19dc32687f900de305c534406f815e028c05692e314da175405986770c9a01bc1d0815f02261fe44d489a7123240144728c5f148101be048808f012641cc03783a9147a4bee92b87f880df02bc056806f02c2057c065810e948302bc05986770c9a4b8c53684410122023c049865d087a296431e84631a7e31d47ea83e3148229140b18c8ea35b07742254f03862646b26b2c71506321dc2612cc251b15286631087df0a461c2c38049f9a39612c2051c0a3224926ee26e85fd11f124c65b3907288ff22a43fc40a39aca16bc51c92e314da17545308091011e01bc049847f0c8e18f43228a591e0629a4408880d1492299421e8b671482028c1f183e9148a0d4c1ed83d9030e042c1c3838304161f24498876d8ba21ed2051c11d14c227e405189bb1b0e317c3f0870b0e1a1c5452e883f0eda461c51e831b088a236446a8dad123232241c992cf14311db63b686d914992d9e07583f906822d9c5b74f039aca16bc51c80b3015e1f044c18c131e06364a97bc0eb06e14b3e08d86590bfd40b62ba902c9913304c5da8c8896eb174c5ba52b3847a0e1a23fc47f14ca42de4068e3296d31d6c3fb447f88fe42dc5268b690f7a29a436c92cf14b92da66b285af016602b495985210a3e126c2698b68a16f35942d7876c99f3012c67c476da566383223fcd650b5e28e49718a6d14c2028c4dd89851316301462f8c7311fe2e042f085df1a9e1f8c3ef80e90936154452082d10e161c340368a5d11de1afc10e8243147a11fc26e876c9c674aac534476d80961db4282447f896211fc23d8e329acb28e49718a6d016602bc048808f012629549558a69224a19dc406864d0cba299452c92f714ba16c431e92fb0db21b6c5268a3d0e9e1fd44d489ab123636a470d89eb0bbe43a485b84a7093a359297dca610ff24ade4d489a71236317c95b85de9a1f126c68752f999a627aa97bd125101a4b3c53252f599d219da979cc2108c54bc631e8dd2a5df0fa43f052ed82160e1a975c3fb08894b8e05980af224a200c5348f0325c54ba629c8630a5cf01440a252e589562fca971c8071ba22992416c20501d620b2970c49509d94b7e24a84f2a5bb0b2c222476b8e161dac3f883e308894b6e3918d72a5b3076422352b1830e0f7a530ca61015e4ac296bc26905214b563268dd094c329846748a68a58f1c3496352d38c7a1f7a968c5af1c7926d64da844694c34494530880d14c929865308a5d224a4b3e4018dbd14d94b3624784cea597061c31b52c989564b1e35192c596e226743ef52c3891e132a960ccb112494afe47392bd91762dba5bdc5b71ece47da06bc0d716f542161a29084990f2ed464352bb8b8e410295cc49b0d714ade24d8d0f0fbd4ad60af8161019604c2959c0af0c9a4ac60598676a55f04142f752ad8d4e1e8c1b652ab8f7a02cc0578983176a30fc33b52a98a3e468c29052a786661e5a750cb2d1d414a964d788330889423e1a48445211e0ef2951c2b70e0d4a6e1c28381035a4a6a950c35307024a7e208841300f94a761aa8691070a0e0435d86bd035a157c94dc2e500f92d5e34a86f305c62d5c6e25299856a0f641848702a52f) (ReplayFast.packedGroup 6 0x481e3c38674982b170c2e28afb28461ebc2d68c15160a481c56783e927ee2c0c3d583492821506e3a78b00a8231fdc3a68be128362c0440687cf0da62bf457f86830e06221c14e9410a8371d345298a1b13ba506c8408afea84716b42e185c5240e2b3c60a8b05134e508c1f485c90b8e26040f9834915f6190c32089a7118e317c4d48a53143627741df888720f605bc4208689103d508e62f8c74982b508c2e193f716061eac60a5427846a0e02a11c5c327ee2c0ca118aa910060e848a194258fda1fa439c91aea847170c9fb8b0310060d0c2e19207159e4fdc58187ab0b5a1f3ca1186d30dc22bf454989fd0d0631c2a11c5c327ee2c0c04583a92285481e2e193f716061eac408903928461f3c65683a51552481c582873b2285481e54983b501161b4c57e920724d5508e3d5942190221f4aa0fc23d0d7d50761f48c7525de111c22286410c864b7441f927ca7ef1efc4c18b47176a26142e193f7157a16b43fb8349071a1b0c47352ff93062ed4896898518be43e43fc8be10caa212459a92ff23cd506e46388cb134e268489687f921f21f8c32a86412833190c5aa541780aa1462a0ac2b30031504e14e821aa82323241de540f8f6608e421283869e8f503c21284271e8d503ea05940d98da1fc23c7c6770f1e19e2a05c7b3020e0e1aa04c40d081601f2a03c7f1280b1064a01c41700f94ffe3f687e9083231b27a3c7af00fa31b47a353f78f82260c5da93f727fd50063d78b990e062d7417285590e954ffe2e193fd99462c029fbc5c30b8a4fdc3e08983176a261462f85c90f661ebc9fc8b0527fa0f8c1ef83d903964a3c3fb87f90e9a193457f87af0f161c0a9fec7e115fe1c2c74353f78b8617242e393f713014fee1c08dc7070d4fe64039288a7ef0adc57f53f589ba193c57052dd85a24b7238fc2cd0e3d4fce1a5825307194fc615583d8a7df1d743af8016a7db4fb4349869512894fb6380870706061d7482b4b5781f217ba037c06f16ad4a560379294a53701bc94d52a180de4a82944c06f25114a76037929ca29f01bc8a7401180de00428d5c06f235546be03791ae98db01bc63651c780de471a8b8c06f22e1450e0379142887701bc21d4e9980de3a627a4c06f1e913d0e0378f429ea301bc7a84f4180de3d0200cc06f0031005e0378016803701bc00d474380de1d0a6e2c06f1b89256603789589ce301bc7384caf80de32ba211c06f0845108603784208e7701bc39d4b9380de2e4a5cec06f17390156037805480af01bc02b407d80de01f25acc06f16b12d0e0378b4296bb01bc5ae53eb85a247229f4c5af165d4f9e2d985b516714f961158ba327c70b441b453e1870a08d402153df820a06ac8e187b30bdd0596420816510994f76170824ca7b7069c0c553d98d1e1a444bc505380de006c82953d7903620fc1a28970a7ab1ebc2af85f2a7a701bc12191870d7a157c94d46078c0e3cda9e8cba9168e35bc3d18390a79f1eac82353cd901a39f29e5cc1723ed4a7e037929e9d7304041cc8eb890b7216c4404be397c61f023bdc06f16861c0a3bcc7790ef5415e037801b20ad4f26065812a932f074c4cb4cc999922f9a9e3c25b0d0608a43538947168e0e3286dd0db0c014f166d58a50a7871d3c71a8ccaa7831c1c380830305714efe0378019002e006c4a053bd8e021c1434a8301057147ae03791eb0fd13da603788051ed14eee03783a50fde2ac440887d90db62ab46de8ab5229e2aba3f7c3a50fdd4ee62bf84910a754ede010853505754ed6037853100fa05e431953b3846e3d129d8c35b06b225ca9adc1c926b51e2e33c878b0ced4ebe3418d4aa75b06a40f853ab895613f29d4c17f07bd4e9e1578702a74b014c95a53a386663aa29b7c1d326dd4e8612d825f04594e7e1fd831908894e764468230a73707bc33e4be3931e20cc4c18b47130a231c62f83e9069231d497790f91d0a0efc1de8553032a20f403a81fd17c5030e31286210376030a9ccc6e30f3d4e5e331866520e54e560948094a7271c2c2c68794a72301bc1458054a71f0ea4790538d91ce40629c5c9a70fed4e261a48394a51b0724069928ca70f16ac33a538583ce19e29c1d06b0fbd4e066de8ab0a6ff0b4c19a537d80de19bc0f689590f354dee0628170a6f31fdc63e92eea6ef12ac6725375816a20629b9c20305414dc603785390a6205fc0c3807d16ae025a9b7c65f20e54db6550936ba0d64bba692c3a71a494da6255936789ba33929b2c6df0a2d4d8e1a48aa0a6c347443ef4c51958a2b046288a8aa6bf2b041148a8aa6bb2b143868ac0a6b7034c0c44e4595622a9c7228aa4a2ab01bc00b9154a6b306b421953578dca145a9aac3410b5e04740758b6f118232a44718012a6a701bc00c801b002e25ea9a8c4f3269f147428f855b099d4d360298298a6970c1c7f2c06f1fc9001e1358006a2cb16c48b24d85868236127a9c7a91ea51d8e03781a500f91d863b0809f0ec523ae05588eaa4ef1e8c93b52c98d064b22899c02b22652d2e0158b4aa36300fc8d8516586864592045c35f011528a62478a289e7f162479f4f538f5e3d4a951c6952545433616290cc9f131a3c7c4501b85fe406a057c57f015d49661059258a2bf034c8af534980de006400b801b12f933160378cc49fcb00647f25347848e1afa9a2c87312414d0e1f1908aa683)))) (q (q (ReplayFast.packedGroup 6 0x533c36f8b11163a52be6de8b18a14f008400e94af0f5e1ab4267842d00f2429c31854af8676544428894e10d6a1b7436c86d52a1a2ebca8a94af0031545618483010e055436a8695150c9a074c00c8cc50602086c1aa951b8ff226a464c95198f82545e54e8ac7000e2acaa8ac63502f20064662830104361ecc31854e186765444010849b099e10b4a8780792a1a01ec00e801903120c2438086370f565384372824f06e610e2a89c8130f35544601084cd09921a4435a80790aae5436a86950f83a6072c31a550d803a00646628189060218dc3d9821aaa1706940c4433b813a0ceca84c09f087d541e1a18cf6aa0b037c5798c271635540e0ae815f0352043aa80caf50b5e2c02a7fcaf329fb178ca7dc5af15fd53ce21087f0a96b2af42d78abaa863142c304433b813e0d6419d94b5239e0f54a1886910d6a1b5ca605431a96a171419d8021093650c436f84cb00f6155c2ad92a30c621934a7994f9843a53d4a6cd4d51cc25362a79c5c50c62162432692a30dc2473c1e4835929e653de45c94f0a9eb26a43fc54f38dc2027c19a879b0f9a0e04a78c7f9135253be73094ed962253aea6a94e98d4e2abca73c229153150c6a18864d0b024a8ca6454e58732470aa18c33b296a473c1e487f102fe0f542e28021003a126c31885290a6e15dc26586e30cea204ca1894e1843a533aa6cc6a71621533ea6a8b1117e62c6aa5ac33b004252d436f86d3099952d632f833b296a008436a84c90aae1b5c35a869106b2027ca6c8634a96b10b495194cb00420cec216849b099a1b8ca6787af2546535431a94b507aa1d34a70821d0fee26a47308c990d4e538e3de8b14a9c30d64a5ec09f298152ce1148bf286770d6404f94b3297a473c1ea833b0d221ad4a6fc6db29810ceea5e91cf07921fc424d833b0c9a160495194d3a9a62c72a6ec39f284d534ea6a8d311632534c6f454d7873e0e0219dc359296652f42e291cf079205fc1ea809f013a008400e86310a5215fc265807d22ea144c37285ef0676083c11c87b502121f1c8a2843ca78f2c5c54f8ab508ab0d049e3433b813e0274173833b08aa116c45c92b5021152f6a5994d70db2197ca5e54db89ba2b9aa6cc3d52981535e01084cf085a13342ad850b29a3197ca6854d58d062c42a69c9a9296f3984a5b54c184ce086aa59c359013a530434886b52966473c26284c707aa0f240bf821b00fa526c173832d0ddd52ce32f94c1297a142c28894b329a34a8c3b0858aa97b534401084c9297a155c9518760a9a31ad43488359013e00842e586310c6614a41ea84c904361b7413354c1804253048e794d10a5218b42bb84cb296719d433b845d29655346a6085c5299f4a8ca66c63129971934a64c7f9135232643de8b1aa983197c01084cf0ab6530433a867708ba2052a63c65f0c6153163dc87b4a9870e041c3839d0215325e56a8c9715315306a5f8529280d52fe31a83c90fe152f601084c90aae156ca5dc4ef0b1552e62888674a96f1a8c58854b58c62171426784cd0ab6142c2c554b38a520d64010801d296218cc1ea83c902fe1fc440a87c70db21b943da820f286152c62e284cf0db2501c40a54af8cc252b60e28676a9574fdc82354a98a964172a53c17f035a0f7aa52c25b1ab9528e59c838c97572eac4b054a180fa14c47a0549f86a61c0c392895927534a7c9d4549d839e07241f0549b860a10f2a4cc1c901a604c2a4bc4dd0b5e13f448088e0a92b01e403d8430a92705844a58058a737204c9cd4bdb97b62942a48c35b07c14ba62e892e8a91f090c1cb8388a91b1ebc307860d0b0a4b8281ac8132069522e2ad867ea91317148e78baf0c6d521e3d48f4112b23a82a42cd8b0bbe16c457d548380fa50b477254818b5219f2a3fc6d727a551f606f8160a8f71ec41c25479846e2e6aa3bce1b11fe1dbc68784fca8eb08fc1c45473a7ee4abaa38c10520d93df60b48f7ca8df0fbc98e910ba2160efaa36c327052151ae0758a20a2cb03ac55b916515b551a600d8976a8cf0fe4223532989364ca2a32c67f0cc616aaa31c5ab0cfd518617d879aa8bf16240e983090031409e0ed9026a8bb1e743ca82df0669516e4468840a8b314e49e0545785b60e02a2ac31b1d49514e0d581f0a8a3006c00b80191301513e02a851ea89b4fdc2f7433985320a5c16d8338a89701f426385eaa89301e40d494478b5619da745ce8b021601dc1244cab80961f146558140979b012c5e6544585b60cdaa21c23d070951061c28383140a4564a16543f848a4a6c35f543d89d218429dac661276950ee3af83290f3150e61d18d1a8427084c1068294a86f16bc6d1543585f20cda894d23d225148b62d7922c9dcb04041c146119dca1842a19c63d0c4950c604f809d00fa062c29b942f06761d04173542f8f221e14173542d883a106c03e542b9cf2434c0d6855f00f9421e8438632a24f171461b90878c6205fc298807c80631b0c344803085970fe446c899b1352449c2238b3d1a7e0b2c93e819b210d50a66d688870d12380aa11c445103a0da2a08c80f1cf945d63db8c08817b19fc8ba867480630fe41a087f71352269c4d788b11b5a317c419838d071e34fc59e884706d602f40cf855300612d361e283c1069e0d441f983f116994ff611b86bc982b170ca1187f90c9a30549fe85c327ee2c0c3d5880d0f9e) (ReplayFast.packedGroup 6 0x171422e91cd0676126c184843506025454abe957f0f62061c29890e507be14445ab83e3253e17bc07e807d082e02f4ac086df0dca4f1c3fc89a718be1f84ac2870d15a62ab492b8a96ab0b2a6c56b92571561560640a86e3278e322c5598a9d25f62b628c2d5832a4e171422e91cd0676126c9748b75224e30dc318809712c2026415783c921ca1fc49a995810e061a046de80230dbe414c9408bf12309560604b80990e9a5604a17cbfb20a546168c286a70e1a0874a178022ab0711748e6833b085a543c9658ea12afa55fc2c4801b0c9a133404c88b32b031b7c3b2557f8e021c143d783d50c6d55f61848b2d012d3a8631886350f5e0f54383445d9d421174a9391cd0d5a545421f557b802e559aab4c6d30ec911768e68ea10d5a545419d845d03a63cfc00d92cd0db2074c5e9c0170036559a22ed1cd1d421ab4a8a833b25d24b3428886dd09861b6436a9555130e25144bc802308ba422ca7983e312fa1efc5e98f94930f174c4c38016aaab072c04a85d30c6511764bd894112f21ef44c788330cee19d40eb845d12fa0fa422352cdaae255542644ea19d420cec8e692cd2a4e10faa99cc8b20a551a62e2953d0c653a8619d91cd259a549c2e2830906020beca348b2d1d4214c404b851116ae17bca8580ff01fa30dc03e864d2a661b9412582e72a8a02f44019568aa8b2044aa25533aa6653cc21c5579a19626a2a99c2fb061210e4a898c8b277b2c54a998b22a59b10b4a879469143a55243188f3f0b124b3403d93bc943b10b450e801b0c6e133c3d7955580f64f02a34c3091eae4ef28e6c33b28d24734aaa84bf2912061c4bb55678c9a22caaaac33b28d21ad48e695672aaa1ab424d95790db61b6402c9571259610f445c89770ba2006caba86370c9a199c78e83d3196e32143da88f90f9605748ea557986764734a65957796ea53c4abacb752aa618c2ab3c09f06020beca9c8baf259618dc04b83c902fe12f4ab35573802e1604965556192ee4b2e2e992caa39b5554a7b91cca97f1d3c58c4dc986ae37228eacae515322bfcab08a80a39b10e4aaa94690d6a1ab419d843f013e54e45d795730da61b6c8e687ad2aea18da8e6d4bf29f21934aaa843f013e2ebca9c849b07364734a1684bd012e0d5c8ea80df0cba53f657987f91352246ca7e54bfaaaa10fca9c94beaaeb542c8ea94f8aae7555421f809f175e0ceca9c94cca39b0e24a85863688b311648e655718aae122c264556f86822aba935d26b152555b6a168386aad72b1c5598343077d55a607f80fd0856559e173807caacb2b240458ab4aac72af40458aa8aac3137484c555fa0962702aaed4b5157a2ae454591bb14e5556e2e895598ba625daaabd4b5157a364c5395555813a2ebca87554f86860f941df54f9955e022c5614bd997b22732a5fc7b50c6618c406c9552a8d30ceca5f85c52a4e553ca4481872aa618c4a7c843528d153e6a5f85c52a9e0ceca4481872aa618c432683c902fe0f54a93849b087a0bec04b84bb00fa53e417354698cbe51a2aa9cbaf09160262aa7d4bf2a4e53de2e294f6a6bf4d7c5505547a1ca18c2a9ed50b0bdd53de2f7950b2911533e1ce8382a97f54f421694f7299e0ceca5f950f0cbe551aa7bd53d067653dcaa7864d0936534aaa8c0170045553e2168b750c621744aa6cbab12f553de19d953d299e5534216950f2a52126c36f86e1099a13442e8801b091e01ec31b86310b1209241e9864d2a961e6ca7b8334aa9b10b4a658b750c6253c62e88976a99f54f4216833b061210d418082fb2a7218dc3188187079205fc1e980970fe2533aa6ccdad1ab5533e24795290936536425a807d05ce0874a9086df299d5366326954d29921baca7887f929ae26a410e94d8aa9b1e6ca65954b8f8e1ed2a9ed53d085a543c21f55498ba2174c04c4a1d8036005c50e84ceaa8f006caa1c01712ed54f6a9e84392a861fa2aa2c4510cfd550e22987f0aa83069c9ad553d885a0ceca9c86310c9a126ca9e94d2aa170334a8554e39352398464c86a329c554fe3518f8716e252d44ce92eeaa7b0bec18495292a2610e2a9dc0d322be542c0b055398ba2174c04b55378fa6115c33f55359a621f82a99cdbd163d53b658d87bf130a32c4a76552b899a134400f8a1caa5314442ad84d0aa23156c3cd50a780f201ec2174a4d8a161224266433b86762934a938019214e54aca889528aa571a4435a950caa53429c19d8a4d2a4e0064a4483c90fe217145d786310c9a05fc1ac843505f60c04184849b2a5254aca78d4d529e21b8458e8d310ff226a44d38e6118be1a8c3f0953195a60fe4556552b804254aca9694dd0dd6130403e952f84720b9aa96c6df0f36156c265552b8f9a1f1c77e5529949a171419d8baf2999429e19d8a4d2a4e429c00c4f0195362b9c5418f011601549e0e981cb186d549618d8ad2aa4707b403e50a7a14e544634a9514a14f026c52685c5003a5224a8585ee949b0cec01090a7149a1a4435a950d003206140e98635175e14c415b84c90e061b543b2550d86b20c14a70c2b10435293685383590676008424d84cf085a133403d92a329c2074c00c8cc50562543437286df2a4233cca888a4caa431934a69551f9a622c72a8ec3411c1154463d787f1079218daa86d2a3299553869518359297e18d4318818507aa1ebc662821b043a)) (q (ReplayFast.packedGroup 6 0x542ab13cdff0e055896844905cabff55c426492cd0e021c1cb008079003a57fc04e8764ac3f069c72355418cba5502847c31b211d565e3d6835506ae565cb0f562380fa588608385eeac3f025c5f155418b9618ccaa08610ac3b172c04e95f10cd218cab0dd4c70cc257c431956199282022c4b954c78a6e531aac5c7032696562c3b249918cc226421ddc3490775585e1fc8ab697c7414c00c93bf26a64d2401188d3125e2f8ab0acbd713913b460d38ed0ac272e046b75611875a055ab07c4dd1add58360c48079034613242888676a4a306b492842b980ee05f404b82b8ac1703ac6135189958e2a7458f918d15b1036e06d85c50ba6133ca94842d00f2580c8c45609a8b608b2b03cc27033e384aa92d525152d462606d85c5099e01ec03c842d0ba61ebc8c487010e0e57fc9e0518981b6171421685d3099e01e40c494cb0c69036e8c480da943b047c8d840db943a036cb0387f128d20f8c3268fd301be577c29891af26c6322c55995790ff1581e50e84cf099a10b403c85130c6218dcaef935b0c9a19743f4867102b2573e6458b0315ee2a142d7847eab8f032c02140dbab8e197c32e8baf0c6e573c267807901b60622b02c3b31409036e3dc80daa9c736145424a1da9c628743d785c50ba6133ca94842d00f201ec3808707278257fcb01c6612ba157fe0c494150b1218d250eca1d23131984aa386330a22462250eca1d2bfe33a49de55e3ac0214c4af087030552578ab00c70106061c1aaffc63128d210b25d5c01726a600645d555fd855257ec04b4df397e237caafdc263043557e61b58aacabef0dac5584df3802e4d4c00c89611be6008aafacb0515f22ad463b8a86abe708cc10d55f181361d94ae255ef81361d92ae4c1830129538e50e849b2a3e57242e285d3099e54a4216807929aa574432694e2abdb08fc1c055eb8cba3022af4cdbd15ad579e32e87b8a9c752fca7187f4ab7b56f4a4495cd0bdd57962c18baeabb71984ae9c65f0031572e3d785c5011e10b47954a1daba64b6cae98a1d0f5e171426784cd085a01ec38087071e564f043ae94150cc252e26e3d57f135128766e38a1d212e4394a91c1e724f52876aed95d32a461d343af93ef0eba00644bc8a1d177e51a2a91d5d30dda14446e395cb0982204c93d8e212a45578634a94150e05572e267842d00f61c0438286952b960ae2aeec695055a1c1a6e3cdc72bb756bc3718557099a5766aef85eeabaf425c29895c52bab198461b55c582f2060caec807c9b8f574c376850b0a265714aea9097085a1be42f78dc70cc218cc0d280cd26b60704308815f0f72565c08455d5ab8a574c37695d50982576c2f755d5885a425aae2d5d32b8a1d343af93ef0eba006482b905312c2096c5ed55c5aba61bb4ac1850b0676571426085ef28d2577c32685372bc2579434a86ff2baa5774132807d064a0c2aae2d583099e10b403c86310c6e1c0432681631c8e4d6c34087a90d2a183caeb93630ff226a44d388872b8a52d2aedc6612bb52e265c48be6abcb1c0caf094152bc60aa4aee9352abc701f415c80fd012d578608380ff00fa3fcc45955df8c62573431b55dd802e415c9df905320e62584ac38fdcabb718cca348763019a57667f98094abaf133c216807b214e18dc124950b070d575603c84cf0bde041c07e9363128a30f44bc536386824d8aae9d5c90b8a174c2679529085a01e4a6595d18c6a46240c455cfa9123f4cae6c1cd2a15572e19595129b7f2ed46df55c9a996571a8facb1b29f6309a504c161141247d2ae3c6312b7a10b2ae2c8c72b0e3a72ae1c22915695706195879aab7f005c0c455bd8c6251a404e8baeab770e6c1c155b98cbe162aadbc35b06b225da22ed4d508b9092e1a9824aab6b1b4c36f84caab670c0417d82e6ab630abc38355af8dae1b8c26551cd887a074c8e655ad96362abc90d8a98ab57457c308424b86b2092aad4cb05156a32d454355a7aa3e56963df89851bc62c42804c3532011568e1558976ab43545415787030e0e567e29b8764ab3b073c8aa559b955e34fc56a5599958e37ac55955978f6a3cbc1ab8094ab2b2014211559395f216bc58255918f5a0d541ab8f38aa130274a84558f957a0474539558da85a523aac5c21b012d562655d808b154d561e1f783e91545560e5648b23211a2a7aac0cac118ea2b4aabfcdad19321efc563957da1d62a72ab4d42d070551861849460aa87203c71055338036549e00c9542a39b02740e58baf0c7146165788c251629431e74487e29ef319f422b87d296af2be45828c2516451176a5b899a86770cec8e6845d16ae1ab435a95151ef212fc2e29527098a131c8639573013255ec36985ab0eca1c0c15783d100fa552c89585eea18f54545ba9127186e026415783c90e060b9c3c087649ef347345ab86ad2a2a117419d8f7903a655cc86386d90972559a863cf7903a611748e68b570d5a545419d95712afe162400d95692af53de68e68b570d5a545435a845d06764ba45ba8ea12aaa0264298957121861b547bc9052a0134a7c1c34b5788ba560c2e28b570fe2105c20c83c9218e01f25abd5832a4e11748c28b572ae6473419d957d096e25844bd900901321934a99557daa4e55cc32685c521ca55fc31b874d0b120f5400d870712ea1a043d487ff135236a46228f3928a12d5e8c2864d2b06) (q (ReplayFast.packedGroup 6 0x59bcb368636acdf58e427787612b720d4cb3786610c560f84ad18251298a59c6a9c82baacdf58e496583530c6a59b61e795a304a2086c4bb55a3a97e54165728aff29c3137474854c5a9c200628fac0d906a60cec10791f525961ad436a84c900f2156c03d86ad093658e4ad195050cbe19844bb801905620f8431594c4aa0b4b2c97686310cee16b40eb950506a60e1c1f18b1b1ad62b52ad1d2cb29423cacb00874d0eba19d46df8bbf20a54bb61a9840922c24bb28fac0d919e61ad4356833b041e4b2c1a9849b2b461bbc2648e7300f2156c8fa5637a5460264b3051f5902a58dc33a80bd0cbe4c7c06f91f52cc31c04b008764ab471ad41a984c3253e40241ec8c8f0ec6554e15795a2841f0d4c2ab842d253e1ad41ec8c8f2012061c3b182af0556554a06cc0d92c32083ab0dcac108aa2a2ab01c349158557662e295d8aba32c5c5908a9f28831d3c51c51059b7a2b02107c0d9041e3f4c88285c528821b7ca2b5441841e3f4c88285c52882515e87295dea883036488286e518a2083c26080d91fa60cec083807d28820e6ca16881106e611bc3d69456a88303641078fd301fe041c2e29105255e130428880bd0f8e599cb0d94c71e5e025c5d5420f841e036488284cd0dca1b7c628d3632aca57fc62849a3963a2c644d19534841f036488284cd0dca1b7c267807b00f210b4a94833b2882429cae89661041e0922a20c6e5073620441b994b90f561eb4aef86372882007479855d1885a133c03d8079214e0cf4b3082490416082400e87072c0657443b0865f06162eaa882d10501b2586640187e8abff022c55895f1951257ae12d95bd8e9e36c66d887f6a9ef1fdc4d48dad1af14416aff84c70b8a036436c86db0da61ad435694f72c3256f42e285ef0b8a270c27695eb2209578e6db8a88a20b17144e195f1186e193406f85ab1022586c33f81ed03de01f408480172bc62f8c3a683e326c6558c3fa89a911620dac8828aa4ac3353dcaff84c701b21b6436d86d30d6a1ab4b0c966b963a2b0c0459587156259a654489991545599e2e295df29122ebcb2cc09d2a1558662e289c309da5864af5c7b72bd558662e289c30bde57c461b864d2c32033c1ae82170e061d34ab187f9135236b4b2c91051571596604590eb151158662e289c30bde16acaa585c51386586c33f81a903e203e4acb9618a9ef57fc26380d90d6a53dc1cd942d07021eb41b954f7abfe171406c86d30d5a5964b2e94f6accb2b544cc8a98a9ef171484b94f6acbb58044e18ddaacb3036435686d30db257fc26385c50db659645d7809d0b0215dc2f792af020e07c433b56598b8a14dc2d596590f8e17bc9578107017959665188f2f2cb957fe06c86d90da61ad435690c32bfe5962b31d20b07de34f2b2cc0790db255c436d86d30d6a598ca7c86d92ae2596436d80590d6a0e6cb3083852bbe1eac2e585d302160e6c6828465256a0ae40af566380f21b6c36990a729f25986b2c965b070e174caef4c5198a22a82b2fd18d15a53c067808ab0acbb25144a0802312fa46344bd565b870e0e041d0810aacb31ecc31b90971c8d595e41990aaacab31d44cd96539b5a43aab28d06b18e9593e3d99590ac9b34e463a564b89da1842b24c7e32c8f561cb0b8aa09f3f0d5c4bc40db9f3e1fda06cc0db1636036c06c87e9100e4b32b22d62d0f7e263c41996472c8a2a2ab23c08b15463e5454456459f2a2ada06dc0db01b21fc4b2283e30d5a591c13586d72bfe171426389c3235e13b4aa09649145e2b1c5748b1f15662c0c3a7834309ba1fdc4d489a7116224646d488c7188a55ac1de87a102c618cc32686051fa602fc06f836f0582205ab24c5c50fe2586c4e184ed2a82587e3dc87bf0f6a260cb0f8bb5187e18cab23c7e90fe2591440386eeac8b1b7426186d5235e545cb1ecbfd2c59036606d80d92c7a590e36b8b1b1586423454c56418f2611d2b1fc19b089958f606c942eac771ef45f28fdeac73172c32e8630ac6f2054b1ac65d0ce958ce06f8386a3eb47d457953ada75a19e2b18d4bf10ed58beaaf9624ac5b2b140458ab0ac57034c021560d8cc218d2ae2c7ab212d50be58d92cda97e2fea15cc1d1039218d206cd42f01b61ab496680d90d6a0ae2a17c0db259a131cab380d8857317144e1942f0e06578415c8c370bde578cabd42b985723d2415495bea85f1d343af93ef285d559e3308c372b8a0704a8cc77d0efe19ea966c0db01b21b54356957109924b3438087071e56156c3ae94151b7f198431a81c10cf5036606d86ad01b257fc26385c51b7e583461b865d0f721ed4a8c85c50cba1ee43da864d1386559c1ae95e10e9a21dc57493031605559e7979566ac1b1714a9e551ba9b226a2a8cc0cf0bdd485608185ee9b7f1714b0d49c38a6e270a5f1c2a913230c8c17340d997c6036c36e85110d5a264490a94c701b2193432e87b90f6a36fc1ab951a9b7f1934b06951906ba260c6df95e0ac1b0d54ab340d9a98e036c26286ad0c6658acb0687b901b21ed290acbe30a22264406d84c50d6a1ab43d985d3242a565c29b865f2c1a18d290ac5d3242958ae261961d0b96142c35a86ad0c6650c430887ad01a6010cacbd4152b152f8e06d86dd102a1ab4a5c864d0cc2197432f87b917c61ed4acb951a97c7174c314960117c526fe29b89beac531d3c56b55f1abe2) (ReplayFast.packedGroup 6 0x53b6157818516ea2e2c170958b0d2a55323c0d4e3041e52c406c8455210e0abc31981850c6214dc19d849b0dd253b41ec88ed04961e0417354ed96ea2e2c1708b890d2a3d447a28018971325e44b98961128a1efc1148b88a9c70364a588455210e0abc35687030d6a18c429b94e305ce1e0417e8764a9c752c406c84550c6214dc3198185210e0abc356870326961ad45ba8b8b172225e43df8983176a1ab474354b1a9c603649fc94b0a97b098c18554b188aa0364a768fd7212e59dc1ac833b2ba6538ca5895af0ab601ec10780d908aa53b47eb863702fe19342198333163637fca8954b1a97a083c06c845529da3f5c84b967706b20ceca5883d91d8a269410c9684a9db538ca5e8455041e126caa386e329d9538ea5e80d92cee115419d95a71fae425cb4487f101b2115419d820f297a59dcad38fd70c6e05fc37390972d12105c03e84c1081e0f3c1f185130ec21ba424d801d021e193432f865d0032098ca4c830b051a540c0f894e2ad1319341ac8b1d2d1254d41f195d387b20ac4ae95689932a2ed4b43d4bf0fe9569e1ac94d509365a0c15583d9082e569c9de54e3a9322abc0ac968715ee538c58156878f7e26146028af3105a2a02a5ec6ad0d6a59dca1786d701b211541ac87b5297a3f5cb1c87b8a97b0d643189683175e0aaca5e56858cbe5312b41c6310c66155c0bf807cad032ed4b3fd4bf0fed59de22a80d92aea55867eb9560acdb115406c9087082e1fc2ae5d4e72b870d6c3da52fb8c9a55cc839935320ae4bec9a4555986b6539e4bc8dd10045534696587011bfe25e2a58c3e329cd47d6025811d18952e46155821a88ab0364107849b0b8a174c5c891f5099a10b437294b1254625cc4b08455128952c68fa85c5041e2e4426686e509362c445578455153147d62e28b910ba61ebc06c86d30db255c4b1b8b912c321ebc5c885c50d6a430c2ad807b00f2172c36c84ef2ae21b4c06c820f0676126caac87610b9617143d987af2c1a56e400c94c505623b141f083e3086618ac408867b03de2abc5798aff29622a025c8c5c5041e2e4426691f50fe20f8ca6895cb0dc6539e58d8aaf1622539c92154d181b217145c8842d0ba61ebcb1b8b910dd203642e28a4d085a54a42e9820f067625dc3b0960d2b72214400c8989050a09f418554b18682469a8fac5c5172210b4a9485d30f5e0364a5891f525461c0479589790e9a2efc33a51f5867603645c894b10b8a133c03d820f099a1b8c1278079149a10b4a9494d529a258348fa5553ab862a7a8fac7b30f5e47d2a68c5c5099a1b8c2e9849b12f225cc4b094b3128952c62e28b91149a10b4a9485d30f5e036419d86e92a9a58dc3b0960d2b722eac42882b104c60a1418551d592c208a49214ea5902619d25c8c6b50ba6172c2e2820f09362e442648079021e3a948ea8979008225fc4b9804312f626043e18985180a31dc4b4815903de075c4be83f91ad5475606c85c52ae25834264855b00f601e42e584ef0f661ebc107833b23aa47d68fa8433102619d432f9672a3eb58343d987af07b63b1431594c50cea1df4adc51d58b8a55c406c960d0992156c2e584ef0dde53444284ea58b8a2e44264855b0b9613bcab886b50ba61ebc06c93f92c1a1bbcb1b87612b7225dc428c7b30f5e21425c8c5c50ba616b424d8b911d4a25e4b36897e9d4b1b7428985d30b5a083c24d8b9112f225fc4b98043184e03ac4b4815903de0eb4a814b918daa130c3d980d906763a9432f86610c562e4400c4ea58a221ecc06c833b0cee19d4a58846503da554a4ddc2b707c1085657f8a5f144e2b944f48a81153226ec8ea420f841e47d47e980ff020e0cec2e292af01b259fc679967721ca132caa3909700f6156c32f82152a9a1b844068249117202f210ac05719e60d4c951801905620f641f1840906fe0dec05e880d2a961bac58e951f042a0a4458c830d297e3a92b3bc35309821b7cb3b567f86a61ab435a84c70f6a1f2c950567d86a61024a72567b8c9a59f2b3cc4c72011554e9f8807ca3eb083c06c8cf3067617142f7955301fe4abcb3c91f521ca1bb402b9547212e58e4326865f2cf659f64bc897512d2260408e8e96acf70d4c11a80190562098c19483d906f60a428fac5c50bde03fc0838353098247d2b3cd55301fe041c1a986e7098259de94f807d07b20aacaa6555381fe041c1a984c723eb4a7c03e955307b1214600c82632989083e06c833b041e47d426784cd2a52293403d88510dbe1b949658cf306a65834aa692a329aa1d84adc8bab05620f641f18409067a52fc18582510d9657444aa8c5f2a6959d610e86aaace70064a628f4505f21e6aa66c979012e026404a8df290a3126c06c833b041e33cc96591f5099e1504b1c960d299a133437188512c722c445798aff0b5e535458d8af315fe1ef44c2898317e6581c6588bb51826322458e802b0d46448c52f87191d2a59be5b48b5490a3185495193ed12f225fc4b0803711a624bc4bd89810d0630943de85af17e6191c4c2898b13062634113884100da239c5c08c131216214493b54cd81b20cec107960d23ea33cc526952925960d4c374954d254608d43b095b92cde1ebca66560d830a5832b37d4c504c62eaab36c0df184d47d606c833b041e4b2c1a986ad0d6a47d436986d9218601e403d855b2cb64b2c1a996392c6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x575e2e8801b030a18e26ceca9d162a367455954318f6e50c2ae9cad907f22acaae5c1c30cf156d63e38678ab5f0164b084b578fc62d5aad1cac72c9a2b62acbd29f06a6596aac5cb1d2ae7566cab0d681132954b63db8608aa57096c54855218b4256e2a60d00906a60b54a605511808e010c30855058662502417354fd8da61b7c26854ed84b62a6292dd40907b9115623987cd08d90cee55c90eb151d036606c801f0ba2122c247845524b60cec318525b8fe21fa431b90972a960f3492d54b7a9aa52daa74c65f0cc2006aa73cdbd1621534e57a8b011b0a2a0a798c35308120e6c768433b81b2122c247820f08aa0cec326849b1e621b6ca694f318cba126ca9084b9297e2a6412d95049da30f6417b846e9d9b2c445728a9915fe2abc5798a8117ab16bc6074991a812264403e4a61865611ca1e5ced11e610cee22a880d0fd2036422a833b0916174433086df0da65764a95863686770364330865f00361154406848b0ba218dc0bf83cb0676123cb0086d30cba1b8436f864d0042126c766866f17aa134403d824929ce07c453083530742281406f94fc94c310cc1ec94d5067e2c44a748af315fe29844a354e7901a0cac45c879b0e9a539a5eac80d003e126c25d85ef00fa0c94153879b0e9a2f540f892af29cf53bc7534bd5a8122f54a71c7ad07b13b3624585d10c6e05fc330865f003620343698ecd2a5219fa766c80d0dc2008425d867f00fa09943c9877f1d99115606c848b0ba2115431854dfad0e1e064d489190f0153462a987e09abb357453c54cd954e08a454854038fe212eca0147818f022b92a64c3f91b4d530694f83d8a967264412583d8a7e3102c4c8c2a713212e265678acd1387365453a49a396362b9465f878195e62bfc356c5af1a8d0f2e17b83ca88bb15ec2c4879a88ab193406c848b091e083ca6443cb854e0c0ca88807c841f174484b89c32c02006a06cc78108aa0364107849b07962e241f189a30c6218ccaba96831716155c5d783cf082e0b84ada809f0d5a551ca8f86e5278e1174a9a46ad8d5a537a4d1c7812c32268a97dd2fb155d4fb66db8a969c931ab43da49a381b211543c08b8907963f5c31b83cd07c655841e7864d1c92268c35686b50db21ed410d87b704a2568a97dcaf323ab2bfc6c28a809c930f2c06c820f08aa1e045c495611fae18dc1e783cd02fe425c965864d09361b4c36f86e12b6a133403d855b0866093c4078e49013e199ca6087a91ed60852724c80f2ce61ea47b58109821217ba5c4c3cb08aa036419d8b892aea5a0c1ac93f097133f5c84b956106b2574a1e5c78108aa036497d83cb16ea18c431990872cda2e2c0c283cf05c2155cada853717121a54acb4b898aae56d429b80970eca1c0c356954c87971e04b0c833b01b247545c492fb067603648ea93ed29664fb419d80d923aa115410785570b0218b4724842d281217bc1e581ad23221ed29f6c33b01b247543c08455041e1ab436c89c329da55c41e585570c5a310ca04958b23212e2697d878108aa036436986df21ca133431b83cf0e0a1df40088b88a5f7115406c833b1dd64fb43f892fb16ea421c04b8099055e1d9447654b187ae1c1a97dd3ed0676036477592fb296252ce965954ca96318b41ed835b2a994bee9f6833b01b23bac3c08455041e1ab436d86d913865974ab885570c5a0f6c1ee835b055e0ad404a807d066e4bec7e9881124a14fb619d80d91dd61fc45c4c7810da6036436f90e52596258437089450936083c4b9822917ce254444c8947176a026404b84552a8e193484b87f50e9a4bec12d880f04e60c34a964781a962115406c833b0f0247545c493ed29ce39249658637012e02641e787650e094fb6a718b8906760364a58878123aa126c9f68e490fe24b2ca6653ed971252c422a95ca97130cec06c94b10f024754326845527da2e24ad78557259618dc4bc83cf1bfe1c125c4d3ed06760364a58878123aa538c22a820f17114756951862d13752e261f18b891c924b2c4bc897323aa2512724c7b10c5a39225c4c49b29da10b4a76862d0c9a589c1f082b50dfa2e24aeb9572a7db1e0432694b101b20cec77593ed2b5e155c96588b29dd70d6477553eda9c61e04a5880d9041e0cec24d94d10d021ec41ec83db132e1bfc0c393ed12f225cca598960a9a3538c3c094b101b2083c19d864d0936534431683db06b62e22a71c7812962115406c833b0d5a1ad44e194e30dae59dca73d4ed0aae37cea76862d1376270c32683cb07c20abc15a807d035a539c6f9957287970d6c1e592fd812e4bf2b3bd6852ab31934b30862d2ab20f6aa71c6b50d5a1e04a58845501b20ceca7196770daa59ecb42c359056e3b1410d567b8c9a53442ab862d2ae20f6c1ee835b055e01f432e92152cf559dea5894e308aa1ab4ae5c9c30f02193406c833b2cc218b41ed89bb0f5a572aa71c6ad0f0252c422a80d90676538c36a94ed0aae18b4ab889bb0c9a59dcb13c35b0796589c4bc5677a9da18b41f082af2b4f01f4ac5c1ad0bdd53b631b83cf0e0d538e35687812962115406c833b0dde144426194051386598431694e313770d644dd54e38c9a572c3d683e1055e01f420681ab102a19fa6f9c1d101b91e06a58845501b20cec24d8b750c6218cc843966d0aae14dc0c282af29c61e04ad794ed07b20d644bc80971be5) (ReplayFast.packedGroup 6 0x32641f7931d2daf1c2cb675697a44a3b74b21cbfd158955fe9668eddac861c8434686d50dae4894b59957f0d7e0874122823d278214c429c807d1dba2a745748ac712f2174c1ab817d01f61ed406e81130f720d2412d8125150a012c6254eddad6655fcb2187210d1a1afc1229225047a1b5436b93c10a6201f429c821d2d2e3b743dc908d128a174c70b56d58b8a5b4a76ec21d278214e4298807d2d2e172cb6a894506920d5c0be80fb0f7a03744c181131db95b569e0853100fa14e410e908d2d2d5b4e08385f2ada305f4319569795722a2c4a085d306ae05f407d825b0f7e1ed406e898b0f7231cc0928277009629caabfd2252c861c8436b96972afe2c8a281c8291226140aabfcab3158e0d0c1f7868d2afe5b3e46489a91c870ef43fb829d1c855a5eb2187212d2d5b2e0de96caad9b0fbc1a183bca38b1a2c8e256cb836e050a281c5030a0a15242ca56c983b62d52b63c5c5255d590e9129642ad8b1d8c31956c38a8201f2b59c6b101b1532e56183ef155d48964d196b30e56471c39694cb244922ce1ef86f71165532e0bf8353253e0f7cb6086f70c9a22ca912c9a32d66471c0bf872d0e56532c38592250dba5b1458f8b2315661d3c91a96c2ad8b05fc3e08983176a5b1491ad4092d82193445986f70a720f7c508835924695b160bf88150ff21934abdd6c124b706ac33c522582fe1c2cabd8b1f16462acc3a796c328125b0432688b30dee14dc92d9225086a5a8ab61cad92d7b34e459e557b82fe5af4a0496c10c9a22cc37b85370a72496c1ef9225086a0d64abd48b3a59618dc3d985d107be0adc45956c1a10e18d43d986f707bd5af63df8983176a20540bf96bd0dee14dc2d587f90c9a05fc84387b307be5afe0d5867aad7b30fc31a56bb88165ae616c83d8ad5f269c62f96af16395acea65942ead5f2abc59e8ad4a997268c39087850f0e532c33a566d8a7a4b2aaf3c499012d55661a08aa52c1e2a22958c32b06150aee00c82ba937f2bac26e8b04934703644df89a30d1a1afc67987e9256237ccaac908b083201f429892cb2c6d5566170908aa5631a3436b877d209f269438149a39636413c95880d90dba1ebcad68b750c9a19742f589a2a5632c6c4df80d90d7e33cc10e904f046e09043f487f107c6106403e92b12d1a0d6c2e98b752bce1ed2958c5d12d3e14b43369158a09f26fc82787e90fe2202c1f187bf131e20cc56a8b191f2a2a62827d3f9137d28461ad92b0937f0364508966d0d1a5acc82789be9be71744b5749bfaab226fcb5a8df2ad6f4a7c1ed56b5aa2a074cb5156b38d1a0d6495182b72d5a14c429b8703047601f43b2817f2a2a26eaaacd5590ba25ac62e98978aab35abc5ba8978a09f59b43468a11209e26fcb3085391be654540e980192af537ce4df96610a7218b43148531137637ccaac504f8f7a59b43468a1113062ed482785d10ba658dc29b862f2d620adc4dd87032a2a1d92b58c5d10ba6328c011504f81b22844b36904f0d1a2dd4b58823b210d5ac606c96af0132025c3b28703055e421ab57c53909321c042c39660ad5b4a8c15b821b0a6e1c0c183876499ff33fc3fb56ab89ce1262b54c68f12ed5a9e2e8969f8c6618c40bf852d00f95a369218972acdb2844a1755af8b8a17aa59dcb3b0131520e2058ec517214bb633a84650ced2846976868d1ffa5a6436b80d92b5e2844b51818503a626ecb368353191e463ca41566d83a61afc5e9c9a52cda091a508d5af25da1a3436b80d914220d4c35f8245047a2f4c4cb948388264a7ca5085310efe15825e9c68d1ffa5a645e94bbf8732520a508c68d14221c0c3a68bbeab5f4bb43468ffd2d321b5436b80d92d3e5a8c0c295af06a61afc122823d2d52172c9da8638ab5f1a34b4c8ffd2d461afc0c2868d043a26945a887072d4e14c4123807d06b226eca539127293a10dc0e295af2d195a9e170823b07be0d6c4bc56a3802e414ab4fd2ed0d1a1b5436b80d92d461afc122823d06a65a9cb4f96a9ad5217442e98094ad531ee4621569f8d1a3ff4b4c87690036005ca28892f128a25d401b84dd0f7a26144c58983180a23fc5da89f3210e171474a969f12fe1d343ad91290e025284414862f0826244c4e98505009649cc0f58101035d5a9e2e59086ad4b16bc70056a3ad2e4bb2b50c74d1fe55a7e4c5969d9702267a805d00b0e055a6e3d983e09ffb1d7c7fe56978dae03643de8983176a5a5ab4cc5370eba1c02b4bc68d0d7e269474352eda9964bb2530c43514c15a561229008864321244528320a5db4bb4b49c5c501b217aab48c75b0d915a3e299801aab5b1a3c3488976a7b3323c1ef830105754bb65ba86d727b23a942d385a1092e05fc03e95ad048a4bb2b46caf7153a2ba45598a852d130d0412d8c66ad0b07bc3c7567b9c4201f29eccb750dae0364b3d96892d0a0d4c06c968d27b21ed435f85d1047a25e2b46c6d70daa5a2e5728aff153213743e18c3d13161e8cb09568996ea1ea43d586bf0c6218cc0bf95ad048a08f403e852d12ed5a1658d87bf19322b54557968194be289c4f482cb163959ee5ba86d501b2172cb1c8633015e05fcb3d83532d02184cb1387b4ad031ea435f8245047a01f42969510acf71b5cad65677953e2c8c90d8ab4ace70b84219523592e648d44bc566d85c20f72b13c68f0d22010ab08c39b1409)) (q (ReplayFast.packedGroup 6 0x36761a0888696af1a541ac8f508b4b169418e86ed015a44ec5ab8af716462c543418a9d287e2c0c2d787f91352398483c968d15662c543418a67145e27c44d489a71cc245bc4438c5f1b3a0d1c51e91da96af0c740568a9d1f3a2c525a7caf716461a0c5338a2f13e22c0c2d78b570d060b2c458928522de221c1b884a5068e2d3aa40d2a31dd614c4a04513b8c9a2a7458a85a922763e7440997030eba1d7cb5181e729013e7655982291646574c7ce4b57895a1914b468b3116ad3e7656c8a67145e27c46e78f9b91620b2a2d2c0d92b5e169247ec75909c21b222d2c0ad063a2c543418a9d0dda23f42d24ea1816626a247ec5a9102623f4330865f2d461d7cae048fd8b5244ecb81874d11f9169654e8ad90b4a3a847ce8ac69d4316a489d929f2e223a84330865f2d465ad415a86950d2628444bc45a59f36169489d4f9b96462bdc3268ea1158e414c32386451f365c7e1f48a67145e27c45f087f70eb65b7cb8dc8bb21d55c6683c8b311e155b7e65888c720f2211441f88a3166a06ecb2ac3c126e60efa829d655158d3a8694f971106a62dd49748ea112f214dc34a82b71ffa0f7c0c29052aa5f0ab4a9756ab8d2614e4b5540adadbe02b4b8c87850f0e5c6c4ac523582fe48d2b8ec5c52c415c6e33f81a91fa55c66b4980acadab5b5403e542f814e02a422545ed8b8a30dc940878f298e4ba43c2877d1026068c0e080d9285e07c4af085ed01f2011a82bc01720ad5c5e2b386c8ae2b46bc3f850ff8c8e43fab89c75f065610d49be8472815b02b46455711a53e0d4cb7fc3db07b205fcb7f40adadbe4b6c056570fa01a1fda89dc72501b25bf2056c0ad063a5b7c376913b153e2a442d48a3b14062714341864d0ed21efc4c2898319622ed46dd96fd036e2a347189702836f1efc4c18bb516d2263c419898513c6317c5208f0b108a20fc5f088ab166a0c7c0db844a9e171c6478549f78d2627da89dc7bd015a262c639970722755c363a68db6ae1709643ad8a50ae13154c351570781520294b82c25b04f15c0e2d488132e021c9c71057019a5e01f2b7fc2af00f95bf639296faaddb263c419898518be0ff404887e293c7317c658871713c6498289dc68313162e0489d9185807e00f4366513b93062ed430a8be10d06262c5c08b69168e44ea4cfd6e710a502b618e96df0dda2a5c96d87bd13062ed458b89851316260c5c08b472dda2da434586890f4218548c280ad0aea267a8c2c7a3037a1fdc3618394815b16a45788a2314b6279432684f510a62134421918510e2207c442806700d612c461380e314fe07749cd80ad15a55bb63fb875b17c216a44c78833130a1934b769185057a4bac56988130cf252e40f6895900fa5bee2988560a5d70c5497556ed8c9a5bb457e518598be30145788a2314b62794b738645230a5be62a887deadef21d440c817508d128f62008a3c933f15c44cf56dfadbe322ab7ac7bf2de72614b78ccb12ddf56bc6ddc49b1b760362988c2d526215b7e18e94d50f7a260c5da96df15315bb64c18b4713162e0412d86cd07265bae26996e982261842b73c659166a20fcb72c64724661f8ab6fc98b17022da44c18b47144e297c30a8be122755a3625687170d4544ee12d86cd072617ec89d5657900e5092b22c8132c6b07bca40561f900e1fcaabfc1c1034607c2a1fc8130b5258d27ddc7591f7550be2e28c370b524a043c787850382068c06c81f10a32053c2f652d780f650fa4d1c5a700f90c7618e96b325ae268ca17868d0e5237cc35f961f163e1d3cabf86dd046e090457489792782174c298908b00fa06b40d387f7245218cc4d48af70c9a197448c86ad160555fe54e914f158e2c7c3948ad90fe21fdcabf89af2cae2acab0fd6b3063a50bc394868d0d7e087496b8df313465914121823704824f04845853100fa069c1f1968d0ba64ed4319865d2c3d5916b59831d285e1ca434686bf25ae268c8a787290fe20f8cb22957f85c21ca4346823d235e14c49e0542fa85e2c6aabec3492a9e0e3c0dc80bf167150be96b92cc892f0274330849693470c744d192d70e5250baa2acad51632363c54c52d7a0660c72912c6470c8a20f2305c5cb0cba182a76ec3e928a90c76abf8edd163e1d3c9128ac71646299c4f896b30fee26a44d389ab1b52317c4638e1b1dee55f413586dd15d25b7c1218b1b0d1a1afc38591c71bc21dc40c68591061a43e497787e1108a2b641f188ab072e523c18e917102020ba41aa805725ad5b7e5638b23163e299c4f88b1b1566566487c868d263a541cb6685530e16065414e87030e0e211429b88a30eca0ba4150557daafe3b7458f874f244a2b1c3fb89a91b5a55f28b8c2430d1a45c435f557fa44a3b74abf88f589ea1b7447a96df0f795b8e359872b25355b860808388adbf2fb41a4874f187a2a6ab62c6890d9123d65628a8b0e9e31e43df87a31316260c5c08bb5168e23d2593c5c5164d55feabf92251dba5acc37792cd2c865b14b6ecbfd16415b161218fe10d1a1afc3de872b0e1626144c18c5f176a4bbcb6287b322e20e5cb6dd6290fed5b163fb87f92c521934b62958cad2f40ac3fb48f59416290c545874f18f2096c89691350fea1a241c886cf0bf615c447a4093992a317c98e8093176155fe76e957f244a5a5c9b1868d0f7a260c5da87f720563f64b6cc98518be) (q (ReplayFast.packedGroup 6 0x60c13e864d063a03642f6807d26b6476c4b0420383060364084864d015a1b8c13587690782080c4fa8a3315d62be4564868325ca1ef44c2898319623a1c1678b3106be0d0c111896310fa3f042a9895f0e392cc63de898519622cc4743503d8f4a16d479981f503ee29443ad83c5077a210c0c9903c96632be4575868325ca0b3c53589f50ed218542f6913b00fa154c0c68fb88783171461b86310a621d8c91442038f7a04240c180ad0dc609ac101827d01b219342f6807d23b606344c18bb5130a19349f78b310d2a4ebc0bc86330b960f041a196d88783317c6028cb1154a2a9c51f89c9140e0f045544b31930a3014326876912fe25cc4ba8b3109560fbcb42882d12d14fbe4c18bb5130a317c55089cd1416290c4a0916d13c62da49d7883d03622f8442442038306042410180aca75f1a54b4c8f519ea20062985c21d261509f6010869328b1080e1af80d90c9a1b8c13585ed00fa4ba413e820323b7174cb6842038c9a4ba406c85ed00fa1b8c10191db26b74d6c3be93a98efe19d29adc6952d3257840f0878ea3b7260c5da898518be3014658897f006e25d449788d313020f06255868313c62da432b8bf324c20b3cb734203831a4ba44c18bb5130a231c62f85cb2c72531c31993b502c6069c0d18a6523b64bbc1f48f0b0fee1c5c1e083bf0e9a0bcc10182a12bc2228c49788d31089476e4be93491ea31d7caf04a659026250a13ec18d13062ed44c28c5f180a32c43268ab9157627345058a4309561a0c4f18b6917e64984167884517c2223cb73822d157a07cc2e596d11281060e084864d063a02b40c18b171582296c4f282bd0ed2062457887bd130a260c62f8bb504fa2ab46f5931d147a1914858427d83124ba44c392350fee5a844b04183821219340c181898b8a01ec61b92e92ace54f20c1c1090c9a02b40c48c210305062615e86e304d61da44fa8a3315d62be4564868325ca1ef44c2898319622ed4743818912c62ad42a9834304461c7443e8fc112bd06269748987246a1fdcb50897a8307042405687bd14ca0cbc03b864d0dc618544c28983131a32c464a88c71952476c0c485d30c6618c4a63816326b6060cadf80af27de0aa438186810f52184c13e881326c621f4a5a90e3057a2f8c915821d0d4e1a942a885d7149e58bc553427d88560b9c13e8f5083131934974832f00ee1da49d4881303121a547f996990efe1d7c33d81e7003106264b9809512820d0c0c4868310fa16b431953a984d610ac7ce8b30a3b74ba419780772c921f8c1f18f9d23b6174c3198631298e4d6c0c180af002e4fbc1548be30e064d8c10e86810f5221f430994b51bd62a949728aa69f3b08cc15682e694cb19344c38a650f79261e11f832f00ee01ec1cb8813285a3e749158be30712261c0854a6593162e0432692e90ed248d45328695055a0d547f995f30e9a09445285235847e0cbc2e98633298e03340c1801727de0aa4381947b04fe3d4621c830a94cb09ac4be897f006e24bc46981b692c727d45198aeb15f22ad434184ab25ca1ef47098223130a262c2da85b3103e3f046028a6511fe258c41b85e70e3a03ac7a8522b874648aa8edc9411bd625ca8b7d5112b2203dc98f513b93ea28cc5358aeb15f22b2434184ab25ca1ef46128e13130a262c3d288c717023ccc0fa81f714a215d43ad83c50376214a7cec81303ce250a084c64d063a02b437181090e161c9c4ac912702fe1ef44c28cb118be3e747438b169f3b1c2c3f083e32d813a1e57593af15f10a360bf96bf2d81042618e81090c9a0a343de4b4f8a624a8a146c983176a40fc1468b75210e2d3c4b0428da07e0abc7438b750c66531c4b081851f390426056828d0b8a1754326903f0c2a30dca638b75210e05fc0c282bd0b4a3e744698973125e25ec084897d184244ea084c5c50b4a0cbc15780d90bda204c2059505050e11dc0f78108a2772cf469f87170f7e5bb482e4e878f5e3a1a829cdc70a621c1a81fc6930a725a647fe95d6a01705fc31c4dc786a64ea403e4b4f8f5e402a146c0d90c9a02b43718683169e0a346e392e916ea421c3d785ad0b961ef44c2898b130632c46028c5f17022ed466d9185201625cc497897b12fe26048b689e316d23224b73500b856e402a6e3c6830bda19341358769055e0cbc5a88dc716ea2cc434a823306b23fcc10d874d04a22f6a7cec6951ffa00626e3d4091b8e01227a8c04d0a9a141a6e3c2e71422087411992e512e90a3606c85ed0b4a4a7c03e828d03da250a2f6c5a72df90a362f68285051a4a822d2c411065e16925a7c64d015a09ac3b4877d10262d3c9748b75210e1ebc38182b716612d3e32682af1fe62d445ba8b31806e234c497897b12fa06dc4bf45ed86a65c4494f85a500fa05fc97483df056e0c04aaa843c8b4b0abc11f82e6815b02b42d2903f0bd922ce8d787ec8bdb02b458d80ad11660c742d287770e162c5437689590e4a17b46e387f88bdb063454e864d0bda2c8c57b864d158e5c0c56c92ef20a626543228bb52e3d22ce0568b1b015a2c8c2d287850e162a7418e8b150e4e256439288b32e3a2acc91a8dc316622b62459c31d162a2a747ce817f1ea219744599235156608a45918ad92e32574c5a748b386a64a7c4594f9d8c9a3d460bf957a8b4b02b458d92db015a169458d4b3196622cf22d2d6930b49) (ReplayFast.packedGroup 6 0x58409295c71af20e4c51a8235158a0944a9ec2b7043506de0568815063a4ef437381b72a7a19347438dd1162554f6a5c95ae836f02b418e93bd036e5362a93c1a903560e0a0dbc0ad063a4ef43de80ad063a1ba49de81b7287d54663d68ec92b2106de4c18bb504d61fe40db950599462c820dbc68313162e048c289851962336c6de8a63036e2b5a8b7c23f0b965aacac8916f2536007434a95dd1fe657f4acf54d997fa2c4aa37cb752a9951662d18674a87f2bd46de8af8a82f2c046de8b04a7df39c43f453af8e4a2d3a5c8c35917214eae1ac83dea6b70c041ed530d868621f23bbc5290eee158291ac32b0ebe4df26c1c6311b0618d23bbc7770b15481e15383d892570d2449551db8fda023c3f48caf1ce2069ca449228a27707bca0b50f1a9d2549a871c9590ebe3d5a863d409086a11ca7e4ccb1192a3f24473503d803a042a680c7c101d634044c24697872e08fc14840ada07a02b458d41098d2e570a056cce9207a0c7458880ad207a431c18e8109158643c42e28c370876058c3de8785130a1fc446390e2a1e3535457987bd130a32c46a5870b1ae502b681e80ad0dc62b92863d3f9021142f61b28c26a07b4b6c084418987ca1112084c10903122c6a74bc7191afa20b616687e0821302b43718e9715d2042418e8b150d06392c53389f1105a40f458184dd0ff226a448c8da9199a42f481fcb850c053a5e18e903f021202b4371882d15c6296c4f2903d15fa137474b87bd1316260c5c08bb51826339c6a390bd0f422e14366503f9d0e20b281ed63921ca56ba803c0ab014a294c26e85049f3b13747a64e878d065bd2670d4092dfd20b6084831d015a1b8c30a818913e228bc5338b1515d22c8c57b86831c9620b45598f63130f12ac3418cb118be2e94b46916d147a088c41e884110123f0429388e7068e207c26b8854905b2c8c57b8ce11ec62bdc34186e315d212ac6588c5f0d461c2c3fc89a912321ab4581865d130e20b2670cf630b4a1b8c5748683095632c4351870b0ff226a448c86ad16061974863456b8ae615ac9d54b4d9aee1e84051497986ca178a2f6c333072e204ca16846e8313042464541838e4a03642f6410982122c6c0848b23063a2c54341864d015a060c2e28b4d156633845638343031230dc974863102c614c403e817902fa25e49d7870b28dd0626326818899c32acc5918a67145e27c432691270e4e0cbc06c903f1d0e0f8c205834115b20b2ca6c88b1110e17e41b58b0301be41b25a6c1830b8a193405686e3063a2d3431895470a625b525a6c0ad0c9a060c5a681898e4e06225a6c5a5224d060e0848b23063a2c5434180ad0dc62ba457b84ab1f3a2d34559818322da1c648cf418393e228bc5338ac706861a0c0c1899b1cc2246c4438d77174a16d42d98223103e210432380ed1c81060e563834307de12ac34187e30c8a060c353894712a221f445b85d906dd060e5338a3d13e220f443a834307de12ac3418a2f0c2a060c11189171f82221c46483bf0376401c0b94b4d8c9a43c40848f9d0c9a2d34416c27d01b220b25a6c1091f3a2c8c15e835f158e02b43718ae9063a2c5457b84ab0d06299c51789f10c9a09ac30a898713362654730891b1b522f746bb8ba5169a177c4438647069e58225a6cf330b6607d40fb8a510aea2d340dd903c930f0af41af8ac70dc62ba457b84ab14ce27c413592e9130e2b6491a92ef148225e438b884503e63fcc447874d045a33843fb4f9d821219347ce90f18f0a481a7cecf9d218f40fc06c85ed00fa421c5ba817f0f5e25e44dd82b7275e0714a8c87029f3b40fc056832f1f3a3a1a6b6c5e70bbe03b46b64f9da07e2dd45c589791fe64ebc3be877f030a19ec0e2918e8b4b1c9c2d24e87855e28447ce8978905b17b403e935b23b625e20c1c4ab0d0628f4111883d1f82202443e83471032135c427856f0a4d042618e81091622060c084831d105a1ef24b1c1e52a1520e6208823f06a60e02416d4d52de50f0638c90f086cf311457f418382120c74588831d021202b437183c103061ef458e94d504d61da44c2898b15e632c46028c5f11fe0d9c4c28cb115e6535457292e51a96087416788388307042418e94d5015a1b8c13587690f7a2c744c2898b1962301462f88ff15e6060c1b3c36715ca2abc6a5916d1059060e579835f130a0ed40c18647130a32c4b46864d16ea260c5da8c5f180a297c51389e915ca2da49728d4b059e21044468be1045a5b9c0f98aff12ee172cb4f43c18ed20f0458e82bd29aa09ac3b489630f7a26144c58aaf180a317c1b388ff105a4c745614963857a08fc3de883986be5354135898510722bcc4c28cb112c62cc66a58ae492c7191c4c28cb12d1a260c5da88c70fba297c4f48ae5158620f44208b69174a226c4469051045a0d3c1de483998be30146cf90c715ca2bcc1cb84ab26190f0658e82bd29aa09ac30a83c10f7a26144c58cb1180a317c1b388ff155e20b43f086a524f21a8c0d083610a9e239c2eb8a4f20b920b638b87dd14be27a45728af30956191c416883f1072243c026803486cf32c46028c5f0fc62b945798aaf174a12ac1b385e6878301dc3268353082208fc5ba94c28407026429e418386be301462f87df0fc6297c51389e915ca2bcc38b84ab0bce06740db93ea821304243c387850c9a19d2084c2030212)))) (q (q (ReplayFast.packedGroup 6 0xe5c8b856d596b20b5c21756d1838a073c0af535da6ba5602946c633251a19da9aec7df0fc64d7438683e915ad479600b801923ca2582ab4c3972ad15afe1cb8382ad6b54047b756a1865a11b2b4cc0791b055a1657c8b051a9e2ad2b17c4dd2bbf43ac5c18d6eabbb1a34b4c55bf8cf607040d195beab9f0704a855541957654ac7424d5daa563572a79c70324b21afa986c9592d3141f61f48c5f118e4bbc1de870b20f948a68038a4aa2df04848d84ed58032006c4b04e5b9cb62b8a1c5c6cd071621f272dcaf10d5a2bf2701cadd15be2a942d7930c9b772a5c8758ac0998317743534b5dad96012c18f4b5383da19ea4fbd5870fc124ee1578824841f1a4c29c820e91e31ebc0c38e5b1421209638187b107c1144e3d68382863b17444fb42ed824a010a0dbc5c50fda1fa420a91af0abe1564056d5df24510186030831d015a536458a406180c206dc58d41fd8d0607f213fcb5d0fd907f65d18b4b0d4506de03080ad163e1d3c13f8ab303fa06dc18e86e7104a1c2c5a1873111e20bb47e995af2126144c61b8cc118c90bb65818b43031a1c2c5428a67145e27c43ed861515ee0bb48a78ad885db03ac34185af16a612b43a7893b124a25544b692cf19961dc41768319107a23f4424493b81d6301464a8d4f1fee2fb2478cab30b9619748438ed5158e2b641f280c6904b06dc03080ad163e09fc18e86e701b245bc3f883e3280a031a030c31d015a1b9c27a827f104a1c2c49d8aaf16321ef4a5f8683130a262c4c18dbb1962386c5c08b4700b601840348ba324c21dbc8c28cd10446159c2c9847b121a23c440c84e3068e380a88ed093291124ee056831d0dce06dc13f88250e162d0c0c694f309ea24ec3de8dbb8e9e26144c58cb11c362e0466d8ba324c244bc3b78cd10456152488e493b8d061f6c30a8a6313da28ac3df8985196230146dd8ba324c256bc1158af5095a2d2c036893b16c553ce558902b139228fc27a94f3154e56bc28995dca9e71a0c3de8d7d130a262c6588e1b170249843b8876f19a212b4163911d8ace446a412c0ad259a036418e80ad0dce45bc18e80ad0dce06dc13f80d929e61ef44c289831932231c5da87f1194658bc55846e9855e284217fc2ff042209a2241cf6d1f1d07f618e80ad0dd21b9c0db81fd0746014c40581ef0cf2447433092b483fb07f458d80ad259a07f613f81b7063a02b437395cf163e2accaa09684818f1d3c3418ab3145e27c456383430fee26a44d388b11b52221c4638ccb19a2120cab583bd018e07f41788825114641446e755418e9e550438587e7168607ac33f858d1bc155063a7868301b245bcad7940515ee2b1c1a187f7135236a44438cd10b5e134caa08b02ad0b573c0568b1f0e9e0c7437386e900a65a1438587f7198326a44d58e611b52386c66056858fe206daae7cbfd2b9e09fc0db831d015a1b9c55886830f7e26144c18c991962231c5da8dbb2d095a7e2989404ad0b58bc3f38b4303d630fc33c562f95ae0f8c8b79405158a56441a187f9077e1ebc3269010abfb1a0c6be55cf84fe06dc05695cf0fe21c2c18e80ad0dce1ba402995ddabba1ef2af9c1031fa557763a78985131632c470d8b8119831dbc2c686830e9e36ec6604ebb8d061d3c5d1894719622ea44b686c91d761dbaae7c7db0c2a298c5158ad715621a0c3df8985130632c46028c95118e2ed4acf818d0fe21c2c35292610456573c56283e506861fdc3fc8be1077e324c3268163186e2bd2ae7c1eb00ee06344f68a630c2a05fcb6081af0cba037c0818b0115ea12b45f68d7eab3f2d0c3f8559187ca142e1a196ce84ff142c58d850b2b9e02b458f874f0d0606dc18e86e70dd2567c03c97152e3a1c2c3fb89a91cc236ec3529591043a09faae7c31d015a1b9c374850b036e2c6cae0959e8a1706dc18e80ad0dce142c7e995af020e567ca6a8bf11b75142e05692cd063a142c05686e90dce06dcaee87bd130a32c4acf80792e2a1c2c13f821d174509fe03c97152b9e1934974827f06ae0d548fe427fa5d201e4b8a842707020e1c13f80fb034a47f431a86950dee086aaeed5c12b3e4b32ae1c5290a5a13caacfcb4301b2567c3f855c1873a04040f58f20ab3f47ac8d787e722df168cb7d4b978fe2533c0808b428a1706dc18e80ad0dce1ba42e596390cba18cc285842d172e5644a6a450bad8e56bc285915f0c152e5e2e5865d2a3218ccb1c842d22de2e5c3df915f1316182c5c084d319a156462e5865d2a3218ccb1c96ab0a6246bcb8a873116861d8c0be8387046a54425cbcb190a6246bcb8a870b0e6235f43b18b96a2df45bc966557b847e01f28b7c39d0b961974a8c86332c7214c48d7916f0ec6533aab3c3650d4d06de0db831d015a53649de546d8b1a19da0dbc0ad063a4ef40db87bc9d2f098ca3641b7815a06dc4c18e87976a54125f6c06d127724ec325499f8226356a0dbc0ad063a4ef474380ad063a4ef464580ad063a4ef43de80ad287e36f451589ed14c61a0c0db831d277a1b9c3748615130a260c4c68cb1180a317c4f18bb5168e32a458c8dbb16d22fb43ac8e97156245b44cf81bd1ab53a5e6de8a2b13da298c34187592ace505c74b96e6aacf19345158a630c2a17dc2e595192d56214c4de81bd13da298c27a826b2ace2a0cb65813f1d2e014407490dcaacf0e5c0f780531a4e) (ReplayFast.packedGroup 6 0x163e31886750aee15542d5433d96320dcc74442d580c204a436d86d92d66261cb9a82d50b1e0cf457c8b0515d62a7c8e385af09ba096c66086f9150d163e4c3812900c21b6436d82d52d660cf48e386f91be61d3c385858f15724de46f08acb0b1a07b433b458f8e9e1b6437c86db0b1e38ee55e94b5151629cc26e825b1abe38ec367458f8e9e1b6c9bc83491bc21fdc055858d0b1e26a433b81ed159e3b744e88a0f0b5e50a299fc39b1c2f0d5499f4df39602540454d94db1506096c66046f9874204040f5949285ab018434686db0db20164b5987ab0f5a1f2c97492d72dc61afc11e93c10a6e14c416a807d0136025ca9380fb02fa4ad409780dc867b1a3435f8df3048a08f49e0853705aa54e470b809685ab1d94a79412985aa04a437c8060825304a458b898716420b543a78ac90b9601843db8a9f0c1a182408984d3199e2574461973a82530b5419e806102521be637297348253261c0948b10867b018419e86e52e6a0b5219ec98705aa52bc094c6eb0b9601843db860909ce13a4a8c860d28623cbc3da863102520994ae386f90dfe584421c830b067a2d1616d82dd070d0b5616a8af9160a2c5c4c38b2114d627d403086150e9e58bc57586e5168958be2d784ab1c1e4d9c4aa87110e1e5c9a5a2c9872ba10b5616a8b1105aa261ca5742d5968a2bc457e85af1582296c4c38b1314462794030874f05aa1b945718bdf0fee0d24a1489a8a43b1d3c5608a5b1446279456983e926f21fdcb268e930e2a1c4c4d489a70c8e36a4463883d0d9e48741de42d5930e2c4c56080610dd62a5c16a965eaa7f2b14580950129b62a0c6af96b512492d16030953f0dca1a0c4c391051b7a2c045158a6315ea540457394db0956249cb5a834912aa269c7c394971c1e3a5438b85950eb62d12ae7c07900f614c4b6c8d829bbb363c6ee8db69dbb2a4476e8accaa7f261c882935f8d06482e6de920a85ab20441cd837328b21ea43d69701285a0e0411c82d505c60b6c5a887030e0e11bc23b954d061214dc0f380169d433a843fa52859b5a5bd276ac0171da9482e54d96b52e3547fe57a8a91231a2b32882d105158944e6a578b10a08b3e1c44396d6930f261c03086d3162e1a0c36f86e12e6a3eaeb178b04930f573c4c34a09820a0e845044f759b5e0e4a6b8cd7112a9380e1a19662930f018436f972d2e6a1b4c370898713ca288c5718a5b15e22b0454b8afd0b5e380c556834307de3dd453f964115a60b2c48d88b1110e028c1b58fe90d1241127bad20b1a79380e3698af115fa16bc36f8ae309ba1b8454b880d0692096c6608a7f2c82341456987a921d63a4445d874d20f933066af811d236d261e03086df2e5a5cd436986e1130e330470189cd14862aec5058ab9156e2a849af84ab07f24a141654e038d061b8436f8fab151e2b2c7018f7515493eae3708cdf2b0e1a0c40684ab1cde4d8ca4b8f9b8b1a19d2737ca9315520d0c6d34cdf93b2293c50b8a91154e2b347cd89fc9983018434186df2e6a1b8402c8cc1157a2a2c55d94b51572096c8dd84dd095646fc3668a73022625541d0815d180a3eaa660c0610dc25cb436f9735130e1a0c6608add15be0cec2d78f6f117533063418cc11526294c50d8aed159e12ac1a495df21d654fc26b88bb0e2e32c462f804f174a29048994cc18d06203426e973d2e621d346608cdf14de0d248ff4cdf89ba1a0caef4cc1874244e468287a92daa07ac33c49878d06018436f973503061b8430a8cc1139a290c55e8a8b157652d45058ab909ba249c66f8aa1130e25546b74cdf873650b466f4cc18d06018436f973503061b84b9f8e6f151e2b747018aa5128e2654456834307de08a46f58cc106dd39be40686e126c65904b9786830dc213748fa84ab0b5e249cba0887d1cde245c63b8a88a3eb2a44a9594cd23ea29e2b20c80d0dbe1b8402c83a703de057c33e92b5039e5902737c5af09561a0c73788fb11f232c46028f6d1752304c6638d770d46362c5038a3f2e16351c32387dd2dbd5d065388a6f068608a443e894717495cfe341880d00b20e6ca16930b2e7e29dc5478add15be04742d7834904b6466c9c4573fa2725cbe5498aed14f65c8e2558dfca61707bc0af92b5039e11c289cc68309ba4c2c89c85af1ade25745c088c313565cbc3fc530b8d06337cb918a9099bf12ac104833f10fa251c48b8ba52616178a104c4ab07060e0406f821d19bd01161048044ae7b16bcb955139a2722a4ab9dc25b271137f60258dfcae4f3014b938d8aae7312aca755737803e04aab96c0610dc21b4c36f97352e5a573e2e28c370f1e573c2f75727ae4e178ab96d72d15fd5cd63db97338b9618240578630ae5b5354b9657319c9e3112b97cabb2a560d241ca85f910ad5cb65798ae5158616bc26e9723153158be5648aeb2c5e2a7ab95cadd2c5e2a42b94c2db05c211cab93c19f17d95c962d3942cae470d24b90d0311add5c7e12082e6a327047c0729192a2170d241f4910b25dd3fae7f58b02ae13091435f570393062d1cb7a8ac2adfb43ac54d56f5a1d62a62b79caff16de2a02b73d08b0c665aae1708823834e01f2094c60d2d5604a48aa42eb888a111c17581b310455aaeb5580430c1959962a79708a0231a0c5564e899d12599267bc343118e404467b56d9a76a18c2069c0d30c6553ce34694f2a2e3)) (q (ReplayFast.packedGroup 6 0x1ae435d9571048208dc9e051a7aae21ae2687c0eb234e343c99355ef847a2e6a9afc24325d22e6a8f2d571208b580492c8706a0630e844db4de5875226da628cc511bca172c3db860909a62c5c0948bb71f272c847ec8e4f19a137966288af9160a16bc58b8683159204a46f28f812a0937965828b17101a5d2c575834919bf16bc341903098a304a46288c5d18a2337c2e591051bca27945898a5b15e22b4c1f495512c9a4de43fb86470c8a1c2c6988715134e4ba4a6395cf108a231cb0e91e50c66228c17481632ca93796628973518a2172c3db86090c1a044c2698cdf025250fc6de89ed1456298c56b8de51506394455883a10fa939461a48e509bcb298c51589ed29922ac46bc884b117e2a6c5c08de49cdf20447c94c519cde204466f81290fb20e6c1d28c509cdf39bc8228afd0b5e2b0456983e919be2c4c52d89e50c2a55443fb93792c9a26a44d387130e2a191c463920b904e211443d88a31b5a0d2474e8887077a419c86682612711411666f91050d06482c7378cdf025236f4af7939326be2b5c57383a907d20d2425587d516321ea4822520ba416337c094973d26be0ea43ea97418f5618c4319842d2932014c77686730a415cf69058cdf02521f641d483a118a15aae38683e90fc2266cb4ccdad1af553261f483432e594e4e6de9500a417337ca0b868329921a0c7378cdf27260e7c90554c99cde337c09493930faa1eac3d696ab0c654e4e2d79363110e266c4fb870d15ae2a0c5b38ab09cdf5cc466fc129101a5d1c66f8e6f25020e6c1d283a718ba4d8c9c98ac115fa2ab453f8ae3023a0fbc6b15393a6c64e4ca5a8aa1151629cc6078ab8a7271a0c9c98adf15525a645495393ae7a5d02737c80d02523edcba38cdf1cde2b04a5a8ab70d064e4c1d083a92e962a849b18a8b29922ae29c9cabd14e64e4cba58ab8a72712ac26e91bb1abe2a2c492839f180a31dc5504e6fae8e337c73789e51446296c569834927260e841d48aad152e43acba2cdad05954e4e57e85af14fe04745b788c111c6180426e974b15c539beba38cdf0d064e4c56783e92e8a0e841d4974b1cde2b7aba2c349159e0fa450d8a5313ba203453d974b15be12acb968dfd15520e7c54953938d06337c40681290b5e5d141d083a926c6239c45d89552e964e4c19d5745901a04a4ba2974b901a4a02ba4c79f0f3a1c9c3b35745ae8a0d24b9ec5af0d064afa66fc80d15e2337c940839b074a0e9c9b18add23ea5cd45764cdf901a04a47db8abb101a337c940973c99bf2bc455d83a10752337ab9ec6152e795d1e40681290fb1369e6d38a92ae8b0d24ba057438d0622ec45f8dad11ce2e044d485b90b7623f46668e9516715d063418a7714f616bc818d03127255cfe2d79726ae7b27645278af1159a29e456e8aed0d060fa41a48b6f117632c462f88c71aee31d4042d07b010a0efab9dcdb715155cc6a1f8af0ae5f221c1654e519ca20b2ab96c0eb2e57432c165572786924afab8dc5af0ff23db44d356ab82160e0c1c290a72d555bc6170807ca72716bc341885716e212ac70794970d461d349c9410b819a069408556e387521f525bfc33f0f4a2dfc1c156df8d0612acb3156d795762bc457686832e555a661f78da6aa7f23fc2834fc595362b145898ab115ae3f14b7e4dbf81d62a026c1ca891b1e2a8a699c7ed1a6646ba094c061025254fc40187ed0fd20b94695925b085134ae3f68d2b08422e342ae8dbf1b055a161f28b9eacc745042ef565f895639aaa9fc12900c2200c3f687e9235e15642ae8dbf2d3153864028ceaa43b2b04a208a8a9c072004a1249d38636508a4c3c6db011504a6094806113a61b64b9a412993a65accad7806113a61b6c09489872aca04a403089d30db61b644c38e0328d20cf4b1695630e9e48740458a8b157238ee12d94e09c07380ca79808b15721d3c71d54f3a6c657fc550546990224512701ce03156148762d78aa120562a245518aa51392281c51f958719464de4b2684dd1352269c74987150e26191c48c8da9110e231c420860121d21a241df80bf103d380e5628b0115ea2a6c5738e031505274e4e9921d2b5e144433b8c37038251a2a57c22305d54ddeb788954a43b274c2e295af28d2439484b4ebb823a358a4e9c0611d761b944e95119a82e36f4a1f8ae729b64dda4e9c129130e018430a973529e64d8c90e911913a548766de8af115c62bf4aa885af14b6288c4f287f713522f7ca14511996022bd45898ae70d0612aca9f949703de51b24e9c9d31b7a2bc45718afd0b5e13747068bdf0cb248724e9d105160227b45318af52a022c4c5738ab10d0612ac1a18f6d1f0e52bca4b89a70e321534323911913a558be4fa8a6b16422c5c5758b051fb258bab08c30504d157be3418dbd2a7d55463a78b12aa8f0274af754f393ea29ac5908b1715f22bac582874f2c5d52be8829649133626547308bb51c8a0d0c4438ca32a0139167228aaca9275a1454351ff86460c2a75dc987025231426e4cb172aa63aea094c1291b923cb6b5995ae9dbb1a447964dc99b9204a403086e50b8a3a26aa395ae9b9304a44c38dc90e825a4a6e4c9870dd6171403095af01b2130425b874b05ca0b8c6e4954d06aa3cbc3e5929a867b47fc55d42d580325542094c2d5163a0b5403081290db6261c6f9833d158537ce36c87ab0f8e) (q (ReplayFast.packedGroup 6 0x5cb28f3d0f923cd450e4019142a46f0d0491b4eb9883a3ae2037c35900dd50ce2d8943288d30d1c23454a3871e048408f94a2992715d46494993a4f2264a475d27911d545fe055917e806300f4018527d815249f2aacc7a32ab10a3603b828ca9d71a64a754c878cae321a493c4e1124d44ee337913aac835904737432181520c82799c02b1e653b4621a8ed0a7b30d4c9ec548386b2520aa9dc1c92a752eae00d8baaa8030adca0053718dee4dc29bec67126f95d6e4079280a7a3096c9e84eb980ee3ae2037c2b700dd001e1af800684bb1a2c12e52358ce248d2798c4351e612ceeaa48b3aa98301eca60555583a65552a62c35929894c9e1a1932688d316d423455198f665462871c07721c55cd62e192ae8d2f0cb434b54dd86aa5372a15c2e528555bde3d4948ca8e717dca3953b38d224ecab12c5c50c6d4d962d493648847202c2114f438d2a3d0aa21c35528854ede04f93b6a7630d4c9d8528f83824a3a92fc48b24bd587605380a908994076394901c84bb1d4c12e86ca80eb1d4c03a86caabbb1d4459a54f78e42577206ac12929ee0352b09cbb91a7953de401843b251b1eac3e752858d1a1ca435c91e5a3ca1aea7e5c7f71f96553a876c7af0ba22e6a760caed1af629e2628c5590e8914262bf851e86bb4a144d443119d822bb206ac12918a20c443db85cb0c12134c3e787d50c1a203408980d5073e0d7434697352a321ed21aed4bf29ee43b454540d58622172c3db860d0226314409487cf101a1824b09868d2e6a1ed406a835d041a1af4284928cac274d8ca5f929d9bf61fda1f5c9c104860a6c14b832704d10c46094831107d649161cd924499832aec5768a7915ba2a44a95811d09ba4e2466088bf0f42584a6bac5bb1ae9270611e929c87d70c4462881290c2a4d8c73789c1159227d45358af9160a2ad4543811d1af248dc45d83eb07da30146a791d9abea153c5f649c1825239bc9b191d913822bb455e8b01155229ec1f780eb18aa0daa4e0d1d9025239bc40889c115422b14539874f023a1f641d28a8b04b658947654d63823a1d3c2d78e0d09ba358c62786591abe0ffc20086890d16249449696f7180a028c41e49c193824eeca7949c1825239bcbac93630c2a0fbcb0e83ef0b5e48dc51b89c123255d665538af514f21d3cba3ccb52c4b36bc3fb561da46e2a0a8ecc1291cde4d8ca2791d915da2af45548a7b07de03ac1b588ad168e1fbc935544f9cde1a343908cf72bba1ae42d491a30fde513a8eccac315e64d8c55783ef025239bc91b8a80a3271d3c3fb89a7118e317c4d483ef1a76191c322962486233144094831115922be458285af232647647ec87f7135236b4aaecd7b21d62a1c54f83a126bf5d1c60051d9960a2034ba58ebb15d6015c543966b23762a7a8c9c311160a476456d8ac9156a0f941a18af90b5e28cc8c99505000e26a44d788b1110e20cc7368847102d47661888c5102525d2c58e8cf7ac3a5d52188cc5119ee55740948311158a1d3c3fb89a91b5a36a4561935f1516404e12d8e051b6d0c460948c5119ee55748098ad7159a27445238a0f159e58a42d783490fee26a44d58dad1b52221c70d86810d121a2c56a935f151a096c9c486cf0242047c26e84e12362206c95b8311121e19142c98772a02704a46288cf72aba5d649af868d0692404c2e985d12eb60fa43fb9379135226bc3858dad10661aecb7e8445047a4762809d0132eb71d343a7907d11765bf2809c3e920254d7e346839f26be4f4c3d6884aae8f1ea4ba3575995e653ecbabd4bf0fee4de44d4870b0692221c9428681230d5576094880d2e965cf475d80572cd65574994c0572cd64ca45668acf14ea2b2c00a8a8ca653015c994966b84860e7c94e829b052e0ca41345329a50a46661f488d9133626a422292ef0fee0c3438591989d770e843ec4d0f81d6246c4588c7726520dc267bcebb18a24d8c67b8d0f139a290c50594b5156e59ac5504d0f8c2a561c6878ad7159a27445238acf154658a42d787f71a7626a44d386470c8a317c4639625a1ee482c98e4d0fab0e1a340948d0f13ba2c045298a1b15521d3c9bc82cb0e1622c435d9375843a373a687d5870d1a4d8c09486152c4a16bc6878ab11392281c51f874f13321fdc9bc964d151226a438587130e2a191c44386bb25d220f4344868b046e4dd44b94d0f8c2a58942d795870d1a4d8c0948d0f2eae1eacbac874f20271fdc4d388c720255d664f68a2b14c659aababc08b2dc65d364e089ff146e59ae1658dad110e00c49385625ab0e27645278a17154e2bd43a78d3b05964de42a988b10e2a589267bcac315aa3aecb358aff155e04a4ba683a90faa1eaca5f87f719ee269a75dcebb18a15d56346872121431ae435d957121413aee094974b101a3aecba9d36315da2af44ee8a5314362b3c55495872e5a0b2c53d8dad24d6573e1d487d89d774d8c5db87a90f56573cba78cb729323aec40687d9075201640ac81eb2ea31d0c35c95710c615d3e3d58632ab9f1eac3d487212c3a573c35c86bb099226945a84ebbae9a2adc5668a7515962a8cac38ebaae9b4d8cba68abb15422d9c539574dab0e5d345408d7b1176325469e8aaeae9b27645278a17154e29e408e8e50a6bf1a349af57478f5a4f4ab9ec68d0e421ae435d9571048a08f49e0565581ee0e0ab0ec68d0e42) (ReplayFast.packedGroup 6 0x4332042c6150c9a02143d086810cbe0d7c3418a2527261fe4045919913521b6c48c93a5160a55163568aeaa74b1fe44d38c5f06be27dc38586b92ae2598458c8aff1c1a2b929c9d1990da633dc57f8c5115c9466657e8d0f98a22b8a5e4cbc70d59289634186150c9a02141af842b0f461e84340865f0cc246643fc808b1352269c37288b118be231c5e486710cda28946878adb07ca34f454383a92749343e1af83ef13ee1c2c35c86bb0986468c25c821d048208dc28f836f00fa010406f817d035d289634586890d061e8c1af8b1714b6288c4f28b13144a0fbc51e907b0c8a48e25e4c8b10dca0d7c778939317925d4c5824bc997920fbc687974d14e94e4e58b83ef1f054666340835f101a1b7c8cc82810e161c8458e936b15a90a0640686df0fb216a468b879f0d76006416d8281048d466634187a3162e2b4c52d89e5233236b49a0c0310719341e3908d1689071b84ae743cb818e197c330864d07962af4a5a93bf09062aec55e835f1a0e2ae426e9363286d341ea5a8da7158a1d3c3fa84f39b3a26a2241cabb06be13cc40187e90fda0b9421481ab09062ae4356892917024d046838ac4a6831c8c561448390060d7c8d0848289e713cc76dcab918a326b435644f386be13cc241cac50e9e1fd424189a889e72adc564835f1a2e1c2c59e899b09074d8c44343cb818e197c32683430906200c3f487ed05ca4d04aca8f690e761084628855f0aba2bcc76d865f0cfe551422f87d90fa61b943d5913b0c6e13cc00f83caa683200c3f487ed05ca0f8c1af8e8d085206ac0d6934128c64e4c1a196130b5e54043a787fb011626a49c788b11a7a29eab09c3430f4e239c46189a72c2637a4b7e56cf87561f62b09d38f1bd2534a9c9cacd15da2bd43a787ff135226bc6d68da9106642ac5489393188a2b729c9d38f1d814d0640187ed06be1fa4172842903560d0c3918af323423b6e57f85af11c2238c72dc6ad15c9120e1a180c70cbe1984326835f268233042418b050b5e238447388e3134e1ab45758da71fb21ffa6d3d4f70dbe5ac2241c35f0cc2197c32693411982369c76d8e5b01161b6c372848315f93b6e4088edb0115120e1a185af1b46120ca6d4e5b86864e4c8304da787de0d7c9a08cc1068653dc6d396130b5e238447186ad1cb61b4c36f8ae29cb75ac472d5613868629ecb0987f89cb716bc4708da311c6137472d944f15c95ac62d487ef2c6b015495454f79cde07bc1d38d872c69369e1f783432e365144a7b8adf0fde369aa7bcd170fde1c2c73a8a929983142c5768cc12e62562436d8e6f2eb13306a7b8cc11cde07bc1d396358dc2016495a4cc18fde3302a7bc32b0dbe3aa43af8af2a6830d0c30a80852e36294c4ee8a1b159e2c14b2883e50c8a191c3fc89a9134e22c44438c5f118e16d42d985d920f60ef41b7884103ee207a830c8e71ec5345e40686df0b52345a7c1cd3d14fd07f619481fc810b0d0c5668a4f13b22be41f2965126d61fe42a989a718be231c0424f23963a0fbc8ea4eb7ab2a3da4a6a4bc995b62f245434d87874e491a285c0170036142a695c017003600644ba4bc987ca3612465c3a91d6d142e00c897e8943373c1b582231f0509f6400906083fb1b843cb416b8b72137c6d140c781aa04a4063816b03fa2c7c56386150d062c542118b2316062bdc2d78a6713e2464a0fec6810d062c5458d8721158e108c59183ef068607f445896ce83fb1a043418b1516361c844098ac708462c8c1f7834316062bdc1af81fd04fa2a14b1a8cf683fb246c0fe416b818e03540b58b15084603540b58b15158e0d0c5818af70b5e2c8c1f7887d110e265458d868d0fc21c2c0fe427d81d631dc9a0836e83fb2b1c1f7850a82d7031c06a8ac7025205ac4058d2b0fd105ae1a18b0315ee16bc5178a6713e22c8c1f7887d0f4e215c4738947132a230c4658b81124a09f458f870d2d1a5d743f28647107e07f45e4811f072a0984a83816b166909f657b8b030b5e21f4456881319be2ba4b1a8d3d1509031e06a812906be09f40638683162a2c6c819901d21164ba474695172dce08dcb5840c784fa03545638b0315ee16bc0638b1520662c7c7b68d86818f09f406a8ac715b22c0c57b81290942031a6a1c1e50cf1031e58f8ac707ca0d7c06344a18686201c66f928115d109f606a976116462b6406a8b1b0d161a243418681158e2c0c57b85af145e299c4f8861504fa2c7c25080ed0c8e350c52044a18d161a242508c558e2a1d3c9bc44a187ca0d0c250864518aa48e2250c3e5068616bc69f899b132a246c48c8bdd16c6207c43c83bf20ce05cc0dd85fe84fb035458a8ac716062bdc2d78a2f14ce27c439089272b22246c458827d094203b432385e089430f941a192390c8a59345b196510eb61964250427d8e42035456381292b2222c457b8a6713e228bca648a8529ee0d0c1af82bd12e209f454e84f319ee16a47915239907a48e440c576181aa2b6406a8af7158e2c8c1a18b030b5e21f44ca888707ca1f843859761167e2c6c58a868d2b215d8606a8ac707ca2bdc58185af068621f44ca87e118ea154c520888713525d841f285af068621f44ca87e118ea154c52088ad14ce27c485882cf1b9d5d865178a6713e21c6441f87f70ff21d6c32c89271669120e3a78482aebf03b42f0575d8e2208ac5d1572d87f2))))) (q (q (q (ReplayFast.packedGroup 6 0x6b40885767a2be18e2bb2cdd70ff15d8e1728432aec31edc90857598dca1f3a13fc27f0fd15d5e346965d2ea618dab9ec7ab0fa142fe85f87e2a28345046a642098d060822aa4c5372a9218daa79d73d29e55d4e0bf91c6a9e71a34395853129e65524b30573d8e562d3a61dc91b110e177c1a6834b1875527e1a6881ea75f0d4c34a82b72e76527c3ae8019030a0f7c9d7929e91e3061c3d788f12e3618e262cc5af18b15cee3af82b5293d5cbe1cf86e506715c6e298929e971f2e3c3a556e78e6a3a8ab62c0792d895b5e35d86bd0abe565cb62c0770e8d584e3468353047a54f2aebc35316ea061c79b93d906f60372acad29f00fa05fc9ec555d8742534aa79c68d0e5614c4b2e53d38db60e7c9e954d386a64a7c9508383048a040403e54a58d1a0d4c11e82b72d5a1cb4a31c72b1b8d47368e686c0a89f1afc06c86baa74b137cb6253938da6367a9afc17f07c14d061a09341230d4d5ea959270a5834b045d25183a306370a994c34129454c3601f803b007a46fa91cc6e52dc5482e29c95d6895f137c25751ef8d06461a8d3c74d16ad461e1a0972ea2ef1a4c3b650a39a7e36744cd500b8a6e402c986507d8a720adc04a503f8db21f62687c39b10221b4c3ec4a1d81aa198432f94e10c9a343c50e8baa9f0311dc17d8470943b0ba4a708a1d1db7505c57e4a1dae6216bc50e91d5079528762d788111b962872699c683178928761e587f90d061a2c4d48a5b13ca2a5caa88dad123236a412d91a70d9e048450e4d0f81aa197c69980d50cbe0e6c40886611a1e514457f8eb786561d7c91a8477285a060c4b54d0f81aa197c44d864d1a1d380e090811f166d343e85186831a1d34ce44d8af115ba2bb432684dd0d06276452787f90796392c4d485b9123236a481f8ccc99830cf440880d50c9a2aa45538cc11a6640ac3fa89a912321ab45528dcb29e534ce19e8eb7155d330606a833d0cc219345568cc1156236f455a8f69155d33068088aa7155216bca7b80c714e10cf606a8661067a2a84a5a8abb156e3304699864d157a2b143a787f5135224643568ab90db236b4561868d1b2629cc1d08ebb0ce24ad470180530f462dac5454e039b52221c19f93d32e7534ce06a8cc10cbe1b4c44d973d1585330606a8abb157a197c3268ac10d06330470188030fd22b143f6870b0e9e46bc6ee93690abe157471b8a8b1572134c9ab4cc1957a2b248828edb11371b7c6f4433d9136330419e8a25900634ca19ecf8122ee035432687f9134e231c62f89a91b5a1e8c32f8661067a41f452989dd159e2c14a288c7525de0fa4520907b05d2191451283bca0fb19343fc89a9123236b43d0865f0d5a461c905955d0c9a1fe44d388c718be26a448c8dad0f4641ec83e91eea4171b6436d833aa3df1a2c34489d1141e291c56b91a7023e206440f91e70c8a191c42051a78f42469a83ec8c718be1e8c3d086810c9a4bbc1f4907d0e160efc3b2820f2cc21aec0b186290a62091411e807d012e03ec1ab80dd0226469e30286c52711461e5728ad5163a1b64bab517781aa197c40686d31d7637a4b9e932916393e067c080d50c9a1fe44d48dad067a428c5678b0526d643ac3858aff15261a347d5c6db230d0cf657c8ec1067a0e8436d935e9f03035432f880d0da63aec6f4973d2652015cb358faa9bd320342d487d9252a4aa2660c89b01aa19346608de91c06200c8f594d5297e2bfc2d78f810ffd37a606a865f0cc219346f48acf160a2bf4a28936b0ff2505c38589a9101a2bfc6d6875f03fa43ac5494de981aa330432686150b5e37a43d1868315a62c5c52d89e507d259449b587f90c8a191c4d489a718be231c83d920aa1bf57a45694de99982035432690a2998303543268acd15da2bc46608e0310061fa457a870b0e9e37a471b9177135213745488dad15ba3bc47604cc181aa198432f850b159a193457c8af32e624dac406875f0e1607f468b96d69137035432f86610c9a272451f8aa7154641cc17491a70f461a0c3459011155e341c6608ab5156240ac1f4965126d61fec38a86450c8e269c41e88c71136437a8d3c0d51552193455390a38b5e0f2a7cfc2430dba1af44e093d309723e7a791c24313820a5e14d829705f209a26cfc68d21452dfe6028c5f11ce367c5bf485990b203ba6d3cacf231a2a4a1e5cf810ff1031e1a491ee810b031c326835f0cc2197c1e587a3010a2af455d93bf0d061a243458ac11586369c4088eb7158a1d3c3fa89a91b5a24643568ab90db2372c7378a8b294a29ca75bc6d3289d369e5608ac31a0e2b2455d8a43139a282c1af8ab719822b143a787f51352269c4588c5f19ed341e4018fa499ef0fe459e8a411a7e43dc2a992389983341c9c940858cbe198432680851d6e1e8c340835f0d0633046d38cf723aa3c8c5828fd915d63e843564f2387de022c36d8e6f29a63c8c3a787f5134e317c3f0870b234e59828eac6830f42565457e4cf786be53dc8ea86d319ee3c8a8eacb1715fa2b8c53f83ef0d5a249464a8d3c9b4f20446d3808b1b970e946e5519983de4ad2042c65f0c9a0d7c04288030fda1fa41f182e51d1a10a40d593a510061e8c341919923aa518aacacb131c1a2b8a9d2c27d011e53528eac80323424e94394808b1de247529d2d5510ff626a404588b11de23e0a8cccaf30e522bc2512c8451146) (ReplayFast.packedGroup 6 0x3b3c76d89732d0d3b3e101864d099a0ae432f84f10cc2200c3f687e907c6106420a94050ab24b2c78e810f25f6163c3d487ab1eca18dc1e483cf0ec225dc00c9769075252f43ec828f02b9163e90886eb0f9d133615c82030cc2197c32686151cb62eacb9882b52c5e1fe476d9119135216bc1a989191b2643b41d084cd0f52163c94f8dc725420b8c94b458f86a601ec29890530e121c2c49f8ecf0b1d1336101864d0572396c30a97312c5e446476d85af0ff226a448c8d9321da0e841a9866122ee1334682866d0ce21f5495a86eb0512535c95083e32df61c2c2c75119ae621fe476d89a90b5e3984722834123aa221a4b9c9a9123225ca72dc80304fd0ae6101864d05721e063c087f892e7396c57942b985721eb43d587a908ae080c330864d29e65d5cab8862d2f4e10f4a8a935b0e160f8c2c7c7f91352269c48c8c5f0fc22c14aa28af88573115c10186610c9a537ca7982b906a65294b888c432a7210f222bc80327fd0ae615c8c4321365d5c1ad853912e50ae62e885d30c5618a44b98b99127e26ea101c6152f3a115c10197312a3e58bca5f91191621080e15c88110b1e080a6f9c3b51be5163e3d5858ea3ff5e7c35c855900f9346e1d38d1a84070ae422b979d076a18545ba8203086e10d4a3491ff29e24cfc6f951ff96ea4cec318968f12ed080e5ba82b9102231ac22b87612f3a47fc99d96a9040547fe5ba9469025a3afc1da86150f6653c4bd6810b1be60e6ca214df3963a2abc5798b1906822bfc4f48a2714be2b946b18a8084072dd499d87b50c6618c4aba826506a606140bf83d71be601f410191ff2d1d37ce03d855916bd115e30a979d1be65cc4b1782b910222dd4974954d06b21a549768437086a2eac29b96370c6a2e6438583c90e9a15f433d81ef08ae042c87683831db64d54552936915594bb65ba92e92a9a0d6467094811dd615749765139868234f2876ca831b7a29fa6f9c2b9102253cc4be8537270d25f69748b750d1a58dcba9863485735e7430a82b921da25f4b98962f22721eb43d587a916ea18c4a63908725fa0064037929905c25ab24becb752f3a0ae487687a90f561eb44be86312802562c01087a9047a37cc5cd558baae22c74ac596af2cfe1c2c3ee89a90d7e22c410e8dcf155d5006bce90ed05721ea43d587ad12fa25dc3d587a92aea5a9c6f9979e92fb25f421e95150e5a421a4bed4f316ea5bfcb8892e912e626ec0bf91c72ce6430a4b9c97312fe25ec4ba802311a600dc4c0897d125e1d3c26e85af230e00c474850ed85725e7487697312802547cb3f89a915ca2c4425594b6a8031854b98962f2f561ebc3d985d10ba6553415b97b1127e10f438494010c5e4d6abd8c5d30ba21ebc4dd8b571dd618bc3a683e32c6e1c2c69c87e0af57426c5ba92fda5d25532876d79d25fa0ae45ba97ab0f5e16b487694f1087a543411e94bf163a1fdc4d48dad13d2289c52f8ad526822abab57d4bf2d5e1fdabd7cb3d155d43b6bd585d109de1ecc5ba92fd0ec20ae4bce89772f5a05fc31790ed07b20aac158807d00321664adc50ed8ba21ebc1f190ed086659ccbb1807b218543b611e90ed2d664a443858b1d2ac21f82bd6c635231e0f84ab882b10416006494885290e8d5eae97e933b2aea18cc0bf863116ea0ae409889770d1e14cc29696a70f6a16acbcf83530db619dc65b805903e205743e68674a5fb1a345ba92e925fa5eac0bf862f238e58dabd5d2fd0f6653cc97484c90d1a0ae431a85370b565e9c21e951526b6471c0d58676af5326f422357a78d1a26ecb88918f07c25e9637b8b5ea5fb4ba45ba868d298e18cc843933b18860f5c39692fc85730614ba782b8af3f1af417186b885735e740c2861505725cc4b17979f29aa52fcab0953507c62dd4b068633092e14b42d687b300f202541ef820b2cb61fdc4d48e61110e0d0472257a3830a5e8cb06579f8572027404d87651e2e543e49d818516ea543c319955520fa1ecca0083dea8930d0485f520b933626544588bb50fee373c8154f17927606145ba89bb012924ee04d809d24150ae615c818512763c5c0e297a32a1d3c5e0c28b752b5a04b40ea81e10c661ecc2e883e1231e025403e820b2c1a156478b493b813a026c3b2818529e65e7c0f081c5238e24ec03e42b9813a0794bcf97a100b20ae4b6881cf07420564a248b75021d0ae60f2818503aa0ae4bd1c6770aaa125abd0c3a912955e7e04e94f3288d5e7640187ed0fd250142ae8674af37142c9df8d2b20ae49ccb918ed4af332ad4bcbd38115595e5603c80770e955e4e1838708af2327a45138a5f16a95e3e4f28a2314b62d52a76d4ed0d995e3655a8341156a36e4543578b84d20a62a57ce6d108e553ca5783bcaf13096c5465787959243ac54f5025a04a2c5abc2c6e12ee15e0e0bf935a8c0f172c1a987b52136011c0c388f10cd2181c00b80dd06f64d6a99dc69126754d6e9ad83deac4f1834304812509ce589c99d8f38af031e7c3ca82fd06695c6eb8d8704aeff2be458b8aeb09564f1a771cf3902563b8a84dc35921355df653c8af917ea2a9abb5c5cb2ed61832bb3c5cb0c1218340579766ae5b0d04b96577badfa2b12bbcd0eb152d5dde5458a3915815dd61d08c02aee71b94bb8c3a918055dbe36d839f1e455db67f28338aed7457c3195769962252fc51c8a988223)) (q (ReplayFast.packedGroup 6 0x53f4412818718a14cc63ce879505ee0c9472291c10e925d8c2ac855f07b228443d887b306b2579a722c72512b213440bf949118a10c7619481fd04064fe400a880d1c8a4e1cbbf93312a521e1c18e8ae515e64cfc56a88d9285e27a451382cb155d0c7604f84f10136578418e8b75012d4cc6a30870b051a2b94579933f26614e1e7228329013e13c40fe8203002a2dd487887930b4e54a46288ae515e62c44b9c894715fe2ea4a6a809f1eca0c2c13280210a7a18c42d6955910f94cfe730973916213916194809f09e207f410193f9002a2034bbf90f10b4e134472282fb060a1e5c385938715ca4cfc57953878e4e4a5c2e99086a67f535494684ab29de4cc656a899b2f5d4a5e04d809f063a1c9c04b824f0d2a5312722d0f10b4e4fe44068f65252e05fc03e83250f2e0c2cbb18ec504c931465ab831d012d25de0bf97628653080c4068c5106524ea41018e4518a20ca487885a70b421e1c903843d002e006c00c971112ed4bee17195969c8b080c6288329101a391497d877f087a4c2e0e2867ca5f739141018c51101a10f40e2867d040631441948e45087a169c3c39206a51b2bf456989e51446296c9468aaca5db2b7c5098a4b13aa2b2c552928d8b5e461a903c18516ea583424b863320fa1ebc3814e458406005472292070b1a168476a94511a56142c839868309560d04a4b520798a243c640686749d9f13bca90428d851a2562722c1fd04064fe46288b75065220340c28e45075604b40ea81e123221f4a722c1e50f1d3146326865f0cc231425ead27320ae3b54a288d2b0a162f54839432983fa080c00a880d0f9e1eac194843d030a18ca194c7ad06520cd416982dd07b10ca65ba83290e9a358c72285a10ce9391682b8a391da9358e04e8f170ecd0ca6a2e87970b425d3c0c2817f003600644ac897683fb080c40686e11dfe080c9fc880d0dc2573c722864d0cbe1984628832900ae0054767893f29360c040fe879d12d60a54385858d05c61f3c03e87ad02fe0f7c1f18d63159a2be45538df38622394a6b1cd151be616bc6b190f11596337c56950f18b5e4814ba68a709d9f1b849fc880d1d9e1f3a86dc2e304993b3e19486e10f5a436c0fe896b21e21eb48c883e1056a4702628d4511a5631442854e458406203437095cf00ae39141949207073e0a6414d8263047e2dd4767520784063914194809b101a1b84ae78057002a4fe4903893f293607f44b5829505c61d249469086a40f080c722880d0dc2573c02b93f9240e1f3a94bcf652d3618ca903c3290dc21eb486d81fd12d65d3c878c17f00fa5d8c90350db8136027c181934b07c20f6414a817f2ce53916101880d0dc2391477fc39f0fb13916101880d0dc2573c9fc8e45087a24c42d08efe9c8b0614ba79083040537ce4ee8a5314362b3c554972d14f5358e1a08a71154a2ab408e84dd0956436a68acb0515f22ad491b8a86802b080c40686d31be6197c3308d6321e200547228d15127e0bec1808cd70f2e1cdc6e34d15a52e05fc0858743298201f42d38d1519ad4a5e1a98c8f07c24a7c17b8cd6a3ab0bec3ce50f19ac637cc330865f04061b4c4068ebb0f9e5d543d487ab2a6643c449f82fb19ae1e5c3a1817f0c6e55c429e80211f5943c63d687a927f243c40bf8b9d2ce64cc2878c7ad0f561ea41f082b10c6e55c47d64d639be6198432f82030da64fe440695cf00ae5dbc498832919ae358c0bf90f107c64d6c88cc7ad0f9d43c610193f91be6198432f880d0da6573c02b976f126243c43269119127e47540fe511984064fe46f9864d101a1b4cae780572ede198432f893121e20ca466b8d6302fe44648eac70b2ade2c748ea8acd2efa1fe28ead1d5155251ac53d51d5a40a2a0288cc80d0da6573c0fe830324921eb41f050f18e421a347fe4eff8cf655fc0f8863303563bfa6f9cdf304053d965ba82b1054e3b3eb538096802b5144695850b24e6005482b4e458da62034b674df38da620343e787a90f565d3c0bf97509ac70ca4369874300fa07f4120934b052924c69a4935328a2142c4989272945b123c26442038f76080c042833d0c5628b450e94e119832b045628dbd159128b63dd8085067a18ac1cd881101aa198432f864d12ea015c70b976f29be1a346608a2d1ac60beca8a847703da471a6b1c68d08e211bc0f682fd05ee471c3814a2d887e1d94516846e99831a34a16841b0a621cac9e0462b99822a8215cc323218d080e101865f0cc20ae440884f10c9a1854774862b17565cc421a8f312c5e3b6c2d78d6321da364c4928cb1180a32547228c77068203ac6c2849b11ce0db41f1869f16220ad418e8eeb142225826b1c8111cde0e9c0f792b50dd60a3c23a462b8572204477482030cc2185431589811e6225d46f949818cc2197c87849759cde0e9c0f792b50db601624b4c3a7233118ae15c881129e65024315835311720e6c7398f31048a51141c1807d035211da315c2b9040618aca7994090d1a198432f87ab0f5a5d5c67095710c5a10d41ef8019055e5e92315c2b910223ba4a7994090d1a080c32683b50c2a31ac02c89731e0218ac31485390f6a4cec19f835b276225a44ba898111a600dc497897b1ac625fa315d4f328121a3432f92cb2eae5984086862b238e07b40d7497390220e9c98544cd8d1a0abc8e387068573080c32682b9099a) (q (ReplayFast.packedGroup 6 0x4bf21e7c6e500a6573c1d487d506725d04aed82688653200cbce827f13010a3640187ed083250142d180bc8307005436c8457030610cc02a96cf051a027c04d84ef255219b45ba8670851b10cc0c18457002a1b641468267079e24c432f8b7506510a360c18457051910ce0c18457002a1b64219809b025e20944b985d306b6061c06e811126b525ce4b9868f0d22025a4b9c09b013e25cc04b8263046e53124b9c61509721ae4bcf870b2d4e1d1c32685410ff22c744d489a71232317c3f087df034225ac4ec8a4f159a0fec82e496b92d62cf45548d9514e125ae4e18ace904b0ad4412953912d61e0404b496b8a725d5a412c35927662d5a219c0150306115c36c828d079e24c432f8b7512d610cc41282372d8a1d2435e8ec509862e4403e496b8d1e1a4404c48259d0210ca3a4d6c52ec510ce59d84b901310f3e22b86d90cc206145ba812d03aa07848c887cf0ce6125cb0684c306cf570c28b428d83fa24c432f836683fb198478b418388ae005436c818303fa0a3404f84ef0ce2007c1ad818726b6463c1f0843300f214f41e74671ab5a1d241ac82b107b20f8418e817f2ec61aea277c09f0d1a0ad427783070ce21d243c0c35b19dd19c63388eea8e933eb425c809689df0ad43468dc506b613ba338c359063a5312277c2b50d1a2d5c3848fad0916025a146c6d908ae07f413384ef051a400432f87ab16ea0ca4a63828c89df099c36c880303fa0a3432f8b7506520d9e29b897c865356b41b384ef0a1612e426186b706520262285c6bd1f5a269471944ef8d721aec25c89a52b6e0f621b3c3670d7a1ae4b62967286cf12e426195b701320c7435d832997221d1a18ec9a526be59ca146c01b003241cc10ac01720ae008c101c3412bd507f63308f1703ca5e8a0c1c6d900a6573c1d4818301364ad43388b750262540a0c1c33904d208dc762925d053500563dd8203101a005404280d5067a18ac32f86610736343c50e93bf1d6e2b0a00ac203002a060c1a988b908120e6c1c181fd042a042c1ef87ef2621085673789730dc201620fec80d073607f421b840911724cac4ba823d048a1eac08593d90c6e55c49c941fd88122d0423881ef0215060e00a8203101a060c21b843503fa1fbc02c832917aa08543a485a1063a1d7414684ef06cd0c765578aff26aa2a020fec80d0da625d43f781fd0b42197c1b38583063a1f5c3a181ed0ef107f60fe850a86cf168432f879d08b619ea0fed27328a234ac8399057023a03ac025834104b649320c1c203002a060c04d94f703fa1fbc3a488250e9a1d7ca6a8ae50f025ce44a38ba906cd20961018015030607f43f7809f013653dc278896b104a3b323c0cafd0b5e2bf43c08aac879f0ac41e796710c6d25ae195880d12d61e74a0490c70cde1f3c7b294e283fb0cac40686d303fa335c181940922320f623a4caa706821d223c0c341189d060e1018183002a1e043f78059065208546b18bd50eba3b324a7cafd15c6583c54b4781901a1b4c3f797550ece168432f8583063a335c3eb94090eef3ac43a1431d901a19ec31884672e79060e101801503fa1fbc02c831d03060ca4766474995da2b748fa8af089df1684406954301b25a9c33d84ef03da1ddc03e4329ac8219844b441838fde01640c1940919c225cc3d887b3042a402c78b8bd4863b07f43f793f9101a39bc10a8b75063a04b475f8bd50b421e743ca83310e925a9c2948ece863b085478b8bd50b420a343ca42158cbe19845ea41fd901a1b4c3f781fd0b4e502418e8797042a0cc44d28e33048d0c762d394090e861e340f6817f24a206ba10ac6d31cf628b435d41fd8f2a1d0c0f6867e802b080c4068329063a0d4c00a875f06060c241ec929f0b4e1e0200ac203101a00540fe831d06520ba49fc821505f60c046288e451e3a169c3c3929f1b8e0af4ad9821d163a53545888ae515e62e944a3894f16e22ed46098c1b120226743fc8aff15aa2f842d786591482448c640922901462d5278ec20306520c7400a81fd101a085418082fb18a239143c0c6750c9a1e02722d73b275e060c349929f1422025a628c96b0f2e4a7c6e38a1100ee4bea10ac09f09e2134494f85a721e2193410a88250f010856268929f0b4e203475d821489a30d4c64783d902fe061c988965a842b027c278880d21e21e743ca864d05ee39145728af3162212ac10a431d865207f41018015063a1d343af8ae515e64cfc726431d865207f410193f9002a20343b4831d0c9a314417d830506025dfc78e87f91352269c7308dad18be331c26892ed252e4cfc572529785d2026c04f95e10e062d4434087a9012e1f4c50883ab07c604cc94b52eda6ae2a9a94bcec70ff2269c62f87e30aa626bc41989a9123236b473092ed251a2e943238719252e1ab45675297a85e1114223883f1102229c0ee831f036a09b41c944d1813e13c438587e107c654c450884d115ca5ce457944d18306134494b4f1da7f25dfc3268059101a1e743cb866f0e165b3c3e787ad1e3a2844998c3e31d8f3b1c3fc4c51863a1934194809f09e207f402c8203002a2034998866f0b4e314404f96cf0f9e1eb49c38f1d003e59b278ecf1d02b232dc08781ad26b54e1e3d687a9056a3712998c31d0c9a0ca404f84f103fa080c9fc8015101a4cc4628c82515ca2bcc3fc933f1351209615a81831c8a) (ReplayFast.packedGroup 6 0x168c337940908e60f6417b82d305750a0640886d90f9e1eb43d48dcb28b25024ba7850b07b205fc25c89a500fa5aec8614183a9e63382088c0150222203436f85a90502060c6f4865f2e950a061b386612615060e0c1801502221b7c40687cf0f5a1ea43ec93f90b520a04ba5865f0cc24aa414686df1de20a2c498879d0f3e0c0c8e0976307b10a06406974b0cbe1984140874302fe46840d583da8307005408886df101a16a40c1974b0cc20d9e49f91d50879060e00a81110dbe20343ec93f90b5207f4ba5865f2552060c146d6cf02aa46820c1c6df1de20a2c498875f0f390446088818306ce0a341e49768886736f451c8a9a879f200c20a87ec87930054088818306ce0a341e7870b07910f3e36c835308661ea43d786912b5a40c44db81872bae1044122935b23990f26b3f89ab1c3652fca2a428d9cb60f2414683cf253e1d2c03b86e925f50f3e298960d259624fc21e8b99060255343498708851b0f241a9828d0d2a1a4caa6818711e2197c3308bab127e0c04b8d935a87931a34a79828d0e5a371c15a86f72c1a10f2146d5152b420a34829843d0ba641f4b064367830604441b384d107c6105494f84112ba20f24ab095348793574429892cb07921c2c76387e10c9a2654b538bb52a9a469c3fb43c98a624b2c5a7820f2a990d9e0c18111002a1b6422b836707921ea421984ef0b46130c29083cf00a913be1a9929f2d721d1a219c6bb0d7208f412284c32b290f3e1e487ab0f521b64aae8079098647fc35c86310e16193458c94bf0fea325c4d543c98db20d4c81889b7079200742e98187231e575a1e4c45706a656b43da955b047a5b5a1b3d4f32e21060e0888353002a1b94425839f0f521eac3ec93d310065cc40c184ef06ce2c743d58edb21da59fc2d789a9134e246462f8d932a6a19341f186330216144a1b3c28d06ce0c2417d830506020a4c384823f0a621d2a1b3c43d013a19841e7428daa2a568421e8661210d060e0888353002a212c3d493d30dca0e7c3ec88032e62060c14686e5073e1f64401835310961ea49e987412cfe269c62f953507c6535c64794dd047e061caa69595096a0ca62d1852d0ac10a361a9884b0f524f4c372839f0fb2200cb9881830f565c440fe807b0a62421ca6396610c6e1934219870b02164cc428941838dca0e7c3ec8803163a1b941cf87d910062c142d7884b0f565c440fe807b210e531c32684330ff222a45434111802a060c088828d09de0d9c18e88030fda1fa41948417280a0f242ac824f0c6e1ebca86953886cf00540c1828d09de044472d973113023b6c2d78673127625d41b3902b2c522cf41a0899b1b5a221c341867092eb1c2ca8a8681251a57a43868a63145627b44b5d187156124ee326843d013a0f3e3b2950e851b044400a8615051a25ac1e795312bd20fe49c041118306115c0888981127659fc4d48dad25da2abca7d89e9144e297c9a08ad492771a3449d830906025454384870b0e5a471c29c817f13860f8c76387e10c9a266c4ca908711622ed4a9c87f72a1a4dd4815493ba9e61a3421e8267013a19840c2893b0eca25d4385872d2db225f4b6095550f661bdc1f1821b0fc208749054981956a2a7c7ec8977868225ce12d8db08223115c00a86d9030613bc4bb8a2d087a04bc180898112e60d6c0c38a1102220372516c661038a5e8a4bbc6150306115c00a84ef12d61a344bb830906025454384870b238e14e40bf89810c66193499889c3a6b628441ac80969303026c04f9539046e21424bbd4f30d1a18540c18457002a13bc4b5843d013a19840c2893b0eca25d4385872d2db25834aaa96c10f661bdc11b83e3043609443f0899b132a36b45da87f724e240aa4bac661240d25ae58289f514d62b6c55a8a871a2a32d41fb83f5117630148ec949289df014c1d496d1087a027c219431daa3e52fc18e83678fee269c4d58c5f1c361f84a9895e907f2360c558431d962e2c8456d8ab523062a7a0c1c183002a0c74146973106ce0ba476d85af09de53544b590ed023a59fc4d489a7123636b448c8887009e320465a92cf22221804891834b147e2cd426f881a92d72ad4412c4f32cfd13be0c1831d002a0a34b9883cf07c63b6c2d78367056a13bc3268eeb14221fe4aa689a9134e2d4448c8c5f0e16364c4b58a8689df005418e828d16ea060c1e783e309c90f3e76d97311a2a43b491b9796863b0d9c04d809f030600541e797310866574476d85af0ce6193418e84ee8ce757443fc89a92b0a36b46de867195a627945118a5b26822ab218ecb75063a139677592fc863b2dd49748b8b012e0c7434a8f4516ad10ce37280532b9e0ea4954867325690f3e0c18015100609fc778976886cf060c00a83cf051a5cc41b386e504ce57448768edb086659fca8f94bf1356561456a8e1b16ce360a1b3c015079e0a340c186710ec20d9c5d5865f0b3a2dd424b954d06b213941ed957f0ced1396a298676892f1674272968f2b710d9e146809d0cc206145ba812d03aa07848c887cf0ce618d424b8baf06cd19c600a83cf051a060c0fe8bab0cbe14dc5ba86712a9a3bac4dd8977254519c632f92e8879f060c00a83292e620f3c13395d11db616bc21984efa9aa547ca5f967f135226acac288871c360d046c1443383fa2eac32f8b7508660d6477582b70d2a0c7410d44338cbe)))) (q (q (ReplayFast.packedGroup 6 0x8d474b520b813e482c01084b504d2490634b807ca417593c9f0519983c6049c1d180531e4204048fa84b52b8e08d474b91550cc63b9a0f1c3a300a646641d181e31e4204049055225ae624ef49168edaa417073c8fa81d11dcd481e2d885af15f547ce11a8355083e530a1f5c3a300a647cc04e812703c60fac955920700424d42903c3a323e6078c7908101024e014c04e92a9052e08fc2d1807ca3e70e8c8f981ef1e4147ce1d18053020a03dc080814723fe571c8f9851d09ce04c28ffc021046a27046898019026213a49a751f3ab8e12d4a16807d065a47ca8fad42d2d4201f28f9d78b23cf027c04d83270532331423651d9a85a51d403e51d5803e04c28e9c3472669473610e90450d021a9a8e0c7e90aba19fa8d5c57d0b1219f28d3c39b1e9d464608383a127be05828c1c33505ee0bec1ec513b86a60e0c950810705c601f288ccb4b0bc543c63d99040a15f0fe469f82cb24aa268283ed74516dd41de0d68c6ca017201c9404ffb9d6e2bda77dc2450d750b562ce8efa8367006c16a418f8366063c84a4f918e2649027b2c8e30c013c767c880ee9d9b43e491291e69aeb0d2477b93a51aea3b3440c8261023e0e5278bd60311cd3bd6121839d07013b468978c810ee21dbc91e8f029d9f0d049f449c7807e00ec4e38a1a9d9b212440c811f22213afe2558c269d6f2ba42558b149d631c8434692b89d172e74120807c886311bc23a9409285a0b940d584309cf70fecbc74e4588fe29ba6d1c3491b4538ce18d8a9e9be31e94a514ded95ce352c58949918fda26443f44dd7868241626e4c3310f2d371e17b87029b7f05f483b4d9388e605442374d8391763b2a498c219126135c61d8846c9ac7333c58b4d1b8dba4ff2235c3a308d5345611e92909a1f2ae45608e0f15791a8635084fc99df09147f04c97a5c2329c35c4c519aea239a4fbcc5f192a27da0b5c68902d5306e3d283be97cb13746af87a516dd2f56197823f05352eb649d8ab493ef27dc6f68bb084771a4411d86ba971731b403e87f105c21aea5a7c10507112cee6f887bc945b49845884a1d95fe2b94b078a9894232f9428349919d3644f24c4d1ab0fd925f658b8ab5244e2a7a4bacb21153e363c56d493b9592553c56d432388160c8c2364931962e54c4afc48f1a8120f62454c3f92891226e06f85ee906b1a0c1a08d6f045235c2418c6830e8d0bae0fb80b905d51e0607c85f08edb3bd445d47478c561e948dd4011802256ba0dbc5c5036e1fb4008926d0be51ba606f81408ce718ac26e87a11abd19c64b086830c57137412d811d23a635ba285cb9b1f5a091c03d84c889ef3a2c50244ef9d0a2b121e6c3cd15591396a92844489a3375c3fa449792d22f5224ac7df0fc61c34a984459955a2bf465a8a7e88ab39bc408851f1b9601521e6caf104323e0a1e4c2af0e4e1c0a1b3c07909ed0cf692b87f6865336fc557431d813e0bf604e843c85770aac1ef428da0062b9210cc34115590856261940483071b941d4934c822313748384109901a120a06ad5e92a61034e00a87b70cba034c4088ff92ed5034e00a865d01aa1edc2e5860d2a5a5e740c1810906a61ed424a81111096034cbb483530f6a3cbc478954c81a71ed462180d32b59060e3db865d279a5cca084c0150cba0354bce87b70b961834a968183042a139c1468109008e0d643da8219293a04acbb9831c851b172c84d946e850344e41454215822200520c1c5cb0cba1edc08896272ed504463db80858cba5cca00ac7bb002a044404280d5067a18ac32f88110736538444d903f143a3302088c0150222060c6c386df2d62197cbad41838222204400a8dcb03060d4c45c840907363cc4a22903f08ee0e0c98881ef02160f7a0c1c11110223ba400a8183086e10d410a8bab0497197c2ce8674842b10d421b88111b9640fc22c865f26de53a400c821483fb57ac01141838222204400a8dcb2442060c0fe87410502197c3308bab04961eb414682b901b21f2c76894090ac219fcae1913a857320446e58e6f2c690a362d1866f28120ae4bc1807c8497060c14086610222204400a8dcb2442197c5d581fd0e821f3c3e980d9074e0154146835906b6092c086954d065226440f69292851b197c1468f3525be1db2146d13b0a32168ca0490c705ee0f62140c11110220054910818303fa1d043b08b7528b2502414087a90f5a5d3c1ec818502fe262403e948327e2553424b8baa8503044400a881128b250246e5922116ea060c0fe87410fa65c041d3812d1d7e19d42ce8bab1eca52ca0fec1112442060cbcc973103fa0a34326865f17560ad43c0828102621eb41ec83e107c632dc68d8edb1b0a0a2e8768a868503044440880151b9648840c181fd051a197c5d582b505761c2c3c0864d05025e64b9887d3074e015414583670f621ecc1ac954d0a7218dc38483cd05fa11540eb83c909a644ec24d93c721da3b6c2d7883518ed0f26bcc83c921da3b6c08e80eb0b5e18147fd90ae87932c5c9e38a9f2aa61a0c2ee8bac86cf33848bb85a30abe47ca15dc78129022d44aa6428d802a0444408922103062dd4a2c940909c90a2eb98805505163b6c87688310fbd0a2e59093c709363722140c8111b9639bc3e780550f561eb467085a3298e4aa20c1c111102200546e586d91cde1f3c02a87ad03060a0432f86612552) (ReplayFast.packedGroup 6 0x290432a84d71f61142e406801b0032005c27b896112fe142c0698a590d06010433890731d060e7c3db829728a2087496093008ce3006c00c801709ee25844bf834119be30a4a28450b8036006400b850b01a624da285c0190036005c82b850b12f64fe44a086712cae41ca338c349092e4d2400d8019002e13dc4b0897f07ca40ba285c0190036005c4bf85b109ee258482b8497269212ac31e85df123a24845b888b70a1641cc11483f92505142e48e88ff122e2ea400d8019002e13dc4b0905712fe12ac24b8ebb24e6096c5288fdf0e9a1634a2e44f789ea13dc9c9953289ef006400d8017092e13dc83986d3008259ac264855b0abe01ec406978089ef006400d801701a629644bf84f70c7a142a27bc0190036005c27b850b84fa25ea27bc0190036005c4bf80d314b216c4369849726920fe427b8681173654cc10e93931b9e126c8f144f7892e428c9a444979fca006c00c80170082142c82b880f092e41cc1cd86710dbe1b4c6958961185651443db93e129225e6c9d884f698571a0c12d801b0032005c26e8ccd12b6238c980893701a65b1c939862b0f4a357a338cfe50036006400b80410a16125c839839b101e1f62285c6e11855125e1af8019003619c4a5e94c3092e3b5436995330d1a142a24bc0190036005c1af80410d32125aa61d4bd1a56006400d80170ce225fc0698a590b62415c1af804122aa530c4b08c0f24e60e9ca8154c38da63172a5ec0190036005c0238041234919c682b80190036005c02380410ce21eac3db945104b652f469586df1b0e14749e7927309362584a60c229026e2f9aa5ec80f09ba19cc93983a70fb220d43698ed48ce7096c1a0811d0ce652ce6d28eca8ce3415c1a0880f0036006400b94911ed651449398a4d1a561f3c3698670a94b1edca4854978682165aa48c5c31e71520e9e789b6a34b1b7c8d254818f9a19b428f546f820607ac0ac4f278b463c9aa35ce6f1022424c1cd87d8a8c3441c49b53a78e5a4e9aa2cc97b28ab453ca9954538b0a13a4bb3543d822650ce32692549f9f047c5c286cf0d9a1d4c7e75401995e041c73c51ff80a60e74093812523fe011a9fed2b921b22c3a669ccd31a7d4fc61f18462a7c31edc68253df8e422c229dfc0550a414ece3d2836aa50f1eb43d58107250d4ebe73781ef2b6939161a48e451fa22a4a722c3491fa239129c3c7ad2d6d4e069548f550ce937a63db86d90b5220346f4903f013e0e6c94a945d26df161c28f535f871e0d041a5839304ae58228b3c341168e21f46ad838d0b7e16f48b353599022372a4fcc5c7097e17ca38dc39710710d8e62f8c050b62118c3ef85df05a206742a8883d104e01b442f88ef12ce1c6c4fc80ef06c61d8447349f9801602ec4fc471b980a16c42ef855109561c6a9a8c00b017250cc7ea856f8ade14929a6c5c314623b743da90f11e714cfe2af8420a67307440af5201a2fa480299ac21106a610f476283e10826062a502d3391249032e50280cb09ed3af675e8b6ea617193c85652fd9b5a5bca97dc3df07b2072c49f4ead9d5a481c57652ed9d0a563c1c952df99362bea965c9eb0bc64ae657584ab162d4aae31e8cfe9d5b481c756529795b618f45665293a68a0512948c6e118014a368a48ca7013a4f226abc3411aad4a2e99396171441463e8c7935907b5497694f84c128e14956a8d87f8a41720f490b86a2a333200c8cc4ff591aa2ed446c8dad0ff23efc1c74ec98b86183c30481d11d91355e1f28ff51aad406e80d90d285770d6415d501ba03645228f9d5ed00f945262e187b7229146662e187b72eb24844869901b22934524652501b8b863b2404e81d1194e45d2764d3c90bdd1e062e48780948b1c3c5224be5923236b45f24e9784b63b2a693c21d06e1348e114870d22f9254626b84db166d04de1a0894712a22d1c44c88b71d9609dc09b836c949b203c64f426d97461dc472c82c704da58224a4c7b30b9a01141c048bd8cc650f23b0d2170e35165e1fc972a8a7f25246c7430f888a111c18796c8896b406cbc9448f80fa31b475143eb902611da142c7b10f661262021c04300a6349a0f4cb0703c736f458540438746014c1f586dd0dca01840f19735024a07a42cb841f23e6010c27385cd0ec254643048d2307021ea40a3823f050a01f423684b5091e14fc28c476183c65cd40f48597024a47cc02184e7083e049c029876122aa0c9c405922a8ec3027c2bd82690a321a5c25a807c8b2f46642cb848f83c6049c09283eb0dca01840f4818b0746014c3b088bd064e0c141488697046a01f402184b50a5e139c2478498917b455421f84e908120d4c1ef82af056e01f402184b511791d8609381250746173402182351d2e458421f4597a3320fac0f186dd2e6a049c09286e30746014c3a08ec90086165c11a9529149a10b474b91550ec24a2a764c1e903c65cd41f586e500c21b74029802109ce1734247853f0a3212d4a16807d047e1a5cad9826883d30e8c08081e91e4114fea9484990aaa15dc29f448f83c61734273812700a61ea43d8848f1d9214642bd8cc50d2e168c5df519983c6049c09283a300a646642cb84e70a32168c1d1920b1e4207a48ec520b874604040a391f48b2f593c02182351d2e455427485190b2e50b41c0519983c6049c09283a300a646640a381e9241645548ec84b50086)) (q (ReplayFast.packedGroup 6 0x4abc3f687e9020644f26ddc80304fe1edc06991eb26c62aac5bd8aa89a57200c0474cbf9b5a221c3418dba98570e6c60c4c298abe17aa5d5c4ab14ed2de65778af506221d3c3fe4a598f6e173430649db8d6e17d24bfc5eb0bde157c3b1494186a6062c9ad843d191d06de04c8097012a06da49bc3530b9a1ed47a98693024e062c9ec45fbada210f2202cf91107d011e1b68369033a0b442024037822e206a00dc04b0a05005e0db96a3006e415c3e28983168e2ed44c58b810032006c00b804722aa096c1c9838d0f461fe4366864d0bf6276a49acce70eb215c4367492f8f4a30f2469c983168e096c4c58b811c0a1b2a0d9c6250a8e1f7a020c9350aa620f432482cf25ed00de00c801b002e25fc90f8041087a01049a481b326a625fc3ad8bab13062ed45f087f9131e20cc5a38985118e317c00d8019002e24bc4698037126e25041a483e9283a44d422383bf10a62de40c7493780824d245d58c990036006400b892f11a600dc0d99353059641cc4bf8983176a1fe4326874d2a66169452c91f7126e421cb8887af00f252825bccc13168e2dbc08e87a5069a0d2c8d8860094b32eac4c18bb50ff2193400c801b002e011c8aa89db8c2251420d9cbab131e20cc4c18b47176a262c5c081b700824d2400d8019002e24bc46980372a662de40d987232cae41cc1a092711ab61fdc3a687590d861b1c4ed8a5922ce47dc89a838b0b7e21924edc80700c21fcc3cb83e313b52de60db8bfd2d4525fe0db8bfb2d4525ee3a6870485870f1474e82c30541010600c801b002e0104a289511036e33a4b5144978b521b8c28f424d86822cba020c01b0032005ca2c897b0032006c00b8fe50fb6125c020954d0666204c2d486e305320a54ba483970499125e0db96a30f7a260c5da953313e625ec36e81b72d461ef44c18bb5092e296432787f51ba21d349d181b2892f1b740db96a30f7a262c70d8985192a317c27a801b0032005c49788d3220e25fc24b830d06660cb401187650e9e3e443b98b790ee2164c03e8715121e063441f4bab836e1ef4b51497b9a5606dcb51897b14b22e0e65f930092f734ac0db96a30036006400b80411fca01843de898b13062e045da8b47182625ec0d9833305320e5c1d19073196a49ca4bdc9f309ba24bc46980370e9e374475593a50cb23f3a24bc01b0032005c0208fe505320a541cb83a3043a41cc93981fd868236e20dbc019002e006c0fe9073036e25eca9991fd2c3106de00c80170036125c01187db036e415c4b0c74f09ef096c3fb8db1016726a43d180b2836f07f483981b7092e006c00c801700820e7cbb686db2a9907f627b9451036e4d2400d8019002e24bc02088d3006e45544b0880326a607f41a0949720fa037c93983a902b925864b081fd8682415c00c80170036125c0fe496186be13dca288019002e006c24b8023008245543a7896124e63bc41d495cf1a56540c36d850b1756004449b496189ee5d1ca2849459cd21b3a0dbc81109ee514400c80170036125c0118047008206dc73787d924e60e941cd905720e60474339825b1a563b2c28e88bb117e230424d8c051702238c63b8ccb13ae25fca308ed48ffb275c3278fa0836f13dc4088019002e006c24b804112d206dc69586d928aa2eaa0dbc4f728a2006400b801b092e008c3fe850b126e06dc796954c8a1716dc28547fd89ee514400c80170036125c011897f01a616bc52c850b8c9e383227bc01b0f6e005c00c8f390b96296402391550c221934a52897f092e008c3a784f7269220447fc927f0fa649cc83983a501d6022c3fa89411352246c4f58ee912f513de00c80170036125c011874f008e4554308864d0ffa13dc00d87b7002e006479c85cb14b245542d68f53294a25fc24b8e1926a6553431e92b689ef13dc69580170032006c24b80230e9e011c8aa86110c9a1ff44d78833135236a4458891b1cc2142c76a86db20ae096c6db87a31b65142e00d87b7002e006479c85cb14b216b4a52897f125e234c01b84ab0bbe178ca99863d0c7e18ec4bd880323d61fa4839870b0682211c072920a89ef006400b801b092e008c3db874f008e455430894a5008213dc4b0934f14721b944a244f7936e1b64a4087ce892f125ca5e8d2a892f006c00c8017092e49cc27b8109128913de27b849724e6005c00c801b294a51442858ed509ba1b4c12d8b832bbe35bc4a0895b12ba238c461930124e224dc8398b27098e55725c1c25b09ba006c00c8017125e234c01b86810f421e8c3458689071a54cc45f88c10e4231cc5c088e30d761b3c30088b5043a403470144978032006c00b84f7294a514424b905710631d1c3d091ba8a17005c00c801b09ee5294a28850b24e6125c4189056892f13dc00d8019002e125c4bd880123b62964490c5b7106b193c23f44978dc2125c9a4801b0032005c49788d3006e20343ec839f20e619c61a0907c8a17203400b8019003613dca5294510d32010434184dd0a161eac2419057141220d4839450b802e006400d84f7294a514426e92111a0a415c839825b1ade2e0c93844f78032006c00b897f0a16034c52c85b109ee258434186e120ae125c338897b10024a2449589408ce316c49a486830956006c00c8017125e234c01b863d147224142ef96df0eb21c5c48b891d12360d345da8ba916e231cc4cd87f91ade) (q (ReplayFast.packedGroup 6 0x36343f541118b6e04429f7c7ed27de17baa90cb0715c22a5453e8abf2e462bbaa88c5b115e5509655585b1154d4a2604e809b0ecd337e4008cdf0f9d39c68fb8aa899bf5484a888caf10021fb40d58e71284a4a24391870b04fa1eac2f78cdeaa6752dc4d44cdfa6c653543db801515fe3ab43d388e710ae230c4aa8b7123420cec4a786a519be5332a90d4f72a221c8c40092892a4250949b1827d0fda39c45d394d50f6e005475687a7116e0f8ca99554381ba0252a99d363155e2a0469e8af2aa6355bc4435529873e0e0a81bd037160d32fe9b18cbeaa4320043e7551190021fa241aca71155620d455442f9860e0be43cb43eb83de0faaa87c6d52dcd540e0f7867ea9fb1a2c47381ff0d992eae5d58a78a9bf0d54a6f511b873a5b822b2c565223553ee8a78b10a9ef200cae7473f80421a44af7448f8db240c43d487ad0e7e123c2138ee4a9e71b6c6c054f1866a1e62a77c35506ae025207dc0fb01291cfe39f8efaa9d31ea43d693d2912f0c6c1f4889719f153863db9459260d537e1a983572782122c04a4ee587423b924e1c68d0e423e5a19bc47108ee0bec19b448f8db2123a10bc9c326b6085c1adc35b01293d967b288e0a9af1a3435c86bb208a269492f85830e05530e15b868d0d72514c92f92a29f5b1a3484d8c431f5a0d6c25f809481e7050c0a280b701e5071e3bf877d0cfe071c33a535f8eba1d7c00b5097a76a425a89fd13f0fbd1d463a897170edd101646c899b273e290420246a98e1a26a44d38e611b5a246462f8b6f22224b3c5208f911e161e8c1a5834d107e477459a935f0d5152f6541892116013ad63fb8d3b134e18f462f8b0b1d6a2c1aa52caab15522a9ca50c64f0c7a4e0aa48cc9b1ca62b42251c81b094620fa678c3411b8633c45b5548186a60f7a3bcc75f0eba1de400b54618692466c7425317a62e269a3bcc1c503a61de2a29c7af0c0f1c0c2c1870685fb0bf4a2987b706a6027c15a935b07b20c248af9461070e0e0c303921f8f5e17342e58f578e061c242ac853a8c0f027c1a9909b0f6a183c124921f0d26181c03d853b1ead51861a9935b22be026c06681a50216250432e8ca485fb514c3db835327464c4415b838728b21ed434980952b8e03341ed82fd002e074c30654538f6e0d4c45c840907364c441c183d923e60f7c21a8017019a0694085915f0316170ca29860e89e713cc3fc54598b9e173404a52f787f24bdaa2ad09307b551463d7837b0bdd34861d08d20a83b0e9c60c4f5d8d061294256802d1b5216c4665874f19a2221c8c287f503fe269c4728fd50c4203142b68f5ca83349843878524a7b307fc341863b0c7e09b48ee93d90d4d09b6bae871104d94f660ff83412c1135262d884ab04d61da434c880313ea29ac5198a870e9e1a0c3fb89a91cc236a444386a30d4e358c0fc87110e1e135c9ec863f148a3524b0453d9910e0cfc255869927565e64730891b0d4e179410e80df263d4ec65738aeb1b7a2b8a9d5ce611236221c5d283650bc94e8e1ef83d9039610f29a9c74f24c54d3e3918b08a693512c2f7904125d303f404a4b75a5d22dd404a40d587f203527ffc07906ce3ffc1ed52f9996e463a960d2f925a500be2d889eb0bbe028c07480e3005d30c64c2898318be278c5da87e10fc62da438c94188ba31744618529d856e4eaa5a9c81316a53ece3448fb29a3717242e380950f5e131468d5283ab462c8a939c6bb0d720914263807ca4d31c34969521f85c60922905c7b324d1315e4088c56a3ff49e44f251fd8f5a0e028f9c43707b1478e21b8016a3b72c3c3278b049cef174c2e88094812f074c73b4095812a025a04cc3971e9e50b48f940978132025c00b51558f6617aa89eca1b14a627745828abd16024bfc57d50c59d0a4314977512b8c7a37da886c7250b4e1e524f7d409086e11ca450c0eb04520d046dc88a113dd43c68f48b34a1472a24843c25b17ed41f659a89e3107d152e2a58e64a0e729ec5498adf15da303c57e506189a22c8a82bc2d3066d40be3d0803f00761812806c34915793f966d791f69f9f2ed45a387f90bf235e2626cc4d1af1125e02984969f6344ac05e4f7ba3ee2f1c4eb4f53820210ba79cc4e723fd34de1a48b4727121b0c12f8fbd10f93356111800921820da40ce8f7a88f7206c80f847b0bc527de1ce80530dba3c8a0dbc7ad0db6252c1cf8aa32f420cfc3d987b11c3234dc56d8f53159e06dc55b89f7203106de3d68e1915b62a8c53a833f0f620d6c1ac8f39036e2b448788489159a1ae435e870b043a4b4c66a8db89ea71eb44a5839f0db6386456d97a114ea04747d896291ea53ec6551833f0f622adc1c789f7117534de3d697a114ea0cfc69b9629159e3e8608e929c9ea73ce43fe8ad09a6f1eb43d9952d0c1e199469b4f3986b20d6c0db90f101a53b5601d803d1d95320e1d18c829cd319940954e638db2520c26290470bea1ebc7314e0395ce2a0c7788a9a9b7736ec40187ed07c644e445685d50682034c70184ab0fd21c2c89c88a124c1380e7018ae09b77200c3f683e304fe0d0469e88ad1cd2023c401808b0dca1f3c3ec86831b7539a62ea80d306822afc701c6830b6221f26e8cad1221a2a526ddc80304fe34ac6e880d31b760d041af87b71d5a453c3f687e905ca10a40d586790c9a41826e8c7ab100609fc8a791430bde) (ReplayFast.packedGroup 6 0x2c4a247c5f71006123c5898683079e2b147788d052ef61eac45d92af2d6956e6adc835f10063bc47e2827f163156e69e786d91c3156de08989d6ab5b494cad655b59fa656ce06f9496ab5b200c59055a38452568280bc3410452405aad0c2cb07f23c7aacad04d292d142628486eaab1717142f585ef291213043b148398a121b8440687d91072034a284c0d328461d04b4980d30a1220e61d4839f223908ce119829a8a1320e40698fd32b5e1f643ea87ad2cce522406685092bda5374aca84bb0129142606995af2912508c4088fd32a3e1714bcc9093163a1424318864d01ab03547634509a1ca2ebc2bb80530a1120e6a118b1d28461d0406995af01b23f4c2e2966729120614066958b2d8e0e7c1bf8839253e5a0c26084bb0cbe015c04a8d13002d562e06994231fa6547c1f180df2f320d0451050a58f6e1974bb88c01214944767e9911d2b5d53e692a8ab09d3701e474d971496530e7c5944e9990063a62a32c1ad05c20dfc21454239006004600880d2a49f48e42c751ef811e2c62182c30504cd33de3d987af19ed2d96127874916c933de10d86b328a52d9612785c30b9a51642d687b719ee2d94bc29211050e2ac456b89ed1456298c58988030d06461c5904b6599ee1edc5b2808f1006438e9278b1896cb33dc2e185cb16ca2ac45858ad713da28ac5318af51642438c54d4b65849e16b43db8bb7101a1b4c3e98b65138a280c5448a3b153e2a348f78a9696cb096c2e585cd28b216b45b28aad202228e4a30874d155e2a847a18b57173201e418e853a96cb16b41a0942316ca4d7c3bf81e517812d962d68341284617345b284ed2ac2049c332861096cb198c5b2542384b6535447393db91760e325b2c5cd16ca05343c74cf7849e1edc67b93db100648429edccf70ed2093c3db88030b1e4ffc9b184f7251f1da4ade808b04b62a2a927c7cf1f4a1baa67bc5ad28b217342e18cf70ed2493c27bca89205613da927c5cb0b5a51642e685c319ee1da41a0874f232e25cc5465197868226046d883f92a56096c69d863d152933de3b481f3050e5e64b9883410ed256143a787f71b6226a44d389ab007a22c44438c5f1c3658543418689225e33dc58b5095932a26845da88330ff22f843fb844b00e619543ab9094a1c718f4534c341215d21461a094228e9320447fc42878db651e2127c5c30b96173c2e694590f6616b43db828718ba20443e983a510a2023c3699197229a13b45348665002e1d249b1924f043a093c03d853b21c6535413e87a7117622dc5618bb116d62a22927d363002e51643d985ad0f5e3d14ab094d5110e2b0c464946104a22abc10d829d2d9929a64088c5d0b9e184453481c30f1d214614387b710221f4c1d28c5d10a2108c3754851850e20447ff87b70fa60e944288c5ca32f2a1c57c958b15d53ffe0f38f8f8cca19e2428c5cf0b9a04ac4288b65a49e1842428c6eb0b96170c2e794590f6616b43d7864d0cc6005c3a494f92ac21d347a2821d2ab65594ac4863d10a21acc3108523208921464728f8e8e930ac421a83e127b60f62143c7b7050e2edc70c87d50756170c2e6945928f22d92143cfff0cc6199400b94590f661ebc3db87490db61b841318b6510061f4c143821b10a250544c847498f6e1d248b2c80d24951d267ff86630cca1baca3280170c9a170c2e585cd28b21ecc2d687af0dd656843a485cb0b9e5164ab0945f13764f6c7754749ab420ac48b2821b0e9254347625165ab42087458e87f92ab626a44d38dad18be23948b283e307be058c31192970c7a0fe45535165963a118c9ab8aae9fff170c2e585cf0b9a51643d985ad0f5e1edc8b295a307561f4c40688030dd656847ff8611015e13b42bc809f0b0e0c741338b99251e086c8cb93a2a51f26943a483db251e19da3a4c3670e913ffe095915f039e52741ed89bb1ffe26943a4c7492185568e8b285cf0b9a1b6c3708b651006493c30895cb02552d9614597990b865cc42e585ad16c945962e185cb0b9a51642d687b7176e38643ea83ab28f25cc4bcc828b16cb4594ac28b65243d561686f8adaa43f51643d987af2cfe1fdc15b874d243e0c746e25165ae620a2cbcc80eb22ca2d94a8280d52b0a51225b2c0eb13522e7c48d80d525962c3a435d0270c7e2d9443551df8e2a0fec8ef55a1aaca56248b295972b0a59244cd899512362ed46a69696a32f465c1f0559794e2022c539558b956a2a7c6078b16ab0b18f44f08a1f14ae2aaca648abeaaeb29f453b917314fd492e3e7924b0fa545965668a75154645945685561a8b2505490f555b94fa2bbc5708aab2d122a52a32d61918da1cf404788030fda06aca3286789dc71734010801f0f6e139c304860f03a23b8aa3cc69128f155560bb899707b6073c308554d8f6e1b6c70c5143811e450c3e948e1868623828dec4dd237a351aaa2c64f1529405680a8a6e811f595c0474d8d960e16c45784d2b952a16c45484cdf94f216c453e48018f4a1e842db8ae1152a18ac53e427da9aa239a047c27d1002337c0478b1099bf34ac6c6834119be1b845b595449b1b337c3708a8921d64fe45504d2b9b1a34ac5574d8d900209f466f86e10dbe363466f86e109f255166958a9889f322fc5c08c73117632c4341825b1ade08a489884f917cd36365718aa5151e0d04114825b071a33c445d870b192a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x34c3959409102a496a2e8d1c702fe1cb4395929f12924a7437b89ad0c7217442e98094935b471c0bf872b253e4a741a9935b132e552400b49498d1a518c82949418b5e32221adc35906b524de1f18d268baf07bc33b45458c4e151429245cf8f421f7c2eb86a2824b0beca2240459316260c4698b81168e304c9e88d6f02421e843d191c5205a3c4c4264023808a200c01180d31616250457381250f6e2c042bcd3010423193c4d64125808a250490890e2808b008c0698b0b12822b9c0928925008a4c045804045808a5dd45588c03074e15e2092cc050046034c5858af5164218f42d8813314c628ac4f68124808b011401180d316162bd4590894115ce04cc10887491601084631e8a63145627b426e864f261631641b18924824b0d8c2f040458046034c5858af5164218f44a08ae715ae15e455883a116522c043db8b19008a1fe4bb29651134e0f8c56288e506a63f541c18ee502c603dca40929d055e24dc04a404592822b9c0118af501a62c2c590863d15ae2c645948b010f6e15e45588a63145627b432686530caa01143068113024a28d49838ac52c9a08443ad884c842331d4b268d37132901163d787b30b9a516402284ed0c22049c00b95611e8a08d411e86ea808b51641d080450f660844156820b056e0e147a9838084231ecc3d78cf7043608d43754045813e02742e794590b9a1ecc0698267008a084499a8949050e429c1f18eb52536514ca5f4b298c9e2f248fb457995ae008c0698b0b15ea2c8431e85b114c628ac4f68d3f133636b49a0402380462ac45948ad70af22c2c3c0ca63145627b47e980df292e508c590457980462ac45948ad70f020d044a08a63145627b47018579160216dc32787f91fa226a454d8dad29ee4d045904e0396521e04011894115ae2ac41a08579160216dc32791f71fa2269c54d86db1eb62c4a2bccab114c628ac4f687b70b86452408994f92b2a19345908609194e15e44018674965340e473787b71602443c3c0849b12822b9c5948b0b01b25acc3858b130e82380c3a6936696531edc58080231562443c3c08341128216dc594868316261b6c859c0591a431edc1d38d2096532b9c3db8b0109ba1ea462788e70e9a52fc4aa896b1ade1b6c54d47819652008c55890b3117632543c050b3a3da2a6a3c0c7811642008c558834123de17d406f810306d60f8cacf47818f02037c2fa4d2183de25a499c93ae8f031e045158023156227b4531949715ae3dac3e3c7ab0bd51e0659480231562250402c878114c628ac4f68d210f9a1f1c85980df292e40e456b50b3a0da480a690c0231562298c51589ed0bd617d43d580df0faa525c1d38ad6965317ac1d4802315620d043d585c30b8a252c5808b0b162628263418b7a804725040828357141234842f887b30b8e2ca40114d2192820d5c5048d210f664aba690c10526422ca411f8095091a12ec90a807c941317249574357820a0e8402c91911bb234840e190b32e6a04c45048357098e470cb788384a16734841d08dd903861e04a3881309f8b42cc4d4496ba1ca25aa701c0d91452499a4b5ca2924ce1c024a0c94112d62c2c06983a729062c4cb638ab10b8a380c7e28fb586821a0c7da4e0392d62c2c06996c715620d044a083a712d62c2c0699483162613d40998a631456380c7e2d3591535380e4d389551176224c12d8eb92e1624d489a912092d725041d3844109ea04cc515896b06823f14701903f1ff22c4c5808683045216dc3d388e7202e22dc9f18f229f8b20444a04f2384b6224c45d8955134e09cc89a970b126a0c8275cc25b22613ace2048cc31e62511423b496b928225ac36c8e6e92d725041d38eb30f6e2c043278ab100862c4c3418b191ed225ac5904eb392820dcc558496b9e4644141a984091d7218544b593112caa3aca791c34907962dec2d88b012e6a2bd2759c409290247cc0c5496ba2c20e145628105079616c457a494192821b940298ef107522b5ca1f8b0b12d63c8ca418ed315622bd4ad68b0092d750fc585894100a60ea47e28b130d0625ac9c78ab11d6648e458087a90f5a2dec327834927065d94882870b1a620f8c94c94dd289309a4b97538f92d63f144a08ad707f234fca2489a101be20cc9c781d7088d50fe7e28ad714c628ac4f6943e92d73f1456b8a63145627b44b58b0b287f034cb638fd32b662ac24b5cfc512822c4c34186e515ae298c51589ed0c7a2bd4bb8923916021eac2db92af12d5250654d825b15ae56e47e28a63145627b44a086d924ba2ac41d090312aba5dd4a4187a909862c0457a80d30d722c2c38594a0a4bb5d1493849419f8a1f6c54d825b15ae56e45318a2b13da2c4c3418a390eb21d6cad18ab106a60e84ae58b0b22de3b6c92e943f2b9e0f8c1c183811dca03dc98889412baf026c9d155cf8c7a16c4bb287e30caa266c61d884ca4bb0d4c92e91c2a2df1a0c8fb8b7b13520d2c1a68dad1b520e4c8b78cccab470d04ad155cbad8e034aadccfc5158a2b5c1f48133158a2b5c54d8a6314565dec1a4825b1b6222ec6d687590eb6231c46c83bf031e111a7e2cb212b722c047e28ab110064f827e2cb2110063f12ae1cdaf16d53f1659095b916025dcc1af87b720023f148f7827f164156e659084f5026617dc2478ab12b7254044018e0304b62ac41a0838d1176239c3418b191f4a) (ReplayFast.packedGroup 6 0x1a3464386bd043a38cc6d381b7188538ce55a8af92f1a0d0485d41b7867e04e40db4d27af1a2be2643c7b70992007c244952d1cd2183a096c17d0db6346c0969771203504b671991c7242a38cc0be8d1b006e006439691c70e561ca4390870b1a4e4d242f7897f01be06b494e862926c64a2c0968c870b6e2aa2719c17d0f56252c1d297a10b8616b468d803700321ca4390870b0c52321e7128aa91602321c5674e259c06193ca488aaa9c071fe46f3c9a9123217fa68dcd1b208d36fe555808b157d068e0d581a3253934de0118a8299ef037c4f5417d8e161c8400c80370e5233dc69b89810db220447378c5d0f9e4f3c1938da7068237846df8aed0c7a05f26f0d5eb152936fe8fb89a9134e36b462f92d31ab936be7568b0f2b522a1c7478b049b4f2aac81592ab154d36669b195ff2b2e558c5508abf1ae318f47084d3799ee471c39587211a4f20440f6913699ef1ca43858721006e33da689d26309ba379a67bc98119ee58a45518977151933de67b89ed1456298c5588a9b04b6497267bc4f7190f38ac59e4c59979226043a78c57232e13da62bd62915a24a5c67f4bc993da28ac5318b2100462ac45418ad72e5a2bd2518cad10b622b324edc2b5061526b62c0925e90a3351c570412d95564c9c55f40d781ae04b22ffc5ff1a8e047453b46b3960a369c55e450f8d1a08f4b098b572a1a099a0f0c23d043504965188f29012900de092868d006e0d4c9e9872b2aba4a7c00c91c70e521c8438581e129c2143c29fc0ad0e9e1fdc4d389ab18be386c29f8d8f12ea2b449698acc8a7f2a7c54892d31529143e08389db201107861a9868d056e08f4775950d27450496346803706a64f4c395929f238e1c841cd88b92a4e049201bd1c70e5607840838037234e0e6ca1687b307121adc2f9403783c200dc00c91c70e521c84083870b0ec617d473c962101ba1adca0583e30fc2266c4ca8dad176a143c8fb926a83c300dc39480190e421c2c359853f0db6078229fc7630a7e1f523b1c39f12951ace395942d073600dc39691c70e42315c36d86b3071206a440883368c532c845828b0f0a162baa29fc39b03c303740f0853f0c7a143a29fd52b10a1143e5858a9515a21d3c29f41e18fbe33fc4cd8dad0e9e5dea0bec74f19fd00de3d687ab0032471c39587290e421c2c0be929b0d6e5b4c3d6952729d200dca168125902211dc0928470806f03740f0864d0cee163401b83278f6e084e01180ac83c31edc3d687f91d8e26a44d383e31232317c772955725de2e220bec7b70f5600648e387210e161a341d092950f961f24b1080ad006e16349c086750cfe1cfc79f81e10cd50376bc38daf2a0902b6a5e8b0a806f1d3c6f040198e52037439691c70e421c2c10b80190ec6171488395f3015a531c4d68bc9212e005c174817d15662c8c51789f114ce2b1c5818ae9150a4c743a784dd1336265448c8da9176a321c9d286cf188a3aac8788201006d05f63b182170e521c848e380dd015a26b4109809502fa4b5461b42138e5a1d8c2e294c7212e005c5e487210e52471c06e8217015a441caf989ad00c20c9c1068212864f1d8c2e2868d0a1e1ed2109c0570c52344c1d78327042518a619f87bd0e9e18a44698a8a979303743b180ad0b8a006410b868d179202543dc8edc97931ee451849ad8b8a1c2c5908b1f158a1ef44c28c5f25de4c743f08ad715620f8c0f692871b7e3b7404a476f9e0a44ba3b1c019042e1ca439080dd0c2a471c0c6870b0ec600f45e489ad0ede2ff4581476f8e161c8439491c7031a037410b80190ec600f45e485af17fa2c8c4f88a67158e1d3c1308c590fea26a44d389ab1232317c70d86ad1f2243e441f890f0ede249c2c94c5994ce27c432c8657109234e47664bc993da2f223b1c019042e1ca439080dd238e0634385876313da28ac5e4ca6316422bd458f8ac518421f843ef83f10c8a20f43e08983176a2da458089411d2a212200cd1c70b9658e432e80190c6614e451ac17d012926b657b8abb15f2276452787bf0e9e26148c58c5f0fbe43e4a54476381ba085c3b14949938203ec1c147638ec62ff4563485195762bd43b1c3492b79143e00c82170f71006610b872d01ba471c39587290e421c2c34685cb2c721974a6393b50dee18cc00c8763034e068c33c88150a1e1eb44a489ad146a08f4a368850946b086cab68305286a35c24d6c2372bf5252633c8815177e19dc2c685ab10a20e8c790450f8b9619743198edd0c1a457cb9986090cee1634287953b07462146a8b962d0e9e462a314c08b0ba730f454440ad8b8a14e425f80ac8ba316bc71242178e5a085c00e85d32692034a10bd1c70ba2085cb8e80d28ba31cb439587631fa6034a10bc2170b8a034a10bd1c70c66193432e80d32be63f4c8e381a901be531c06e872b0e521c84385810d208e16ac33f881101fa2ad49b68aa281fb1fe41a089a9251636b4ad440dd8e5a471c0bf85d101ba034c2e295f31fa64d2407e926d253903764a486610cbe471c0bf8017146a14e41ad82b50d1a1bcc6e28cc50e56085ca0483e3294e18a432e85d10e521c8432689ad16422ad45918adb1792037404a94c5043a08dc719885097932c140898d991fa62be251aca352a7218da51ac9bb28be2e624d6c70b0a721bdc1ad933107bd25268e3817f16ea4a743948721186e)) (q (ReplayFast.packedGroup 6 0x3efe3698bb69ddb3bb45458fbf08aa398c55c835714e620c455e87b715861a349a64fbf9dda2a2c7df8ac50e9e4d8c4b94fbf9f7e2a8440684550da63bb45458fb722822af455c8357106229ca7dfc08f159211543698eed1516096c7df880f1f6e2af498c8a730ce62ae48a0d3cf20013efe4e68a431416497455b4eeda2822af47df8eed15893efe7df839f1542450455e919915920e94b2383a914e645d61dc8ab6a2833efc1cf936315420ea453983a522822b143a78fa0a28329cc55b89cd1486282c047867115913efe7df880d08aa1b6c6018abd1f7e520c55c8ac51022343c539874f0fee2f944d44fbf88aa1b6c3ec4e998d1e0252402c7ef1b0e42cc7b544698f563ed222ace99157a20140478ac9139a290c505880d08aa1b843f781090fb22adc539839f0ce22a8222ac805101a3a640478ac915822a2c12d84690dbe11547df87d9156e26a492b8dad15420e849764469958211a474c8abd0d062ae426e8d6f12b6238c9808abf22331714882cfd328ae56ba7dfc805101a3d4e7a987f888ab1b7c2d4825b157a27345218d8708aa4914ac784d315424d8cba18eca9d3320147768e9915153bb63db90829d332b04234825b0b861edc74c8ccd09a645d4307864d02263dd43fc4e9992ba2e0446189ab185f0e4c7df87f8900b44145648805157e3a642344805a20a2b24562874f08d220146178eed0f6e2af4ac787fc9ddb2b143a78469100a30bc70fc803228530be6879776900b200c24790392285123e40187ab0bd61fb499f87e888d3034c55f848f15822aec53985b10d0627345218a0b08d220140478eed15922adc31e8e1f0fbe29047858717108220fc61d89a922a21fe43fb8655185d20165398abb0b622b0434189cd1486282c562874f0fee51044d489a71356398448d8da9110e013c70d8ccb1dee4f642f085df01d209b48ee44698b621a0c5218a0b15424d8c40280eb110e21f43d3863f1352245c45681fd22321fe408a861908d13bb693f839b157a491c7768ab8900b2a849b19140891f034c55d8abf0b622b04402848f0f6e2adc34189cd1486282c6878a8b28822b14047880d159234148c38aa0891f2af45608abb01a62afc7768ab90c9e20142d8868309e62a841d091971592023c687921d091d465e88286df232320343ec4805957e16c456083a7100a2ae47768abd0f6e30645649105101e1f4a402cac10d06361c56291050e9e2b244028ceb1de24d8c6da8a8a9ddb193c3418da125a218f43a78eed1591343e8c88abf02122b143a791971592200ca7b87f72ec23bc436d89a91b52343a8cbc7db02122b245628ab7139a290c50591050e9e5e843fb87b729d226a455e8aa11b5a16dc9a05191939a290c50580d32b962a848c88ab7284656d45645191a8461fbc56491050db639ba362c7a30d8a0e428c5c5ab013a15ec9d64f0584463c148b5517b835a2d0a89bc57505de2122898c5910a0d44bea778386a2431c441139002a21f2a843db884b158a40c490e50f1a7262b0a044c5b10c4618849a881710112149270fcabb0c7a16c44cd891b1232177c24d84ab1572438c9e693651c3e2af2871d3cd0c9e2af27a3cf47047a03fa829c64701d23502816c0df2a853f463e0898518be1914b7c8c249ea719349404f3f93c659ba151c71107ea08ac8bd42078546081a1b1cc0506c627aa790c34701ca0db2782c7a10f4a3f22776c08f1589128e81086a50d46088c2514ee5a38e49ca76ec5ef257603e2747c0ff0f6939a634191bc9be34a4c2f04c939fd2324a136c06b04d921ae2dc8df08ec303a44354005800a1d823a8c6830ea137763418ddc8b9303fc9a445098a120182143c021050d07860109478821b0d540f040ff8b8e043204ac0ff012905ee0bd80948303060404a40f581ea025207cc0f9012903de07b8094830f061c04a40cf819e0252068c0d1012904362e48094819b033404a40b5816a025200fc01f0219043e00f810e8317007c0c5401d803a062a095c01d025504c600e81309c672a7c5e68aea99f32c8454f8adb19f22baa712ca7914fa118c5434e23952a18f45484df3a52e2b426d3d1c728a534263948721006e388a5ffc6c7072515262d8863b094e384a0dbc5b10c76152470941398206342201bc019238e1ca4390870b0d1a00dc0be812d027206dc55a8b0f15f22c147ec864f24c626a448c86ad15d649546d7811303d63bb20dbc6db036e008c73794a50e9e5af45688acf252e193c6ea41b7836e4d645e494a517fe1d3cb5e8a7515a22b3c94b8e1097ff37cc56641b79d5a2de40db8811179252947128acf0e9e2ffc53d4b7996f22bb20dbc6db015a369c0db8a7b18af29dc4fdcb2914f906de07592c115f62b843a7935506822dbc26e858d28ee22fa09cc17d0db65dc4096826b006e006439487210e161a3434c8c5d036e1ecca2c81f3046e27ec6d3813918ae4c5c90f41399b4e4d8cb238c570fc204e44cd8995134222c46d68bb51066211c76a8447088a08bc445927c93f72ad47ec8adb150e0d046d887f704a22e7c10d83e5056e2b220dbc17d0db61ca43908c5d2ee21edc01b81b71dc6321c4fd8ac92a0a2ad456d9685150d27ee01b817d0f6e1b6cbb881b71dc6321c9b18c5d0e1627ea643c35b188527eeb2389fa836f05f436d812d0e521c8462e80192ee21edc01b872b0e16) (ReplayFast.packedGroup 6 0x2c9c57f80d30f6e5a4c5db4b2789ea535426e8b2716122dc44d48da91ade20e454c4b7181a617143fc864d1d112c9e26e94d5164e2a646b78b81135647da593c5b709ba34c40848a810422357a234cf77155d0be66078ae5164e2abc17c8b1b16e234c440794d513d249b438587ef1532096c1a0846915fe3edc7fc8a8121a6012c06c91491612044c7658c4b117608a464a88e71f66288c52d8f110b7e410a234c2f916362dc4698880f0fde2a646078ae5164e2abca6a84dd0ce635bc54089551ed611a45884c0f964e2abc17c8b1b16e234c44078d87149a39f454087ab0fde2bfc54c811d04b63b2c45d8fb516212c9e17c8b1b1a620e6c593924715c92c9e69882f916360e6c4078b2712522e043ec8d3105f22c6c6078aff09ba535437094ec964f34c417c8b1b16e2303c57f91bd0e16351c7a685b715022c2498c80d9164d3d3669882f91636303c57f84dd237a3d32607c7b71cb92dc617c8b1b16e20e6c57980d3161218f48de8d31162249fc9238aff1b422b925b8caaf05f22c6c6988b710fde303a5b8c2f916362c4457980d3161218f4698880f1b0e2dc45724c0f95320be458d8b1115e6034c58485b11a62203c3858a8100aa303c57286df0b52345cbad87951eaa1d9a8decd3105f22c6c407864d237a2bcc0698b090c9e18f42d88aff16225d6c93f8ae5155e1fbc5b88a99181e2a028decd3105f22c6c407844129aa1da45888719100a1fbc5138a811532096c8e28c31868208a479188e70b5a3ed217ccce905f11a5e409833318610be669882f90d2e2b944099280a2cf53548c289e924051a5e3df898b18e62a649478a810f7613d402586ed0d2e0c34b8246978f7e262c5c094d51a62204c385970d0f2d0be669888130e160ccc8b381e703da0be4618869715c930c62d493988d2f34c4199928f10261eeca6a89e90e1613d402b87bd1316260c5c08bb5230a1fdc3fc874d1622297c953951300c2169c2d08b0900fa005c6628655086a1a5ca6591bc85f3459c0f38d31251e204ca6a89e92526169c2d485a10bda015c00b8aaf0f8a26144c5898317022ed45a391850142297c58882f90802443c8f642f993162e04a6a8983176a02848c287bb13d234c417c806116122e5461842f986661c2c17c933305293c563218f14a5273a9469851678f8234c49478a8110261eeca6a89e90e16260c5da87f90fee2f843a68b11254e01845138a5f161219548de916707c6250c557528f99d207bc6989223902619e28e2caaf073649fc923922315fd2dc62558d87074e16c4084805922a6037c2f2891d16e24714a75528b868231c489c5287863e112a3c1c1e710261e0c2d389eea4db1c5c588525b8cc6199400b524983ca057a5f4c7c117d2498a918c7fd16111f5e3cb87d70ecd488e08e8ae50c5613743d291bea43f0e64a168101244611c290ecb110e325e42901cb1123db1c6452f8f3ea38b348468241c9a38a072400e51c5ac5607240c551c3907a291411586aa8143339c3ac80a0a37b260c5da91511861352e25587a117e6352c114822b04463f0441b883d0aa615342f3850701d601328d3c9bd03bd465e5508455158e4d8c82c51758f7a318451e510f868244d25f5c75917d53c3e1a084011e1e318a880c6831962317c4738c8d06c21f82641c1ef1026320a878c3f908c5425634f92309ddb200c8f54d1f843a347a6ccc6bb048a08f42e44d0f9e5e0252505c3e30891115622a8eed1576034c55f8a0b0c7a2b244018fa51585282e5058455212a1b643a78d0f0fee26a46d68da920262a2ca748c009a1f36645058d0f14e63bb40698abf15762a845b08abd0f6e44025b0cd4f16c24d4a6cccd0f14161da422a90950db23bb40698abb1a5a317492293591b322b22859c4d30d9d343e22a90950db239bc68790b2a1c705f4a6b4d0f9a1e2a2c84a8a0b0ed23bb40698abf0406193c8878abca167282c6878a8b1bd3096c3a787f9016656f2505d0951dda034c55f8abb139a290c5058ac5011e438c564863d1bd204cc3fc8363134d37a65398eed01a62afc55d808f159218f422a90950db220349e68c9f0fb22af47088aa1073e37a284acab91dda034c55f8abb212a2ca455e5095a16643c468784550f6e3efc562909515424d8c9475095a1662adc8788d0f151611543db8fbf158a0c6c12d8ab902663bb40698abf157627345218a0b27c2200c564874f2b7a42548ef8e91069a0d2c5208f91107a135c40c50f1a1662adc55c8eed1576034c55f85b108aa27345218a0b14e6015c87887b71f7e2b14880976f1516012c12d8d9b1126301462f8ac31a0e2b2431e846307f600bc345834b11cd440622a8fbf158a29cc5509249100645d4b238ac8a1e329cc55c8eed1576015c0698abf0b62115455e958f09ba20c43008a8b125a5dbc4618cb5154142ce55c8eed1576034c55f85b108aa42cc562808f0da62b2431e8c5d1cde2af4ac784dd0c0224946028d8b093643c2859c4551022440473783a70db642cc3e951019572440455e84dd1dda2aec0698abf0b62115453980571abe465c49286db050e0e94bb78c95052e2a8410e81fca32f2ae45398a8b157a137412d907f9abe24a43a7907ea2032ae47768abb08aa1edc408927f18d63fe45508b65151629cc07593630096096c633924d043a044c56196f70c1e18340be91010d7d))) (q (q (ReplayFast.packedGroup 6 0x1541d58a711546267c5568c7f194e1edc554811d072622fc5c08ccd14a2134c8d2902a994f2ab43ea86df28822ac263fca8915460eac4cf8a7118b32a944188aa90f6e1f543e98b5f901a1baa4cfc25b14e2520c552804b10622aa48698c0322921b4c0898ab11b3622445a383928e932abc1d58a8904b61edc51c8db1155a0cfc769824f18851be612d970b22dd143e2e187b72a5a183c33293c92e6e132c2f8414d8b8602143db814d2a5a183c33293c91cf10536042814c885f4a7c17e414da1a64a3473c4085810a5cd404297750f6e341440183a10e92008c0a697a10df20164069850f08aa1f3401b868d133e2d7c217823d048a1ad4176807d0a5e1264269874f01ba1fdc4d489af1b5220cc3678c5907d25e2262ccd3b1c464c946f9442f80461d2404287b71a0a200c0a697a10df2034c287845501ba1f3401b842f07421a344cf83810d7e53bcab88b2d09125804a9686630ec910be1f1842f048a3f8416b95710e0a1d3469d8e23133237ca4cfc7b30b9a516411e8381214e430a287c7b72f421f341a987b70d1a310ca2c823d056e143c7a28da70ec91f36a5f967f135236b46d484dba0262a620a6c14d01a602141a997750f6e3414401802302661bacb9893b109b61f34aa88eb507c62c44a6e94cf28b203dc349954a8f9b36f4011414d88aa1edc0428d0510065dd4375973101a61d2401181332b0a4ec40a684db90062c5c6a48b0e829b0fa43a78eb4810b1edc042814d1006163a0a6c0852f322d941a087b720321d24042958516ca0534bcc87b718be136ca96860d09a602bc08981271ab622fc6d68b812d02426c176869309d6005c15a96010e121c2c3a68b3d1ac5136eac28c9506822f5c62f80230f6e19343fc89a9135e36cc6d684db106600f4a178d3f26825654a4b85d92e61136e6d48dad162e3344269899f0c1d053604287492f32008c22a814d162e2b6c4fa8a6b15d654147c989a9134e136c26b8dad1b52231cabe8cca829b02143a4979916ca591c01187b72b0a05343868a5b14462794aca955101a63ad4578414d868242e459e408580461edcbd0814d0f6e386462e8b6524da02143e68c590e16329c34690a08f9b3eb4653414d8f6e5e8402c8b650046053440188110f9a2d7c0898b651a161edc63f8ca72576321a685c98116ca1edc6538c43067e57c40698d0b2c522a3412d83911bf622fc3268b81216654b2685ce570406388a653caaf04062a6263fc4552aca022cac3966896bf342c306414d8f6e5e845b287d31ff2053463f860d0c1e5bdc3268663015e329c2768021250e19fc0f5815120da4a2c5af926d2b625a1c55789a906822a64947cdad16d54a2e3858c6d18b14a1e2d5855d00f62d7a0a6c7b70fa60534943864d0cf14a1e3db97a109ee044c92a4dfb9bf61fe2936c455011613da90ec83115011d4e3a995dca40701f433a855b0bd547b6b9b84eca38b0fa44cd89a11b5a20ccbbd8445063635ec53751c183ce005a60ed4050bea05448e048e1983a2382017c63d005d46f653e80eb15dd459e1f193a29e9b034c55392d31555377e0458aa29a63363c4f3cddf24c5213e65886a30936434a17cc9e716363d345408b1114be289c17c8ad513d234c44278aaf2b46042454c484f93ce2c6c7a68a81109e2b9469886df074246427a6c133109e2b9469889e716361b7c385880d0b52345c3ec879f0f2a4e449b787669e1b1b7c2d4879f0fb22f2e9c8938086c718f41b14b5d87fa2c9e3218c6293cf0be456a87bb29aa1ef44c2898b1306317c5c08bb513ce01840508b09172a2f2c8b349e7909e2b9469885a90f7a263c4198983176a262c5c0898505f22b54a6a870b164e02848b389bd0fee112c3a689e6964f213c5728d310b521ef44c7883313162e044c28c5f05f22b54a6a870b07fa29043f18af30c86066c58485c5089a0c343cc874d10ee1b2432684d30c62579428b48c5937a4a1a427cb5d118a2c6c17c8ad529aa27a43de89851316260c4c78c99180a2e045da8833230a213c03f89bd05961fe45888aaf0caa2c245938a812d8e2bcc22384ab1d131f742ef4b2785f22b5458887192dda2c9a427c2f915aa260c5da8b6929aa262c5c08beb230a261462f884f0bee49b490e805b07fa1f8c32188530ff1213e5ae88c5163653544f4926d15fe1ef426e930d130a262c4c18b2f124e23fc5c08bb51826401ca7e969116223a547008f0d166a0304483881b0a4e127c4274b718f7a13744c589831702304c1c58e0096bb0be456a88c516361f044c7883313062d1c5da898b17021e94a6a926d17d644d491796ed25ba5e42593c8c51636535417c8ad50f8a262c5c08beb230a263c419898d1952260c5da898513d249b4698876914be2c4441f8f3f16d2229c0ec87f916ba112a462c4f5164e2bfc5b88b09118a3a248de85b11e9946f655782f915aa0fe454094d525163d3680d8af29d132c9c57f87b71a624a4427a8b2715fe231480d8e88936b26d43f14e89918a2a0454c804b05f22b545b88b0913d249b457985b10c7a1d847448b109cfb39f4b314e898e3212acb6f8a2714be20f473ec5df06960d3448e881911fe272a462cb2715fe1edc69888c5155e303e4068d04918b2c445938aff118a126c25590d315e5231617c8ad507f22c445938aff29aa34c446282292f0a2a625b8c70b1a62) (ReplayFast.packedGroup 6 0x27b45318a9b162634dc5858b212e321a0c32a86530c7a3b1481788491a6620f2817d70b0eb6393a762c717258a5a32699c1db07fa26d2656ccad01ba1d3c6de8a9704b61fdcade89a90f4636a49f64cad81ba57424a6c0dd24fe204492280d319d63ab465697311db611544a68d2da06e193c0f1c1e3161d25361a48edb1a5a253458b8fd91a6525361a487f9079626a44d38e61123236a462f88e5129a40bc6de8a5b160e3b3431e86230e9e3bdc7d9816f103134b601191b286f71c349c140dd81a6037219ed26315fd037606e881106f63b1419e8d2d297e2a0457f811d2461471669b8af5161635c45804ec581a603748e2868d0db20e6c4e0817d0d761ae412284c30972537ca168ec500f9471636c91c498fb31f496940dd81ba1b6406987cd238b00dc34691c4a4af2a0c6bd8b0081bb03743e6508f8c9e2bfa78dcf1b15d90376346817d0db21aec35c8245047a423c261807d09720c7406e929f02f6323a06ed25706f61a340be86d90d72423c02a80dd0e06161c2be851ea11f034c92f966081bb1154069829d01ba49641f4908f2ef62bd458590f31175496654696291f31423e1f4908f1c4638b292bc37b0db20cf4346925702fa034c35d86b9098612e4aae853f208a496404f925ea4af0dec19e868d0db205f406991c58d761ae44d284c3097214fa8d9ca8308fe2c02696c6d91f6d0dee36c88031a5a0dea1aed4bf08aa0d743fb514986b61ed27efc5c30f6e0bf4a2893069e8b171c2f785eb02062d0ca014f31a1a639e40a5c14b2291301e6038fde9d8b03ecadd4eb381f217ba722cd6f16fe255270ec1e713dd32b665687ad073622e479884091d664c44add948123e607bc08592750496005a6fdc1cb0039376e1a98125056e2d6494e4d179cde0e9c0f7847508e2525416e807d035a19fc8a9851500b114fe38187070b0614ea1bdc53f0fd20dea359c64f15a10dee3e787ad0f561ea429f8d170b3a168c3ec81530d66034c8a095af1fa612dc06f95852ba20decb6784f7004636f452d8a2313ca525a1bdd62106f60df404a807d13ce3fccb338b91060a3b124f3cf450ec91ace0a987cf0f6e1acc69b8a9b16162c0408e91f704b63dd2359c74f1a2e16343598ad1152a0c6c70e46b38f9e1edc68b858d0d662b6c54f8b05063617e2359c1530f9e1edc3d687ab0f5214fc68b859d0b461f644f384f707424a546fd8ead1c8a3b6c35986b9253e1f3492f92991bb539160a9864f24c626a448c83a10f6e1eb43d587a91c8a115494f91b30d761ae411e824506fa12e403e817b270e4d6cace9542a36743b46ca97309bf7054c73196211db643b403e864f24c616dc08e89a91bf6398448c83490c0a1154269851d0936497cad88a2d85f228b24f3c1530f9e1edc4f391411db6561493192571ca736f454b49e79ca6498c4d48dad1b52279c8098a8c93cf0fe492b89e69ca72b3c1a092ce904b18f441249e79526388c412c64f09a117e64f387728a7f054c29f80231d761c2c3dd87cf0f6e46cc41289812f323b6cac28b3d068203547298dbd1336195c01d882f0bf2296ca1448258f6e00449368e5b29aa262427b8ead104946ce0a9817d067a13dc22b88b38116115229fc70b1a2e168c0a987cf2d9e1ea43d687b711661d048a080d30a7d1d0638587410e963b6c03b82e305b20b941c391b307b24bec9d183df2a1a26cc04d80cd26e2062a8d9c45501ba56148e292ee9a2f1f6433a84cf25aa0152267cf5502ab1f3c3db92a882a71b7c40685a92366054c03d855f2f01054e8d9815325a21b7c40687d90b52468433a815503ca07ac7aa91a5002e122468b8743099d46ce40685a90dbe1f6496891b325ab055433f4153a5a21b7c40687d90b52327c3d592d50be2054c8d952d5901a327c3d586df1f6e4b443ec85a925aa46940a985eea617027c04d866aa5ab468c04f858728b94b462d4880d0dbe01547db9380a59f2bb44ee8afb14a6286c549863d215d4aae5548aab1512570c8fb433d867a175495580d316114afe0698b0e867b2c7436c8e6f297e2bcc731948307522b54557833d15314aaea5f86d9163a39bc31e8ad51a760fe4557903129d21f324c8c81118d52626401848f0f8e26244c8529390061f1c3f696190abe46ba08dc11b022e2cda946c3cf08a9281650290ac96672b7c5828aed16662bf2945c0f72a854a1e04a8382a36f245c60989d6a1e7317c2314bc79d2a2f1c96750c3826a519a859c5b715fd429e0ec9466983b200c3e989890fda30748a150a184522a32836c5b706824afa0dfc11b037d3eb6b4987d49f2717343db952d0c1e1994b9b4ed387de44e25bbcb7726b618cc31b8581002d2dde0c28b769d6b0ffc87991788f032b5c3c080d293f327e41c248778eaa194c43b49f993f253ba74cc6911d31369e3d894ef1a9312fc35f4b87970e0dc2685c07b0e7a4d1a3a4ca890e922acc53887bf13062d1c12d8d0b0c3a2aa2685c983176a30fc4c58b8113062d1c63f811304b60e343d186cd194f134c3084c7f84b60e4a62ccc13133f04744eb4749875629c4544899f04b6034c5558c590e922a947698aa9023a46dc4eb474998b229c4544883115521edc7df902b0e91316654483ab14e231641d58a8918fe2aa43db8ca698ff2a24808899f01a6509412d805514e204748df84d3234a13da4cfca8904b6)) (q (ReplayFast.packedGroup 6 0x9d68288a47101e029c13a8a3f10da292c44c90492452126c7fc90d3146e293c06980eb14ae34a49a289ea9133240c44c970690db02940538d87282228dc529811d04b64cd213ad051148e4334525825b10da02a4052932b0f6e401c4818a5f1132270c10e8274a19b1b7c922486d80fe020402e808300b6017cbc7868304b641445238a4b24fe294c80384dd10da23e2828d42f11b2410e44a9706a07712dc2f54fc7ae52091a7cbc0a5015614127add01d0e521ae482285572e293bee5238ed38152029c3df898f1066112a761c4b70be1389632b865315f537462f9849b239935a6ae486610c6533f63468efa998753bc04c4255a1d20954666857309c531461cc83ea971f024c60f401980322e3c15783de97670e5c6614bb19762190c320884497631f8c3ef83fd0e2e21125d3c7ab19392cde64e807c941b1aec2e4c23704821722119c6e5075257cc02980f9046601f2501c53906b5087e90a8742800b00ac4228965107a087c7e080e511ce00148214093992a317c1f787e3140642241a1809319fa00ac62f83ef0fc64c742a982f111ce0b3c4638c9506d6176482e861b077d280e67e8c5f263a0b3c1f787e30aa600ac5018093192a283484490b094b74d7c3814a318d1a513a501cc5f0ed20fbc3f188c719fa001c50181952a0d280e0158c5f263a1c341f787e30aa643dc04988c706862114447822f03ee0ef244fcaf50e1a2bc23fdcaf10c7a2c1a3f2ca2f13e22cda224cc95152a2834583436f8dae4a9a178c2cf28b62ef2160c2f110220b041b787d3074a022a1b7c36f192a0fbc1a1836b01be2e9a178c2c10892325462f8ad7263a1c343858ad515a61a341af8bb1043a1aec36d8dde85830dbc2248c9507de0d0c16082f115a60dac06f87e485e30dbc22482c1192a0fbc1a1868311ce0bc45068a8c85e320343708fb7159e0dac2db80df1fa62b42160c36f101a024c4638c9507de0d0c3f7880517620dac06f8fd3058228343f28b071f66288c74e82f12d991f965d38fbe85e332541b580b90322087c06f821d17ae317c821881f0c82227c3f2870b20a20bc4179838d1b5a26a43ff861f11ce1a047cb8fd31cf240da160cc9507de0d0c1b58bb117ae024c4638c5f14de280c54a8e9d01c23eccb6682c103ee3df440c864111121f9438b822e86df034c2248093192a0dbc3fd8aef160e2b445188ed314f928c640889e115de39bc7fc86d31d5a464c58547fb86de112464a835f076a1fec5668af114622ec4579821d138528c6ac489910db61edc7378b788ff7317c1f7846286df11241f783431b7a1a0c4738a310ff62bbc585836f0fde34aa1b7cc95196208a47e3836e8ff716c457a85b1192a0fbc1af87ef299a39b2224c8c718be0d0c69f950708921fec34c8a5b1766034c34190cd15dd2ece5d983430b8a32541f7903a97670d0c62f8d3f167a1c2c46396cd053a11243fd869905f2541c2208c9507de31445d987a90f561c0c383875d24be4352628c699192a0d0c6e8861b1eb52ece841844894b7110464a8c5f07de0d0c2ea8d3d08c6034c64a8c5f07de1f6c6e881091c491fee224876918be34fc4639507032a2cf42a9834320f6024c64a8bd72161112662f8d3f118e541c0ca8b3d0aa65b341a1907b012632541f7836b005202e4422883d111e228c43a844914b62cfc73681f70ff608ba52dcaf51a7a34da3fdcd3f032a0d7c1da826b2c5a42ac82888d5010e1d5c5da81730c321fea224cc5f167a34fc2a988c72a0e06541a1907b01260fbc64a96cd06d600a4422888f107a037c73c8bb103ee001c1178bbd0e1a28ac6288b008127024c5238bb3149e02a405383ef089223545da8a5b01be355a52dce7914a647dc7e98a568127024c53380a5014e3254761880f17621fbc51d822914b61b4c7db931914a628dc08e8d691af53b0e531809314ce325462f931d0e161c3452f8a5b0d1a2ec410e89870d75024e64a83ef06863b0c04950cd8c36239a049cc5f219a295c64a805f00b60204041805d00fe024cbc78bb3149e0d0c5d8934711ce16dc73c8a52a68f1a7498e50cd97663f4c52740938106020403f805f00b60174049868d2f21024e5d98a4f0126126c26287bf131623fc8244bb398be2ecc6f54bbd8d3a2ef25d9cc5f0c7a4c74040807f00b6231c64a83ef06860dacb66950701ca17640b988e710f62ecc866533f907e151c2a893398186179299acd691d954cc67948094a64f431c00b4b73830a2dca98bc3ed077d338621a96010a623382986c47d0a492fbe3de8bef0ee94b563468019289d4b460838c6ca59f138c2b6c56d0ae21882962c687069e21f295fc827108221ec40f847d01854a560c295d4a46306640ce8144a36703e42f84d8f80421a5429f4d8d85c206b403e4cad9cee061c31b969f16ed2e26835935c8d672b3c3598b88921f40dc53f8d9515f9159e5438b05023a1ff495f4565929a037427a80d32b0a5cc465691b30e9e1fd44d489a7135636a462f88e51c3615944fa8a3314d62a7c58b8b0f1ac60c6c6c7902f0ee61c3c38885670b2624344878849107e18fc0b38fd48acb29047c88dbd14b62c1c4f295251b1a18f48ef87730aca18828d9d7312b0a034c0118b0b164218f4b288455236652fc10982fd07c65d92109c0d3042546ce54d8a39162532b606e9731129a56140698cad1456) (q (ReplayFast.packedGroup 6 0x3b7c20f80170b3a19da20fd42d0362107c1a98b72883f00e402d87c113062ed44c58e1b130a317c60289c715922af44e68a8b15762b1489689411fa220a459a89130b265b9420f49c780b600e45a38bb5118e18541cc83491af248bc4e38e84929733a40f78ee72c8a016c01c8399285a252c17487c113062d1c5da8985118e1854b2183491af23a1489a89c782262f848f8815b108602347e7810110f6228c43e807d04020af415083c5877a0f140c99066929710d4236cee105ee11b24a4d23327d5248e40794e4883f43f441f4337883e010c1cc81ef066d240e0f78399070209147738bbe86f718f41bd47eb8a2a19f219bd6570fd611dc16f83369203074c335480fa9de1ecc0828ec2807f07bc1cc86791202540c33185a3002e50b47c0403d83de49ea01dd4ef129100e601c8a1b12061edc01e803f12461a0c511803b0d9e1d3c4074923a30a00ee4ae88c3007a00ec1c94903945e00f401d8e54920319946a1414f84860e5c19986d713820a6c1498901291e3464b088057029e32e2480c3970dae090c199829b138250b420e8735173a1b04347947b098603dc02b481d96b20adcb6a480f9f7e28aa2fcc7d917961e72280c80d0d1a00dc9c987950b42497c3804039903a287c2db880f007a00e401d803f0bf228bc3278605125223fc5c08ccd0d9a1b3c51186810e9a289c01b86b909361d3c515880d0f2a16342d48501142521ce7e293528bf317e440ec81d145e00ec01f8901142621cc9168a16920300f401d803f0f7a262c4c18b8118261b343d08e0090e72074517803d007e441c5fb8a22903b203c01e8039007e034c2e295af09362074515874f0d9e256c4809423146636f4511904720c520760698fd301be17140478a33103a4abc7378a07141e3b5462990b6903b034c7e980df007a00e401d803f13fe49340a087a5124621a2125c80d01a63f4c2d491a1049606a415c80bc901f00f401f880f14461a0c666895512b632c4471881d142e21ccb778a1e90e700fc01e880f144633344ad88e3007621ca407c80f145e1b4c515803d007600fc3a786cf12b6238c40e8a171e5a287c439c5b70c9e181240ec5f7138d203e3dd80610bf3287c2db85f88d8f1ebc348868f236517e63e18d97224513fe1a5949e84eb11f47ac413d80b6194c32a87bf130a317c969846305a218f42d888e5180a2cd4483813d00d206740c985e5261a189209ec05b192216c44728c05267d02ae3418ece81530adc157818102ee14bc03e40a796c6047c8db40a59616023c58640838fee269c62f80d3010312546f98b3f0ff501fe3228f6080bf5e6442593b0804f016c01390dd00a1017602d802700722d5202dc05d00b6017c03f8081010609d451d86c714ce17e4535894b14ae034c0528a4b0dca441c40e8bce814b252c52b86c714ce034cad7849b1fa6037c054880f14a6029405380ab09ba13fc4818873023a04f240ec6c714ce09d451d87ef101a464452387cf073e1eac40e494b8152203c4908a5281531b1c5338275147628dc05480d314ae04244a540a994861b1c5338a4f01522034531481d903a28fa527ca430d8e299c13a8a3b0906252a521c6c714ce09d451d83a90bf229ac03f808100ba020c02d805f14861f6424186db179d290e3638a6710221b1c5338a572b9628fc2e28a47103b226c2fc8a6b07f2587440e90b68bf31b1c2fc8a669297298c054c80f0152294a407c07f01020174041805b00be1b1c53382751476029c52f8a4712960e7c1d48a3f146e203c5359199149e03ac6ab8a431cb65e42407c27514761b1c533894b073e28fc1a083a9146e297c52383f9101e2364458836b1a7a037c866494b98321b1c53387b700fe020402e808300b6017c13a8a3b100620345358a63129636f4bc74c198d8e32cc5334a5f8d8e299c3db807f01020174041805b00be09d451d8a5f14d626443f78bcfaf1e36f45314a5f84ea28ec3638a67074a1edc60c476f81264062363cefb0ede298c3e2898b11fe263c4198983176a2f3c13a8a3b0106020403f805f00b60174a178a471026297c61f87f70e9a4a9c39086c72f1d3bee03f808100ba020c02d805f0ede298c3e2898b11fe260c5da8bcf04ea28ec36b978f187e1b1a5e7cefb149617dc5e79006942317cc26384bf235e44ba363ca531df6292c36380a5015628442828a4f09a6302277dd0431df53b4e74c85f29a331b7412183810f623464a7746c79df63b4c52186c71496410e3e0876f14c609d451d8f9793062ed43fb874d16b51b1e3df898b130623fc5da8b470fee3a143638f969da7410c7698a47086a10dc00b87bb0f723b4c523827514761dbc531833314be4d7c33185a12a262d4c4ac50439df6344482189a904ea28ec3fb8bfd0e9a2d6c5315043949609d451d8ed3148e1f044c58983131a23fc5da8b471952473451b8c83208547363d682751476029405380ab028a037c3fb85050d8e0e341a08a3f08125afa8a5c17b00f943563d585ef0206512a866ce79149d3ba64058ee8a0a308b43534a11814a02ac2558a110f8541264b792aea087298c3b7c74f0edd3fe636b8cd692df4c8411a80fe91331934b22427584ea299c3de898b18e65c1a13ac27514d617e6047914b14c502a63a780a9015617e213ac27514c602a4055904312de1d3c3b9486d81d634a2407c3f92c39) (ReplayFast.packedGroup 6 0xe4429450380b600e42814a5780b600e46b6403180b600c2529c03900b63df2165c05b00720b2a527c039242d292e02d9168948f00e402d94289487016c01c92fe82cb016c01c8164947f016c9f54a3b80b64f9a468c05b11a128de02d803927ad28ce01c8fbc946300e493b45fd80b600e42fe4a2f807249f250fc03900b644ca509c03900b62d2a4c9c05b0072264a4b5c03900b6456a432c05b2361213601c901e909300e47e0484580724082421c05b0072324a420c05b00723eea41fc05b20b920f601c805b10c9003e01c800e904300e4410481b8072206a41cc03900b63e8a40fc039103d206601c8818905300e402d8b34904f00e402d884c902f016c01c88488f0300e402d88288ecb00e402d8842811b00e402d808c8e97016c413474180b62112036c05b00d9092e02d88408467016c41f421b80b620f210bc039102d03f602d8b848033016c59c40158f6e00543d687ab0f523f4cad780192912599c0c280fd0e1625fc17282e305b20f6410b8f2d257651ac066949b0435085ead7849b10720c145c895770c9a54cc3fc40fd8f6e0054ad780192912126c7e994230f565a4ca358217107203f40a990e50c6219343fc8b1d13520be4a5b4217834a1eac95d944b0476033207ec019297e1edc00a95af0936508c76d951f163a2c443c097991b7a4d9c5098ae680331edc00a8fd301be56bca1187ab0f52092c10b80190e825e641a080fd2cba287c872845526b25614ac883e5219503f610b824b0f6e1eaca6380152b5e508c3d6855f0e960b9407e87650de60c24b7f95d881fb092ca1182170f6e0054ad7855f0e960b7c172870b00321d04bcc8fd301be1eb43d587a912d628a49ac8233212630dc5bb864d01f91d063db80152b5e1eb43d59621073e1d042af957b25351d061cf87b7002a1eacb10824b298e3f4ca1187ad0f525a4c107965d248a0254298823529ba4a844f396d48033085c12587b70f56531c00a95af1fa6508c3d687a900325884b638741041e597404a853100fa08e44f38ff28e831edc3d687a90abe01f417282e323fa0e6c3a04019842e092c3db87ab298e0054ad78fd328461eb43d497990116115494a8017056a529c50f855f00fa0b9400c96ff26e20c2450a4a1f8f6e1eaca638015252a005c15a824b1fa6508c3d687a9041e5974a8a929919c21c0c298918f1b1a279c066421784961edc3d594c7002a56bc7e987ad0f52085c79684c7141a28c46cc89a51b1a1c0c3b2929924d9092e3db80152b5e1ea412582171e5a4aec26389c3141a36644d28a1e84971edc00a8a2f02121b848c8824b073e2802517c7b7002a56bc51795f3141e0ceca434a2f8f6e0054ad787ab298e468c3d48055234a280487296212b8a4d7c7a047819b7a1e02509c7b7002a562c03d87ab0bd617bca4484b72cce033494f82ab0472284a515c7ad098e1adc94d4a279b56383a511cda912323e747078a7e8c171ea435c84c7097e287c35d880d0f6e1eb43d5928905c2512c2f794a70352182a170c7ad05c20b6c97d83d9086a1f5a50fc7ab0f5214fc381935f1ad208ec84b433b86764d7a50dd4870f8d285e369874324e5284e3d687a9274654347704a0f8212361c0a94973a6c611544b98a8905824e2a503c5890cd5182e8d5866b0cf1175e54f89bf1ccd0cee02c880d0f6e023c3a6928903ca182c2eb87cb067619e24ffc05b007227745548a93159e29a458249d780b600e45528aeb13aa2a3c5348aca9383016c01c8aad043227945698a97215e2c5a481c6831546397c546433b8f72016469081e50f5a193433081d303a207340ac918f08aa1ffc4d48dad1b5249ac19d90e31c1e5de22ebc1e5101a057c2eb87d88c17079440683a11d76057c2ebc77f03a219f220fc40923e50cde58a8683066d0f2e69b892116150cde563892b15390ac61a48ac682b72b1c58a8683079504f638485811ead01861cb8d18807f0e6420f81ef2e6a1eec01f865d00c23b9ca8c942d1206056c3058383029214742169638807f07bc1588337083e0e6401e803f076a5cd402194d32e621efc4c5898317022ed43fc87f71fb22ff401c89ed15362c2c589970b027900fe20f83370bee010c09989d7285a175c3df8983168e00fc4818cc113fe5bac6bc403f8cda00fa481d51912050ac62d192f483930724307415b883e17dc021839902661eec26984e700c253bc0ad89c113fe2dcc158415b81ee0bb40ad49ff80b600e43df898513062ed45a389ff06921fdc3fc82c3226a15d4004886493ff2b048438a8a8587016c01c88c706921fdc3fc8d79245e44d42ba8865011a02fc45182c285630d4c20484e709d2005c21a935b1dc20ac40c342f785ee415a20fc337083e275e2d185d799d2175a4e3cb0b0c7a2bd24a4c05b190225224a5c02127810cde4058336883f50b4491841f03de010c27a927b07321f044c28c5f1296534c4e38aed15f62c04582926915f9271e01c805b0f82260c5da898b1c36261462f8c051d2a5cc4640894123f22a545878b0b160e3f44b72912d0e1a2124486883d0b2643ea4a5c983176a261462f8c05227a252c089815b01be271c8fb8aee938f2d1c5da8c811282271c55f89eb1591271e01c805b1d2a0d243fc922f0c9e476c4248ecd1615252e6098b471af2275c55f441f83de33a44a584f500865b1c7739645285a))))) (q (q (q (ReplayFast.packedGroup 6 0x13fc41887eb248a1b7c67d87ab2c4200543db8a932a8a2a5c54788010d0638f43a68a1b153120c6370839f23211fae27f8cfb002a1edc3f58a93152a248453747eb851e054c27f8cfb0f6e1fac57e8a7f10622b8a3f5c25b051e054c27f8cfb002a256c4818ae113aa1faa4adc28f02a613fc3d596210f6e28e457f874d1435240e341825b100213746b7895512b632c44718cdb1abe29f43f5d02f1ad10e461a0839114ee29fc53784dd0d065c821c8c341023a1fac34187a711ce230c49283911f3a096c54747eb952e19cc5714155901a1b7c2d491a51d52161c0aa44ff851e005440687b70f5617ac2f7849b01be016c27f8afd159e2aa440287ef14f62a4c12d94c089ff1edc00a828f0f5617ac24d85ef01be016c40687eb021220145078ad309fe2b2a3f5c7b7002a0a3c3d585eb093617bc06f805b120616dc4ae8aa315a629d41a08683023a1faa4aec7ab0bde1edc00a828f0bd6126c06f805b120616dc4068a090fde015450a901114e22a2408e825b236a24b44ae87a70c0a556426991a4942b16dc1a08055142a04745378a7f04521a0c6714a158682285449687a70c0a1a0c26984dd234a2b8a50ac34111860e3a481c28f101a00543db87ab160e2b4455588050fde4b7c54a825b12052826326864f250219e433a8ad103de07b42d38b7c80b7023c3e4805b23b6193c4f08cb915551f264ee8b0519722aa202dc08f0f9228243fc92551352269c55589c920222ab47308dad18be3c2c02d888f07264e843534a09962e2c3c55a86830b6e0d043f5d19b1ab51f2608e87bb105e023c3fc89a91b52123c65c8aab202229c45bd8109141e5562247cb17161e2ad434185b71b390a3e00a87b70f761eac147848f0f923b6c511958514125e641a09255105e17bc06f85970fd528263e487b7002a123c51187f9135224646d68edb0f564abc75e828a93134a649d147eb962e282458747cb8f5630a403e47c9891e1eac2f7880325261fa43f6917b1311123e3d5848f0bde200c3f690770fd1123e14787ad0f52123c36d93d3141a1c2c01b96ae891f1edc2478b0112c22a4a374c9a90f463a7a247c28f002a1f243e584f71302123c9e780150f6e26b450a86e88f9700543d687ab0f5258842f7944b00f64b5c12284bf14564a841c0809508aa0b5c08683490a7e0944a5f8db08f934f3c14780150f6e1eac3d487c90f961facb108ebb1dca26b4a5f8d83142b096c6e547eb8f961f2400a84f72d9e2604247c34100461d3c3fb89a9116236b45eb874f068237845b58db116f600c4546428f851e0e6c1d283a7091e1edc00a93cf135a1fac3a7902b160234dc3398ae6940f2c145758a870ce62ad23f5c7b7002a4f3c4d6825b1b06372c55483411b61123e14783a5091e1fac54b8a9b1b7a2a7a3f5c28f091e0e6cbcc87b71db60e9c145811d068200543d5825b072222ec6d68fb513522c1c9a98b12851f1edc00a848f1ac6288c3f594d5297e5a1c4d48da9051e4d6458e8b191b6e394a147cd63091e20443ec80150f6e288c375826b051d26b65478a9b1526142c54a47eb9a5a09ac40887d9091e00543db87a91ac61bac5d387eb142a005413586eb102226b23f5c25b144609ac3758edb10221d34aa387f5140e26a46d68da914a21b2c3678b171c6a43b40f787eb12d138d608e86c4935b1eac2f589ad2971358e696826b279e016469093cf04d600543db825b0dd2372c580874f1c9e358a6e5c8010c9e4fd4585907f14f91ba69e787b70f56360c3a789ed160234dc57394db023a012c2fe85ef10d21ba26c1c25b0fea26a46d48d638d961e8c6d84d2d891e00543db8d2d15362a7c5498a952a8a36f49a98a9713524f3c48c8059151e3e746908a6e9a5b20443ec8015091e1edc36d828f144734b476d428f9022123c3ec86db0f6e3b6c00a828f0e9e0f2a147c8111b96123c3ec86db27621edc76d84dd002a2ec43d687f51352269c45889191b52288c62f8c452092008c0f78d210f424044147860521ee11dc08f83e3042e45e25d8d1db1fb226fc71a8d6292073ed46c144ff89ba240a01cc03909fd016e02d8bb0800b00e402d80048fcb016c3f242f180b60bc2768c05b21613b3601c805b257d352e01c805b1a953b0e02d94a886c700e402d8362823700e402d811a9cfb016c8e14e678072016c8f846f980b61be2618c0391861397e01c8e7c8ea700e402d87528947016c01c84a29ca3016c01c91369b5700e47914d9980b600e479f4d9780b600e4ad14d758072016c92e4d6d80b600e4ad040458072016c0224d6980b645ba6abc03900b65652136c05b04d911ee01c847a8d53016c01c86a89a8700e402d93d8948b016c5224cd580b63352202c05b0809254601c805b12a1346601c805b20f900be01c805b005d338601c805b23b932e601c805b292d165e01c805b0b2d010602d8040861f00e402d830e808f016c023401b8072016c00d467180b600e4338418f8072016c0c74c9380b65822435c05b10d5314e01c805b1ae930ee01c8ed09833016c7664bed80b65d0a5e7c05b2945128601c84a0979700e47b94b8580b63ee25b9c05b26512d5602d9192969700e402d8e50967f00e461d4b3980b600e48c34b358072016c9a04a6b8072016c7814a698072016ca644a6780b62fb2531c05b23910c8601c832094bf00e4799485380b6) (ReplayFast.packedGroup 6 0x3e94778936325f9182e5808d371562193ca8e43cd8bae200c09887b7002a0a3c756874f0fee26a4458860b04fe37349b18cbf07c6221c77886830799182e3a787f713523ab4a6a95308baf200c04787b7002a0a3c7568a25079e47ac22a94bf29aa0d248478bc4826304c43db8015051e3ab42eb860b04b627ec56f8ae114ee193c30e8da50bfd182e3db80150c1527ee3db828f002a3ab409885d7129e27ec4ee8afb14f62b3c025876101662c040478b050c7a285457e868309565c6472f8ec5043528563db801515f6023c582863d051e3ab43d486d3256e1fdc3a6850115fd27ee8dd89fa929f2a4453c8aed23762b722ebc1310f6e0054147826b0bae253c50a8a1715de0c447bd4a17802a315c3db8015051e285c1af8b67246e36bc1f18dcc942f047413587b7002a3ab43d6892113c22c1c5708aab0d0613741cf82092e4e357c8df8455124a097c1e7929f1962301462f8b0f0a825b944b9c4ab174a25cc3514a159d5a1acc4e88ad115962b3456989251252193c26e84ab0d0639a46588c0511fe368483886a30d4e097c894863f12e70b3c649494f8bae04c400a828f0f5a1ea49e9894f15a229d45668aa30c9e38446c28df326862b524a7c7a90f5a4f4c2eb8131051e00543db894f1b5e25cc5048a7124a629f2504c11d16ce3dec555497393b229e43388aa6929f1ea43d693d30bae04c43db8015051e3ab440187ed1a0e0f8c57987d9906a48dc62b45d784d604c43db8015051e1eb43d48aed14f62b3c56f85d715fa4f4c55480eb0f92341c57f45d795f62b3c57689dd1d5a12ac34185d7011e2c1431e8b392592177c76296df1cd61c6448d834b1336290464945d78d062bec57689dd1d5a2c043a787f71352269c4d58e61123636a4443804f1c365214170cd43199504c63db8015051e3ab4098810900461d3c17087f71352175c76d8afd10061a0c57f888704fe40322ebc7b705c22b3c098810900461d3c00a87f7135236b44ee828f1d5a1eb43d486db27a653dc5548b3503a10b86098810900461d3c3db8015051e3ab43d687a90bae27645668aef15ba498c26e89a91d2636b457982e11a0e4f4c0e88b35154d175e098810900461d3c3db8015051e3ab43d687a90bae2b2c570864f24c6269c3ec86db27a653dc552925303a11f669d88ae30d0613cc7b7928d1549175e09884dd0212008c3a787b7002a0a3c75689270fee2ca474989a913c2291a098c28f002a1edc09883a10f1a20342eb87d88ff70d8c4d345d78f6e005404781d10bae2b3c5688acb16522b322ebc7b7002a182c12d86d31d5a175c3ad87590ff6277457d8aed15be2bf431e86832e323b144808ccd09ae253c5ca89a9134e398462f804f174a290450f494f904e20a401c8233110e266c520490192aa2e0462f89ab14822e5440047fb8f6e005430586d30bae1d643ad825b1d5a1fec4f08b0715c22bbc341971909ba46fc72281210c8e20163228801902e086a3fdc6d323ee26a47308dad1b52331c5b586f90f46253a2ebc7f7135236b46d487fb2026175a3fdca9314722bf23c6c02301671d3c3c68a9304b656f405987f68f1b175c3a7825b1d224fd46c14131851e00543db8131004613dc101860b9526175e54a8a8f16522a4227fca9704062ab2098c7b7002a0a3c756808f0262074422e868306762b2c55289d516710cee19d8aa915562ca4553445d8ff6270219dc3411d5a1a0c473887d134e251c3fc8cdb1e362ce48508ba485c32dec5948e3e83a32c145878aeb16522be2098c08f00b20a3c00a87b70f521b4c0988b9b173a270c35d84790e160b840e88b1c85c307ac047828f002a1edc3d682e102b24be43c5831d12010b8601087b70f5a475404d8f1929390746a52834108aa591c16088bb134e2f84510926b00522dca098c015011e0a3c3db87ad134a074438580370e6a04c46c680df196e0f7c9b18b1d2c8e2884a5241d18da6203414787a90d720b8416d9781048e169c01084c88263203402c87b70e861cdc0f5824702b204c40e8867885c320343698cd7134a023c14787b70f521ae43cb84c90e9a0cec010824705c24d8c4b985d6851f1eac3d4828f08ba1b4c27f821f21aa1ae411d84bf1d6513fe30584ff051e117436993cf101a023c00a87b70f5a1eac3d480572d9e283401b87430bde17240d681a90cfe1e2c2d0878d0cd60a544cb825108aa4bb458e88bb11820b0447188308c1713fc22e93cf051e203400a87b7100a1fbc50a825b0c162aa45388aa5100246e2305c7b7002a11749e784ff051e203440287ef011e281c50a834116d622ec16084550c16282250aca932a8a2a245378a8f196a36947ce4a07940e2a7a504cae512b71f1c57f483195522aac9808aa48fd7047474b47c7953219cc540460b89fe0a3c22e86d3002a14040be89c3134a182a27fc45d051e1eac3d49621142d117614784ff1062203467d80150f6e1eb43f5924507361b7c4ad825b08ba56ec1c0821d26221f1c56f8ae314ee20043418a0904e60c342378477038a518493a83df08a928263db8adf11222d1c30e47c7851e13fc41887ad0fd60e6c22e8381043a256c12d92450dbe33ec3db895d15fa29ec0258cc909361f1a22ec7ab2c420a3c40680150f6e50b420d903524061f2c0f3846108ba19aa4aec25b002a20048dd8a7d14fe193c734495b851e)) (q (ReplayFast.packedGroup 6 0x2bea17bcadf15c235c453b42b995522a948dd8a7084fb1edc00a8131001e05541358059079a0a3c0538a07041205ac12d8ead04fa29ec53b839109ba1f1c36989450e9a140213ec25b04d61edc00a8ead04fa2b7c8398c67043a270c4ad427d9c2246ec570420984d63ab47128a1513ba2bec5548a7b0c7a0d0407585e11496245a0b5c26b1bd23c020aac0b110220554737816b0a2a540a0b5c0b102aa361c0f783a7001e09ac0988811051e1edc3d6896922a65b4465b8d1708ea0bdc1f04155814e003c12d826b026202c414780150f6e01540aa80dd14465e6476d828b023a52cc6ca415590221b7c2d49247234a055415c858508ce19f2053c00f04d604c400a80b110221edc1478ead15da3c6c553827d0682029c18880551aba22ec46088e711c61a0c3028af109a6469406e40a7874e361c81f9730801f04c405887b7002a0a3c0078f1b15f22a9c548804908aa0b047b1400f826202c43db8015051e3ab40078afb161e2a5455583a526b22b8426e80a7050e1b6c737805714fa0a5c6af821d124a32540fe40a795562c1c3f78dbd2389003e09880b110220a3c00a87b7001e4d645448a93153e388c7088a6f074e361c81f8e532389003e09880b1001e4eec544400f81620a3c3db800f160a2a4c1d280a7050e1b6c737805714f60a5c075821d13d6302c0fe40a78fde3b6a007c0b1001e2bac547863d1c2229dc73781090db64ec2007c64f068204c400a80b10f6e0a3c75687a909ba1ab4838943702d624943458c95001e2c5c58e8a9f006e1b6c35d8e6f043a349a007cc0519022394327863d012627ac05180a701da003c410890b10f60222098c28f016204c41d48059079a0c9c30587b7002a3ab410485ff124a3014247892d151e2a7c7118a991b42177c50b8a96925b0a3c0588131075201641e683270c161edc00a8ead041217fc4928c05125a230c24787ff14fa29dc5438a810c7a25742ef8a1789364e4a3ffc25b0c39182e247828f016204c41d48059079a0c9c00a87b71d5a2bec56f8a7b160a2a4c31e804b04b62bfc3ff821d04ee224c6588c050bbe403c24d860a8413123c14780b102620ea402c83cd064e00543db8ead23b6082450ac64f2a8a2b844a7d1bb14f908263db80151c4a01641e68afb1526195410448b997522d1c80947ff81621edc00a828f1d5a270c45c8afd201a5b7a104c25b0f6e2b7c53d804b002a2bec4ee876901620e6c220828f0bf21d343ad8aff0412266c44a82c784ee09e4163832084131edc00a8afb0c7a2b7c75687ad0f521f7c3f1870b07c61c0410495710c174e4c57e45f99c9a175e12d804b123622546d4827704f23bdc163802e891f0a3c0588131075201641e680150f6e26b4247825b1b962584580451d833203a46f8448f8f6e00541d4828f016204c44d6848f09c337a4580448f8f6e00541d4828f016204c402c83cd1d5a380a1e6cd2101610ea63d487ad27a60c9c14780b102620e6c00a87b71d5a1fbc76d93b1144613743568925123232c460289a9079a115445c8409043a0ea481243cd9b461ffc341955087531ea43d693d3002a54a410480df13d62c1a193c28f016204c400a87b71d5a1eb43d48aed1e362b7426e827d27a6012457884550d06368a13ec28f01621edc00a8ead00b234844a7413187364d64923856481631edc00a828f1d5a1eb43d4813101622764566827d15f2060c55383390aca4f4cb98427d851e00540588aef0f6e3c6c098808f1006175c57a8aa7040649545488ef1062102c609880150f6e1eec0588afb064e200c052874f04fa2aac1a08203152a3bc47d08a7c84fb00543dd8327014a1d3c40187b7051e3ab451283cf23d611543fb834904fa269a193c01515a2278409887b7051e3ab43d687a9161e060c5558339161615946de93d3160d060e1658dad166902c63db8015051e3ab40588acf0c9e060c04785d72c522a8c1a08bc50d062b546838ad283071edc0588acf0c9e27440988015051e3ab43d48adb1be6060c55183411c2229d45078bc92c525614bb28dd5178a1b6406e840107fe1c2c389868b0d121ae435d821b103212e411b80b4830704c414787ad0f520ce4ac293d30ac902c6098828f002a1edc3d687a9079a02c419c856527a6060c76d8a23064e4d4c31e8dbd13522e249c1976512321c2ca8f83e3121e537494c80532891060e0c18b168673203436f8eff02a5060e34189f523b62c147568b212a0a3f642b29441278638dc5bd89a9134e26ac2b386e500a6134c26f84e1069a39844728e1b0a3a28c46a1862109362424a0c40b1879a04c414780150f6e02c40c18b051b5e123c50789a92a09060e05883cd026200543db863d03061d343a78327101a1b7c2d48a0f0bf1060e67f8d3b0e160fe4bcc880d141e3c32058c3cd02620a3c3db80b1101a283c78680370c1502c636c87b70f5a1ea45e480dd0e9e1fdc4d489a71232317c058834126c62aa455a8f4d0c9e118c3858aaf1b2a0f8c35d8a71253208dc1d4805304d20ce2058cbc90e9e1fdc4d78833134e317c4d48dad1162037436c87b7002a3ab43d488871f661a2c30580370d721aec26184b9048208dc05a853f00fa0bfc058818d030656a49cf96151f2227ee40c821a8c172c7457f9253155d0f3609887b7002a0a3c756808f1006175c305874f079a1fdc06e84571352) (q (ReplayFast.packedGroup 6 0x20163a79012889311240528b0d0f82260c5a38bb50ff206f463f4449814a2c343e08983176a0ce45b48852867302946458b0c83d30fec52e8f06834b02947c5417d8d2a2072052c1a508aa078c54a817d160e1eec4f081e9014a2c3c2248ad106722aac11483431ad90ce60f181e9161611240a9880d001e34144028aef20360ce2402c1e9161620340078d0503c611240a981a502fa1754a90444983d211043dd80a5161e069422a81e3152a05f4583800f06e62aac1f7827283d31da4007844906e607a2224c1a503c636fa0f4c1e9034a11540f18a9502fa2c1c5688dcd161e10ae1f4890283d307a4007837308562c3c0d2845503c605f45558449068622ec0f18b6b15291ba60079038885726dc0f4c3e3034a11540f18a9502fa2c1c3dd8ad103d202947ca88d9161222c477689fd155507a60f18a9515a2069422a834907c605f4583800f161e10ac4818b0b101a341419c868316d624acaef8dad0b5a134c4d48c3f2a5906966058b0f034a2aac5f681e907c6078c54a817d160e0694555822918162c3c3748b0b0e1a4802374c1e908820f8c0d28aab18162c3c0f18a9502fa2c1c3b4827384520d041b48e75192a1c646d541e9834a2aac0f18a9502fa2c1c0f4870b19e107a66058b0f034a2aac5f68b0903d21ba421a82b511d907a66058b0f034a2aac5f681e9101a2c249af843703ce09cc23946e9834a07a46058b0f15562fb440686a904e70c340d28aab03c62a541a0817d160e08a4341825b04e6224c6588fc911ce2f9c57785ad219d1aa6a8985a10b4e387400b41e998162c3c0be81e8834b2c240be8b0718162c3c0f18a9513c2315c56881a5074229f43748aef196e0bf457d8ead25be0ce45858565178e240c3548ae107f60ff45f0912d100a4c5265bc1a502fa078c62b83a118162c3c5688b07152a0f8c209929f12062c2c4068c678b4e02f2481c70d24191ba60d283a102fa078c5848c571fbe1ba419ccafb03c62a540be8b070672240c57046e983c61ba20d2c17d18162c3c583800f1b7a2c2c40687d283170d4c1c1838126225204aeb810b034a00740c580f698af003c1b94c0b9cb62c225f6cad102fa2c1c0f18a9513c2365a0f1cbed011e078c577817d160e003c401924f0fa629f41cf8aab1b762c225f6c1e3161e2bbc0be8b07001e27846de8b0b0dc220340848d8114fa2aac07587ef19722b420f1c17d160e003c5f68a7d24222fd437081e297db05f45838bed101a078e40181e297db05f4583800f13c25d643e987cf15c20e7c3708aab029a0d0457d8b6f09ba2fb25fac00f2dc52f0e9e287f6936f453c58448cb8922315a0bec17d074e204456847d1801e1d8a1d3c17d074e2034374cb0b0e9e2a5412d8de10dd21fda1d3c00f074e1d8c55543a7801e5e843e883a7161e27848de8cb88fa31f4400797a100ae0e9c58788cb2ede2aaa465ca7d13c219c46ab8afa8fa30e9c587800f13c248e43e88aab068232e46b680df1a3e46f23e8c00f073e26da1d3c80302fb003c3dd87d102fa02941d3874f2a9a53cc3fb92df2a362aaa0bec00f02fa39fc585417d82fa2b4458787d114fa003c3a787f7135236b46d49013152a53cc5fa8aaa8fa3003c80088cb152a05f456889e104b60e9c5878d751556340c9f083570da602cc58543a7952a1eec052808f196e080c22a83cf09ed05f6007817d1616327c007817d16161b4c3e883a714fa2f0c5558c6b152a2b843398fb715f505f60078373001e31ac3b48c0b1ed605f46714c0ba28203720becaab001e31ac54a8a7d0f762b840be867315f6434c12784bf181505f65708b0d001e31ac4e1817d07364cac70b8b0b18ce516465f8ce3996e115265fcb0d001e0d4c6218b08996f0d246f04c6794fa2a5475691bb15f5270e0078f6a82fb2aac5708b0d001e31ac54a8a7d02fa19cc57d417d961a003c635817d18ba1b4c6df417d961a093c5708a7d001e31ac54a804b155646f4aad825b0682087492681130c1e02bc584800f0d1a05f44e18c8718af13acb304c0b990e2c225d3c00f18910a16142835a8bb70d4c2ed41558f4a2ea46098154973745c4263809896fb5004b0f4b7799f22a1a5b3c06d11dd124e2628493208d291e1d08a169463003c70f4a2b8e9e34c2512c68d1dc928861ce9474943702542f74a17820a4abca2180fe942b48545a14a078e1659d24b7c7b312dd25a6082839d048627e24aed2dd1da11406263850092b7003c7df494f801e2eda4a6c2ed02b125165758b05137e311467a9098925b063c2234821820e3a64b84807c8f8f1ebca0f80fe8f6f519435f4735820606ba305c6950e0d1456347869101ed140639a86c0891f08941ff924288eb08d45d943cda53e4d6a1d4c1a1107d0e46835832785f21f7a188ce77030e18da17bc2b110f90ae6176860c851f17145bb427d847a45820aac38b0c0104c67da88ba8163207c41340a7904221ea00acaa90b6e2aaa007c0150f6e0a3c75680b1001e023c8a78423297e535405393590262215c5c08aff178a36dcaa24131801e023c14780b1014e4d644a68ee926c5029e058800f0846453ca6a808f297e20443db8015051e3ab476f9619244233ac1f1870b26c61e9c5e288b70c9a3c6c5579469227255d2007c7b7002a0a3c7568131001e09ac053815500b20f3450382b906820bdc13e863d129e) (ReplayFast.packedGroup 6 0x2ed45ee88d72a9e42ac54b858f2846078a2c7c5b120de458a2b3c455011e159ca5f9423014a53541a187f713525444443456788aa159c2c7845507ca0d7c1ae8dbb14f616bca1187d88b1f159c1f2834306ba29e45768ec1117623046d6811d192a231c65488d91ef635848ae94ae8acf0d742b38a7907730f941dc4567801e0d7c1ae824f07ca0d0c2b38d3d2846406466f86831ed9159e007835f06ba093c1a190ba89ff4054547445781b207ec1ae808f162634dc8f78a311b762bd2008c0d903f60d74401808f001e0f3c72d801108ae3074a5f80a5155e1fdc4d4891b16222b945408af3095603ac5dd43ab81b207ec1d58e5b079e55bc22b800f183a396c2b3880300220294b0c870b09fe163c57244ff9006115c0078ad3197613fa2c7d4d522e5159e2b38acc89ff023c22b800f0dd638620a0c38f1ace05021d5c0d903f60eac27f842329f6036227fc00f06e60d74401800f2286453c22a84ff15e5159e8a78af289ff453c1ae8a81229e2b94a1180a50b621a648a784ab29aa2abc07588e08757200c1d591eb15a90eae1ae8ad5154629d44018a311f4a2b346dd8ad286bb023c1ae8803001e163a1aec803001e023c9088d0527fe49b20fdc0d91006023c0078e190db21b940fd8d05004613fc04784f706ba200c114825b0682332c4aa8c95241d0d76a11808f001e2a5c1a086830e9e022c3fb977713523074695888683f703640e8c08f001e386437281d11856453ca5f8a9912ee2aba0e8c803001e1f4c70c86e5011e0eac1e791eb06b903660fd86bd03f6003c2b3884b156a036457c80d3014a16c40e88b1706821a0c7b395048acf036457c81fb01a602942d881d1162e2a7c2b28ab506823f647af418183020f6a170c56703b907ee0fd800f0e8e2a7c43482e1156921a606c8af901a602942d881d1162e1a0c95c8aeb13ea0d0443488e72dbe21f44aa863b128e04248128b210456088c66884d719c51d1e06c8af903a207ec95c826b278e074400783a11a0a2d7c3ea41fb83a2036457c92b915d62c5c54381fb15b6034c34180a50b6221bc1a687470096096c66488a10ec2287c31d85df120a24742a6953e9143272c26b88f9175235ba3a3c1d101b22be495c8a870e8e2ad40078a9f05c34a44170486f83a2036457c92b915d61d1c06980a50b622c5c34189f510d2239cb6f887d01d222ec31d8947071a2dac12f89728e8f036457c80eb068221a2170c0d915f2034c05285b103a22c5c34189f516423f64a8289a9134e26ac730891b1b52221c0278e1b05c24ff212bc75704ae36c20fdc74703f521a606c8af903a22c5c0698683014a16c48a34747874a1b86007942083f72bac0e88b1701b22be40078a9f11420dcc55a40d983f6036435ec6df129d07ee57586bd03f6406a35ec1d1162e1a0c0fd8a87160a1af43a38a9e8d7b0364314c6e1129d159e3b2888481b3074406c95d089f3164c036891281b3036405281d1162e1a0c7ec800f09f213d402f950506822dec4d489a711ce2c146d68da90b5a356c6088cce89f303640a6862881b32c747ec81d101b24ec427c95af096e126c7e985c5001e343c9e344f99fa607ec007884b0dca424c8528c372b5219346d68ea681b3074458b86831fb207ec54384f5029a56bc4df849b128a2a7c67295af001e1c2ca8f80d9180228020fdc1d1162e07ec3418bf50dc23f64007923915d602145828bb126ee383a0fdc1fb03a213e41ab86df2ba113e654f825b03a22c5c55a898124e21b7c27c8aea850f0c747ab4131868204c20fdc00f0faa0e843e781fb101a2c82098c13116d507ee3b4898083a32c7414381fb0ace034c0e84567806e1a34007895b0ace3f4c2e28f2d041e4b547d6837d0f6a28341ad95648acf07ec4ad82870c510e9e0078f2d18910a1e0078fbf03f602145438057074e2be400780d3014a16c42b3826b050e2644bb7950528b22b6c55a834120322e7c4d48887192a0fd46d68db91ab6045410b4567874e2be406980a50b6207ec5758fd9010a2a1c34c800f153e012c2b3835f06e62b6c3b09505153e2c8456d831b13ea26a44d588951b52386c5bb90e912ea1dcc167854d273a092a2b3c1fb010a2a1c5758a9f00963f641d38af9156a093c0758567022605044348bb50d7a134c632952c8d7b0e9c57c81fb010a2a1c55a80eb153e2bac02585670226050435e886e8acf003c0fd8085049e3f64306860f0c9a134c2b386bd953e3f64b4e456793561fd21d3c14d03f7159c86b8567174e33c456d86d918061a644fa800f15f203741358de5073e2ad41a080d3074e1af42d8863f0c763a1c46a88ad108e5e34125888d045e07cc0fd945927191af636c8567180633c406e839f156a0d0457c800f1bca2a1c0758ba715b60e9c2d88e87122e22b42f2978d0936087435e86810f5e4e32678c00f0db22eda2b3c00f0ace48e48188a0f13012e9e36c8ba68acf2c14543811d001e3efc7ec85671cc6441c55a91db24a90d561aa92b299d720644444ce381ca03b44fd4b4fa5de442c4cd861f110d234e46987c294070e645a7428f8b8a567c0bf91a914060a3a65fd3b909da161c3804cb789d63aba5c3c5f501be1ebc35f87f1043a0f8c5c346c7898a1b1c66c4c7f8f5e17ba605c0ff0bdd2fb613482ff0ebe1c0a4fec741115520761fc837122f2037c353849b0be9)))) (q (q (ReplayFast.packedGroup 6 0x29431e85b10102003c4d388e50c464c1c22b84548723026c04f8021025613b430786112ac219341c8437b86f6120e140800f0102203468285d501a64c2c17480a51d060d747cd805d81020a04406800f0baa034c052863d1a0a11744cd89a908c61fdc16884cf0e2e120c2559485122e247460988ff0d6613f42838a41172a15cc02e44cfa06e1fe2241d1f715bd1176052863d0b620a042ea8e611236246466385e10bbe243c5d5869b0e32038c0748887069633821bdc5d50102034c052863d0b62003c4068d051d060a0419d835d0e16371c3cb435d8c7a16c42ea92d32582266c730891b1232177c4878bab094a12b425580e301d2264c547433b85f22b944828b1083c71c0c9bf879a821f005c2d086632735020e08782ec8103003c04088111ed60204408800f1976020c04081e305021754bcb80d306f61bac62e40838db2029431e85b10502078c04087ef0106266c730891b06ba0cec3418d4d14fd0cee31e85b110062ab45528a7115121a1c19d900e86bb18f42d8891b10063984443821906820d2c5528a7115122e9419dc227005d020e0f1808108820a043f786d901060ed4052863d0b621da4969846305a20cec1ae89c9155a2a945388a890e2e012c28e8a6286bb28f41ae8341110e21f442b87a71352251c48b8b81118644d427f8cdb108236da1aec9e504323b442a8966286771b6405292d308c60b440f1808105021fbc3b49011147a1a0c34589e515c629fc54b8ed1005e15442a68c068107029431e85b105021da422a9363010637ac3f192d313922ab45528a7115120fcc1f887170956012c3a09663239622ac34e8893223d020e9b18455133634e46d688870d863a12040c00f010220349258081101a1da404181e305021f6c2ea848301a6117405286830b6218f41ae87e313ae266c25593aa8103020c0f182810fb617545e4833b010a034c0408995176a288c3fc433b8fb617545e480d305021f6c2ea800f014a02042678c5f16ca2282041c1e30fb65e645518281154a078c55689c901061754007880d0e8e1d34104848301a6404454480a5284a5c648178759067618f44958b651d8a11544808d6f2136134ca96860f0c9a4e5c1769383056a1a4c6764747901a078c00787f7135236a4925880d09064044af14083955e078c3ed85d50e8e2f24a5f80828e8f1d1c0f182f905021f6c2ea880d0906034ca6a8ae508ba02941a091728e8f078c2ea82090e8e18f42b24747a97e0be467f4209801e45920f1c00f0db2029431e8fbf03c62644ab982810412003c7df808503c626445b286d9014a18f4270964926c642e20f1c2810412003c7df808516ca49b427081e3135259fa0f1c28104122d9400786d9014a3efc042926d09c252fc31e85b11236200c0f144e1801e3efc34680372292232c7c94209801e3efc36c80a50e8e13841044747801e2644bd084ce89c31b643a34209814a18f414087db001e2a4c4ff88111ed6175410484e08e8f0294140864f0e8e008c780474785020164052863d0fb621bc3a78b610a161ff43a389d702263492437c50b15491d1e53d850b14ed1b662ea80d285031754140856581a60292140c7db05022e9c0078fbf0baa159406e92390db2185431e84cf1dc621bcb2487df0e16566c3a38c8690df003c3ed85d505023efc5d385651c562f22202c91712362ed42028be1225a1b7e5ca8828899f18542678aa31552282453844cf899e29ec9298a74899f18f407588a91c222b3a24ac6df101a16a450793592eb6015426742818baa1f6c06982810d7a159424a935910de5e641bdc0a50c7a17548e2837b13361f7c3868afd1c2229fa1bdc8b11232243c1bd864f14f62a4c11481fc90df1ba424ac7db0baa0a0435e856501a6029431e800f10de235424a899b132a22c448c8bb5128a48e405285d511c21aca4a2c0a50c7a23542ea8aad0e1a5292470c3f923ee44e453d48d596022ac40118a8315ae334c6a7486f8fb6175414086bd0aca034c052863d11c22354558886f15ad23863ed85d505021af42b280d3014a008c46ac63d0fb627fc4e0864f06f51596007884b0ac921be69f83f91336246c458886f1a9e4bdc57e8229152521be69b8a6f1a4629fa140d3cd0fb6175443480d3014a18f443793592f32561469f83f9133622c414048a186824062140d77305010c161328267060a0c1c5ab486f8fb61754434979901a602942d8886f0406394a437c34100462a0c5898a9b04521a0c63881fc90d3003c42593cd0ac920d634694e1056e584c381830704cd200e01680290bc91f66006852501851d1ea6194588dcb2d9c25845d7817206440b8417382e6163e648882888af269c62f87e313520ed41db90a92b0110ee075836286bb1a0c1fc83ff151a093e1a0822911ce36aa0fdc5b1180a317c05187df0fc60b4476841e395022b942eb8a9880230364007880303f60d7400881e32286093a1d5cfb10ab6462a127c35d07562a9c22b824f155216bca118834849f0d74401824f0b1e029432e843a8b1f003c1ae824f0b6240449b1938c88af0eac6838aae8757200c00787d308aa023c40191eb297e1fdc4d48dad073e5bd20f1c01101b2078c22a808f001e261c70c41e38756004406c81fb06ba200c00784572286078a2b3d1f715fd078e22a83e506860d742b38a7f15e23e0c07588ad192a) (ReplayFast.packedGroup 6 0x7140f68cc52481120e4c7883313062ed410d82330fee394444091ac88bb096c72a445787fa58fa215c7130a95101640b83fb04350e7e53e8abf1af60d247798e6687231454a3d405b80b600421bdc33113dd0de604688aa86bb1b5426285a91a364efa19dd40521150c2e9138a9885130ccc915425393062d1c5da89851d0a094c1614281a5ba1c7cafe426590261b5c1998777254d084e2dd80188257016c04d812b151a084c3b4895b15a61a0c13983ff1861084e02d812b151a096c1a096291b61070e15b8eeb06ce363a095c05b01361f6c3149585025a2b5202dc2650256054c04d800f101a1f4c1af82091e62026c109812b06be082414081c306be0424016802900b50a06007880d0f9e5a4caf9895882570994095809a84cb070c1fc809b001e1f6c3148265247243b45cf87f70e9e27b43388d571db5099604d86290426070c0a6835f04ca280408480231b7a2792132c7db1db61eec0528a230b6e495441781828427070c00782f9167a26545da8213210659fa109c1c305f22cf44cd8e611622370c54c41c387f2026c007895b03865e84109812d8db604b43468a0c84272a045cf967e8387026c4ad812b87f20d04084802b13da274c4e241099972060c06f85ad0bdd026e02e8acd13b2034c04d81090256062ea958d7482571b6c09589c70e9e01744ec835f0fb6060c3fb8ead2ee25df2095c6db129d042604d805d01a62bbc56683f913b21f6c57897310d0604ac0848a791672185c991412b80ba1f6cb988af101a62bbc04d86410c862b341fc89d906be2a44a668153205e5c6456e874b0436217c05989a9116225ac99b40b3972a454440b409b80ba034c56687db01361a64b988d3f134220cc4cd8dad00ba27649ab8b351cae22a408490c319bd026e69f8995176a01740078af11f7e3bba040c32913d5017614085d5001e020402e809b06e6008c042818b001e02041b980b28137175406980a50c7a099402e8081050204ac231832705120f8c1cd839f26ba0bf404d412b80ba09943ed85d501a6029431e85b105024ec4876812b0d02266c4ca891b110e237c40192cb0426028c2ef8349069a0d2c0748b1303863b3456982db8632477a144c05d04ca0a043ed85d501a602942d880810c7a04ac3408b7f134e1ec40078463064e0f8c34a86930706571c8fb948d1db50996132812b0d1a0204059927f15fd09962ea812b01a602942d8805d0d1a52fc140864f1bce498a095c12b0387315c040412b8baa1594140805d0256021405987db0b62070c4cd899d132a246c70d8bb504ca2b8c5698b1314fe4b2c05180e92aa245445ca912d1aca5e3a132c28100ba16c431e82138fb62db49d841c38c7a0204140805d02560214059800f08c60c9c9ae83e3260e0bf4a6e9458825702cc2ea812b0386062e069818a83f72b3c57e842b1525062e14085d5014a3ab431e818b159e2bf456f89dd0e1a12ac9698cff27064b1c4cd87570eaa19543d186870d0a10146d68827103e408c2f2418b814a18f4007808107421f5402e864f1712062c0f1c9a723ed062e1a9863d0baa317c47284631faa0f8c0b1818b07024d6c64782890bf5070e09580b305021f6c2ea86d9014a3ab431e8b330c9e1fe47bd89a9023a246c53f8bab290904ae02e85d5042502ce04082810baa01743e880d3016602143c640b38baa034c0528081050201743e880b3151a29d456589d12c5217e2059c28100ba02042ea87d101a6029404d863d0b621a640598a9b15062b9c4f6804b0ec207ec45d977b015a2c62059c5d501a6029431e808100ba1f443e680ad1c5a1152056c0371069026e2ea80b3015901760078fbf001e02044068d050502078c3d7805d291a026c095809d0cca4b84a96409b8102203402e833b03c61ec43d785d501a602940078d05050209940e1809f01364b849e48609070e19341f1906b08c5070e40681c30b420d72132c80d001e34148af8e8304ca1f4c5db87b106f24c4412483df00ee0b6c21c80bd0efe1684185835da5c2005c7c9939480bb0a040078081101a341419d85d501a60294741835d0e161f3c02e84830b1a0e443cd833500ee02f219dc081001e39720f1c081001e39741bd8281010220340078e831a0a1f3c0f1858d0b4e168400b81b100ba0cec730845708ba10bca6a8b31162111762ea80d3014a20340f185a706f6168400b81b1001e1f3c2c6805d0676115c9698c5f1b5a19943c3863d0b620a0422a834908ba53549b0445d86920e3c80c81130b9a32fc30844578102003c4068d051d060be4217833b001e02044068e831b5a175406980a50b621154bbc86831efd0cee04085d501a6029431e800f101a3414741899b13524b4c231832707c60b4417e84552b021fdc1f483f317c21c5c3ad89d11001017604085d501a60294007880d1a0a3a0c140835d08ba01744d48b6883c70dec1c88081101a003c2ea80d3014a18f42d88d051d060a040e1833b06ba1c2c0f143918102203400787cf0baa034c0528d051d060a043a6877f03861fdc1ae845d1351070e1c8809d0cca19f40e18a592c950e4668e801686f7203400785d501a6029431e809b06f61d349af8327132a2ed43fa864d27522eda1bdc081001e397404d809f0baa020406980a50c7a003c4068d0505020dec1c8945908ae1934a9691ed0c19115e3fc85d501a6)) (q (ReplayFast.packedGroup 6 0x29458680c915a20ce45708aef13c20f8c1fc83a915560d4c3f98b070f7e2c244c28727055e32c497d87030d0235da3e5c0a5161a032456887e708c20f8c1fc8aab06a62c243e582af25f51fce1a9807700f61d0c12293fb20123a6462347e7814a2c340648ad11c522afa3e5c72700f60abc1e487050f621a4c29d809f22ce318a19ccaef0672032456889e10fa22c2c8058b0f034a260c4c78c99176a20cc16587f715562c243a680c90672402c58785a915a21ce433b81d7088e0fa455f81a31e85198e07f903b0cc51e760528b0d15f627849038a410d391ce607f903b051d19be15a868d1b8919b67a280f88b1f1e5c33687988b17595c55543398c9a0ce228ec5a90daa1e72282c5bb11cd11860528c631619108e049938a881f0c240e98589002d03260528b0d01920e7e3a68bfa84cb0ccc7fc41919af23bcc08a801882eb0d0491740c981922aac0ba87d116160e7c587840f0322099458487210d1a06944c28093157e3bac4768701134a02a41ed835b165a1afa210c5a90daa1e520c8cb0901922aac1cf8b0f02ea1f445858b07034a26140498abf131631cc2078813032223b415a86a9061a0ccc54a822923ad06460648aab02ea1f44585839f161e064457081a5130a317c207916d1962204c4f0870b12b21f843ef81ed08e60ccc54a82291882400c1d44191881e1f44585839f161e204c0ba80c9155616a45ad8a95045206944c2898b130632c462f8c95012631cc5da8b47157e2c24b878c4122da10840c88473061a475a0c8c39f161e032455589e103de079c53e801701ce158c0c8442190260cac53087e72a25103e1cf8b0f0fa22c2c0648aab081e169ca048abf01261412207c3e3081e1c2c1cf851d161d103e3e88b0b10260294586879b08c2162a1cfc39f08462c1a1cfc40f0fa22c2c409839e881f1f445858813014a2c340648aab07c6103c2108abf0b4e1ce43cd83331fba2a52054c2b5055e02a400b852b276e452a27fd12d10521d543fb419189fe086a0bac0c9155602945868191161e163c3e88b0b0b4216640ba458f8b1e0294586881317fa2c2a2c7c0a5161a032455587bf13062ed45a387f70ff2193433d8341226a356c78981ef1936399a0c8c191014a2c3476f880b08a2162e674867a8323029458680c91556162c1a08599157e3b7c1f184210b4e2c2c82c87bf130a260c4638bb5168e3a7489a912d17c2356c0c8858f20cd166621a91e28b17202c2cc84210fd914164c281a4873f4d3c3f94175971e2afa064c0a5161a305c71880c882870ccc1cb846e81931ff43e88b0b10261f2c0528b0d06be11044f087bf130a262c4c1898d18be23fc654858b10a2314453e839f076a03242c685a915c2015c2678a95009658ec28284d302ea1c2c3548a6103ae19bc0a181130c224b7a0bac7bf131631cc4c28c5f1ba61f842a781a114c60b3443740c9814a2c343e587bf13061f44585898518be2144628839f06a60ed453e84412a261c2c6e987e101924f7c58340c9834232c41af89e1174608741668a630806599446687a10f461a1c3428875103205d408a9633019121be1648f4a90a30f8ca1687e10b4e1c2ca89458b814a2c343df89831826262c63987d1161627841868333152a162c57088a110de2bec4548a7d07321e1c756885127ea0112454c0a5161a04cc7a5811d073e08746558353081258ca450c7d116160ccc2c5805906560cc40528b0d0f7e260c40985a10b4e005ca16807d03ce487c1cf8177086e323a437c7d116160cac92d858b15c20ccc54a830d014a2c343df898b18e64e6c53e825b1fc520d638b82328b171f44585832b0662204c2d4883524b619f40f681e700fa005c584852b09d2162a41ac0a5161a1efc4c187d1161600fc53e8333152a2d1c3ff8afa8ffb029458687d116161fe40de87f70e9a06c43df8983168e35e41c98abf04a22c243fe8017086a0ad495847fd8fa22c2c3fc809f037a35e455f840907261fdc3a6881304b62a541998a650d521f9e0f689588fa302945fe8b0c8f9b427c0ef47cb936e2c3a1cfcabf168e2ed41cf8349245d182e03d87ab0f9617ac2ab860a8f7703fc637828e8f1b08d41bf8c0a8f0f07bc81a8dd9285a299449180588eef44b440b8c188ec31a0c0508d9887d70ccc1f547479cb20d2c1c646eb833a298a175c3e5034a263c41984470686261464a836b032e211c6aa88c7077a0bacaa7417387ca0d0c46c88d71162231c1b583bd2a9e0bcc0dd80b9032205ca372c8a5063d1b6e1678ed08db31a2c40f46b3814a2c3461080a5161a19143598df715551ace0528b0d0c8a1f044c28c050d661f7c7c88b070e1615445848b0b0bbe1a3462387a5187a2a52359c7170c8a1aca361c4a50d3e00e443e46b3814a374c586469d8f82260c6448fd110010d661ac953c8d372be457b8df7159919c60458a888cc703fc2f585ef09824ba403e428f81fe286a13fc27f051e0d6c65645fba9de04920d9c64103650a3e14787e7041d17e624f86a28b9b4aec2f785eb01f2040c2638691171515ce62f88e51431000600580010dc915962a88ed0836724cc4cd81b28a97152c320863d13b208ca2a5c9e115de1914119451d814a3c1c5864515931e20cc4c18b47213e111a283caef0c8e191462f89e111ce0bc43f044ffa21e205a267c5a10b4e204c2f6942d1286) (q (ReplayFast.packedGroup 6 0xa1e00780d1025e0f1c1048f2906a6083e06f8a6d001e3ca41a9817b025e1d3460e820f20720c4413fc0050c9e31a413f800f183a00441a9833f216e4aac31497a12f3109fe007903900220d4c0958aa28413003c068812f078e3ca41a986930bde06b408181a907ba0ad437e81c5002e598400781c7189208220e2c5890afa19da0bdc12f01a2003c2e1909b038a09fc0bd83c684ff170c2f58079096e12fc24492150a1d071613f800f0b86426c09780d1038a01f473c828706ce0f1e1ad8dc122910d9e0e2807d0976434a143c0cd1e521a4c29794b0838b09fc00785c32136034415785eb1cf20714142c7b106b6122cad841c9855e0f641ee87b106b656c45a88491039109fe00785c3213604bc06886f10dea1bcca158e8f22920f7409e895904fe0a14273814c84ff12dc0a6413d80ee25fa097c0d1001e2d5c07f813d056a09fc1ad812f0bd6122492d8608825f09fc1ad80d116ae03fc09781cb965a17aa097c12f001e307409e86f70e160a1c13f8353001e03445ab81cb01b20d9c01b8a2301ab0354bcc43678f623d04081820886231f24567428784fe0d6c1a980d116ae03fc7b4800f1892204481c85eb0bde29b45148b2d0f12494213fc00f01a22d5c09e82af01fe3ca47478c4304fe0f6c14785eb0cc64b0c1e38367050e2044a454287801e117c23287d284ff003c0688b571d1e3ca40e9c0cd18fd072e15a82af252a449c00b8581239e0c441eb9176827b03445ab800f025e04f40e2cf29019a0f8209ec0d116ae03fc3d8835b0e12122c2f5412f81a22d5c60540d1801e03441e98f29025e033463f8e8e825f003c06883d31e520f5484d86950b8a37ec03c853f025e3da409e8779006e5e5209ec00f213604bc2e280d11bf60f4c2cc81a30d2a3ca41ea8b99027a15dc33b412f81a20f54007909b0b8a0f4c7948695039624fc14340d1801e09fc068909b0d2a0adc0978d8f25461f44a8a94530aaa517ca568016825f034494e82b70d2a04bc2068453281211445ac855d28be19ea097c0d104fe0adc34a8021063a3d5c49f87792a8d034600780d11e520f44349812f01fe103c3848707127e1de404e81c503a617ac25b84bb288d103e00780d11e52122c8aa40d181a20f1e0078c1c81a304bc00780ff190e034443780d8825f003c1e3812f08a6113c3e943c78b32003c79486930a6a0f44384840f0afa20447bc412f84fe3da421b859901fe0344007835b190e45241ef8681055e1bfc37d83c72a861ba473c812e878f001497495c701f201f41e3857b001e2044a9b43c7994a0f1cbcc828b20da3b6a1e3c00f149a166ca5d40d1801e0d4c79483c7081256ec94e80d11a1d0f1e1e7800f078e1ebc07f929d07c64a7c2098ddb0e9a517c49f81c50fee269c62f88752546155433b487599ba03621e3c00f06a63ca484d93071c5e343caa181cf10ea24fc45082af078e484a450d4810e0a4f5494f48758dfe520494f85570be509fe00785c5252a426c43a843d04fe0c04a40929f0a62589243ad5490b3109fe00785c5213609fc06c86370a72321c437c86f02560824bcc41c3aec6070a437c0ff1d650d6634a835890c34a7c89d485182562a9a405c0d900ba2bca3f9c02900560dc23f3c455158d19b6336944c87ef0fdc1b546b78be6284426386b72e291f4634a93088a0b21941a38504888715445c242f58176408a161c861102e434417a8392857f28bc2218c9104660afc83a400997c20d24161800910791f2e74c86af2cf11e763d784c71da51a7e3d0869f184d1ace08294ce8cb71a3c6a4454b89364982283c347103d120e36586cf0d12138a224c3f10ac90bae2048353070e0e0c1cb8248834b1ca411e9715098e01c2064ceeb137607340d3801c800b1f4400240a583b2046409f40879afe3fdc2f1854f094a086c40f83471fcd001658580051556021cb2b8b0e810f032456880a5161a06943e0898f1066260c5a38bb5130a317c2ea89e114821fdc3fc82eb07f6021c2fb8e951fa21e7424182f50c39021e0648ad1014a2c340d285d50f82261462f8983176a263c4198a4105d60fec5f087f913c21124359821b046624f4453865b010e2312175c4470fc211143f192dd0a9628ba002c0c915a22c2c1758abf000a4fe4587400581922b441fc8341014a2c340d285d50f8237dc78389850c8e191464a90b71b9e176416780050a0d162e40b89cf0a0511864a886cc867301e408185f51e8a132a05bc983168e356c1a0898f1066261464a8cb1088e0dac28a8135016e07742518880834b02945868bfd01922b4458581a5161e4fe455f82eb0b1506960648ad115de0ce45708b0b0f961f9c0d2898518be5bb4658898b11fe260c5a38bb513c232641658aab0fee1d341a984610fe61f7c38583fb07c62f844058b0716121c5c10d824b10a239e41c38afb043a3a544ef881700723c4a428c10700fa3d0c2d380950a5e2cb42b0480b93c21a643fe810700fa150476847fd86aa302a3f9c0c915a20fec577833915c227841d48ec30a82153c03e81071cf22bec26e84fc88c3032456889e108c226144c787fd18be20cc96e87e08fcf029458680c915a2278455f87e706920fa43df89850ffa317c463907a8f97032456887cb07d21fcc55f47cb8f960af40528b0d01922b444f087c10ffb2614b768c5f29a220fa3f9c7cb057a) (ReplayFast.packedGroup 6 0xd245768acd07d227647608a79117636b462f88c711b226a49778c7520f62f8474a816a804700dc22a8011001e008c4ad880d0c521f3c3e98c9f01360e8404780c9117636b46588c5f11b226a43fc8be10c9a04a400290370c9e19541e0868315262b3c4ee8adf14f635dc1f4830e819300dc22a834916d635e47f6926a8137003c011880d193e1f3c008812b006e1154b238aa301924bbc763899b0c9a246404d81291061032600880230256003c4068c9f154a1f3c3859693013600142bc8aa88047008c06480db002200dc22a80dd26c6003c60a97a1026a4064160812d155d037601180c901b6037209ac011006e591c3ed8455159e27745548a7b06220b045a581351bf1036e00887db001e212c3b1814d1db503260118037001e0324425876322320044007802301921d8c425800523ee26a448c87db26024ec2064c0dd0046004401b8455001e5e849b180c9000a47dc4d489a71b5a0b045b78a70819300dc7e995af0b924b54b334023806e1154007802301b604f404580c92c5a19c4557868d028217147e992d525761ed410680ce82830c6c01b845500220fa400292a523ed032609e80db004603240a9814b1a6e2b9c0258d37006e11541a483cb023a3f4c06f814082a7291c2fb8a6f02a604747bd80051532171434696211dc9054e79689ac829700dc22a918d002104f6064813d01362c0209ec0c9027a026c549413d806e1154008918d01b700dc92c84548047032401b8455029a008c5678ddf06ae29d4490803722320012011c0230192053401b845500220fa406d8005027a2a4c4818afc827b0fa432791f726d626bc386883309c9036e01b80c92231008e064814d0046054a064c0c9006e00443ed800f027a1f5406d87f90c9a04a451185c32862434a06dc0110fb60324ac2803708aa036c4d48dad2df9036e1f48e5312060c6c222955101b504f601b8455002204f40a583e924b104f601b8455027a0d241d080c90022003c69b89ed15362c4c56b83e902a6170c7fa9019088e4bac62f81c303b24bbc9ae875902d7154c1874153806e11540088ad707d227b45809257117636b462f88c711b226a4977935d088a111c74a91f70aa6066c15f414b806e04f41d080c908aa00440a9814b03f5054e01b84550692032400887db1fea56149928e528297054c0a58a6f2d562a5a0a9ca7515a635ec386876c8297240c9928a7f2d32236209ec0c9002200dcb23962d11662a2455189031559037600887db02565e62064c0111cc604ac27b409b829a023e4068cb3279a017e2e185ef21a6052c80d403780be003c008812b102232ec047805f06be00dc064911d000a04f401b90b3001e004402f812b068204f401b809b29aa221c42b89a9170203745268a1c81bb1f6c511968681370014007801100be04ac0648c49011e20441af813d006e1b4c8a089ad211e05aa047c05f00221ba4095405f806e017c62b8aae80bf0374064805f011e0364220813d006e003c095880d0c52054c5728aff155e2a64682921c80bf026c34c8441027a00dc00794bf02f6004460e812b2cfe3b6c513805e82f700dca5f809b0d061a6409e817b2a3e508c1e7800515fe2abc2db81d2838710cc008417b806e52fc58c80370136377454c409b802208044d488b10136070c0bd834117ae04220e1c2011352070c01b82f9041e52fc104420f838600dc4ad82f8838700dc5888201134e00dc62f8b3d038626a455782099b5236b401b800f0ec6136a0e1c037038652fa100c0372cfe070e4ad8b10838300e4125413d806e04f458881c1006e070c54c8201027a023c06c82f929aa096c42788bb134e30ba100c0370386023c40541d3868236d454c41c383861f6c00841c3827a00dc06c94e7006e2c620e0c0c9027a466406c800f0c52053427a93590256017a09ec13d0191026e02e809a827b04f42e19040827b170c007933b0b8604f4ae385ee82f700dc557413d8b86003c652860f0b0a411c276412f8682128206ec03715a9032604d80ad80ba004204dcaf3006f04bc008805d0192034c00780371522026c0568f1b0ff226a46d68da9100a3efc57a409b806e0324008805d025e034c553809b12b603743748b7916ca138201bc12f006e1a34008805d019201247d58850825f004402e8e5b0192003c09780492e62026c4068e83154d04de2cc9114825f004402e80c915222bc44ec80d31cb60014007952b2e622034097809b154e40bc6828d6915da0bf4217841318cd04be008805d1cb60324b98880d15e236f4548952b13b2110462b8495154e270ca668add068209cc53c840107fe012c09b8eb91896224408c8ba91082294206ac3410ff249542798db31352269c4178201116223943118621017e06e4242881f10f2175c1fb817081a3047c42240c981a2035407f89bb0b8a3bac0d3801d038203240078c1d0cee19e4408812f253e15742aa92a2825f26ec77581a703850356007909b041203540e9914881ab08240078f290d260f5c06a870709164244104800f1e520f5c34980d50e0e122c1a9820f0be103562f5870b001e3ca41a984bf027a2d0c4ac85ef01be29b481c835301b2003c84d817b025e1d34188827f16ea193406a413d827a0826007812f01a20f1c10486f507ba0b942f584bb2b4d082600780d1025e0f1c7948209050e17c425d828500f9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bee40c8a4481074b8c04146f782fe0012379c273208d124e36e805309251bc62cc83da821b0254b10810d054a512a377c4df10311bb640f89108dd3061c2e246e7833e299a370c64f0d591b4e28f85872551160e40985a10b062d4cb3d426590260992363c8130d7b152c9c246b78b4214fc33d432583f611c2169c2d3064a4e8a34dc02f02f519c62d48e068cd71b5c409833303ce335c4f746698c9a1712333c53902c6171231ac6d70c6919862fa85eb01be1ebc7a386bf0fe224dc0c0430790260a2436b833306de015c3eb83070529197e1f287e68cbb0e0c1c38243050d0f7628483ce86071b5c3cf87d70f2e0c2418183dd07b205fc3d88d3508fd19463488e808c731a3c25f86b88c6f0f8c1fc87f103a518d61218c470f961b02319c65b012915762ae8535002d18c677b8a5e8c5f0f3cae680048c5b3f5c5d796590b8918a66c881808c4728cc12544a189422a1a12ec4e311e623dc40d825d0f010d761ae81390e861b1a2b9c63d0b6215ca30ac6b90d7e1b744d245698b62474423141b78f7a26146028569247a06dc429454d8ee215343b9460f83d619da2ffcacf27d22b32031c06700c5000e1a2800282531e9409441558f4605522f8c7a32129011626e80448b9716c496541bf83b206fa04dc7d1013517267a386b6899b01dc26645c78c2a19aa00ec615003914ee30a853a800b18dc00245c58c6600120c3c1870009166e51a80048a6714cc002457d8c5a00120bcc179000905fe0bf8004830b0614002457b8c5e0012296c52d0009157633480048a971984002453f8cbe001229cc65d000914de29b80048a6b199c00245298a520012298c5390009143e29880048a1339dc00244ed8b960012139c5c5000909b60148ecc811318f4044406380c609b2020c7f30081072e2e381ca84ab36f4139400d801a0952272d6dd03a5000e0018cd487172ea41c544e18d26232a251d2790945136e31e935081f753bc07d413d827a1f9a0dfc651037d128671981d2892b428c0c04491900e4fba245c7c1037512164be81d2806300c46ba408fa8b2023a095c12b041d11fe36b8e8a88cb00a467142758aa209d222fd1f32bad046e032811a88ab0e5c8fa4453805a3382228c02b1925113e0168bca886717dca55442f87321e1a215c693196d107e3468f5a85e300ac178440f86a6107a1fbc7b129bd0f861cb91d8864710d419143d7859e2ef21eac72d19f90436348810c87a7343410743d19872083a1e7c63100090f2e31a8004878f18e400243b3a97e2f6c588424985da183a047c2ed011d03ee03e80fb2ada55a4124400f801e1a6a17bc00f05ed0ec600796048563003c15843af801e1f920adc00f02b50eb600792828757003c83043a7801e48921d2c00f1ff50e860078eb68737003c7cf4377801e3faa1b9c00f2ced0d9e00795d286af003c9de433f801e55aa19bc00f2b050c460079598861f003c8c442fd801e4fea160c00f2a2d0a1e00783b2850b003c40a427f801e2a72107c00f13e108360078ad88413003c1d74201801e0eb20fdc00f076107d60078b1e83a7003c59141d1801e2ba20e1c00f160506ee0078af68303003c559417b801e2a120b5c00f0f71054e00786ee829b003c373414b801e2c520a0c00f0dd904f65fb8ac0826b32c42a585ea825b08d4afd412b805a276461289dc8253188431281bb26f50446292862481bb003c19b40db8dc6014c95440c7801e2c0c56380c7150903660078b0315d22acc0888b1481a70bb430940c98d1e123435f40ad8936378a054c35b0301026e38180a90e01023e07a954280bf09441ac405d801e427201bc5df0bc203a46704023801e2c6a00ac00f2c522fec56c4011801e20541d5400f8046315c007895b0022034c2e2808f09ea00dc882400f802a0044069808f09ea008c00783a72072280200ac01101a6023c27a8023001e0e9c2848c4880230054056805f013600443ed8023102200dc007876900ba31acac4409b815a00dc22a8011154e0fbc0118441001e2bd47df87ef15e209cc548405f8046204404784f500be32ca00ac0c9000a008c04d8aa9002a1ba4327847f14e1026e0088005011e13d4011803708aa003c0498925013616dc3278f6b0bfd026e01b84550022024c45d8023001e1f4c1d2926a811f023c04d80ad15b9026e0118ba7011e008c00786bd00ba50740e8405d81b20174b98408f811e026a064c8110045026e04d8adf0b86008c01b8455001e004493f93630ede2a9204dc023006e1154007808f002240e41b98a7726c62a9404992bc811f008c0078a4d011e00dc1cd9363074a57fc22a408f8dc2008a042c3772661016e38b87191352269c41f8919118e065460d8d468047004402e802300b60214553801100ba1f6c00786290ec65cc2042c12b0021016e008805d00462b34042805b154d0216011801100ba2a4401b8455159a0fa44ec87db06be023c4348add010a29e4025809b15ea240c18d8c55112e111446c88d711b6225462f8e1b1b3631d421581f50462034c44780050c861d0204dc023002201745488acd011e1f6c434808514f200dc22a83e913b2003c7df80d315e20014aa08a3904b65c646d68759218a23644d48717172a0c3a042c00f181e0212047c01100ba008c54880230022017401b8455159a0fa4007808f1a0a20344cc8af4811f) (ReplayFast.packedGroup 6 0x2f8464a84cb11ae232c74641318296170c0c0805724ce008486d814d02620a5c13f4295834a06041a0817b03a2070c65a811d117622fc4608dad1ef6325446388ff11c623644d4846b00460a54845868d0e520f8c2998e430fcd0a560d28181068207d40e8820d041e052c14a83e3088e0dac1ba813b095244c214ac1a503020834acf85c912061f9c06f83e50c51022e14a92cd0a82170c73c85eb0116422c34687292576131c0d6807d0c5b0b5c38386070a75022e06f8057034a08243df8983176a022c1f181ad265a4f740a682971bae1d22045c1a50b8617ac24d80570412567c3f892670042122486d8ec90f5a053414b87490ff2022c326961b0c2255549e44541a59a0a54316908b07c61ca434681a50f82260c5da8985118e15049b187f723ee1d348408abc8a831f044c68ca92abe263c4198983176a1502316c1a5052a18b41f187c1131a32a4aaf898f1066260c5a38bb50a8211641d991f70d662aa4567806b00d21c3c05b454187c650142a086b3884a47dc15d8be106ea2b3a316c1a50f82260c5a38bb5130a325465892cd052a567c3f8818d0e16116421291f70576322c3fb8aa9159e19543a982a31ab604542514295834a09cc3e08983176a0a54316908b0d1a1ca429987f90fee19343a685c50e06069c16b84288c5b06943e08983176a09cc3fc864d0b8a0f3c84987ec8b9309cc87386f68a6722cca024295834a0ba414a8afe85d309cc73c85392126171214ac7bf13062d1c5578cb5150107c60bd8921038507161a8881a834b06940f89473038a2b3c3e28983176a04148fb88a8838b0a548d781a503e251cc3ce81050e7a0f8c45482e90bea31fc6b990e505be1c043a69661038a1fdc0eb88dc884f07e42284375888a0dd42234425a3ee29ea1bac1d911890aee8fb8b0083e30aec14a8427084a069429981f10eda2cda0f8c29505764b6c8d7872f0e7a109c20a81a50b9239e4a32837503e117263e28983168e2ff41d94533a35e1054139850f0c5e22a222fc2730c5a17ba15dd65705750a5614a8533101e04141c3821d0d66117c2e481a5255e1fc42fa944d04e61c2c391849b09822b4c5898a2b152d14ce299845e89832fc4355445f852a117c260453d800a3f5c2e244c191b61ce42f785f5281e1304b2b87450fe1117e29e8b7d05774b340d242ab85560aec22f801c91b73d1c823453d834a14f416f862d84e618bc31685ea8a7b06949fc82950e72041c29e8b370f6f09cc3b6d3cb27ed14f601094ef00f60aac15d845f2746007404f82730a7a0f3c3269630852b0a5484587f105d214ceacf81071222302a171c5330ed90b7e3e28983176a159a14ac295034a1fc4b2b82df1d360b8c174c105255e12342fa42e38e161f144c2898319622ed45a391ff15fe47dc1398aff0ff2195c32c864d23ee0f3c2e290e5172615642f982e92a16027429e8479076644b417188268767495c56242e995fe1fe432b865906a64e8c04f82e90a7a209c23c82e380725bca16fd2d10b910a560d294730f6e170c2f58b7d00ae1fc461492671142122417182df1d921eb417e814d052a09441d947b79cf2041ca06479d820a236a39ed1af082a3d1c39e84c70f3a1edc2f948d58f7601f2246c48d24cd069610681a5029623840fa890f020a4abc46a8e790bea1ecc139827f0386126c8fb831b135226bc7308833088a0f8c3f88a072609243e011817b121e1ce44888415084a109c15887e7166e30541398fe516dd244601094ef2b3e041c1c38383046a0a1a487c17b004623840d28903020e567c5a18415235e0dd4a3281f1038604747bd82730a1e18ba0f8c5c30bd61eec87286950e02279caa381f10389240e73c81c3023a3dec45449019e52343c1c348e1a5b6008a0d2c023211606943dd91ae91b713042fa48d592de4aba235c65708d523360f7903491970f8ca028445088e1504462c1db14d522ce13988a9212600142ab85ea915309cc2f748a785ea03c2450c7451129225e11c82fc912b01f42f781ad0fe1208e1588bc48fdb43942f942e58fd21fb417283cf0b8a2e3441145818a6e0f3a0d1c5a11e862e640d185810cf521d60108f43173201e429d429385220a4c371805690e753bca13809490df1ec434a8693250d21a6822862f071121462878706909f090c6d38b9a909700141e781cd1c8d211604d8b40908305fc4178f43030d20c640994950d6e1662417c5310d261c02130c75b04c22f0a15cc4ed057120568d586a89023143cb30480d8f621a4c0c383de901714dc2cc47ef9dee1b2c344881e8d973bdc36586c904c225423f2c32d08160abcb8f47d58d1a07bc3bc85990faa102cb5047d583de1f4c287940901ea01f23e9d6012546005c284854b079d1de629b92a30ef11f3ea0480a88f9319341e7459d8b3a1c0215ccf430f3e1ea434982b88f3f1c041e4859d8a1e01f2041c59d0105180e35186ab0d0e0b3422844d98c7a1ada235c4d90c0503d60bf929d035e142407a82c98a6200120b0c2c90fc1020e029846b0f3e058400b8083035a479a3dcc1790b891e7e093846a8b3b014c36e859d1eaa19da0f0c1e10a111e1e107850b16aa14fc29b87868f13193c2db84dd10e51e1e1e5817f0fcd1de6284876f8a6e1db629f83ce8e0b19dc2d58577038a1c123b1d44b020639e237fc40b081a512a37ec50f079d)) (q (ReplayFast.packedGroup 6 0x383c9b489550e221c3c6028d8b0dce178a2c9d37500e1161e3469571097a1c04b00966125460bb492d85870c2115ae2c885530ee914f619c850f2e2910a6214853c8a830d2489a8e668a7b1ef44c18bb52db514ce29c84ed06721714287817f00f9141e5228c3a89f3152c00b44598d1a1ca441784590a1213de2cd85c4885310a45fd44cb89f21dca248c5b11f99117e2c98a6b0ee910a63a7842888b32d0c2ce43dd87ba143c298940500fa0b640bf929c885304c40458491158a10a439492850d1a1ef44c28983192a2ed43fb874d0e0255c4038821d1aaa2ac4121815288531244562808b0fb62b9c57a87bd13062ed45f087f7131e20cc5a389851962322c5898d7908b210a40de85f708bd1246248813089270adc05443dd97320f72248c08b0f82260c5da84910fee1d3424944b78d1a1ca43bc87f10fa6143ca0244938d1a1ca43809571211633cc03883e326662ac2248caf50f82260c5da87db08b21fdc2fb8b1315ce1f044c7883313062d1c5da898b11fe261465887db085212342b5845e891b2e54235c53909da0ce42e2850f02fe5014acf442996262b9c1778f1300e61e8c3d284291c29117e25587c1131e20cc4c18bb5130a32c4046896524c20a0438e85491ccd11665738af5162612ac3e0898f106626146028cb1160248ec612868308532c4c57389ed25ca37b4b32871f17090ece3d18341069659944b943398a7213b41e742e9893a06b216cc5090dd10aae45d874d118e420214bc1630cd103860708115027d082657f8e2715c906b61a28506834b05b4aa74197868628cc52993170495063e349852f0e0104be2878005020721040c2935e816f2ff415d408b811602dc08188070b5219fc0f58caf0fd1040e05b808b025e040c098d2cd0045040e73c90d3096e03e4081915700fa170c14b8b430d2a0ab438387030c0e14ec29c85c52a8e542a097c0b70116069409881f5030204bc249820304fd04be0c781a5026206041a081c303ea052c0cb81a50302083405b808b0bde17ac14b80df020612dc3f3959f166e03e41f282d70d2a18a43bd812f1159063e0118131816e022c0d28209035a063c15593630f6e17bc06f81030262567a155c7b7052f327450a9406831f022c05b8209035a04cc0d28aa315622aa43df89851306263c4638bb5106639c41f382730bde327406f81032b3e0f8ca028447232e4d8c896818f077d08260d29047098a124c09c8c6d170e13da0d6c209035a02dc04585ef193a17ac0819405114212dc3f882d906b603e43e093a30556260c04f8bb5175e1f24b4340b7816e4b6c01180b7011640cc0d292db155e0a5c2f785f5091a35ca14bd3f9034a4d8c06f8103195e587c098c3e320b104be5da8e30816f022c0d280b7041a0604011812f0fce04c40e18c151cf2434c081959f168610a474682d7084a4aec34687030c0e1c1c3a6853b0cce3f2a098c1a5016e0604106808b004604bc3f383e5068207d4098868d052e1ecc13980ff23ee48fc32789a704a2444c463827f077a08dca094297834a422c74687290d1a4aec1f283410bde225406f80f9055a1c0c3a695790fed04c60c087e707ca0d040fa814b0262065e2d682730c9e38e2098c5ef0bd6037c872836b23f618ba097cf45025e070c2e18e7921a604c408180f905d2132a097c20d034a04bc84587290262501413984c723ee2ee4330412f9e8a06041a0820f026617540a583392b3e2d0c1f19405052e47dc3278b7b135226bc92a8685116220cc08f812f06d6065c22340b78116069405b85f70b8639e48698103259a567c5a183b31d1a10a416b842525761a3438386070a7616ac29c867712c61712212d0e525861c1a1dcc539084902de04580b7077211643db81a521163a34394868d257617bc44a80f9055a0e7c38144598e5204c413980ff27ee1f443a68be887731efc4c18b47176a261405b808b02660ee43fc87f70c9a10948fb865500122af2212c27321ce0f3a1dcc3391e8a567c5a19405052e47dc1d9d59f280a4fdc33682e9856e182c84d42978a1e22a495180f8816f022c05b81ad0262082616f845e835b0b7c13941318bd6173426386b1280d02de3df8983176a159c13985eb21ca30fc1e7408b811602dc40385a9017a19fc0d58e0a816f022c0d280b7041a05ec0fa81810412070c73c9093026206b41dc87e68263435c86984b722ae170c098967f2d0a2b0a104c181068205ec5b788bb1b5a32544d491f7004609cc2f780df035a197c1b540b78116069405b8e7901be4b340d68d1113524d8c3fb902b2c5241641f28ca3158904c6a02835b114246543f840b78116069409880b7208e131468d8729170e1d2205bc1a50f7e260c104898f10662d1c5da8985192a32c4098808b052e4d8c1d984590fee585421291f715522b3c55e82a30ed60f946ac80b6852f06b414ad1f7289906b68498295035a105c9968662852b567c94e80770cc508265da81a504e617bc84981f1987e1712098c1a505be09cc2f585ef212614f2045c1a501164b6c4038295041205ec0c081c303e20474a198130852b170c24842098f82260c5da87f90c9a159c098c27305c9022e0d2808b052a170c73c82e90bd604c495d84c70046422c34687290c5a2252098c5c30bd6037c0d2818103ea05ec106820f041204c43f883e3035a2e7c3148a6d172a) (q (ReplayFast.packedGroup 6 0x1c96d801c80c7496c940401d95aa001c07e873300e204c4031808b003a03543e041678e9a108457240d5930a0354b818c950d021b5c35d8ac31f5e2aba07ec00700e204c4031808b29aa03f2098c80709da14e417240fd8f82261457985b11e2d03564c28af30b6211a2038c07125b6001a038c00727f2022c3e08985130632544638bb515e61fe43fb8ad51586595c16f8071155d01d60c2854b0b8901c61f2884280c74fe4003401dacae001e00381f500c601c43a7801d03020d04101827f0dba008c39487f7203a1fc44d4821d07c63c7a00ec00703ea1d3c0318071003a1ca43fb8cf313521f9c20f8dad21d61b7413f401d8046001e00e80752c7a01d400e936300e2018c00392cd0d1a1ca404586dd0ca21fc480e86b907c63a34a3284b9171606ac06a8bfd15ea2ac41028a8281ab014c4a6407580e2018c00e92cd11ea107a00ec06300e24b343948cf301fa551c49f8075096e422c34694050832130c685801d137501d634687290dba3a8c19d400780c601c40458075041a06ec0e180d50fce0ac4011813123ee193c5bd89a9135e48144588dad106605ec6bc811f02ce06041f28007108e085c73641678fce27dc0acd0eb04fd04c6031868d0e52022c0dd80710fe20f8c06b91af03020b0491b86dd0ca205ec80e8b8b0a12014ca3281ab034e0564a1e85c481af168c261836481ab022c0dd85af041a083c03183b500461ca425b8cf323ee193c0c089a9135e495406a84f30d161a241a088b11066047c31f863b108e27ea03acc1700ea10e403192cd00e21fdc3fc874d0c9a02dc34687290e061c043f8850f0a6e0b5c8d7807d08b218540d581a72bc2082c2e281d5203a1eac06b85110c1d03f634687290e06185410a908a80eb4b3403184b700e72ff460b82ba80c701cc0a5808b037607d403a80630fce0ac43418ca3135236b46d488871af233442d8811309a614e4308406380e6052c04581bb03ea083c038813100ea17dc27a846b0b621d3c3fb89a9134e26ac7308da911ca386c341944104c233446658ef7110e013c6a18063068215b407e86550c423f547ae848102ce1bec35140fd8d06205c12e8889094a4142043c4ed0a721822039cbfd16262b5c3df807313062ed45f0808b15ea1efc4c28983176a2d1c3418ac513da13bc1a49135010d01ce03a813108d61efc03989830ca63212039c07317f502ae0ee8a5c80e72c4c0458af500ea04c43ed87bf1316260c5c08bb5091a02ac0398a9a81a3112c52a84468157117412d8113199a1fe4269864d0c2101ce3df898f1066260c5a38985076a27b4135875b0d060a04414808d119e22ac18f844500e6101c9388341010f28ec4734075810e01d405581c3011606ec2d7814b0fee26a415890a881570e84043cbfb2aa201d4045808715ae2b3c55b87bd13062ed474a87530f7a260c5a38acf13a20d246bc80d10bfd021e03a807128361ef44c18bb5011641a43de898513060f4c27a8e950ff2193c32b80fd0ea6222c32b8757102e1ef44c788331316386c4c28c05196248ec5228087015503f62d78ac5258a1d6c341882911ce241c1a888651036129442a8f71167502ae40b890d148a117c25681b709821a8c34380fc80eb02ac107814b03860f7403a818103fe26a46d68da90d060c620ffc181011606ec0a581f5041a083c0ff42a38a9a132a0ffc68323d2498c2d7912d07ce205c41381ff12aa25b49d281ad10fa245c4568fe70a0d07fe4148907104e1a0c2d78cb122d6239c28281ad094a3e9c42a407587ba022c05581bb029607d410683b502620d4c20a82a30fee26a44d389ab135e398448c8da911ca386c4198ccb00c6332c0e1864f0b5e38e40ff868311fa4e94667835f041e1f6c03a84171fde05ec0e1820f0df22e5c13f4075862601d4039854d11a1105e4328829018a241c2a243dd81560e863a781f486cb143c2b040ab81562fea18cc8fd274a2dca055c74f01162bd418c8ab1162602ac5804319960204c418c8be90547105467982a32b3e1bd40bf948086332c04098874d27960a8e20a835319e6567c398817f07ba4d6c4cb853f002d03f65f78e65063208b2043c7bd130a32c464a82a313062ed460285af0eae1d547828e950ea6209c40b808701da03942514071811604c4214820d03ea0d94394868d0e9e03f43f387f71352269c45888c700e206041a183e5077a0a7438395710b2501c621481f50e9e03f43fb89a7118e0d940458131250a054c12180712ae2422c394868d0e0e0a743f383e305620ef207ec429011604c4106836501fa070c0fa874f0e5233cc0c08e4d1162246c0dd84b70b621ca48458637280a164c24d8587221205ea07ec1f50e9e07440dd820f0b5e13745ef87f71d2626a462789191b521a2430080fd0d9d0d962ce84290296022c0dd83a103ea0744106820f02621d3c29e818106ca13b429c85c502c63f2c3f385c9082d0d96341874f0b621fdc4d489ab1cc2246c6d488871c362e94528834706ca08a46a185e4882f13b419c85330a7217142c08531082e0abc0c28017030e0d6c1ec83092bc114f6214814b0d0607d43a7859d011606ec1d081310b9a1fdc4d48e6124c21c2c29e85b10562221a2e6ccf30b931d3c3858cbd24c116ae6588c0511ce25e45d2459d811610a40dd81d1038616bc0a583a103ea083c3ed874f1652) (ReplayFast.packedGroup 6 0x3f0c5d24465800e1da410781d303e616cc2ec92c90e321c5c2328f0504be4f6a0f9c6830b565b7c282887d1f0e451c47d89550c8a251c38c80e517d62e9411181f289e7009c0dd8181029613cc29e854c8ac316d442484530436179c606968c8a9b001c0c081d30a9a001c0e986830b260604076820f0ac208341b385870b6a16cc125881f04460da445882ca8b27191476245878d06221c16540ed8802191c07690be8ac3204c2b085b10b0314e49404561800e1a0c0e9820f11ce21f445d8955134e251c0508b692d1a08cc89a88288a9b1c642a2c3ff0456480229ec34103011416200864701da458a279c007038616bc34181d3041e249c25889a71d2a2da440b834106ee21f44cd894722da28f4b46821a896332c46028c5f1e0a239c8b68a3d068e114cab385e2849b063478a89590a7213b4081c1030b8907ce036821b122620642ca849f09ae13f2095c7bd13162e044c18bb50142261462f916d049a1e9408d80411b31046e32c8c8a804f009c026caa71c7e2bc40038af913b21ef44c2898b1306317c5c08bb5168e45b4050824d0f4a141c020c40120b6318a01ac63d02561162013c0070ed2009c01a89e5162e01343de8c990236010453f84590a720b2c15c8ad28083001c58b8ae30f7a26140498ac1192a30148ba89e501d6172c29c84ed014607cc02094d508d3171412ec17f12b2040a0f9c00701d62c5c4f293b307fe086c42481f308962c42051c645094e3402020c7bd130a3254602917501463514b058b2f093a0d141a381ad1032092c1ff80411e0d046e0038b1715c61ef464c89e515fa11a400389e5162e16bc49387bd130a262c5c084dd29fa046c53f898318261b840498ac1102607bc12e8c83051220c4a04425d93ca1ef40228a9682371ef44c28c050b5e028c4c18c132d4a13744c58b81192a317c8ba960b022e127440c811b04363ad4b48404d804e00d40268afd000e2c5c4f287690f7a326412e813308b214e4b22846884bb001c58b87bd130a301453f80eb13d6094e27685390b524a0433b85c5102655fa026c00709ea2c5c4f285af0f7a45d44c28c0518be325476786890d163f4475a806d08ca23bc25885e2806b009c12e8253000e1da44fa8aeb25721a0c3de92e5130a262c1148223045632c460285ab11fe1e946a5884900d220dc4868a57006a0684102804c84bb009c279850504a6097228cc74d2a25144634180a10a0f443c6cc425d800e1a0c4fa85f702661efc4c289831e0a2ed45a3834111ce16d4426910f04b9141601382530a0903a63e189851e0a03a2282c0070d06564c126802689e7009c27a8253000e27d454380eb0d061f041a08985131a2cbc7e48cb1180a3254782804f195216cc9d98849045208ac40f883700a248c41258a132cca179a129c7bf130a32c45d08252899716a4940867f246a496a129c7bd130a3c1434180e98f7a261462f916d196245d4b46821b10922cbc1a38453217a2fca013c0070ed22ad44e48aad2022132c2fb8027154a12ac3de8aaf167626144c1870b0e2e32c462f8bb5168e2da4074813306c614e4129826b05722a8c5208e67084e44d215cc8132289094e099898b170217dc54484952bc6094c269874d154218443e8882f05d903a60038aa520222ad43de898b17022fac4c18b47176a26146028aad09562cec38592e5059e272453882b904d613bc3d28ef31b32191c0748e4089df1ef44c28cb11c2a239c82983b2857329c455290110e922a24af1814110263e34b1d4027800e2ab42658ab513921efc13089851306326462f89e3176a2d1c0138aaf00c6118c96982d105722904059821a85732a8c44c94f480c716a42fb85390c1e25643fb8e670e9a44d415c9362804f001c8088ab50f7e262c5c08983176a02844c68ca9155a26144f18c5f09ea132c4e48a7100c609ac7cb8aa30ff23c2c52080272d963662031c7bf13162e044c28cb10b524044556874900aa1254af1881309a61d3428c849b24c21c2c3cd832b00c5116622c87bc884f2fcc93082cf084d132e0038ab513922aa416f87bd124e26144c18c0518be2ed4b728e951b321c6441695fc896f307c256c093158512363e08983176a11ae74a869c88d30b2c5694175968e2ed47e889411d2a08cc0ba882888bf1f04098845986c62612225c3cf0a620b6220fc40d083d10e61658ab68853001c58e42c18b32005c0f38470800f001c39d82c0883f166423942c1800e453c1608022861753541854419897e166a20bce47078d105625f90e0880f209c519885287bb00243fb43d189da15740c243a18a620f1a0c2c5810b8a061400b436589da0f3c2e280af2b550cee79b954286330d6ca2a4313904e20a440f82330c762d8a172c5e31cfa039452742df954e16bc55442d78b62254a160c007229e4b32053cc05034e2d8c05342bb9036097643181231ab5092634984d30491081e12f8206842b209c105cfb30db2239a101c4650d3e0db2088c5b1180a177c25285e118b6124447288e7069206dc43c89090bae04420ffc867024507562288b852bf90036006822125c906de3d2850d0071069e2d88c05034d06aea7780f70709069e47285e10bae3f52015c02d005200ac95689c882630f444e440fd9902277206ac42b002d022e2d8863f2ebd007629f8766800f001c96d801c80e3152c52d401d8046)))) (q (q (ReplayFast.packedGroup 6 0xf043df8983176a1a0c4c58b81014226346548c131f2e26145528aa1260205cc55493f714e206641b443ed8e321f8416686a483330934409818d0c86318c1f1819d033214f409f81130c1a18443d480af2b62480a1e0c7bf13062ed44c58b81130a0f041f98b268783317c1e0849486d32e546cc434580ea09749af85c5000a4df429f850f264d09364ac81ed081a14f43c5417390260a244669408826b040c17c802702e6170c3df8135130905ce08182f929aa009c2ea8dd30f7e26144c18cb118be2ed45d08ba32cca1f841668567075104a629c914525020d92081c007156a011c13580270852040cb6e800715b61efc4c18bb513162e044c28c9519622ad44fa876902e604a458293f7049a14e42348066849b001c34180a116d22ad44fa8b95104e28cc7bb41298d061efc4c18bb513162e04050812882e7001c34189f5068a088c86091e106d22e8c353819d088504a63df8983168e2614341834110d6239a081c0070852040cb6e800704f62bac1dc87690d061efc4c18bb513162e040508b69168e261464a8cb102522e8c35389df0aa2443c00389f50f02209c4b381ad049904a6003876911ca32c434189f50446443c3b2882702e621ec5198069095259944738f6d0252151c3514173800e08ac1118cb10d0627d43c0882712ce28cc38e88e70bf206b2081c00708525b740038b050d061efc4c18bb513162e040508b6911fe09ac3b48103137e2bac08d81730b1509369f2871c82e72d1c65a410396b6548c9af4063828203ca023c04700c61efc4c28c5f22da32c45d08983176a325408180270baa05cc6de8b6913c62a6c114824d21be34fc2ce84b0849b001c01380470206018c3df8985196205cc6de8a9b04522f9c24d80931982260c5a38bb513162e041268edb27ee0d8429c83d122aa0f3c15a84350a1e23c21b0ccb118be45b45d08f150a2109366588ba1090905ce3df898518be45b46588ba1131e20cc4c18b47176a262c5c08093004e05cc1b083ed15162a3412683f92f521d821f6cc5f22da024c64a8cb10452207455b824d0a210d8634180a116d21da41b083ec890b1a0c09543ed98be45b45498a8d1d2a34fc6cc88170dca115a1b0cc95196208a45f3881d0936121456741738f7e261462f916d19622e842ea881307da1a0c4f18fff04f60504079870b12b2374c5d187e1031a20fc111836102e6092a079c81326be1e543cb85a101e50fb63df898519622e8434183ed02562a4a1f6c7bf130a262c4c18bb519622e845c08cb104522f9c24d8c5f22da0fb478a8495972a1d82242d1f707db09cc2f54063800e040c02380272f3227248088a890f7e26144c18cb113c62ed483c8b6907da2a842428aa927ee12545518063077216763df8983176a02cc5ae821a80c72a8c3df898b1702260c5da80a116d22a244c28cb120f22d1c4e487490ff25bb403186551a311256013898b1702404440984cb02821254af184d30e9a4434a04853d18121ea41e48d2f240512163df898b1702260c5da80a116d22a244c28cb120f227242428aa31d2a5bb46cc448593062ed44c28a89139212140228aa4890b2a844e484850b6e239c24a8e95069a0d2c4324485902609cc03a928124f614fc91a801687db1efc4c18f8515110c2e6e4807c84f7204c2654103808e2abc17c830a808f001c3418a9f004e1efc24289851316260c4c78cb1192a31cc5c08bb5106610a40238fd918f1011e0038a9f2aa62f9c2a8868301422da43858ab50baa1da41f68ac9008e2b6c13d8e95172a2c149fb8539020509ee3c089670e3a0fd418a8a5d1fee03c409d827a808f001c55a8a9f2aa62f9c2a8876907da27d4220804687db001c4fa83ed1f522e122c3c34318650fb61f68fdc88732d1c5da8c4d0ff105ce51988e6808f0d0402341318f8204c44c2806b9932024c21c4067800e2b6c4fa8ac906860f9460b87f70ff22f840b981892f52111c1778e51114a0c7c033806b108e417c15f4147828e1e3a2b0c5310e1112c6258883e8a9b0b2c56b43478152005a078c067044a0c544b88371089a0d1c0ee885b01e114f6409971324b512c60cf81a106e10f162a587b8854307b420f429f83421c3417287a30d0e44d414f8c91113a233c48a864900d60a8420183c51af100ae025802a8947354438687bf130a317c3f081a113062ed443b86410946086c8968b95102d128e3df898b18e6386c4c28cb1059a0c5c355877504f613ec47542e583421a94b3282cd107d03ce1958016805726346548983176a08cc125888110ba469c07940278056052c0dd802703ea0b9445d896d134e001c0e9870d0302083c1a09135225a03b414f84b11336398448d853d0466128c2da807e8a7b0ffc115917c896345b47c88232853f20a43a9829f21690b96003802b0296074c01381f5037606041078c5f1f221c343ef8a3d1962173c64a8c05096217c4172420b8b62082a026c43b130900ae015804c8a0b1efc101cc99059500ae013820329b200ac279c0072db9080e00380272f3103a611183ae80571f044c28c05192a317c8b68203196200ac07442038f46080a232c4b70851080e3d086870d0a01fc10141f39bea50e2013c027029606ec0c084f303a20e941a080070d06074c107876903e616d42d984650a0a088c40f853d04561584322824a8a7b100432392188a0b) (ReplayFast.packedGroup 6 0x46c5b4801a867f000c1e287c1067e0c0e199826510265024181874303da1adc20f43c58dae0994139868d078e0f1423f43c78e4203ca026c63d0b621f040268d40867f009c557410389da097419f840d28121e7c287875f02050cfe276833f04560cac2ae43478c7a16c46a28362867f13b412e822b253a14d42ae8bed0b321d7c4ed43118f82260c5da8e95130a317c51e8c9516d23b3c75a869c84ab301431e8d4f06c5093e12e89bb0e061c043cf882f056a14dc2068346845709741e385310a6e0d6c378422988ca2aba09ac16b0269088e55782cb15a905960228ab8826b1b5c39081350c720d6a09ac6d70e42310c32880fe804f12b44c24003808e06040018027041a04260e9820f021103a60f788cd281201f4a3794990e69039e2d4927b2a4600f494081ed00aa171c2c289591e4a03a206cc09f0eba1aa2001c0470046011c00183571026011c0e181810296074c013868301ce05943f382070c9e16dc06c86410fbe44fc4cd85432339036602381c3004e052c0c0881301ce05943f382070b6e1a0c06c901704fd036602381c3004e052c0c0881301ce05943f382070c9e074c2a2820f02e603640bd8959031a04d20b2c1d30a8a1a0c107834301260fbc98e8955134e48044cd899511fa2da41118e61110e2f747a986a30b7216ec0e884a9103e05941df40e7808e052c3418769038611040c081d30e161c64073864f0b6e0364127827e81b3011c34b80d881d3204c94085a924f6548c01e8f3503da4d7c02a8f272cf5039e02381d302961c5c38c8181004e175410387e701d209fc11480e7205103a6023814b03a6060401382070fce024c4aa88fb0e2e1c6438585d506661a5c0e88e0f09ba1d34a89858d01ce1a8481440e783a606043f383ef041e20fc8448195115a2f7419f4003808e008c02383570006011c0c081290296039c0e985450d060d04130822b0fbe4d844cd89950b7e16f47308dad1b522ed43529135014203a2115c7e703a6083c3208643032e04d40bd40e783a6083c0734197902623348a294090a79039e341834301260fbc98e8955134e48044cd899501422da411582231cc2221c5ee84a12cca065a001c027008e074c0a5870d03ea04a438b87190302083c2ea868304aa0c441a082610c5a266c4ca88b11b5a36a44438bb5014216fc2de9135102e0ebc10d822301ce000a316c813076a052c0e9820f1e2a1f8c1f1853d026a45140bd4135843609841a086830c7604d445d89550c6d0c460c081d3041e1f9c18883432052266c4ca8223110e2f740cbc5bd032d09560a5868303a61c340fa87170e32110410787dd0c8602fc10d862d0fce0d04130825504fe05cc0bd863b026a185c45d89a719ce3bcc414463b8f4e215c47388c3170218de4d38ef30142205a316c683012625544d380a116d21b7a250c34326c220e41df4007800e1282314c007198100460038010801f001c007417d800e05f2311c007137d182e0038fd88517001c14544e5800e1392304c0072b090eb600383ac8757001c1d54601800e4ec22ffc007252d172e00385ca8bf3001c95c45f1800e564a1d3c007074d175e0038eda8863001c21845cd800e40922e4c007127516ae0038bac8b47001ca494567800e5cc2288c007282d141e00396d486e7001c1b9405d800e01721abc00706ad12c6003951e866f001c19b449f800e57d224ac00713e90a16003828483a7001c0e94485800e2b6a234c0071569110e0038a8687b7001c57c43d7800e2c821d4c00715d50db60038b0486d3001c58b4361800e2a7a10cc007159102fe38c8834808f011c05f94d883e3084c0c285310a1e0ad40f8421384e60f3a05fcc1f000e011c05f8ad30ed22ab458b89e518be325469f8b3d0aa624c499e819f0db502fe0038213008e2c5c55689e50f7e26144c18c9918be32545da8b471e2a4544645865504322da47d9882911160d142df88e71d6a5e3c32081b30fbe02e405f836d0d8a4f441eb434580320e32164c81306d1084e0238aad004e001c58b87bf130a024c5608b11040f09cc12e820710160012094c8130251081e097825d28120f6c164835a826b0d04341824b0e8228cc4518223040d04be392812e825709741ed935b0b32157429b83c6820715741e34047800e009c2ea804704d6040c09597990f7e26146588ba10426066409a90de84271a0c3df898518be45b4658870d1aa2440464687e12cca088c0d08623075104d600387bf130a024c6608983168e2ed44c58b811b7a2c641b08273026a14e41e883cf056a10d4298850f03e30d6c4784135800e1efc4c28cb11742121476d412b8206011c013812b0f7e26146588ba10f7e260c5da89850ed209ac09a827303322a8c0498ab715aa09740f841998f7e260c5da898b17022da44c289e30d0632c462f83ed131e20cc04889bd2dda27f406840918ec20ff40488c62826b1efc4c18bb513162e0434180a116d226144f18cb118be0fb45a3859d08862a8a095c135008e0ccc4098103004e1efc4c28cb11742066413981290426024c1a2868302562af2109c6830f7e26144c18bb513162e040508b6911fe278c7cb8769154a2aa426e8bf70236205c486859509fa127c1098b7083331a0c3df89851962317c1f68983176a262c5c080a1168e0664221cf150a0d0da6a8986a90b4e0ad4a0488ec8333)) (q (ReplayFast.packedGroup 6 0x17ac95d914d098e14ec0c48aae83c3000c0f082190f86260c5a38429078e1b5c19f41e180261da40f08229971e088e4e6804d1575078640980030b8639e42f592bb229a037c263853b03122b0c1a183ef20b1062600b868d0e425802035c1e10312000c1ae801300d607ee9e5836c83c3000c36a83c704510626001835d0b52004c081818908d22a845538aa32c8e18f4b289209136906260018103002607840fd86d50b5212141f28ca10312111c18681d70cee10a4390935f0b1d07ee009800302062e3c0f0c00306ba08644e68abb156e045e2d88182820716a4409927b0cea07b492d8743065619c2033c2dd05a50146409826528120a22013c1fb08dd004e013801303a6083c0c081bb00a2083403381c30b5e060a033c01300ce011401140518026019c00181310045004e03380270006004c4e48aa708d2040c55482df0f8226144c1898f180a317c5da88332dca3a540288aa316d21a741fd92dd1e0d040e0098067008a2aba028c131155d004e02884290f82004c0288985192a326456a83f90fe6088a028c0030e42019c3bc868d1ffa005c0d88013008a009c3b48103092a0f6c1b685f10f82249c4c2898b1306263460288ff176a2d1c6548b690eca1e0440b8939122620dc02883a90c4644a42ca84fd093a2dca028c48500061c843bc837309ea0f6c13580db00a2110c2d1849f204e153c325410382ea040c08b87210ef21a347fe80170a96097436b81e10b89040e0ba8103022d05d64ec85051599045e3e089851932301407e82cb130a317c51e8c0501fa260c5678a8d091e05d2081c6d50e421de406d87c1130a326460280fd05962b3c53a8eb118ed036e2d480da808b097429c84ed0b89004e001806702620c0c013810300262bcc3e08985180a03f454c8ae5008a2bfa009c067000604c4214800300ce04c4181803d00aa009c08186d50b5213d457988130d32307c6028c950f82262c4c1898d06522e046098ca91532421457f8a810b5e3f4463b849b0026146c08b84d3089e17449d2864d02ce2d4c3a141318d1a1c8412e87790b32093c4dd935f0a1201d2081c44100ce009c00180710262040c0e2830308521f044c28983131a317c64a8bb5195228f4aaf832906820dac1ff8a9915ca2a04051886d046622048d341c58a720ae2098caf302071a34390810280cf009c033818103761f9c0a3802300061c8434681810262204c0e98093134e1fdc3a6836f0e061c044d295710d7d051e0e98093134e235c1f78343041e08340768a690fee5ea42238be10eb60b82098c1a90045019e013876900ce0b6409887c1130a262c4c1898f192a23fc5da883300d60f142344131800604c423483db07520db42f882190c461f0c4c2898b1306301464a88ff176a304c8948fe908521ab445a8659043212545b4814710520d847d4823282631da43e089851316260c6028c5f118e23fc5c08bb5182604c44e48aa715422aa416f8aa52dca2da47e884dd124e3a54700876510521e0424694fd10f6244c1f890670b2a3c1c27e82c5093a07141e141318f8204c44c242d980ce009c16c806b08d212141ed82190f820f9460b89850ff21fdc64a88c7108501aeb23806b13922a9c5518aa905be1f04b768f071306263c5da883316d24b742464311956e273428242d980060b6421481a990261b542d481a885b3204c00186d50b52307c0988aaf03530f1c0f3854b0cf504c604994b5139a2af41888aba80cf009c00186990ed204c40339647035227245538aa315421f04b768e29131e3c1c322883312b906a63b481310352019e234806704d60dca11dc9830a2a2ed45b48e66835304c4035c06b0f7d04c60988aaf026210a425b8131804e04c20a3c72110261b5c71892a68263000c038881302621b5c390868d09da14e43b783cf0b8a55c435f89a50e061d7c3bf95be82631c8434691e51b3d01c64098580804f000c01380710262051c011413183a608340c0820f04e61f9c1a1889b0b2d01c6001813100e21f044c18bb504e605ac3fc933b0c9a3b742e2841505b1051e038827300ea1a34390935f02d620bc8a4407186ba09cc73c8539057e01c41e781a90ec602bc11d81470c210afe29c83648263009c001835d0ed204c43e089851306263c62f88c7176a20cc23289c908d22a8c5508aa92c8e59243f08e951ad6154cb7682bf088911964c7883313062ed44c588ff130a325403583c5890a0ea41b6821900ce188c5b48e95031227cc6aa82710a0501ae4c28c9517b201aa10fc21f040e3b72098c02700060d7473c853926c601c40d482070ba604c419b42078dae19420d4c74303521e2a038c53904e63b741b2402780060d7413981291026081c01387e703a606040e881c30126137447d83c500461c843b784650e421a3413f835d03a209cc0bd9099093617cc35f9093134a01c42e2441f8a964d7a1e2c3c50045009e0018207004e08643e18983168e10a41e2833fa1d60d82103c20706061282013c12900060d7419f87c10942009c4e48aa9154a011454440278f82107c01344a1902604a413980750942005c195859902d64cec76e81fb0dfe11ba250c2730b4214fc5a983cf0e8614a42c1441f90260d741398769040e1c843b7841f08cb451495d85ef0a963d4407c441f8f8226144c58983012623fc5da8ab9157a2a2c53989f309ba) (q (ReplayFast.packedGroup 6 0x2e54059887f114a034422181a5972a454424a8d5b068204547d9834481a312141358769026602c41ed80d106823f9c0ee413b80061a643b481a503be1f044c2898b130626344c78c5f192a23fc5da8ca910664544aaf809f14f22b3456e800f214e0fe459e8b690c82205c2ce88e9121a07a4167859506e204ec25941df834a000c02083f90b861b5c2fb8f070e164aeca2685eb0ca24f2497484c72dee11fa020c9d114ea1f041a08985130626340208fb3176a2d1c654915116d2443c070c765110a1f340708344834b000c3b481330162117c0ba40b18b86087a035c02700620ed4009800306ba01ac4e4846915462a9c040c63d0b621efc6318dd3130a260c1fd83fd180a23945da8b6922a22e542ce88290aa2151c648933880d7000c0138013010201ac1b9800306ba02c40c5cacd13b2062a035c06b085201ac0d2863d0b62351454041a580d60d74579406b8daa16a4346872100d64d7ca1d87010f32005c2bf82830a3d03c64ec89851306263c62f8bb510663c5469f8b3d16d202cc320870b04362bcc52e943b03ae496c33b40818006004c013808106e6000c0098027010204cc1ae80a901631efc31e898518be4b4c385959b0d1a01ac9af904e81532b344ec8a9107f21efc63189851306263c3208c95176a20cc5b48b9501e21672040c35d0daa16a424b84e9002e02a421487c1130a326462f808121e22b52054c7212875020656689d9059500a600d804b04b243d436740278062004c001802908d2009c5548b8301522a92013c16f08d2000c0818aa50f7e261462f89c908820ed401381a5154e29c42d8846325a615248298a3e805300c40098769016200a410a81df0f8226144c18c13010207dc98089d504aa2b720fbc9dd013e2bb2040c0030cd61f044c18bb500b203a433581e710261fe40408d5281d3079c40988cd06f603a20efc013016200a401880030f82260c5da8c1303be078657f864f0411077e346872126be1fe412387010c9a14ac2c141359026099409a8333281207840f690c703bd0786132874300fa090418341df86661b5c1328813002e088c2d0895716a506d6409817303de233402c940901d2298439b8331102a005a014c16f005106b6040867a813f301421d89ea810310dc0f388130b4e5024192402981621104018801300061a640148495075202041ed85b10f8626144c68c05192a32a4045809f088603acb05849d03c20d84436804b210a43240da81df05ba06b444141e18dae078204fc10f0852027c12340818bee4fdc37f81f7085100a605880310026009c0d287c1131a32a4aaf898b18e62614001802910261da404082470e4203641a3830d15ba2a44a958fe314f1091e9af8813002e166419582a10e860b22040c7c1130a30140408af2834b204c0f7810f065640d486340298ed2012431e85b10f8235044c280290875009e00181a50bee4fdc37f8813229a513400b85990656364c01341f790261a34390853d078e4d7c7fe86750f261aa20d2c5f727ee1bfc4098173229a4aeca268599063102c64098013000616a436a835d0162040c1b6864f08521c84210874d0f8626144c18c052206134c28b849b007a127a058c0030062004c054c0b105b210dc001866b03ce1b5440981470f82261462f846325a60f8c385847308420cc49448eeb0152091c25c86c0828f0d744098aed15e6193c3908dff084102c608186d5078e0d7427a881315e61f044c2898318be2ed4969870b02ce0cf2018c0130ed202c40e9820f03021f9c1a1809307de22ec46b89a7006208343fb8d6d0eb6111438f80b3114a43ac18f403181621f9c0e98181012624940188013028e074415c816f8cca079c91141478fce074c0c0809311760fbc1a1809d00060d7416c81bb038618f448f817b01b60b12058c147006206c4009824f034a1254234848506861efc4c28983192a231c7d98bb51aaa161c2e48b6922a207dc0b780b0834b093c0a3801300061a643b482d313920692169cb8f049f051c10c83111541051e018801300061a643b48147139211a455082d3154e18f49e58aa905b22a942a48dd3049e318a16cc1e7102616a45e042d383ce204c001835d154a2e0c7c78aa8828f00c40f388130026000c0a38b8f05b20b4a16ec7c3131a32a44c28c9501d6582c6dc836b094e0b3411987411102223c0ef886d045d0b665c7881308521c8434b842106c21d3446942d387522e0c7c7836c84471d0c36b847f0d1a1f5a0a3c7690432088c0f3881300060d747c781888063004c01881d3041e06043f383430126269c169820d028e06ec8fb8597209a070a169c0030302074c04988bb06860b1436b8288858b2dac13f42b9a602070a144c3c7004507861e3842880d71b544d84031802601ac01881e104532a945c18aa883c3078410ac36d17060ea20f0cb8f03132af45c18ab88063004c00186990ed2062401889c908d22a840d2caa30f7e38a44c2898f2dda190462f883312ba4bba018c189002600c424a848504320d0c3df89851306231c5da85ab034a45445b487f90c3e05bc10a40318312004c3b482292c8e004c73c80df26c60dac85f88ad116e2ed45ee87f90c32185ca8387a7139a00c455b418980d6004c00186990ed2204c0f089c908d22a8455287bf130a317c0c48aa70a924b4c231824f87e20fcc76841898b86) (ReplayFast.packedGroup 6 0x496c3fb8db1135209446d6829103e60524b7b8611172213ac07c40e9800202c600181f50e9e06040e984230fcd02a63e0898d1952262c639898518be02c402580a924621f8c0cd819f1a5102a6054811b0466260c5da84fe81c32c044cf8a8281a35b9424640b18e2a0c5c3f082cd1e9502ae4de912481531c4c2c88dd30a9e58ea044c56f0111000600080a7800613ca051c71502c21dc204fc5311f1102362e181ef07465a843b1406ba1ee3e4451e823280032ff4000405180ea1dbc00b404784e63b740b5933a8003000c558800124362a6a018c077055e1cb4a7181c8800309ac0018ab108821f044c28093158a00c4046804900062ac44f687c1130a317c51e8a8313062d1c5da898b17023254023869906822da488780510002028c035880080031f044c28c9503fa260c5da8b47221e2da41a08c5f147a03ac4c68ca913162e0404f8ce70eb215c400087a10b6a16cc368825f19d608ba000c7c1130a317c51e80eb180a35142f188e70c8a000410b406b8eb2028477b87a10d1201ac3228d44813f1d94413888510761f34973408d800600c454187c11306304c55889850126011c0468b01133e000c5628273208e2b9c58c876f0b3207c43268f9c811b000c0188a8315621f044c2898d1952260c5a38bb5192a011c4f684411a360d045b4910f1e220afc8a88fb301c100c60018ab10f8226140498ac5008e27b40188049013e2c64045c3a303de1f548e3840d01e9020e1d181ef010500c6099800315621f044c28093158a260c5a38bb5131623fc64a804704d6346c5738f0f16d2443c0188b0113e6536c2c5403180062ac48878b690baa0e8c099826b011645440468765111e217c01840838dba020a045c4ed0a7207bc3b180750cee0f3c1918577002d01ae3a0824b111e08bc8e9881e80a30ffc3f082cf1869010627686fc8063000c1a080470d32229c1c695f71656097c1ff822e804f000c5fe8ab0802747dc1b6400f8e860c2a001c013001e0604001820d041e074c08481170375000e0078181041e074c01883b50026000c01381c30c9e16dc02081bb0c7a01440e884dd0d5a28144928929093a23945c086210a4653f401180a70d1a1c840d8935f0e0101460e981bb0c7a070c327881303021b54028817b1a9e008c48b8721078e237c34b81e71faa058c0454051902659140f7805100d60734011808b886e1b5439089bb1f8e1b0426184b90f9d01ae36a8288809b31f43fa40418026003c01381c30b6e00c4001835d03a201040bd806b0cd60132035c35d03a2070c020817b0b6e04d4026d1bb04fd01061ae8173036a016407440279026003c0c081d30062004c0018027037601040bd80eb13d6245c011868d0e423ff4026925b03ce19ac0d6404d8b62083c12385630682292a020c02302de1a343908ffd021d009e0018031001e05bc0ef8022801f004c013800f00820854114804d0f8226340358ca92096080a035c3f9130a260c4c78c5f192a2ed44198f151a7e2cf43f98b9516d202cc320887f0156086a026cacf17062b2a020c00f004e004c001804127962aa2020c1fb0ed20d74020912b06ba2764282404193a20134566400f804e004c0358041001e27242348aa3154a2a9c31e87c10a92318c4c183fb176a07a2007c04100d6003c0d880270026000c0548495090a0ea41ed85b10a921f044c28983131e301464a8bb51066022c8a88b690166209c43f88a504360fd4058844301a20dca058d60b05d234f2054c7690f7e261462f80a921e205d2054c9d1013e2b32020c0310006170c02087bf13062ed43fb8aaf0e9a1a3439087d10792072a020c00f00d6009c009876900820dcc10087bf130a260c64c8c95176a454410487bf13062d1c5da898b18e601640d88acb151a123c12d8b6906423b2c7f18113249229d2020c00f00d6199404e80270026000c058804108861f044c28983176a2d1c0d2404180061b5c2fb804107f23c1c38592bb289a081c64b95c70c2101ae001835d0b52003c0138013015211a424283db0b6212540d8806b08861f046a28341130a260c31f820511ce3ecc6028bb507ea1a2c8a88b69062502a6001835d0b52003c01380130ed202a45518aa70b6218f44e4869900d629c43e09053130a301462f85df0fc61f7c078c55107f63b42054c00306ba16a40078027002602a41fc80f125e6062a078c35d0daa16a41fc87bf18c618f4078406b8cca01aa054c6650bfe2b342d88d4514ea01ae0f28676801f009c018801300d6003c4e4846915462a943df89851306317c5da8b6901522a9c231854907f61672054c00303be2aba007c13b00d6009c01880130006003c3df8495090a0ea41b089851316260c4c78c0518e62ed44198b69172a02cc43f80a907b61524045821b07ea0c54112844d1e960772054c1df0851003e3b481f70f7e26144c58983131a317c64a88ff176a32a478a9151043e557c1a38a9101522b3456e800f07f22da45ca801b0c82457441484d7146d087e3df8985192a32640ef8ad504130fe43f982ca83bf170c390935f03be1f440e5ce792896072c97441f78ed204cc0fb80a90c7a37dc4e8845883ef170c3b182bd03be2b541fc87bf18c626144c18641192a2ed43f981e996d216720efc68d26be0f2209dc06b004e004c001813b0f7e26144c1898f192a2ed45a3883316d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2434187bf130a260c6588c0518be2ed45d083ed16d20f04068408b81d2002434187bf130a262c4c18cb1180a317c4638b81176a2e841f68b690142022c068cabd296a034455d40e98002002407487bf130a260c6588c1317420f043148abd085e193c6f78a7281db1f045a48d7a81d309cc34187bf130a262c4c1898d1962317c4638b81176a32a45d083ed014203a4045c0e51d2a36641f9808b0fc503a600092af001218a455e8a732b1e03a493d85ef03ae4992074cabd18262d1c55c84dd09aa05545e740cf8e720002053c00104e6143c3178dd10709002605385f7019e03a40048ad315822bc41f483490f822614879823a8013033c07480ed0bee1efc4c2898319622ed45a38ba1001103b64e68ab700d61efcb8c845d130a262c4c196ed17022ed47ed876081d317dc0748ac113ca1f044c28983176a2d1c004c00901cb0d245da8b470ff248bc5f080e481d317dc6de87bf130a262c4c18cb113c623fc5c08bb5168e2e845b480e907821502074c02719621a0c62f83ed1742301422080a70c522aec02780eb01d2374c3f0864714c503ae01384630dd627aa074c001004e1c2c34180e9157212ac97281c514e6015c0198a8b09de0ccc26785190c6100ce11089cb0dda00ca074c27b05f1039689a885281af1c2c17c935f0f35029e05380d7043242341b040d7814e1efc4c28cb11742260c5a38bb50bee035c074800901c903a600087f70e9a1fe432685c32c4217ac24d8a2d0426010487296230e7254640be889681af029c3df898519622e844c18b47176a17dc0748009000203a42208983176a262c6398985196218a45458ac101ae1da42178b6922a2096c83c81b105b229cc1908fe3157103a600089851962170c2fb8539289a17ac24d8a2d0426010487285c52c461ce4a8c950b04720ab434a905481cb26146588ba113062ed45458ac1156e278c5b490790b39035e00085c32c4218a44098ac312b203cc2658140814f029c067c3690d06086424a85f70f7e26144c5898317022ed45a38b6901420d243fc8e85226a239c12f84068163000411f823511a902a60008333085e0e5c2e185ed028626e42d38c290f1a079c8a6951326960a4a053c7bf130a32c45d08983168e2ed42e180a9014e17dc004cb9522a21fdc1a48e8500123ecc0c840a9800209ac31489cd15821da40cc8ab7085e17ac00087bf130a32c419983970d06126c93086a70e160be410e86970526439412882ff12f62f6a053c26b014e1efc4c28983131e32c45da88330b8617ac24d85f7145a02a41f487f92f521fdc222857505de214a054c0010b8617ac95785390426010487285311986094c86f40a78c5201ac0948ab68117065474e408380020e5c43780830f5a47f404c850f2089020e000839710de0ccc3da8f2f29de2fb4298904514060a4a035c629139a2b043b48198804f0d7c00040038c82294c1df40018006000401381d3041e0604106836703ea0d5c3a78341030632e46ba84230fee34ec6b685d904a2008c3f38b9f043a06ec0bd8359003d009e5fe80a7004e000c4f68d110002000c2a6405f815246041514047881622ba00fc0ff1db90006001800103ea060410781d306ae1d3c02381bb00be070c2d7801f26a6193c31e89a7004601341d588e50d1a1c2c38987150802188410d8523101259841a085631f66149200fc0010302000c0fa80470376017c04187e706ae007c01181c303a207d40dd85af1c1a19645ef84dd0e9e083c0e9808b04fe0d0412d82570d9e20a44aa8c5f00d5022e0e881f50376070c2d78e0d0c9a074c084808b00fa07b43c3944681171a34395850f0ef21f4a00fc001004600040c0800303ea011c0dd805f01061f9c3a78357003e25dc13f401f81160424046940900fa07b40bf81af253a49bc00f80cf01274d6c028408d8e56035a041c1c3041e074c1a1809307de269c74a912d07ce1ddc4cd88b106ee0dac344868b01ca0eba02fc003000207d402f80f4806314cc018880b099900c62768533081600c202fc0e90002011c00181f506ae060402f8023037605ec075874f03a6042429985b10c7a1784611891680bf09ac07485f70002011c0dd800303ea0d5c0c0813301060d040e8805f0116008a02fc1d301da1d3c10785b10c7a017c3298655011a26a44d388b11b5a36a44438c5f1f663bdc7c892d305760bc4790408d8e9e44b4413882900d6266c48d8da916c61fba02fc1d30c7a16c4076874f041e1fd41d5804d1352269c1ff87131162221c12582f11e42082a023c00100060d5c04681c30162017c13f8047000205ec0c080f90ce6074207cc00102f6000c1ab81f503021bcc9a989a91b5a1faa023c003000207d413f81c3008e4d4c2db864f134e239408b81d101f2008a08bd353135236a43a7906481f31a3409c84c5238e185438386070d7e148c2cc862702c626ec5e9405f8002070c058800306ae07d43a78d1b03a2017c2858273260619342e2817f212617cc01184c7021201f202fc1c3004613743a7808b26a61e244d48113257636a4a1c80f90d9e08dc02f408d800600040fa808d01eb09fc3a7897703010236074800100060d5c0fa874f0302346c1a0808d0046170c37f80f482131cb43f240f58b8639e495d909306b64a741ef92e9055e512a046c5c30dfe07bc1d18763011a0cb412083230b32) (ReplayFast.packedGroup 6 0x26144c1898f2dda317c5da883325de31d48a88b9516d24b742a9979081030fa44c2898f2dda317c419846325de31d44ec80f480bb006c4e680811575006e00d8015801e0054004869917fa2b144f6810880370174076816b003600241cf813d80021c84346882f0e0253bc3da8509047a345435d86d52ae103b602e80090d1a1c8460b80e58a7213b42fb87f70ff22f843a6875b105e1c0c38088530a1e14dc0d88017282a0aa427b807c80bb003c004869900b9006e0008273255e002437982bf0ed2006c6168aff158603b4540401b801e002434c87c1131a32a4aaf8983176a262c47f80e516d204245678a8d14ea2b2c4f98e9509ba006a072ca8b14e62ae455e8e9516d2012c26e80c993e6140a02ecac313d2042456a400f801e13cc0078219001200040a78361222e0172039c0010b865884512843302a50196276862e805300040f7839902bd003e032800f00e600a205bcbb5016d00a600780090052058400ec079003900a6000802900ca003c004816b028a03941cb8243285a0584064931b2b1a446c905813d29dd03963e089851306301462f8bb5168e039407e95411d2a25043bb96fc82c3003c96640c98002002403e8245285a0194007816b028a1a348e383d51fc21efc4c18bb50ff219340b081532ae2132498d96610192027420b4161800201f41228fe10d1a00fc25c94ef2ada1ed481e8508828b1bcc04f92cc827b14c43174139800214c4434401d8d1a0584287801d238e598200ec09d0a7e40141e5400f8002019401480090d321da40a7801d001e0b5c3e089851306301462f8b4701fa550431e90ff25a6118c22485de81fb03f44ec400f800200243e08983176a05ac3fb874d001e01e420e810706aa03fc2f984bf29de55b435787b4801f00044098139098e12fc00794ef0d6a55b42f48e48827300043a187c71da600043a187c7265e1afa00ec0010012053c032816b02720074b45868d027a1c8403c8077028a345428493c10f6a14c4a77413d80021a343a1813d00423454ab884c90ab61c0420f8ea4827b000434685090f6a53bc298884a803b0004409809f02ca1d0c09e8d15047a1a442638f49285a0cc417382a5003a168435e8016803b204c710801d0ce904f6000827302ca04f43a180d10be63a640b340d18002131c25f86b501a1059e00082730d7e17cc41080950b4e14b48ac4165800209cc0f6841d020e06bc2f98355083104f6000874324e618e4348828e813f0004139868d1e5e1dbc2fd84f1013d04e600087bf1306204c5a38bb50012053c27a835d035216a4aa087f70e9a059c28e870b0e860cac6e981ed16a6136427c411581ee0572032c5f700521efc4c28983176a2d1c09c8165172a05d43fc865306921fdc9178d79027a41a44138065022a082a0bac00102ca04e43df8983168e261462f8c050052002434c8769029e550487f863d08c64b4c2d883f11006159470941738daa0b641e341658f7e260c2fb80e50051058603d868d238e143c9e04145aae2252c264413d93062d1c5da83dd130904e600080290012170c09c96212896091420d810d086600043df898301462634654813d02a6289458c955f148504f600085c3072e47f421c410d8002170cb10944b00f6106c12288130e860cc432d82e729de0bfcab6810d1d32496c5ce914d23821e3a09cc009014610cc15f413580020e5c12189f9020e471c4274029804e110400487bf026a261455e8c0518be00a455d8fd102724bc44a4846282732af43df8983176a00a4a5a8abb1d2a261462f8c052dca262c70d89cd02722b14035813ba25a1a7209cc001157a27340a78a8b158606a40b24029957a260c5da89f313162e0447f8c7300524d4c0c4835d158900a60008abd04e61bcc55c92af09ba046c539964300021da40a78029151504d64e684410f7e26146028c5f026a2aec09c863d08c64b4c2d882d101d6154470941398012590c00087bf131a32a44c18bb513162e0463984410ed2053c0388a8b15720714539804b16d202ae12d80ab21de24d41bc4135800200242e196212896590c000807b083609143a183311586196ca9780d1a9de0254ab640a380020e6450b406b8e9e028a004c00900d6034208bc00104e6084c298850f2c4617bc3938d0f1fe2025207cc3511031022e00092af019e16a459b86952a5e02f4954877d0a0d01ae045806b17fa1f044f28ac115a626144c796ed18be20cc07c958082132ff43df8e29130a263cb768c5f106603e697780f5a5ba03a62a98ed080d7022c00486830f7e26144c58983131e32c462f8b81176a20cc5d083ed16d201ac07a83c101d23a543b090ff2dda2b3207acabd156e52d455d8a4108d501ae04587bf13062ed4341898b170202845b489851962317c1f68ba1131e20cc463800900d60f040748e9510521d8444e83f318c6065460d88c70d06239c9b983ba81d32b3c1f497a91ccd01ae00085d501161efc4c18bb50d06262c5c080a116d226146588c5f07da2e844c78833131a32a44f18009157a2adc0358e950b3a209c3b0827310e20ff4631819f08ae066c9578a73028a34a4138826f0d4e12bc09e408b8012022c068c21906d20db434183490f7e26144c18fcf11cd022e000800901162b0457e8349187a2ff454b8b130666204c0768a7f245650b464585a70c9a3a92045c08b01d2)) (q (ReplayFast.packedGroup 6 0x19044ec8a9115e25c64817859c820302443e0898518be00240808047064d04063e0898519622e844c18c5f0012011c58882f929aa2bcc2e796651afa1a8c1f686470d86092a07cc3fd0ec102460008273255d00fe000813300120d4c135803f012212541b4904907b616c407c83a90bf23854b038c270f7a26144c18cb1176a2d1c5ca93cb0fee2f8417a83b3107903e6000800906a64124048803f073a014c37185a92b82125c5ea852100fa122421481fb085a157c9518f390229024601f800100120d4c8248769003604cc3de89851316260c4c78cb118be2e045da883317420d8c5668af1172a01e67858090807f002401f8077808e10a201fc03f0002002402382f906a6412413587bd130a32c462f91ff064e2bcc58880270c8a3c1c0d086030b9e0a3425285dd0d3e0b340e08b2e808f00041a9825d004a142400280510a1e0f3201fc009007e0be4a6a86e300a616a4290849b2b4900fe00086e3073a014c5ea95c100fa14cc12e81ab01b50096000825d056e4a7434a929f0e4a214200dc001073200241a9840900360e0ca69827d01ee00943df8983176a00fc214402580020e6400483530812006c1c180df29a609f407b967d004a1ef44c28983180a2ed44f58af3007f01e48e38e31031d0096000839900120d4c204801b070609f407b850903de01d4171859908da005a00dc001001259f41cc804700ee0da41ed801b0b6207bc01f8059075251f475f401b80020024b3e801b008e01dc1ed836906c20e6420481ef007e1ef421483a90bf226144c58cb1180a386c47f8025261e403a012c3a907ae0f6c8908495001203e4533819f2c0e00942d685f10e16014429c8041056a1c1207cc70f0b224c4c2b540778002006c02380092cfa1104099803f00ee03b408089d91522128c57840778036011c03b87bd13062c4c54b8b4713162e0440240778002006c0238009007e59f422080770f7a2614658814901f218020a4c17d13d903e622080f90c8e009c6028cb1169a12ac2208009076a05243868f07200605843014149980a32c45a68a9b095632c412d868317ce2fdc02784d7143d01de4ec8af115ea1efc6a8870d130a262c4c18cb118be231c70d8bb5168e1f840138174808f0004004967d0092010c03b83a900360e6420487bd130a262c6588c05170210a402385cb01be0e2410e85cc808f000402183a906d2053430580471c1e1442075cc0518be03aa03bc0010036010c004967d00921104099807701da040631e85b100120ed43de8d511c2626144f28ae3094e301462f80eb0e2a4b4a03bc0010036010c004967d009209ac3de89851962301462f8077064e54d4323810080ef0004021801b001259f43de8983176a262c47f804904d604cc0a68601008e175c2d78c891d2a13745b48ca30b15011e000839908120d4c29c853300ee011c157823f065a288421b83df23fa0a6c0a48ed681f3318c6e982d100120ed438b84ab02f1006e0008009073210240e581cd003601643e281ef102631445308471086e043c1b6815701f10736000800903961da4b3e8399081204cc00d80590f8626144c18c05176a07bc4098c5114c211c421b810f01fa03e422c91f715d9072e0008009073210241f5412b800213b42048353025507263198000836b00047838a491af906ae29f85290795034e2e1944a812f0004121839103de025c03d872b0d7e156c25e83f70cee06ac92d82b30259025e000942d012e1ecc98d40978002090ca16931b223647f4a7791c700fa11542708be3012e10fa032c001048614e4276801d285a56348fe8efd01a601920abc9851306301460995b702ad06be9808adc81f3000419581af01f25c9475241af8a7e13e201acc8b006a193c57641ad800250b42f68a652a120c248e040a98002069419988130b86588405880a905265424b088cc50042079c81a8cc2834b00040f783eb206a50b2069c4ed0a6202bc069419b800253bc29887b106663cf42b08701136612d4180872508621e1414c41918daa3b620c5c59f0eba1e620abc001085e07bc1ed815701be172a00fc001020a0d5400f41898b5e12320c1c0010f8e17aa0c0c00104e620842f94179804e1efc4c28c0518c61bac2f34101804e0be45888af315ca2d340bc40f98002204c1cc8c5103de0cac19886b708e2005c0e7854b02ae3a9408089a2802300042e197351cf200442f540038c86190410d80f9000505f65fc91fe82f312ac3014139800253bc2988139083a212a066c001105e53bc380850f0e0605e403e8507055a03341c34179905e05e4af0859a82eb44b414f416780020e5c0b285c5079e042c0bc850f07c105960008509046a482a0b0c22714c5057e3df8c612a69051663d8000821316c42b285de81eb000426281050be903b64f6845915e902067c880ea80330d24742838f0232006202ed47f0001006e01f8000802b116453c400f885e0002004c00f09e600040078009066e30b4214400f802a003c00d800901da017407a87690d3202043df405d8012003c076805d01eb03d400040ed803600240a2815f01da000434c8c2d0f7e04244c589c518e62f420afcac30002273400d80090d1a1c846168cd90f7e2a2c55c8983187a117445c8bb50f461e941a5834d07161d6c5ca8950828b0004007800901eb2adc1a48c3d151a30b456a40ed8f82) (q (ReplayFast.packedGroup 6 0xff45c08bb5051e3a543b08b1281eb03d409d80fd97fa01d401a801b0f82261460280fd131e20cc4c18bb518be2b5c57a8a9b160254045208e9516d24bac34e40f58276040403a8035001203d40a9968b024a08f486a413b82021c2c03a800902fa017412b81230506091414682050d7e037c24d84bd2ae21ef407b898525463014a7f4101820200d403a93cb0bad040603a801b006a02442eb856707a61ef42d790df130a260c62f8bb51282290474a80ed0e2a04ea076cb130e32366203ac009006a067407681010036374c3df89851306317c5da87e107c601d431e8eee80eb05f429c84ed00ea0ce42e282850cf215640bf824500fa05440a6819e83d73c2414740ed8266002400d8035033a1c2c03a810117fa03b203ac28509da14e40be83390b8a01d433c867502fe15542bb81e5048a01f400b8151029a0a9c10f82e6833b07ac14f801b006a06741658dd30f7e18f42ff82c9130a262c4ec8af515e238fc18d8cb118be386c6398b811cca1a8ca95875104f213ec8bf42cb833a07ac14f826b1ba60b2631e86410c862bc42458e3f130a260c6be8cb118be2d1c1f687470441067614f81eb006a227c31e85b1026603b438687130e2a27943e08c63130a23940ce41eb806a006c14284ed0a7200240be833900ea19e433a81eb0aaa15dc0f2807d002e0a9c1ec949b0f82260c5da967f089605260a48358858b05f438584b10a660abc0bc81d513110b0e0be82730f6906760998d41033a01b4125890b10ba03be26d80ee857f4a8c07b41d58d2a2032013c02703a90aee01384268057009c01542b9804e180a000cd1500010ace31a8000855b240400042a9908a0002152c86f00010a8e439800085431974000429fae6a000207dc0fb000104b60968000853717ec0004295a60a0002042c08500010a4e616800085231f2c000428f9dea0002146c39100010a263dd80008287050c000428393ee000213ecd0f000109d6175800084e31ff4000426f964a0002132ce2f0001096623a800084af25a4000425599de0002127c5db0001091e1d8800080c301840004245a9a6000201dc03b0001053e0a780008487412400042419766000211fc40f000108f61ea8000847725bc00042399d32000211bc9f9000108d65128000812b025400040f781ee0002118d4ef000108beb108000845b1cfc0004229a902000204cc0990001089e38d80008087010c00040cb81960002112cf390001088e43080008443009c228421f968a000210ccb7f0001085e1cd8000842b584c0004213ab820002105c02714c508262898000840f16940004205a63e0002101d4cf00010806ac6800083ff4abc00041fda01200020fdc2fd000107dea16800083e72efc00041f19c2e00020f4c027147d079694f800083bf4a8400041dd9e9e00020e7cf2f0001073673980008397323c00041c192860002083c107000104160828000837b0e0400041b3804e08c20d5c0270459067e1c3800082fb0d4c00040ef804e03ba0bcc411000105de209800082eb1024000416186fe00020abc37d000105361228000829308e4000412384860002047c2350001019e1cb800080bb0e74000403f8732000201ac08f00ce00fc10a800100ce023c0048353006a01741b081330bee1efc4c18bb5172a2da48a8876510ce117461e834d0245019e000808f007e00241a9803500ba1a643b48067020205acb45812580020d4c34683052c260492033c7bf13062d1c5da898b1702019c4ec8a9115ba2e545b4825b27e62dac3d1834d08c10406000810528e2170c3b184c72d29023e000803f00120d4c01a805d011e05acb4580b9800200942848e2e811f00040048353006a01742fb87bf13062ed43fb874d011e2a643fc87f717c21d6c42981bd08b9023e34683c90a650176000839d04860e4402e407780021b544fb83530d1a0f5418280692a1e0644b09935f00fa05dc047406980021c843468ffd07aa53c2033c0270f7e26144728c5f180a326400d813300120ed42d8863d10064b4c23182d100ce290476881b30aa2151c2f280c301723c72033c027130a317c969846305a216c431e8c051006260c5da88e5193200241da814d29ea2da48a880690caa20a44678402807f000400480350b5227dc00d86d506a61efc4c1898f176a20cc01f8001003600d44fb80090f7e260c5da85a90daa0d4c3fb87f90e9a193430787430f32019c19a82fb0cde2b5201fc7f90fee19343a6860f0e861e641868067088a0f8c8c14035804e04cc01a87bf130a260c6028bb5168e04041ed803f0bf22f843fb8077172a16c42e593cb2c0e0bd41618858807f00d408083db06d200fc1b087bf13062ed44c2813317c21fe40a48b950c9e2da4341845d0eca013c0ff41498f7e260c5da87f90c9a1fdc3a685a90c1e052203bc07700110526000836100120d4c214845d004a256412e882f0226142494541018002041401a87bf13062ed404891f71cf20db201ac03f020205243b4801b02661efc08a8035130a262c4c18c991ba617dc6588b81176a2d1c5d08157152e096c5ca8b6922a20e341c98765069a07fa0abc01b18c60b444728c050e2e053407ccb9501f1053601382d100120ed45668a630b622da48a894f5033a064c32a85e50c4a09d441441498002040408287bf13062ed414a4035826600d208ac63d0bfe) (ReplayFast.packedGroup 6 0x554418d82db00bd01164c7883313062ed44c58b81130a317c03c402b84e605f40ba816b05860ab498881d4804b00240be84ed002e14cc29c8179055e07544c483d1067201bc2254017801202141e84015804a005403a801b0f7a00b44c18a7918b22bb200ac025003e00543df89851316260c6588b81176a2e8400b81151ba6318c168802d159a03e45784017808a002200ac7bd130a20ac0048175003e0094095853d102600ac042801b02fa26144c1898d18be2ed465487df0fc61c2c168801505b216a49af801701ae19f40d188bd08ce032a00ac01f004a1da400d8141005a00540798af115222b740d89151009648c46cc402b801204ac220801b0c7a190432189d914f22bc454888130f7e132c4c28add196200aa012c0090036007c02a80250f7e26144c18cb118be2ed46098ba100fe012407a828700c6190405880890e4a088a058cb690b3a3c2c57e930115c502262d480cf0fa24d7c0e386d2809305f4139812f04ba0794024822880ff0094004801f02fa170c1178959060a39e42f580350d2a0d6415b8ffd02c24e8a031c01f00360a1c004817d1ba6318c38583e3054a4a649d18049a62207ea01bc24d0091009600f8037001202140be816b1e52018c00b935f004a204c073814101e6068c886872701f5018e0ba823f086e124a012c00902fa3ca40ba801b04e60974012822b04fa0cea015d079005501260b7827b00c500de2e185f7001217aca26810712b200d47a182b7047e4d7a01ac289019e01f41578424805b16c431e8009076a1ef401a8c631c2626141fe83fb005a301462f88e513d61f7c2a8806d0e96242c43d80c308fa022200fc01f04d6012401b82f929aa01fc3b48af3162218243df815f1ba635f41fe83fb130a260c32282211962317c0fc85cf10f901fe01b94d505f2012400f826b0f7e374c4c28cb1180a317c5d087e1162202c40d085cf00fe0fb46be813b165d00de024801f0036038c3de89851306263c6588c0518be2ed45a38c1310662e8401b828b0bae159c2d796e501d6191408e83a7222218240768f0707f6092c1c784df007103b600d828b0fba3a541ba80ec81d7159c3de898518be3014b7285af19622e844c18bb50fbe318c1688e951912062489680ec81c7007c00d8009076a00dc14585670f7e26144c18cb1180a317c4728bb5174203ac31e85b113d600d423187df21b2414c07183fb0aa201b43a5826d121621ec5f087d881d7012401b800902fa13b40758f0707c60f4415a853903aa04b422540eb858a002201bc049003e09ac3b480750f7e26146588c0518be2e84058863d0b62118c3ef82d106c600d44f590d91482038c2a88ed1006e0d2c8e540b1959a06645784049803e0024220804901d6535417c8009076a1ef478389851962317c5d083270c8e191405840eb8012021400d801f0092019c220803502ca014201ac7bd130a317c31e80350fbd02c610583ed1621024e0e08333058207b44ac80d8810b10d415a824e806b16c431e8009076a1ef46318e13130a0b44016855101d5007e01a808504d6007ca6a85d50f7e374c4c289831962317c5d087e103422c44b3283ed0d4a08840fc887d21660b9200fc035010a006c00f828b0bae1efc783898307c6304c4cf800902fa09cc0b58f292136061c049401f81fa00d4135876900ea03d43df8985130632c45da8ba1003d00d62e18085028600d4a6c8009010a374c3df898518be1f8405881a119622e842e185d504d604143208100820b317c3f083e3001217dc135817d07a204149ad82b50d024bec384812d0afa112a01ac5c3010a00d40a1d4d5162202b63df8985015a17aa082cc5f0fc2068465886a507da5994110874b0b8207e4473403581fa02141358009006a1efc4c289831ba632c462f8bb50c82190c3f0810515a645445ca8b691cf504166e986430c82170c080d0cf057103f600480b182fa02c2042cbfd010a2c4c4f6826b001205f40cc8ad70163019c12081dd016103d63de898318260402042c0f504d61efc4c2898319622ed46098ba101fa0214080801f8332007a080c01b14ea267c567408585f200241038259048209d40b5808481fb1efc4c28cb117420be407a870b01fa002417c87bf040e09ac08085c3131e20cc0cc96ed25ba3b4411796c28203002417c85c30f7e260c5da898b17022614385817d15a6454438c8683172a36640c6864300fa318c1f18e79016206f4004817d02ae0ab43d48989056e025425d852f031e362424c40fd8b860024103801b02fa05d4033833304b2026413a82a505463ff425d852f093209a421584e70b32015c0a18f2b053103d617c870b04d6002403a8b1301ea27b40cc8ad681eb09cc0be817500ce096404c822704ea0a9415188112532061425d8f3a80eb011c004403584e605f4097825d03ca4d6c1e8401b806a006c279401fa3ee2bf200dc01b00ea03f200dc009020a006c00f85f5098e079200dc10500ea03d400d8035001205f43df85f5130a262c24d8c5f18e61f841f18295043a1304589952523ae2a5a03ac17f001205f41218075006a04042eb856707a605420bfc00902fa03d40f54151803600d43de898518be3e4407a8f07180a48cc4c18bb521be250474a912d080904ee0fc8220820300240be80f500ea006c01a8ad713da2c043de8f07130a262c4c183e307f6)))) (q (q (ReplayFast.packedGroup 6 0x162a01cc067034a13b429c85c50082059c8af950b03ee08243064005800e0014013c047004500160038023000e04a40b582b10386003c0bd827302961a0c0e780cf03a2015c315827f00ce00143d8819b02721c940d6401f800e008a002c00700ce09cc3f3814b0132143c39280050106029c0b183e3128e2f7474e401b800e083a00ac00703a500360b582648017079403e8287007500263478190800f0034272801b001a110c00383db0f86263c419898d1952260c5a38bb5130a301424a800b001205f400a848516d201bc3fb8be1104e20a4214874d0d1a3424149809b0fa20d8412d93f3187a1174497861d0f460d3401c811307160db423d847928b240b200ac01b001a110c3e189831826262c639800b001205d40e683610852096c68480850262267c409836d02060ea47f1830d0d52036409b935e800f00342798015001a002c00d8009008a0a1c2148009008a0d8412d801b0d1a34241828cd9042a001c10e81c9046d0056006800b085200240e68d09003e0c140c1805f042a034411e400d8f7e260c5da800d002a59fa00bc68d02fa00c42998179055e4bec9d34015801a1efc4c18c130016006c004817d002a05ac621801317fa0382009c17d0a12085415b830504c6004c0e681e52745005600687bf130a002c34c8015002e009c5fe8c5f180a27b456b8af5148218f423192d301e24362013c7bf13062ed4005868d00121fdc02f874d274d005e00a800d0f7e261462f8c0500120ed422080171df218f42d8846325a6200c1688081004d005e0058009039a003403940158bee00343df898f106626346548983176a002c00b8bfd00362a0c56b8b6900de399a009c68d0e562142006c063002600343df8983168e2ed457f8b6f023a1fdc5ff81548027004c00d8063002a1efc4c28c5f180a002c004817d02d6012405c4063802600543df800b00c601aa037c01b001205f40ec80a500de111a035c5f70ed21efc4c78833131a32a44c18bb5001601ac56a801b001a00240be8b691cce5ea4052806f87c6037c150406b8f7e261462f8c0500161a6431e85b108c64b4c40182d1004e29040844063930a317c602801b001205f4023804988c60f8c67b82a08027004c57980090016011402480130ed2006c1ae8a810f7e260c5da8b691532260c5da898b11fe2b9457f804b09ba046c064404980260054005801b00122bcc02282870092017e2e1822f01a5012603d814d03bd011609186d7056614043a1810703f9004e005800905260114009800915da4f2c023404580160a4c3df8983168e2ed40228a912a561fe41c6845d0c9a24bc3d18113194e0e2a022c00b0e420a4c004802d860a08542e1822f0bde07240a680d2802b1efc0058009039a00b4006801513062d1c54c87ff15fd005600487690882005400581cd005a0034013807115ca1efc4c68ca913062ed44c58b8118e62da454c804b015500b600a800908821da40058131004f006c3df898d1952557c4c28c5f180a00241da863d0b62118c22c8dd321b2414c2a881e8802b002c00487bf002a2bcc013802d06ba260c60981e0805b09cc0b582c3052208e42f94027801600540868af2802b1efc00580091306304c00a8027005a2bb40988147035d00b60058009039a2a4422087690f7e260c5da898b18e604ac8a8810315ba012ca958b69172a0b1a013c00b021a007e00481cd0025005600481cd003629e4086801382d60492006c01b1501002e00a8429002a139400a801307b6006c221801f090a1f044c28c0506d2002402384910b62260c5da8b950ed2263c419898d1952262c5c088e5196212543418b69014202cc3c08827165e257c47b890b2796009c1b0800d0016207c25282810e3a4982005c5b1001602ec06080c50a4a172c09f86270b524822013c009008e1da413584850f8226146028491131e20cc24a834b036e0a0431f8026803f0054016801f085100b600a84e4803f002400a801b0886011c3e189851316260c47f8bb51826267c00f836c8057204c042817500ce024a00fc0150026002440983db008e16c41b4868311ce0d2c00d8443180a12440278cb1092a45441308b951052044440d863f094a132c15d89cb0751004e00a84f3002a10a400a87bf13062ed403a80130012170c2f5822f0fee25643a687d100690056004801529aa0be400f801b02fa00ac5888287036900ae00a844116221f0c4c28cb11742317ca6a82f900120ed46e98f0707da59940d0820a804b094c1dc4015802a0094015802d0acd00ae01280150f7e260c05b8015003e00ac00485c3045e0c1400880cf02922cda015c0250036005414587bf1306304c015899f0bad00ae00a80250882007c00d87bf130a32c45d085c30bee260c5da898b170231cc70d88e518be0a2c5ca915116d2205c3c0888911ee00ac54b8b132aa2096c03590e9090606cc5e6402b8f0223dc41486831b7a02b41f68a9b064202fc12d864317ee3f8c63184e3032616f42408624804b005401285d70056159c022860900360a2c00f87bd130a32c45d087bd130a301462f96e513062ed45b480491e160622022c7bd001202140ba8983176a0144284929d0af61fdc3a68b988057005400f801b051600942eb87bd13062ed4004802b0c123a544c28cb117420114024c7bd13062ed44f9898f1066262c70d8a971626) (ReplayFast.packedGroup 6 0xb5424489591e861fe495a818b01ee26bc0eb830d040620cc5054025800e00640078003000a008c003814b005609fc51c8007029608343a6802503fe03fc5ab831d10e900ae00381c302fa0834121817b004a498c4d48dad1b52383c0e880cf011e0d64128861c804b001c00a80351e16070c2db87590eb600943ef87e307fa00aa012c0150036190c3208233004900d600381c30c9e41aa012c00702f6070c2db80248057001c00a801b02f6070c05f8025978e20a200cc007002a006c002820d02961a0c00c817b001e00ac13f9719205e00940dd85b10c7a164c019825b006a08cc10d8829016604647ba4033a2a21d644d489a71b5223942b686c8804b001c0a58005005609fc00c800302fa170c1178a390e9a008c7a18025048e025434983c88057001c0078019000600140158023040e0092015c007002a006c0bd820d02961a0c0dd85b10c7a00cc32a8653006a00ac3ad8cff0fee1c6438b89a9167e092a015c015003618f401a85b1104e20a405f802b25a500d669980148067005431e85b10ff24e0c4d489a70e32246c4438c5f009e0d2c520845321b100962e1822f0bd6256403e8557254600d200cc007002a000c002820d0296006413f9719205e0a7c0dd800f04b628e43a680230eb2005400d863d0b621a0c2c980250caa209c4148233148200ae59f899a804b005431e87f9270626a44d3870b1b5215cc3e886cd0f521ebc124400f801e000a00cc007000605f4002820d04d6090c00780190caa194c0158025004500ae00380150376052c34181d1074a09844138829111a00ac8cf92d28057006c00a8719017e29041fe899b0ad239841a581ab1749009602e817d048616a4371849700a6084c290822509ce256421682bf02b9006600d8015000e06ec09987690ff61fe2007c007004d000e003801500360014106814b0d061f9c001827f2e3240bc007817b004a070c00c864f23ee4dacb2889a9135e1c5c3218da9037e08cc47e88288033001c0128003001e015413f8005041a1f9c00f814b003206ec139802b0ede16a4954822f12b202f43c8808a804b001c00a800304fe0014106800f02f6052c81787e707d217dc87580dd117636b462f88c711b226a463a8e9d25b2186c733400f800e000c3f38005029604cc0074019802a006c00381c30b5e1a0c2c9820d205e1f9c00c83ad2ca231d43ac8659133626744ca878106ee4b14485835110ca0ebc29384a5090d0066003801500361a0c2c981c3205e5c643238233004a196432b8828801f0054003820d04fe40bc1f490eb147222ec6d68759118e23644968e9c8007001c3f3814b0d06000c0dd800f02f60064b9f81c28033001c002800f0296000c00c8253000e00542768539041a1f9c00f83e906721714057816322be442c74e86130e16231c3d489a701c9009600a80070036070c34187f926d659444d487190e2e191c48c8377043642b41a8834f0ddd006600a8007037608343f383e90d0615a431e85b108c60d441a783ad2ca2266c3ac875b0caa246c28683ae801f001c00a801b000606ec002820d0fce0fa40a58683001e070c2d782b105ee056c1bb89950cb2195c46489a925de29041de87f7017e0bcc414400f800e005400181bb000a08343f3801f07d2052c34182b10ad213b429c800f000e005429c84ed0fce08343b783390b8a02bc2988163010e1844176910b0f52049c047870b26be0332007c5a90dc6014c290842d079d000e00380250006070c2db864f02b5000e003801b002a0094002820d0fce007c007817b07d2052c34185c3045e2564158800303a2098400c8b4f0caa194c41480bf0c86076c4da4019800e006c0a587e70d061fe40ad8e4b135216fc2de8dad0031000e003801b002a0ac410687e707d216a43718b37057a0cbc3cc874d075a1fdc6d889a704be231c7d98002804b001c002820d0fce007c0078273004a00ac067816b039d00ae0038025038617540a581d10056193408b874d144e1fda015c01500360fa43fc936b00b65942007c23b03fd0016002800f0056001c00a81c30c9e06ec31e814b1b42074401e817b04223652015c007000a003c01c802b006e008c003801500360e940e881bb0b6218f40a5827f0d061da40cb817b0076010cb2f90d90e2e0d34019891c806f001c13d8022801f001c0028039005609fc007817b006e070c2db91bb03a2008c40980e6806f001c01b80228057001c01580228077001c01d81ba8073001c020827f000a00e40dd85b10fce052c341892a806723fc0194041800a00e400a8007037616c431e881302960ac4020864d2502010e00381bb2dbe0742020c007002a006c2d8814b0d060ac444389330c7a1f9c4118fd50e9a1d643ad816902da2d6c41481d1017e45ca01dc90503a100e600380050072070c32785b7001e052c34180c68073001c007817b1026052c34185c3056208bc01c827f04b62dac45f8c73170236dc011874d12b209ec0e881411fc60c343cb403980ce02a2002c007004e001c00281bb02961a0c3f3803904fe096c01d81c30b5e518201dc0070046001c0a58813038a05ec13d81d1074a37f201cc0070046001c15880050376052c34187690072070c1bb85af13520bdc47388f9124a00ec0bd86c7023a4d7c7b28b5b09ba074201dc0070b5e09ac099804303a2137445a8b691d2a)) (q (ReplayFast.packedGroup 6 0x8343a78cff26f218f43f38013002e05ac8a44009800e008c00a8001000e002c002800f061e00240a98235020e05dc1384009800200540038005001e0c3c00581250f561314004400f80060004003800b04ae05ec68d81d1000a1d3c3fb89a917ca00440e1400b8002001c1ab400984aa08bc59b4005800e008c0008003000e001400481d10e9e0d5c005827f04b6003c68981c2801f00040018007002a0d5c00481d1000a002c0a9823d0d1a1d3c02f81bb0b6218f495b87f68017000c00080150036001c3a781cd00ce04d43f381bb194618f44d48b291a76246c6d481c307e23bdc04b869a800b001c0118001000e00241ab800b04fe054c12d8005038605ac04f81bb045a003c284808500a100160038001001609fc1ab80310006096c3a780048017000400a80030036001c00481d10e9e0d5c0e681350fce06ec1588ca31352269c48c8da918be3bdc7c88c1921fe43e4424824b11ce1a2440f800b0386047c755400b802a006c001800700020d5c0e68009026a06ec15887e71946269c3a789a91b523bdc62f8c191092007410090f91f2243fc12588e70d12207c03384ed00ca14e40f8810b074202d2004c0070046000400380150006002c3a7835708821a3400c81bb0c7a009413f80270386193c931804d1d4213444d387150e261a2c4728008804f000c0008007002a0d5c0058019037618f43a78cff002a000c00380010bee0d5c346802504fe002c00c81bb0c7a16c427a874f004e021492d8e4d000e09fc12d8dad1b5236dc36784d32dd21b12013c0070006005400d87130e2a096c3a787e70562328c69d8db51352269c1f986891b52239411986cf11e64b3a012c00700ce085a00cc4c50306471c08385f48017001c0118001000e0d5c00581c30de606ec04681f700c209fc0b5825b001e004c132400f800e000c00a801b0e9e1f9c1588ca31352269c6d689191b52317c1ca8c190242314a005c0070046000c0038017011a0ac40fb8ca300c226a4947827e8013000c00d874f0b623f540c9820b14a60edc3448bc4800b001c1588db08007000400381f48003001c00180050002003c0dd80190012070c011800700162ca40e8400b800e005400d82930d1a193c106863d0b621a643b486d50b52543c11e806900fa1d340c6882524c601341fd89a71da223942a386208013001c0118015000e006c00c8005001e06ec31e85b10002000c346872105263ff413f8267042a096c00481d100161c043a6935f1b621fdc0d887a3069a26a46d486ca8017001c00a827f03a2096c34681bb015e55c435f821d001605ec143804b04ee224c4488219168e3812005d45924b6184409380d505d9002600180010e420a4c34680190daa16a4a878009047a01dc0054019800e008c000817502fa000c409801926be079c3c189970cf9006640980850e421a3415486a90b32116c2d0867e801f001c011800700060014346872119b2074400c800100060114390802c8003001c00a800500061f9c00781bb0c7a0004106801f18ea0a4c4cd965304fd00060038023002a001c00280250386193c001800f037618f42d8868d0e42009c0e886e109ba249450288e50936188412a80010a464f02013c0070006001400780250e421a340e1864f037616c436a950f001208f4158823103e638240bd4025800e008c0038003029e09fc002800f03761f9c0b982b103a20164003801b002a096c2d8802502f62daca3088bb0d16301462f88c720f600ba012c015102600fc0f780290226049c9c4810f11760cac62f93f108ed003e00387e7001e1fdc4d48dad003e001c001829302b1003e00380050006008c346872119b2074400780198af2070a007c0070046003c00182930e421a343a685c300be08bc0a6865b0462141c0fd400f800e000c002800f038616dc003868d0e4233640e8829304fe028c8dd817a801f04340014005800e009c00380030fce007c149827f000a1d347cc4005800a006400f4005800e1f9c007820d000a070c00180250fee26a44d38da918be231c0118007002a006c1f486990ed21a343908cd903a231143d18c7525de41ec1df819501d1009600a8007003609cc3f3800f041a0fa400281c300061d34011868d0e420a4c381870119b209fc14e850f03a2060426e849b012205ec84c88fb11f2231c2fe82970775003e0038023000e003c3a68003029e09fc00281c3035238ec0e8400f801e0066001800502d604f2007c0030e421a34002827302d6073c14d84bf0a6209549e04005800e009c0038023002a001c094820d0fce0fa4001868d0e420a4c13f82b121d6096c1558db08007001c00a801b02961a0c002820d0032070c00785b70c9e00940dd863d000609fcb8c902f0b2600cc01589a9134e246462f88e525a629047ea8621017e01b4414890b0372149426f86048057001c8fb81c28007005400d8007000a0834012814b0032070c007864f037618f400f8da103a216a400183b50d061b8c015882524c601341f183fb07fa26a44d3870b0e2e1d2c1bb88e5287621ec7ea8163018a072c0b881b1087900ae00380150032070c007864f004a06ec31e85b700060ed43a687590eb600ac0bd8bc70eca21ec0d381e28057005400380190386003c327814b004a06ec31e8da103a21b8c002820d003e000c0be805d01b6125c0298213013a) (q (ReplayFast.packedGroup 3 0x8431e87e7002e142400640018032001c001801b002a002c38580230d1a048c35f849b0e261c5400881d1001206ec002820d0e9e1fdc4d489a7123636a462f88e51dee290410d824b1012212442e80010c7a00bc07785e48003000400380030036005400481bb0e9e004400287f7135236a477b87150e2608344d38c5f1482086c42489af1066246c005870b00461a3409186bf2ae2126c38096612a8e158c2c4801302f63a241ba401380220024ab8800b02460f3c1e587b30026542c1024011800e008c0088019800e000c4b0827e8023002c34686dd028a09bc38584b9001f000c00a800700161a3400481bb000a) (ReplayFast.packedGroup 0 0x1f000600540038001001206ec0058005041a003c3a78cff26f2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466228 : (runProg 6 (evenMask 217) (s2466228,get4 s2466228 0) p2466228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h31 h44 h51 h52 h53 h58 h59 h61 h63 h64 h91 h108 h110 h112 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466228 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3301,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z808 1),Z3944,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1500,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u7 Z286 7),Z3470,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z988,(R Z4027 u53 53),Z988,Z988⟩,(R u1 Z1653 1),Z2488⟩,⟨⟨Z459,Z3658,Z459,Z459⟩,⟨(R u71 Z1150 71),Z4128,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1822 u52 52),(R Z2747 u125 125)⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,(R Z1317 u122 122),(R u71 Z1999 71),Z2892⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3323,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z849,Z3962,Z849,Z849⟩,Z1522,(R Z2297 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3522,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4049,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1698,Z2560⟩,⟨⟨(R u27 Z493 27),Z3715,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1187,Z4163,Z1187,Z1187⟩,(R Z1851 u108 108),Z2780⟩,⟨⟨(R u6 Z653 6),Z3879,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1417,(R u112 Z2045 112),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3375,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,Z3984,Z884,Z884⟩,Z1587,Z2337⟩,⟨⟨(R u1 Z382 1),Z3578,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1063 6),Z4083,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1730,(R Z2593 u122 122)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3756,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u57 (R u27 Z1220 27) 57),Z1905,Z2800⟩,⟨⟨(R u71 Z714 71),Z3903,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1452 u31 31) u61 61),Z2086,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3422,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u51 (R u27 Z916 27) 51),(R Z4006 u53 53),(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1627,(R u112 Z2412 112)⟩,⟨⟨Z424,Z3621,Z424,Z424⟩,⟨(R u70 Z1100 70),Z4104,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u51 Z1763 51),Z2691⟩,⟨⟨(R Z579 u108 108),Z3811,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1274,(R Z1952 u110 110),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨(R u112 Z769 112),Z3921,(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1480 u125 125),(R (R Z2140 u44 44) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3305,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3948,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1508,(R Z2217 u108 108)⟩,⟨⟨(R u7 Z296 7),Z3488,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z993,Z4032,Z993,Z993⟩,(R u65 Z1670 65),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z468,Z3665,Z468,Z468⟩,⟨(R u71 Z1156 71),(R Z4135 u53 53),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1826,(R Z2752 u125 125)⟩,⟨⟨(R Z627 u69 69),Z3861,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1321 u122 122),(R u71 Z2004 71),Z2898⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3328,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z860,(R Z3970 u53 53),Z860,Z860⟩,Z1528,Z2313⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3547,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1034,Z4053,Z1034,Z1034⟩,Z1705,(R Z2566 u58 58)⟩,⟨⟨Z513,Z3721,Z513,Z513⟩,Z1196,Z1880,Z2784⟩,⟨⟨(R u70 Z670 70),Z3883,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1421,(R u112 Z2054 112),(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z141,Z3382,Z141,Z141⟩,⟨Z894,Z3990,Z894,Z894⟩,(R (R Z1611 u31 31) u64 64),(R Z2351 u48 48)⟩,⟨⟨Z391,Z3593,Z391,Z391⟩,⟨(R u6 Z1071 6),Z4088,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1741,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z555,Z3776,Z555,Z555⟩,(R u57 (R u27 Z1229 27) 57),(R u6 Z1918 6),Z2804⟩,⟨⟨(R u71 Z723 71),Z3907,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,(R u121 Z2100 121),Z3085⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3432,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z950 u91 91) u115 115),Z4010,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1631,Z2421⟩,⟨⟨Z434,Z3632,Z434,Z434⟩,⟨Z1110,Z4110,Z1110,Z1110⟩,Z1777,(R Z2695 u115 115)⟩,⟨⟨Z590,Z3823,Z590,Z590⟩,(R (R Z1291 u28 28) u58 58),(R u7 Z1967 7),Z2859⟩,⟨⟨Z777,(R Z3929 u53 53),Z777,Z777⟩,Z1485,Z2152,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u112 Z3309 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),Z3954,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,(R Z2221 u108 108)⟩,⟨⟨(R u71 Z302 71),Z3508,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,Z4037,Z998,Z998⟩,(R u65 Z1679 65),(R u121 Z2523 121)⟩,⟨⟨Z473,Z3691,Z473,Z473⟩,⟨Z1170,(R Z4148 u53 53),Z1170,Z1170⟩,Z1837,Z2766⟩,⟨⟨(R u6 Z638 6),Z3866,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2023,Z2903⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3337,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z870,Z3974,Z870,Z870⟩,Z1532,(R (R Z2323 u110 110) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3566,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,Z4059,Z1041,Z1041⟩,Z1716,Z2579⟩,⟨⟨(R Z526 u91 91),Z3735,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1204,Z1886,Z2788⟩,⟨⟨Z686,Z3895,Z686,Z686⟩,(R Z1425 u91 91),(R u57 Z2070 57),(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z164,Z3388,Z164,Z164⟩,⟨Z898,Z3994,Z898,Z898⟩,Z1616,Z2395⟩,⟨⟨(R u65 Z403 65),Z3602,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1077 6),Z4093,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1745,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z565,Z3783,Z565,Z565⟩,(R u57 Z1235 57),(R u6 Z1924 6),(R u51 Z2812 51)⟩,⟨⟨(R u71 Z730 71),Z3913,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1465,(R u121 Z2107 121),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3437,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z963,Z4016,Z963,Z963⟩,Z1636,(R u112 Z2471 112)⟩,⟨⟨Z443,Z3642,Z443,Z443⟩,⟨(R u7 Z1122 7),Z4116,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1797 u115 115),Z2727⟩,⟨⟨(R Z601 u5 5),Z3829,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1295 u28 28) u58 58),(R u7 Z1976 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z786,Z3933,Z786,Z786⟩,Z1490,(R (R Z2167 u108 108) u122 122),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z837 65),Z3958,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1517,Z2280⟩,⟨⟨(R u71 Z310 71),Z3515,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,(R Z4043 u53 53),Z1002,Z1002⟩,Z1687,Z2541⟩,⟨⟨(R u27 Z480 27),Z3708,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1178,(R Z4158 u53 53),Z1178,Z1178⟩,(R Z1847 u108 108),Z2771⟩,⟨⟨(R u6 Z647 6),Z3875,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1413,(R u112 Z2039 112),Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3352,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,Z3980,Z876,Z876⟩,(R (R Z1582 u91 91) u127 127),(R Z2328 u125 125)⟩,⟨⟨(R u1 Z373 1),Z3572,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z4078,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1722,(R Z2588 u122 122)⟩,⟨⟨Z532,Z3746,Z532,Z532⟩,Z1213,Z1895,Z2793⟩,⟨⟨(R u7 Z697 7),Z3899,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1436,(R u57 Z2078 57),(R (R (R Z3050 u91 91) u115 115) u127 127)⟩⟩,⟨⟨⟨Z190,Z3412,Z190,Z190⟩,⟨(R u51 Z905 51),Z3998,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1620,(R u63 Z2401 63)⟩,⟨⟨(R u65 Z411 65),Z3616,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1093 70),Z4099,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1751,Z2687⟩,⟨⟨(R Z575 u108 108),Z3789,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u121 Z1260 121),(R u70 Z1941 70),(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨Z745,Z3917,Z745,Z745⟩,(R Z1476 u125 125),Z2124,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3445,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z976 u28 28) u52 52),Z4021,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1640,(R u112 (R (R Z2484 u108 108) u110 110) 112)⟩,⟨⟨Z451,Z3652,Z451,Z451⟩,⟨(R u71 Z1142 71),Z4121,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1803,Z2738⟩,⟨⟨Z610,Z3837,Z610,Z610⟩,Z1306,(R u71 Z1991 71),Z2887⟩,⟨⟨(R u1 Z800 1),Z3940,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1494,Z2183,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u112 Z3302 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z809 1),Z3945,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1502,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u7 Z287 7),Z3471,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z989,Z4028,Z989,Z989⟩,(R u1 Z1655 1),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z460,Z3660,Z460,Z460⟩,⟨(R u71 Z1152 71),Z4129,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1823 u44 44) u52 52),(R Z2748 u125 125)⟩,⟨⟨Z619,Z3858,Z619,Z619⟩,(R Z1318 u122 122),(R u71 Z2000 71),Z2895⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3324,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z854,Z3965,Z854,Z854⟩,Z1523,(R Z2299 u61 61)⟩,⟨⟨Z315,Z3524,Z315,Z315⟩,⟨(R (R Z1028 u5 5) u53 53),Z4050,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1699,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z496,Z3716,Z496,Z496⟩,⟨Z1191,Z4165,Z1191,Z1191⟩,Z1852,Z2781⟩,⟨⟨(R u70 Z661 70),Z3880,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1418,(R u112 Z2048 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3376,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z886,Z3987,Z886,Z886⟩,Z1601,Z2339⟩,⟨⟨(R u1 Z383 1),Z3579,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1065 6),(R Z4085 u53 53),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1731,(R u51 Z2607 51)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3757,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u57 Z1223 57),(R u6 Z1912 6),Z2801⟩,⟨⟨(R u71 Z717 71),Z3904,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1453 u61 61),(R u121 Z2093 121),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3424,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z925,Z4007,Z925,Z925⟩,Z1628,(R u112 Z2413 112)⟩,⟨⟨Z425,Z3623,Z425,Z425⟩,⟨(R u70 Z1102 70),Z4106,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1768,Z2692⟩,⟨⟨Z580,Z3813,Z580,Z580⟩,Z1275,Z1958,(R (R Z2854 u115 115) u127 127)⟩,⟨⟨Z771,Z3922,Z771,Z771⟩,Z1481,(R (R Z2141 u44 44) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u112 Z3306 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3951,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1509,(R Z2218 u108 108)⟩,⟨⟨(R u7 Z297 7),Z3489,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z994,Z4034,Z994,Z994⟩,(R u65 Z1673 65),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z469,Z3670,Z469,Z469⟩,⟨Z1158,Z4136,Z1158,Z1158⟩,Z1828,Z2753⟩,⟨⟨(R Z628 u69 69),Z3862,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1336 27),Z2005,Z2899⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3331,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z863,Z3971,Z863,Z863⟩,Z1529,Z2315⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3550,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1035,Z4054,Z1035,Z1035⟩,Z1707,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z521 u91 91),Z3722,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1198,Z1881,Z2785⟩,⟨⟨(R u70 Z673 70),Z3884,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1422 u91 91),Z2060,(R u121 Z2937 121)⟩⟩,⟨⟨⟨Z161,Z3384,Z161,Z161⟩,⟨Z895,Z3991,Z895,Z895⟩,(R (R (R Z1612 u28 28) u31 31) u64 64),(R Z2353 u48 48)⟩,⟨⟨(R u65 Z396 65),Z3596,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z4090,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1742,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z556,Z3778,Z556,Z556⟩,(R u57 (R u27 Z1231 27) 57),(R u6 Z1920 6),Z2805⟩,⟨⟨(R u71 Z726 71),Z3908,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1459,(R u121 Z2102 121),Z3087⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3433,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z4011,Z951,Z951⟩,Z1633,(R Z2434 u127 127)⟩,⟨⟨Z437,Z3633,Z437,Z437⟩,⟨(R u7 Z1113 7),Z4111,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1783,(R Z2696 u115 115)⟩,⟨⟨Z592,Z3826,Z592,Z592⟩,(R (R Z1292 u28 28) u58 58),(R u7 Z1968 7),Z2863⟩,⟨⟨(R u112 Z778 112),(R Z3930 u53 53),(R u112 Z778 112),(R u112 Z778 112)⟩,Z1486,(R (R (R Z2164 u108 108) u110 110) u122 122),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u112 Z3310 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z832 65),Z3955,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1513,Z2222⟩,⟨⟨(R u71 Z303 71),Z3509,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z999,Z4038,Z999,Z999⟩,(R u65 Z1681 65),(R u121 Z2531 121)⟩,⟨⟨Z474,Z3696,Z474,Z474⟩,⟨Z1172,Z4149,Z1172,Z1172⟩,Z1841,Z2767⟩,⟨⟨(R u6 Z641 6),Z3868,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R (R u27 Z1347 27) u28 28) u31 31) u59 59),(R Z2033 u48 48),Z2904⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3339,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z872,Z3975,Z872,Z872⟩,Z1533,(R (R Z2325 u110 110) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3568,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1043,Z4060,Z1043,Z1043⟩,Z1718,Z2580⟩,⟨⟨Z527,Z3737,Z527,Z527⟩,Z1207,Z1889,Z2790⟩,⟨⟨(R u7 Z688 7),Z3896,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1426 u91 91),(R u57 Z2072 57),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z187,Z3390,Z187,Z187⟩,⟨(R u27 Z900 27),Z3995,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1617,(R u63 Z2396 63)⟩,⟨⟨(R u65 Z405 65),Z3613,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z4095,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,Z2684⟩,⟨⟨Z567,Z3784,Z567,Z567⟩,(R u121 Z1249 121),(R u6 Z1925 6),(R u51 Z2813 51)⟩,⟨⟨(R u71 Z732 71),Z3914,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1466,(R u121 Z2109 121),(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3439,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z973 u28 28) u52 52),Z4018,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1637,(R u112 Z2481 112)⟩,⟨⟨Z446,Z3644,Z446,Z446⟩,⟨(R u7 Z1126 7),(R Z4118 u53 53),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1798 u115 115),Z2729⟩,⟨⟨(R Z602 u5 5),Z3830,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1296,(R u7 Z1977 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z792,Z3934,Z792,Z792⟩,Z1491,(R (R Z2168 u110 110) u122 122),(R (R Z3210 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z840,Z3959,Z840,Z840⟩,Z1518,Z2283⟩,⟨⟨(R u71 Z311 71),Z3517,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z4044,Z1003,Z1003⟩,Z1693,Z2547⟩,⟨⟨Z481,Z3710,Z481,Z481⟩,⟨Z1181,(R Z4159 u53 53),Z1181,Z1181⟩,Z1848,(R Z2776 u53 53)⟩,⟨⟨(R u6 Z648 6),Z3876,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1414,Z2040,Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3353,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z878,Z3981,Z878,Z878⟩,(R (R Z1583 u91 91) u127 127),Z2334⟩,⟨⟨(R u1 Z376 1),Z3574,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1053 u69 69),Z4079,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,(R Z2589 u122 122)⟩,⟨⟨Z538,Z3749,Z538,Z538⟩,Z1214,(R Z1900 u69 69),Z2794⟩,⟨⟨(R u7 Z701 7),Z3900,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1449 u31 31),(R u57 Z2080 57),Z3052⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3413,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4001,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1621,(R Z2404 u48 48)⟩,⟨⟨(R u65 Z412 65),Z3617,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1095 70),Z4100,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u51 Z1752 51),Z2688⟩,⟨⟨(R Z576 u108 108),Z3791,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u121 Z1261 121),(R u70 Z1944 70),(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨Z751,Z3918,Z751,Z751⟩,(R Z1477 u125 125),Z2126,Z3158⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3446,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z977 u28 28) u52 52),Z4022,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R u1 Z1644 1),(R u112 (R Z2485 u110 110) 112)⟩,⟨⟨Z453,Z3653,Z453,Z453⟩,⟨(R u71 Z1144 71),Z4123,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1812,Z2739⟩,⟨⟨Z612,Z3839,Z612,Z612⟩,Z1307,(R u71 Z1993 71),Z2888⟩,⟨⟨(R u1 Z802 1),Z3941,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1496,Z2188,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3303,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z811 1),Z3946,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1505,(R Z2196 u59 59)⟩,⟨⟨(R u7 Z294 7),Z3472,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z990,Z4029,Z990,Z990⟩,(R u1 Z1659 1),(R u57 Z2496 57)⟩,⟨⟨Z463,Z3661,Z463,Z463⟩,⟨(R u71 Z1153 71),Z4130,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1824 u44 44) u52 52),(R Z2750 u125 125)⟩,⟨⟨Z622,Z3859,Z622,Z622⟩,(R Z1319 u122 122),(R u71 Z2002 71),Z2896⟩⟩,⟨⟨⟨Z35,Z3325,Z35,Z35⟩,⟨Z856,Z3966,Z856,Z856⟩,Z1525,(R Z2301 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3545,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1031,Z4051,Z1031,Z1031⟩,Z1701,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z504,Z3718,Z504,Z504⟩,Z1193,(R (R Z1875 u5 5) u53 53),Z2782⟩,⟨⟨(R u70 Z664 70),Z3881,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1419,Z2049,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3378,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z889,Z3988,Z889,Z889⟩,(R (R (R Z1609 u28 28) u31 31) u64 64),Z2346⟩,⟨⟨(R u1 Z385 1),Z3589,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1067 6),Z4086,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1733,(R u51 Z2610 51)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3763,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u57 Z1225 57),(R u6 Z1914 6),Z2802⟩,⟨⟨(R u71 Z720 71),Z3905,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1454 u31 31) u61 61),(R u121 Z2096 121),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3425,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R (R Z948 u91 91) u115 115),Z4008,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1629,(R u112 Z2415 112)⟩,⟨⟨Z431,Z3627,Z431,Z431⟩,⟨(R u70 Z1103 70),(R Z4108 u53 53),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1773,Z2693⟩,⟨⟨Z583,Z3816,Z583,Z583⟩,Z1277,(R u7 Z1962 7),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R u112 Z772 112),Z3925,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1482,(R Z2142 u58 58),(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u112 Z3307 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z826 65),Z3952,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1510,(R Z2219 u108 108)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3491,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z995,Z4035,Z995,Z995⟩,(R u65 Z1675 65),(R u121 Z2519 121)⟩,⟨⟨Z471,Z3689,Z471,Z471⟩,⟨Z1163,Z4137,Z1163,Z1163⟩,Z1831,Z2764⟩,⟨⟨Z633,Z3863,Z633,Z633⟩,(R (R (R (R u27 Z1344 27) u28 28) u31 31) u59 59),Z2011,Z2901⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3333,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z866,Z3972,Z866,Z866⟩,Z1530,Z2317⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3563,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1037,Z4056,Z1037,Z1037⟩,Z1710,Z2570⟩,⟨⟨(R Z524 u91 91),Z3724,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1200,Z1883,Z2786⟩,⟨⟨(R u70 Z676 70),Z3885,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1423 u91 91),Z2064,(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z162,Z3385,Z162,Z162⟩,⟨Z896,Z3992,Z896,Z896⟩,(R (R Z1613 u28 28) u64 64),Z2382⟩,⟨⟨(R u65 Z399 65),Z3598,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z4091,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1743,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z559,Z3780,Z559,Z559⟩,(R u57 (R u27 Z1232 27) 57),(R u6 Z1921 6),Z2806⟩,⟨⟨(R u71 Z727 71),Z3911,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1460,(R u121 Z2104 121),Z3096⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3434,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z4012,Z952,Z952⟩,Z1634,(R u112 Z2469 112)⟩,⟨⟨Z440,Z3635,Z440,Z440⟩,⟨(R u7 Z1116 7),Z4113,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1795 u115 115),(R Z2697 u115 115)⟩,⟨⟨Z596,Z3827,Z596,Z596⟩,(R (R Z1293 u28 28) u58 58),(R u7 Z1971 7),Z2875⟩,⟨⟨(R u112 Z781 112),Z3931,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1487,(R (R Z2165 u108 108) u110 110),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3312 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z834 65),Z3956,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1514,Z2276⟩,⟨⟨(R u71 Z308 71),Z3510,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1000,Z4039,Z1000,Z1000⟩,(R u65 Z1682 65),(R u121 Z2532 121)⟩,⟨⟨(R u27 Z477 27),Z3703,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1174,Z4150,Z1174,Z1174⟩,Z1844,Z2768⟩,⟨⟨(R u6 Z642 6),Z3873,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R (R u27 Z1348 27) u31 31) u59 59),(R Z2035 u48 48),Z2906⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3341,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z873,Z3976,Z873,Z873⟩,Z1562,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z368,Z3569,Z368,Z368⟩,⟨Z1045,Z4061,Z1045,Z1045⟩,Z1720,Z2583⟩,⟨⟨Z528,Z3742,Z528,Z528⟩,Z1210,Z1890,Z2791⟩,⟨⟨(R u7 Z691 7),Z3897,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1428,(R u57 Z2074 57),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨Z188,Z3403,Z188,Z188⟩,⟨(R u51 Z902 51),Z3996,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1618,(R u63 Z2398 63)⟩,⟨⟨(R u65 Z408 65),Z3614,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1089 70),(R Z4097 u53 53),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1748,Z2685⟩,⟨⟨Z570,Z3786,Z570,Z570⟩,(R u121 Z1251 121),(R u70 Z1935 70),(R u63 Z2814 63)⟩,⟨⟨Z735,Z3915,Z735,Z735⟩,Z1468,Z2117,(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3441,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z974 u52 52),Z4019,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1638,(R u112 (R (R Z2482 u108 108) u110 110) 112)⟩,⟨⟨Z448,Z3645,Z448,Z448⟩,⟨(R u7 Z1129 7),Z4119,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1799,Z2730⟩,⟨⟨(R Z604 u5 5),Z3833,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1301,(R u7 Z1978 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z795 1),Z3935,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1492,(R (R (R Z2169 u108 108) u110 110) u122 122),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3320,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z845,Z3960,Z845,Z845⟩,Z1519,Z2285⟩,⟨⟨(R u71 Z312 71),Z3519,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z4045,Z1004,Z1004⟩,Z1695,Z2548⟩,⟨⟨(R u27 Z484 27),Z3712,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1184,(R Z4160 u53 53),Z1184,Z1184⟩,(R Z1849 u108 108),(R Z2777 u53 53)⟩,⟨⟨(R u6 Z650 6),Z3877,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,(R u112 Z2042 112),Z2910⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3372,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z880,Z3982,Z880,Z880⟩,(R (R Z1585 u91 91) u127 127),Z2335⟩,⟨⟨(R u1 Z377 1),Z3575,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,Z4080,Z1057,Z1057⟩,Z1725,(R Z2591 u122 122)⟩,⟨⟨(R Z549 u44 44),Z3750,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1215,(R Z1901 u69 69),Z2796⟩,⟨⟨(R u7 Z704 7),Z3901,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1450 u31 31) u61 61),(R u57 Z2081 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3415,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u51 Z911 51),Z4002,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1623,(R u112 Z2409 112)⟩,⟨⟨Z417,Z3619,Z417,Z417⟩,⟨(R u70 Z1097 70),Z4102,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u51 Z1754 51),Z2689⟩,⟨⟨(R Z577 u108 108),Z3792,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1263 u91 91),(R u70 Z1947 70),Z2835⟩,⟨⟨(R Z761 u48 48),Z3919,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1478 u125 125),Z2135,Z3178⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3467,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z981,Z4023,Z981,Z981⟩,(R u1 Z1647 1),(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨Z454,Z3654,Z454,Z454⟩,⟨(R u71 Z1146 71),Z4125,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1820 u44 44) u52 52),Z2742⟩,⟨⟨Z613,Z3840,Z613,Z613⟩,Z1309,(R u71 Z1994 71),Z2890⟩,⟨⟨(R u1 Z804 1),Z3942,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1497,(R (R Z2191 u44 44) u59 59),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u112 Z3304 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z814,Z3947,Z814,Z814⟩,Z1506,Z2214⟩,⟨⟨(R u7 Z295 7),Z3479,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z992,Z4030,Z992,Z992⟩,Z1661,(R u57 Z2497 57)⟩,⟨⟨Z466,Z3663,Z466,Z466⟩,⟨(R u71 Z1155 71),Z4133,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1825 u44 44) u52 52),(R Z2751 u125 125)⟩,⟨⟨Z625,Z3860,Z625,Z625⟩,(R Z1320 u122 122),(R u71 Z2003 71),Z2897⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3327,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z858,(R Z3969 u53 53),Z858,Z858⟩,Z1526,(R Z2302 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3546,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z4052,Z1032,Z1032⟩,Z1704,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z507,Z3719,Z507,Z507⟩,Z1194,(R (R Z1876 u5 5) u53 53),Z2783⟩,⟨⟨(R u70 Z667 70),Z3882,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1420,(R u112 Z2051 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3380,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z892,Z3989,Z892,Z892⟩,(R (R (R Z1610 u28 28) u31 31) u64 64),Z2348⟩,⟨⟨(R u1 Z386 1),Z3591,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z4087,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1736,(R u51 Z2613 51)⟩,⟨⟨Z554,Z3775,Z554,Z554⟩,(R u57 Z1226 57),(R u6 Z1915 6),Z2803⟩,⟨⟨(R u71 Z721 71),Z3906,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1456,(R u121 Z2098 121),Z3083⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3427,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z949 u91 91) u115 115),Z4009,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1630,Z2419⟩,⟨⟨Z433,Z3629,Z433,Z433⟩,⟨Z1105,Z4109,Z1105,Z1105⟩,Z1774,(R Z2694 u115 115)⟩,⟨⟨Z584,Z3817,Z584,Z584⟩,Z1286,(R u7 Z1965 7),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u112 Z775 112),Z3926,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1483,(R (R Z2143 u44 44) u58 58),Z3199⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3308,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z828 65),Z3953,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1511,(R Z2220 u108 108)⟩,⟨⟨(R u71 Z301 71),Z3495,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z996,Z4036,Z996,Z996⟩,(R u65 Z1676 65),(R u121 Z2522 121)⟩,⟨⟨Z472,Z3690,Z472,Z472⟩,⟨Z1168,Z4138,Z1168,Z1168⟩,Z1832,Z2765⟩,⟨⟨(R u6 Z635 6),Z3864,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R (R (R u27 Z1345 27) u28 28) u31 31) u59 59),Z2017,Z2902⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3335,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z868,Z3973,Z868,Z868⟩,Z1531,Z2320⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3564,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1039,(R Z4058 u53 53),Z1039,Z1039⟩,Z1715,Z2577⟩,⟨⟨(R Z525 u91 91),Z3733,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1202,Z1884,Z2787⟩,⟨⟨(R Z682 u110 110),Z3886,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1424 u91 91),(R u57 Z2067 57),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z163,Z3386,Z163,Z163⟩,⟨Z897,Z3993,Z897,Z897⟩,Z1614,(R u63 Z2394 63)⟩,⟨⟨(R u65 Z402 65),Z3599,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1076 6),Z4092,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1744,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z564,Z3782,Z564,Z564⟩,(R u57 Z1234 57),(R u6 Z1923 6),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨(R u71 Z729 71),Z3912,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,(R u121 Z2106 121),(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3436,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z957,Z4015,Z957,Z957⟩,Z1635,(R u112 Z2470 112)⟩,⟨⟨Z442,Z3641,Z442,Z442⟩,⟨(R u7 Z1120 7),Z4114,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1796 u115 115),(R Z2698 u115 115)⟩,⟨⟨Z599,Z3828,Z599,Z599⟩,(R Z1294 u58 58),(R u7 Z1973 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u112 Z784 112),Z3932,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1488,(R (R (R Z2166 u108 108) u110 110) u122 122),(R (R Z3208 u110 110) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z835 65),Z3957,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1516,Z2277⟩,⟨⟨(R u71 Z309 71),Z3512,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1001,Z4041,Z1001,Z1001⟩,(R u65 Z1684 65),(R Z2537 u115 115)⟩,⟨⟨Z478,Z3707,Z478,Z478⟩,⟨Z1176,Z4151,Z1176,Z1176⟩,(R Z1846 u108 108),Z2770⟩,⟨⟨(R u6 Z644 6),Z3874,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1412,Z2038,Z2907⟩⟩,⟨⟨⟨Z88,Z3351,Z88,Z88⟩,⟨Z875,Z3979,Z875,Z875⟩,Z1563,(R (R Z2327 u110 110) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3570,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1048,Z4077,Z1048,Z1048⟩,Z1721,Z2586⟩,⟨⟨Z529,Z3743,Z529,Z529⟩,Z1212,Z1892,Z2792⟩,⟨⟨(R u7 Z695 7),Z3898,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1434,(R u57 Z2076 57),(R u121 Z3028 121)⟩⟩,⟨⟨⟨Z189,Z3410,Z189,Z189⟩,⟨(R u27 Z903 27),Z3997,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1619,(R u63 Z2399 63)⟩,⟨⟨(R u65 Z409 65),Z3615,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1091 70),Z4098,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u51 Z1749 51),Z2686⟩,⟨⟨Z574,Z3787,Z574,Z574⟩,(R u121 Z1252 121),(R u70 Z1938 70),(R u63 Z2815 63)⟩,⟨⟨Z739,Z3916,Z739,Z739⟩,Z1471,Z2122,(R Z3103 u108 108)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3443,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z975 u28 28) u52 52),Z4020,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1639,(R u112 (R (R Z2483 u108 108) u110 110) 112)⟩,⟨⟨Z450,Z3651,Z450,Z450⟩,⟨(R u71 Z1139 71),Z4120,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1800,Z2736⟩,⟨⟨Z609,Z3835,Z609,Z609⟩,Z1303,(R u71 Z1988 71),Z2886⟩,⟨⟨(R u1 Z798 1),Z3936,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1493,Z2170,(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3321,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z847,Z3961,Z847,Z847⟩,Z1520,Z2289⟩,⟨⟨(R u71 Z313 71),Z3521,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),Z4046,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1696,Z2551⟩,⟨⟨(R u27 Z490 27),Z3713,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1186,Z4162,Z1186,Z1186⟩,(R Z1850 u108 108),(R Z2778 u53 53)⟩,⟨⟨(R u6 Z651 6),Z3878,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1416,Z2043,Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3373,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z3983,Z882,Z882⟩,(R (R Z1586 u91 91) u127 127),Z2336⟩,⟨⟨(R u1 Z379 1),Z3577,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),Z4081,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1727,(R Z2592 u122 122)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3754,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1216,(R Z1902 u69 69),Z2797⟩,⟨⟨(R Z709 u31 31),Z3902,(R Z709 u31 31),(R Z709 u31 31)⟩,(R (R Z1451 u31 31) u61 61),(R u57 Z2083 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3417,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u51 (R u27 Z913 27) 51),(R Z4005 u53 53),(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1625,(R u112 Z2410 112)⟩,⟨⟨Z421,Z3620,Z421,Z421⟩,⟨(R u70 Z1099 70),Z4103,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u51 Z1760 51),Z2690⟩,⟨⟨(R Z578 u108 108),Z3810,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1269,(R u70 Z1950 70),Z2836⟩,⟨⟨(R Z763 u48 48),Z3920,(R Z763 u48 48),(R Z763 u48 48)⟩,(R Z1479 u125 125),(R (R Z2138 u44 44) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3469,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z986,Z4025,Z986,Z986⟩,(R u1 Z1650 1),(R u112 (R (R Z2487 u108 108) u110 110) 112)⟩,⟨⟨Z457,Z3656,Z457,Z457⟩,⟨(R u71 Z1148 71),(R Z4127 u53 53),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1821 u44 44),Z2745⟩,⟨⟨Z616,Z3841,Z616,Z616⟩,Z1312,(R u71 Z1997 71),Z2891⟩,⟨⟨(R u1 Z806 1),Z3943,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1499,(R (R Z2193 u44 44) u59 59),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466228 ok2466228)
