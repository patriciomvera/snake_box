import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3490133) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 138553901154406) (lf 1368103) (lf 1368103)) (lf 127008023060679) (lf 1925227)) (node (node (lf 1433735) (lf 3375485) (lf 1433735) (lf 1433735)) (lf 4228243495) (lf 15906480325) (lf 140203773485231)) (node (node (lf 118209782161559) (lf 14228185172) (lf 118209782161559) (lf 118209782161559)) (lf 136351858475188) (lf 188022797295686) (lf 3293443)) (node (node (lf 12684861589) (lf 15302295604) (lf 12684861589) (lf 12684861589)) (lf 69823216672799) (lf 69825364451415) (lf 3260715))) (node (node (node (lf 73733) (lf 3342687) (lf 73733) (lf 73733)) (lf 1035923583015338118) (lf 119310502125765) (lf 131407546245291)) (node (node (lf 1812111379) (lf 1089543) (lf 1812111379) (lf 1812111379)) (lf 3557187619) (lf 14966989007) (lf 24831082546)) (node (node (lf 101715094462613) (lf 17046757502) (lf 101715094462613) (lf 101715094462613)) (lf 103916399583387) (lf 119311441764505) (lf 3260685)) (node (node (lf 10805829787) (lf 139650191573046) (lf 10805829787) (lf 10805829787)) (lf 21475344444) (lf 6376005665) (lf 3424567))) (node (node (node (lf 1630343) (lf 3391851) (lf 1630343) (lf 1630343)) (lf 58827831894059) (lf 1663051) (lf 139104127639781)) (node (node (lf 46731190509587) (lf 14227767301) (lf 46731190509587) (lf 46731190509587)) (lf 1387141674136010772) (lf 663625) (lf 208915598770236)) (node (node (lf 50029859659795) (lf 14630920282) (lf 50029859659795) (lf 50029859659795)) (lf 68723570860061) (lf 190221820583962) (lf 3211543)) (node (node (lf 2214830105) (lf 128656283091016) (lf 2214830105) (lf 2214830105)) (lf 1663171) (lf 130307497435301) (lf 3408193))) (node (node (node (lf 1679493) (lf 3359091) (lf 1679493) (lf 1679493)) (lf 3020251173) (lf 1053962173263995074) (lf 7449960495)) (node (node (lf 7822230220957683957892) (lf 17046683653) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1396146124410372118) (lf 22817710148) (lf 17114718399)) (node (node (lf 981886983818403986) (lf 109961363914776) (lf 981886983818403986) (lf 981886983818403986)) (lf 1135011022429913244) (lf 1135028616763703500) (lf 3522845)) (node (node (lf 11208532131) (lf 136353804124246) (lf 11208532131) (lf 11208532131)) (lf 8412670172895966150788) (lf 131407277777063) (lf 3408201)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424599) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6912598055) (lf 139653681234026) (lf 6912598055) (lf 6912598055)) (lf 7896134315035445444742) (lf 59930565173323)) (node (node (lf 1695919) (lf 3473789) (lf 1695919) (lf 1695919)) (lf 11879702695) (lf 5436465227) (lf 1144045712696983726)) (node (node (lf 6715326495144419672198) (lf 14630838362) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638710399027) (lf 1540282755446259734) (lf 3449251)) (node (node (lf 1302559) (lf 138550545711156) (lf 1302559) (lf 1302559)) (lf 140200551866551) (lf 105785658223678075989245982) (lf 3522861))) (node (node (node (lf 1122437) (lf 3473761) (lf 1122437) (lf 1122437)) (lf 162730271342600) (lf 128106595147913) (lf 130857723322538)) (node (node (lf 3422773267) (lf 1089553) (lf 3422773267) (lf 3422773267)) (lf 3691405331) (lf 16040714443) (lf 3080313)) (node (node (lf 101715094446217) (lf 12080783412) (lf 101715094446217) (lf 101715094446217)) (lf 855787295844155546) (lf 136903762026697) (lf 3211535)) (node (node (lf 10671579287) (lf 119859250413626) (lf 10671579287) (lf 10671579287)) (lf 1597507) (lf 193520355377184) (lf 3359035))) (node (node (node (lf 684626317392527492) (lf 3539307) (lf 684626317392527492) (lf 684626317392527492)) (lf 129204361732267) (lf 12175256455500821782594) (lf 139104127639725)) (node (node (lf 46732801187861) (lf 14630469637) (lf 46732801187861) (lf 46732801187861)) (lf 103915996881045) (lf 114912656949392) (lf 16980484285)) (node (node (lf 10404368998033204142098) (lf 15436226662) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8389107757) (lf 14832853195) (lf 3375385)) (node (node (lf 88521290481808) (lf 117661971955796) (lf 88521290481808) (lf 88521290481808)) (lf 46734412161093) (lf 129757741613220) (lf 3522881))) (node (node (node (lf 918828892453732484) (lf 3506547) (lf 918828892453732484) (lf 918828892453732484)) (lf 11068532865973856059428) (lf 7315497035) (lf 8523735119)) (node (node (lf 47830836387863) (lf 1187975) (lf 47830836387863) (lf 47830836387863)) (lf 101717107859607) (lf 186922681532436) (lf 17114833145)) (node (node (lf 4093878299) (lf 15302066200) (lf 4093878299) (lf 4093878299)) (lf 4228341815) (lf 1135028616360984732) (lf 3195173)) (node (node (lf 1351717) (lf 126458467762266) (lf 1351717) (lf 1351717)) (lf 47834058006599) (lf 130857454854310) (lf 3539273)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (lf 56628540137507) (lf 1646665) (lf 61030076801067)) (node (node (lf 270353) (lf 3383707) (lf 270353) (lf 270353)) (lf 12819226791) (lf 5302214727) (lf 7449976913)) (node (node (lf 1253401) (lf 15436144742) (lf 1253401) (lf 1253401)) (lf 34638576115739) (lf 14564384919) (lf 3383707)) (node (node (lf 6375612447) (lf 116560447045686) (lf 6375612447) (lf 6375612447)) (lf 140200551833759) (lf 140202699612319) (lf 3375413))) (node (node (node (lf 1105927) (lf 3309923) (lf 1105927) (lf 1105927)) (lf 19864535048) (lf 128106595131529) (lf 1941613)) (node (node (lf 1220755) (lf 12080021509) (lf 1220755) (lf 1220755)) (lf 33538661834789) (lf 8781650092566125297862) (lf 16712016057)) (node (node (lf 7969714099905612644488) (lf 12483436602) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094124085) (lf 1117012018962530504) (lf 3326223)) (node (node (lf 14966579351) (lf 136351925076026) (lf 14966579351) (lf 14966579351)) (lf 5033746499) (lf 6913024067) (lf 3195197))) (node (node (node (lf 630801) (lf 3342703) (lf 630801) (lf 630801)) (lf 102816082649251) (lf 120410282221763) (lf 1135037413930598572)) (node (node (lf 99516339626131) (lf 15435874309) (lf 99516339626131) (lf 99516339626131)) (lf 103366241058964) (lf 1745043) (lf 2089087)) (node (node (lf 102814874558611) (lf 16644186232) (lf 102814874558611) (lf 102814874558611)) (lf 103916399665309) (lf 14967070875) (lf 3490073)) (node (node (lf 2885984291) (lf 128657088397396) (lf 2885984291) (lf 2885984291)) (lf 125908377182403) (lf 61029808365607) (lf 3227973))) (node (node (node (lf 385055) (lf 3408249) (lf 385055) (lf 385055)) (lf 11879686309) (lf 12249124497688531386436) (lf 61030076833839)) (node (node (lf 47832447049751) (lf 12080701492) (lf 47832447049751) (lf 47832447049751)) (lf 101167352037526) (lf 14832804037) (lf 2081016)) (node (node (lf 10478020867438799962132) (lf 138548666662936) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 4228309039) (lf 8523604059) (lf 3408169)) (node (node (lf 10773132750418740527108) (lf 139652607492186) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 56630687948871) (lf 136904835916005) (lf 3260747)))) (node (node (node (node (lf 1597587) (lf 3539291) (lf 1597587) (lf 1597587)) (lf 127005338427555) (lf 12101424440460528091144) (lf 13355938164705535279146)) (node (node (lf 1450129) (lf 3506559) (lf 1450129) (lf 1450129)) (lf 11879694480) (lf 7449731143) (lf 202317522370640)) (node (node (lf 1261025489527685140) (lf 16644104312) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 11584825526706189451290) (lf 122609976533143) (lf 3326217)) (node (node (lf 4228112407) (lf 126456051843126) (lf 4228112407) (lf 4228112407)) (lf 1144019321196232862) (lf 1004422578034032798) (lf 3506485))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (lf 32438613270563) (lf 8560226109437932765320) (lf 68726792478765)) (node (node (lf 1220629) (lf 12482723845) (lf 1220629) (lf 1220629)) (lf 1387141674136125476) (lf 663631) (lf 2072701)) (node (node (lf 7969822190145161560200) (lf 14228267092) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064504365) (lf 1794139) (lf 3227925)) (node (node (lf 2214846489) (lf 117661166649416) (lf 2214846489) (lf 2214846489)) (lf 13624713411) (lf 13060772241828601151522) (lf 3277119))) (node (node (node (lf 1417361) (lf 3457393) (lf 1417361) (lf 1417361)) (lf 837765199746654370) (lf 129207314800843) (lf 1957999)) (node (node (lf 117110136316053) (lf 16643981317) (lf 117110136316053) (lf 117110136316053)) (lf 30239992635415) (lf 1794243) (lf 1720444884026638398)) (node (node (lf 120409073901723) (lf 17046839422) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971885) (lf 139103053766861) (lf 3244315)) (node (node (lf 6644097059) (lf 119861129461846) (lf 6644097059) (lf 6644097059)) (lf 125908377247941) (lf 1612349146651181094) (lf 3211591))) (node (node (node (lf 1302673) (lf 3506553) (lf 1302673) (lf 1302673)) (lf 8707709976289488486564) (lf 15906480331) (lf 140203773485287)) (node (node (lf 87421443301523) (lf 12483354682) (lf 87421443301523) (lf 87421443301523)) (lf 136901614297269) (lf 121510330671253) (lf 3195139)) (node (node (lf 14832345243) (lf 109963242962996) (lf 14832345243) (lf 14832345243)) (lf 8523341855) (lf 6376054815) (lf 3522857)) (node (node (lf 125906229502117) (lf 16913301628) (lf 125906229502117) (lf 125906229502117)) (lf 118210990497987) (lf 136355080093924) (lf 3375445))))) (node (node (node (node (node (lf 286739) (lf 3539285) (lf 286739) (lf 286739)) (node (lf 3691307043) (lf 139653412798566) (lf 3691307043) (lf 3691307043)) (lf 127007486173379) (lf 61030211084387)) (node (node (lf 1695879) (lf 3391869) (lf 1695879) (lf 1695879)) (lf 7449468967) (lf 15906611405) (lf 140203773452495)) (node (node (lf 100615985488019) (lf 14362001415) (lf 100615985488019) (lf 100615985488019)) (lf 136351858475160) (lf 1540282755446259734) (lf 3326211)) (node (node (lf 14832345237) (lf 126455917625396) (lf 14832345237) (lf 14832345237)) (lf 96114251522628260181950494) (lf 52232909938719) (lf 3309867))) (node (node (node (lf 172037) (lf 3375457) (lf 172037) (lf 172037)) (lf 1035927981061849222) (lf 128106595147973) (lf 130307900137643)) (node (node (lf 3422724115) (lf 1106053) (lf 3422724115) (lf 3422724115)) (lf 3557187603) (lf 16040730831) (lf 2039929)) (node (node (lf 119307280507029) (lf 10200743953) (lf 119307280507029) (lf 119307280507029)) (lf 105015911211163) (lf 136903762043081) (lf 3293453)) (node (node (lf 10805829783) (lf 109963645616186) (lf 10805829783) (lf 10805829783)) (lf 175926021685280) (lf 23623090256) (lf 3473719))) (node (node (node (lf 1122313) (lf 3441003) (lf 1122313) (lf 1122313)) (lf 58827831861283) (lf 58829979623499) (lf 130307900350669)) (node (node (lf 46732801122323) (lf 14228168788) (lf 46732801122323) (lf 46732801122323)) (lf 103916265447589) (lf 114912858317001) (lf 208915598770236)) (node (node (lf 50031738740763) (lf 1867793) (lf 50031738740763) (lf 50031738740763)) (lf 4094074925) (lf 190221619118106) (lf 3227927)) (node (node (lf 270365) (lf 136352864600136) (lf 270365) (lf 270365)) (lf 1613893) (lf 129757943210180) (lf 3440961))) (node (node (node (lf 1417373) (lf 3391859) (lf 1417373) (lf 1417373)) (lf 4094009381) (lf 1053962173398212802) (lf 8523735143)) (node (node (lf 1237015) (lf 17046741118) (lf 1237015) (lf 1237015)) (lf 1396149973036613654) (lf 22817710100) (lf 17114587327)) (node (node (lf 981886983952621714) (lf 116558433779736) (lf 981886983952621714) (lf 981886983952621714)) (lf 1135011022429847708) (lf 995415378645057692) (lf 3440927)) (node (node (lf 11476967587) (lf 138552827412566) (lf 11476967587) (lf 11476967587)) (lf 1630279) (lf 128108608413863) (lf 3424585)))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (node (lf 6912663591) (lf 138555109113976) (lf 6912663591) (lf 6912663591)) (lf 8486430125394151096454) (lf 59930565173291)) (node (node (lf 927837191354318982) (lf 3506557) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 5436465223) (lf 1076488969238724782)) (node (node (lf 7895918115861830975622) (lf 1867783) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638710399003) (lf 1540282755446259734) (lf 3482023)) (node (node (lf 2214846491) (lf 139650057355316) (lf 2214846491) (lf 2214846491)) (lf 140200551866543) (lf 122610245099727) (lf 3440943))) (node (node (node (lf 1220741) (lf 3490145) (lf 1220741) (lf 1220741)) (lf 19864535076) (lf 119311039013061) (lf 1071986469458493610)) (node (node (lf 10109040946669330530323) (lf 1187973) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 3959840803) (lf 14966972615) (lf 3080313)) (node (node (lf 119307280490633) (lf 12214255633) (lf 119307280490633) (lf 119307280490633)) (lf 103366643761306) (lf 119311307448473) (lf 3244303)) (node (node (lf 12819095707) (lf 15302344762) (lf 12819095707) (lf 12819095707)) (lf 4765294659) (lf 193520355377184) (lf 3391803))) (node (node (node (lf 900799099506311300) (lf 3309933) (lf 900799099506311300) (lf 900799099506311300)) (lf 102815948431523) (lf 12175328513094859710530) (lf 139104127590605)) (node (node (lf 83417800140907063963435012) (lf 14630821978) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103366442524836) (lf 1761493) (lf 16980353213)) (node (node (lf 10404369013426501156891) (lf 15704342545) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8389107741) (lf 14832853147) (lf 3408153)) (node (node (lf 88521156264080) (lf 119860995244116) (lf 88521156264080) (lf 88521156264080)) (lf 11953832472922519257092) (lf 1062977070777794724) (lf 3547567))) (node (node (node (lf 253969) (lf 3539315) (lf 253969) (lf 253969)) (lf 11611234469) (lf 5436448837) (lf 8523735087)) (node (node (lf 47832447000599) (lf 10200743943) (lf 47832447000599) (lf 47832447000599)) (lf 105015642742935) (lf 14832836821) (lf 17047716088)) (node (node (lf 2214830101) (lf 126454038577176) (lf 2214830101) (lf 2214830101)) (lf 4228341807) (lf 1826911) (lf 3162407)) (node (node (lf 3557072931) (lf 128657491050586) (lf 3557072931) (lf 3557072931)) (lf 56630151028807) (lf 127558852591782) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 44535120453701) (lf 58830516477995)) (node (node (lf 663569) (lf 3408255) (lf 663569) (lf 663569)) (lf 16040452263) (lf 6375989323) (lf 202317522370640)) (node (node (lf 18143619768341) (lf 15704342535) (lf 18143619768341) (lf 18143619768341)) (lf 32439015923739) (lf 122610110881991) (lf 3178761)) (node (node (lf 2080595991) (lf 117659958689846) (lf 2080595991) (lf 2080595991)) (lf 860289795624386718) (lf 140202699579599) (lf 3391797))) (node (node (node (lf 73735) (lf 3359079) (lf 73735) (lf 73735)) (lf 19864518664) (lf 128107132035209) (lf 8389501035)) (node (node (lf 10403111059) (lf 12080685108) (lf 10403111059) (lf 10403111059)) (lf 33538661834773) (lf 1712209) (lf 16711884985)) (node (node (lf 7969822190145161576596) (lf 13422362641) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4094124077) (lf 977398781112287384) (lf 3522835)) (node (node (lf 14966841503) (lf 138550948364346) (lf 14966841503) (lf 14966841503)) (lf 6644359235) (lf 6913024035) (lf 3277117))) (node (node (node (lf 630829) (lf 3375473) (lf 630829) (lf 630829)) (lf 129204361715875) (lf 129206375243971) (lf 1067481769849749676)) (node (node (lf 117110136283283) (lf 15436128358) (lf 117110136283283) (lf 117110136283283)) (lf 1499191) (lf 1794263) (lf 210015244632158)) (node (node (lf 120409073885339) (lf 16912449553) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021045) (lf 14698504347) (lf 3522841)) (node (node (lf 6644080675) (lf 136353669906516) (lf 6644080675) (lf 6644080675)) (lf 117111747322053) (lf 56631493189671) (lf 3260741))) (node (node (node (lf 647199) (lf 3424633) (lf 647199) (lf 647199)) (lf 12684992677) (lf 14027432139) (lf 69826438291535)) (node (node (lf 84022336846697872777953286) (lf 12214255623) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855785096552431766) (lf 14832803989) (lf 2064632)) (node (node (lf 10805813403) (lf 139648178307096) (lf 10805813403) (lf 10805813403)) (lf 4228309023) (lf 6376087583) (lf 3424553)) (node (node (lf 99517413499043) (lf 15436906598) (lf 99517413499043) (lf 99517413499043)) (lf 98530627489893313900199942) (lf 128108608659657) (lf 3342667)))) (node (node (node (node (lf 1597603) (lf 3211615) (lf 1597603) (lf 1597603)) (lf 127005875298467) (lf 1477220814650114056) (lf 13355929156955920744490)) (node (node (lf 1712273) (lf 3539327) (lf 1712273) (lf 1712273)) (lf 11879678096) (lf 7449862223) (lf 24696963152)) (node (node (lf 1261021641035644936) (lf 16912449543) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11584834533905444192282) (lf 999917878962077846) (lf 3178765)) (node (node (lf 6375596055) (lf 128655075131446) (lf 6375596055) (lf 6375596055)) (lf 1144019320927797406) (lf 1144036915530088606) (lf 3522869))) (node (node (node (lf 1122439) (lf 3506535) (lf 1122439) (lf 1122439)) (lf 58827831877675) (lf 8560262138234951729288) (lf 8389501005)) (node (node (lf 29138736029715) (lf 12483338298) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136125460) (lf 5436448841) (lf 25502392428)) (node (node (lf 1269787) (lf 14362001425) (lf 1269787) (lf 1269787)) (lf 33539064504349) (lf 52232909840411) (lf 3277077)) (node (node (lf 2214846489) (lf 119860189937736) (lf 2214846489) (lf 2214846489)) (lf 1614019) (lf 130307766132933) (lf 3309887))) (node (node (node (lf 1679505) (lf 3482023) (lf 1679505) (lf 1679505)) (lf 1053937981860438178) (lf 129207314768067) (lf 7449960551)) (node (node (lf 117110136348821) (lf 16644087928) (lf 117110136348821) (lf 117110136348821)) (lf 34638307581975) (lf 1794195) (lf 1720444884026638398)) (node (node (lf 120409073868947) (lf 98966247473176) (lf 120409073868947) (lf 120409073868947)) (lf 139100905971869) (lf 139103053766813) (lf 3277083)) (node (node (lf 3422904355) (lf 15302574166) (lf 3422904355) (lf 3422904355)) (lf 7822338331541218279556) (lf 1612345298024710182) (lf 3227975))) (node (node (node (lf 1433745) (lf 3539321) (lf 1433745) (lf 1433745)) (lf 1433647) (lf 14027432133) (lf 131407411994831)) (node (node (lf 100615582834835) (lf 13422362631) (lf 100615582834835) (lf 100615582834835)) (lf 136901614297241) (lf 990910679573102740) (lf 3219847)) (node (node (lf 10805813397) (lf 116560312827956) (lf 10805813397) (lf 10805813397)) (lf 34638576148527) (lf 8523604047) (lf 3162411)) (node (node (lf 810742502000967812) (lf 17047519358) (lf 810742502000967812) (lf 810742502000967812)) (lf 127007083520195) (lf 128108541542600) (lf 3391829))))) (node (node (node (node (node (lf 548883) (lf 3359063) (lf 548883) (lf 548883)) (node (lf 6912532515) (lf 136355146301546) (lf 6912532515) (lf 6912532515)) (lf 127008023044291) (lf 61030211084363)) (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 8707854109071898132676) (lf 140203773452463)) (node (node (lf 118209782145171) (lf 14362402902) (lf 118209782145171) (lf 118209782145171)) (lf 136351858458776) (lf 188022797295638) (lf 3350935)) (node (node (lf 14832607389) (lf 128654940913716) (lf 14832607389) (lf 14832607389)) (lf 105015911309487) (lf 69825364418639) (lf 3391789))) (node (node (node (lf 303109) (lf 3408225) (lf 303109) (lf 303109)) (lf 1035927981531652230) (lf 110514274869385) (lf 131407411765419)) (node (node (lf 1812127763) (lf 139269) (lf 1812127763) (lf 1812127763)) (lf 3959873587) (lf 13893198023) (lf 3080313)) (node (node (lf 101715094462601) (lf 10201735192) (lf 101715094462601) (lf 101715094462601)) (lf 104466222637226) (lf 119311441666201) (lf 3326221)) (node (node (lf 12819112095) (lf 116560715481146) (lf 12819112095) (lf 12819112095)) (lf 21475344416) (lf 193520355377184) (lf 3506487))) (node (node (node (lf 4899151881) (lf 3457387) (lf 4899151881) (lf 4899151881)) (lf 10994520702001000833058) (lf 58829979639883) (lf 130307900350637)) (node (node (lf 46731190542357) (lf 14362001413) (lf 46731190542357) (lf 46731190542357)) (lf 103916265447573) (lf 114912791199888) (lf 208915598770236)) (node (node (lf 50031738707987) (lf 1867921) (lf 50031738707987) (lf 50031738707987)) (lf 4094074909) (lf 1558297154224209946) (lf 3277079)) (node (node (lf 270361) (lf 138551887888456) (lf 270361) (lf 270361)) (lf 46734143692867) (lf 129757943210148) (lf 3473729))) (node (node (node (lf 1679517) (lf 3424627) (lf 1679517) (lf 1679517)) (lf 7315234853) (lf 1679437) (lf 7449927759)) (node (node (lf 30238247673875) (lf 1187847) (lf 30238247673875) (lf 30238247673875)) (lf 105015777091751) (lf 186922681532436) (lf 140203773386943)) (node (node (lf 1286173) (lf 117657945423896) (lf 1286173) (lf 1286173)) (lf 1135011022027194524) (lf 1135028616763703452) (lf 3424547)) (node (node (lf 11476983971) (lf 139652339056726) (lf 11476983971) (lf 11476983971)) (lf 47833655337027) (lf 131407143297191) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 30239724199971) (lf 139654620758136) (lf 30239724199971) (lf 30239724199971)) (lf 8486466154191170060422) (lf 59930564976683)) (node (node (lf 1187857) (lf 3539325) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 6376005711) (lf 1144045712696787118)) (node (node (lf 7896026202252887867526) (lf 1867911) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 33539064487979) (lf 14967054551) (lf 3514795)) (node (node (lf 2214846487) (lf 102266795671606) (lf 2214846487) (lf 2214846487)) (lf 140200551866527) (lf 140202699612375) (lf 3457327))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (lf 162730271342600) (lf 128107132035269) (lf 129758144315562)) (node (node (lf 10134659219) (lf 10200743941) (lf 10134659219) (lf 10134659219)) (lf 3959840787) (lf 16040714439) (lf 3080313)) (node (node (lf 119309428007061) (lf 12215001142) (lf 119309428007061) (lf 119309428007061)) (lf 104466155389082) (lf 136903762026649) (lf 3260687)) (node (node (lf 14966579355) (lf 126456320278586) (lf 14966579355) (lf 14966579355)) (lf 5033730115) (lf 23622975520) (lf 3440955))) (node (node (node (lf 237585) (lf 3342701) (lf 237585) (lf 237585)) (lf 129204227498147) (lf 120410416455883) (lf 139104127590573)) (node (node (lf 83418980732527781374738436) (lf 1867781) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103366442524820) (lf 1794261) (lf 139104127525053)) (node (node (lf 102815008792731) (lf 15704662122) (lf 102815008792731) (lf 102815008792731)) (lf 95509714816837451367415836) (lf 121510733373595) (lf 3424537)) (node (node (lf 1335331) (lf 15302557780) (lf 1335331) (lf 1335331)) (lf 125907571876035) (lf 1892455) (lf 3178821))) (node (node (node (lf 385041) (lf 3252619) (lf 385041) (lf 385041)) (lf 12684992683) (lf 7315529805) (lf 69826438324327)) (node (node (lf 30238650327059) (lf 10201653272) (lf 30238650327059) (lf 30238650327059)) (lf 104465954168998) (lf 14564368581) (lf 17047716088)) (node (node (lf 4093911069) (lf 128653061865496) (lf 4093911069) (lf 4093911069)) (lf 4228341791) (lf 6376087639) (lf 3227943)) (node (node (lf 29140078338083) (lf 136354072559706) (lf 29140078338083) (lf 29140078338083)) (lf 56630687899719) (lf 1071984270166769830) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (lf 88859811120685952352403462) (lf 40136939708425) (lf 13355938164705535475786)) (node (node (lf 1187977) (lf 3441023) (lf 1187977) (lf 1187977)) (lf 16040583343) (lf 7449731147) (lf 24696963180)) (node (node (lf 13745439023113) (lf 15704580202) (lf 13745439023113) (lf 13745439023113)) (lf 11584834534455804051498) (lf 14967038151) (lf 3211529)) (node (node (lf 4228112411) (lf 119858981978166) (lf 4228112411) (lf 4228112411)) (lf 1144019321196298414) (lf 140202699579551) (lf 3424565))) (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (lf 1400875) (lf 8560262142083443769540) (lf 7315742797)) (node (node (lf 1237139) (lf 12214255621) (lf 1237139) (lf 1237139)) (lf 29140480991253) (lf 5436465229) (lf 136904835801273)) (node (node (lf 7969822186296669536392) (lf 13422960712) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4094124061) (lf 1117012018962530456) (lf 3178773)) (node (node (lf 8191210140627843104918) (lf 139650460008506) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 6644392003) (lf 7181459523) (lf 3309885))) (node (node (node (lf 9887797121271134814212) (lf 3408241) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129205167055019) (lf 129207314784459) (lf 1135037413930401964)) (node (node (lf 99516339658901) (lf 15704342533) (lf 99516339658901) (lf 99516339658901)) (lf 34638307680295) (lf 1761475) (lf 210015244632126)) (node (node (lf 102815008776339) (lf 16912621692) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021037) (lf 999920078253801626) (lf 3162395)) (node (node (lf 2886000675) (lf 138552693194836) (lf 2886000675) (lf 2886000675)) (lf 125907840344261) (lf 61029808136231) (lf 3342661))) (node (node (node (lf 647215) (lf 3449251) (lf 647215) (lf 647215)) (lf 15906218149) (lf 13758980293) (lf 69826438291503)) (node (node (lf 84023517438318590189256710) (lf 12214919222) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 104465886920854) (lf 14295802005) (lf 3162371)) (node (node (lf 10537361557) (lf 100067638165556) (lf 10537361557) (lf 10537361557)) (lf 8523341879) (lf 6376054863) (lf 3457321)) (node (node (lf 125905692565667) (lf 15705342058) (lf 125905692565667) (lf 125905692565667)) (lf 98531217785703672605851654) (lf 136904835915977) (lf 3375437)))) (node (node (node (node (lf 873787397950718084) (lf 3244383) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 1477224663142154248) (lf 13355938164155175485482)) (node (node (lf 1204243) (lf 57349) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 14027448523) (lf 24696946768)) (node (node (lf 1261025489527685128) (lf 16912539772) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 105016045559979) (lf 119311441764553) (lf 3195149)) (node (node (lf 6375858207) (lf 136351656640566) (lf 6375858207) (lf 6375858207)) (lf 4228358177) (lf 1144036915530023070) (lf 3359031))) (node (node (node (lf 1237127) (lf 3539303) (lf 1237127) (lf 1237127)) (lf 32438747488291) (lf 8560262142083443769480) (lf 8389500973)) (node (node (lf 46730922074131) (lf 13422362629) (lf 46730922074131) (lf 46730922074131)) (lf 1387137825643986964) (lf 5436448841) (lf 208915598770236)) (node (node (lf 50031738724379) (lf 14362484822) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860085) (lf 190221820584010) (lf 3326229)) (node (node (lf 270367) (lf 15302459464) (lf 270367) (lf 270367)) (lf 13624729795) (lf 130307766132901) (lf 3350935))) (node (node (node (lf 1286277) (lf 3506545) (lf 1286277) (lf 1286277)) (lf 1053944579064430763) (lf 981897982156300482) (lf 8523735147)) (node (node (lf 7822122132367603810436) (lf 16912449541) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1396149973036711974) (lf 981902380739608722) (lf 1720444884026638398)) (node (node (lf 837756402579759250) (lf 100065759117336) (lf 837756402579759250) (lf 837756402579759250)) (lf 851282596235411612) (lf 139103053717709) (lf 3391773)) (node (node (lf 6644129827) (lf 126458199326806) (lf 6644129827) (lf 6644129827)) (lf 8412634141899923931268) (lf 1612349146650951718) (lf 3342663))) (node (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (lf 3154468903) (lf 15906513101) (lf 131407411994799)) (node (node (lf 100615985504407) (lf 13422878792) (lf 100615985504407) (lf 100615985504407)) (lf 136901614280857) (lf 1761367) (lf 3227907)) (node (node (lf 12684894365) (lf 117659824472116) (lf 12684894365) (lf 12684894365)) (lf 34638576148511) (lf 8523603999) (lf 3195179)) (node (node (lf 1026915284114751620) (lf 128658296356966) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 118211393167559) (lf 136355080093896) (lf 3424597))))) (node (node (node (node (node (lf 548899) (lf 3408215) (lf 548899) (lf 548899)) (node (lf 3691372583) (lf 138554169589866) (lf 3691372583) (lf 3691372583)) (lf 127008023109831) (lf 61030211084331)) (node (node (lf 1695903) (lf 3441021) (lf 1695903) (lf 1695903)) (lf 11142328850567594852390) (lf 1695823) (lf 1144045712696983758)) (node (node (lf 118209782210711) (lf 14630469639) (lf 118209782210711) (lf 118209782210711)) (lf 1531963) (lf 188022327394326) (lf 3416479)) (node (node (lf 8117414157133615939732) (lf 136351522422836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911309471) (lf 69825364418591) (lf 3440941))) (node (node (node (lf 565253) (lf 3440993) (lf 565253) (lf 565253)) (lf 2617548809) (lf 128107668906183) (lf 130857723322570)) (node (node (lf 3422740499) (lf 1187845) (lf 3422740499) (lf 3422740499)) (lf 3691405347) (lf 14966972619) (lf 3080313)) (node (node (lf 119309428007063) (lf 12080021521) (lf 119309428007063) (lf 119309428007063)) (lf 104466222637210) (lf 136903762043033) (lf 3162383)) (node (node (lf 14966595743) (lf 117660227125306) (lf 14966595743) (lf 14966595743)) (lf 21475328032) (lf 23623090208) (lf 3522871))) (node (node (node (lf 79791760533807327459983364) (lf 3506539) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994736874783114616866) (lf 58829979607107) (lf 139104127639757)) (node (node (lf 46732801155093) (lf 14362386518) (lf 46732801155093) (lf 46732801155093)) (lf 101716973625493) (lf 114912791167120) (lf 16980484317)) (node (node (lf 10404224882845128286226) (lf 15435874321) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8389107765) (lf 122610379350219) (lf 3326231)) (node (node (lf 88521290514576) (lf 139651399532616) (lf 88521290514576) (lf 88521290514576)) (lf 46734412128323) (lf 127558718357668) (lf 3506497))) (node (node (node (lf 1679533) (lf 3473779) (lf 1679533) (lf 1679533)) (lf 7315365933) (lf 5167996997) (lf 7449927727)) (node (node (lf 47830433718291) (lf 1105937) (lf 47830433718291) (lf 47830433718291)) (lf 105015777091735) (lf 186922681532436) (lf 140203706269886)) (node (node (lf 1946378261) (lf 119856968712216) (lf 1946378261) (lf 1946378261)) (lf 1564735) (lf 1135028616763637916) (lf 3457315)) (node (node (lf 93469629776035) (lf 15302606938) (lf 93469629776035) (lf 93469629776035)) (lf 56629748359235) (lf 130857454854342) (lf 3490121)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (node (lf 56628003266595) (lf 139654889193596) (lf 56628003266595) (lf 56628003266595)) (lf 8486466157489704943750) (lf 61030076801099)) (node (node (lf 139273) (lf 3359103) (lf 139273) (lf 139273)) (lf 16040452267) (lf 7449747535) (lf 1144045712428351662)) (node (node (lf 7896026205551422750854) (lf 15435874311) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33539064422427) (lf 14564384967) (lf 3547567)) (node (node (lf 4228128799) (lf 109963377180726) (lf 4228128799) (lf 4228128799)) (lf 140200551833775) (lf 140202699612367) (lf 3522863))) (node (node (node (lf 1613957) (lf 3539297) (lf 1613957) (lf 1613957)) (lf 162730271342600) (lf 128107668906181) (lf 130857655943338)) (node (node (lf 10403094675) (lf 10201636888) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 16040845519) (lf 16712016089)) (node (node (lf 6789122479188201341064) (lf 12482723857) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1548349) (lf 136903761928345) (lf 3293455)) (node (node (lf 12819095703) (lf 128655343566906) (lf 12819095703) (lf 12819095703)) (lf 6644342851) (lf 7181492323) (lf 3522875))) (node (node (node (lf 368657) (lf 3285391) (lf 368657) (lf 368657)) (lf 129205167038635) (lf 129206509478091) (lf 1135037413930598604)) (node (node (lf 99516071190675) (lf 1867909) (lf 99516071190675) (lf 99516071190675)) (lf 101167217803412) (lf 1745091) (lf 139104060407996)) (node (node (lf 120407194837147) (lf 16643981329) (lf 120407194837147) (lf 120407194837147)) (lf 103916399665325) (lf 14967070923) (lf 3473689)) (node (node (lf 2617548835) (lf 126458065109076) (lf 2617548835) (lf 2617548835)) (lf 125907840311491) (lf 61029808365639) (lf 3195205))) (node (node (node (lf 647185) (lf 3375481) (lf 647185) (lf 647185)) (lf 15906218155) (lf 7315497029) (lf 61030076833871)) (node (node (lf 47832446984211) (lf 12080021511) (lf 47832446984211) (lf 47832446984211)) (lf 104465954168982) (lf 14564368533) (lf 2081020)) (node (node (lf 4093878293) (lf 136349643374616) (lf 4093878293) (lf 4093878293)) (lf 8523341883) (lf 6376087631) (lf 3375401)) (node (node (lf 3557138469) (lf 138553095848026) (lf 3557138469) (lf 3557138469)) (lf 56630687883331) (lf 130857387475110) (lf 3244363)))) (node (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (lf 100617059360931) (lf 1477224663142154308) (lf 13355938164705535475754)) (node (node (lf 1319057) (lf 3473791) (lf 1319057) (lf 1319057)) (lf 8781505959783715651750) (lf 6375989319) (lf 202317522370640)) (node (node (lf 18143619751945) (lf 16643981319) (lf 18143619751945) (lf 18143619751945)) (lf 11584834534455804051482) (lf 14967038103) (lf 3227913)) (node (node (lf 6375596059) (lf 15302311990) (lf 6375596059) (lf 6375596059)) (lf 1144019321196298398) (lf 1144036915530088654) (lf 3473717))) (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (lf 58827026571307) (lf 7969930299079227113608) (lf 7315742765)) (node (node (lf 1269907) (lf 12214902838) (lf 1269907) (lf 1269907)) (lf 33538661720085) (lf 5436465225) (lf 136904768684216)) (node (node (lf 7969822190145161576584) (lf 14227767313) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8389107771) (lf 1117012018962432152) (lf 3195157)) (node (node (lf 1318945) (lf 116561655005256) (lf 1318945) (lf 1318945)) (lf 13356277955) (lf 7181459491) (lf 3162431))) (node (node (node (lf 1286289) (lf 3441009) (lf 1286289) (lf 1286289)) (lf 129205167022243) (lf 129206509461699) (lf 1135037413527748780)) (node (node (lf 117108525703317) (lf 15704563818) (lf 117108525703317) (lf 117108525703317)) (lf 34638307680279) (lf 1761427) (lf 210015244501054)) (node (node (lf 120407194820755) (lf 17046683665) (lf 120407194820755) (lf 120407194820755)) (lf 139100906021021) (lf 139103053766869) (lf 3195163)) (node (node (lf 3422871587) (lf 139652204838996) (lf 3422871587) (lf 3422871587)) (lf 125908377215173) (lf 1612349146651181126) (lf 3162439))) (node (node (node (lf 9961593105864873607174) (lf 3473785) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906349229) (lf 14832738507) (lf 110621361574202983892762670)) (node (node (lf 84023517546408279781031942) (lf 12482723847) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101717107974297) (lf 121510599237829) (lf 3187075)) (node (node (lf 12684861595) (lf 102266661453876) (lf 12684861595) (lf 12684861595)) (lf 8523341871) (lf 8523604055) (lf 3506473)) (node (node (lf 125906229436579) (lf 16644866168) (lf 125906229436579) (lf 125906229436579)) (lf 98531217821735768159698950) (lf 136904835899593) (lf 3440973)))) (node (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (lf 819750800901554310) (lf 1477224663142137864) (lf 131407546245323)) (node (node (lf 1543675923) (lf 1105925) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 14027448519) (lf 811059)) (node (node (lf 1261025489527668744) (lf 17046683655) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 105016045559963) (lf 136903762043093) (lf 3244301)) (node (node (lf 86441664369572614550798358) (lf 138550679928886) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 175926021685280) (lf 1144036915261587614) (lf 3408183))) (node (node (node (lf 1368199) (lf 3359083) (lf 1368199) (lf 1368199)) (lf 58827026554915) (lf 8560262142083443753096) (lf 13429788191944845393964)) (node (node (lf 29139004465171) (lf 13422862408) (lf 29139004465171) (lf 29139004465171)) (lf 11363464594523139899412) (lf 663629) (lf 25502392380)) (node (node (lf 32437673615379) (lf 14630469649) (lf 32437673615379) (lf 32437673615379)) (lf 68723570860077) (lf 1558297154224209946) (lf 3162391)) (node (node (lf 2214830105) (lf 126457259802696) (lf 2214830105) (lf 2214830105)) (lf 1630403) (lf 128108474179749) (lf 3375425))) (node (node (node (lf 1417349) (lf 3539313) (lf 1417349) (lf 1417349)) (lf 1417261) (lf 1053955576194228418) (lf 7449960527)) (node (node (lf 7822230218758660702340) (lf 16912523388) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1396149973036711958) (lf 1744981) (lf 17114718431)) (node (node (lf 981871590655615122) (lf 102264782405656) (lf 981871590655615122) (lf 981871590655615122)) (lf 1135011022429913260) (lf 139103053717661) (lf 3440925)) (node (node (lf 87650737709102135901454371) (lf 128657222615126) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8412670170696942895236) (lf 13208364209366475784230) (lf 3375433))) (node (node (node (lf 1302663) (lf 3219847) (lf 1302663) (lf 1302663)) (lf 4228243499) (lf 14832738501) (lf 140203773485263)) (node (node (lf 118208171548823) (lf 14227767303) (lf 118208171548823) (lf 118208171548823)) (lf 101717040857240) (lf 52232641372183) (lf 3260675)) (node (node (lf 14832378013) (lf 119858847760436) (lf 14832378013) (lf 14832378013)) (lf 69823216705591) (lf 52232909938767) (lf 3244331)) (node (node (lf 1026919682631049348) (lf 136354877866086) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 127007486189767) (lf 136355080077512) (lf 3473749))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d56383888316412d4e06384e28def1c1c4418a1c8deb1bdc37a4b5187da14025a6cb4d10f12d3e4458b4d953e138a5a5c0c705752d2621c893490c321843504b478476090c2a0853d027a0514223844314591b661b786d88fd721f43f54361877211d41f0435f86c2018c1af4b4583c20ba41674b4388fa11ec2e14b41843217aa59fc47f07b52cf623f83e09677011408f4a378ab628da593c3ff0bcd1e4e593879296732b3c35247e590b61f92549ca930d492cde31885c2966b086c1784b338ada169a598c3e30bdd2cbe1bf8aea965b2bfc4384b2b952a21c2594c8c1164b2a945584a8395061062589c3750da92c0610085e8950700940108a8295ef1c44402850095af1aec557ca8f110129e629386b68e1718c434c441991b22c0420c88b1000222b401280230e1614b429788c1117a2ac453c8af710021c1c46e870d104a1ba43cc88e1058213045898577073a16aa385cad7116a2abc20c88b10d6e2c9437488e101c6009401082ef05e20d9c1008b0f117a1c2c1174ad7883222c40128023053a0af43c887930e221c1c44787710f822c8c56b88e0964f22143b84aaf883222c400088ad004a008c17d86b1116a0a7415e87910f261c44383888f0ee21f0456b88e106ea2abc36a8201041619642f488d095af0094010822905b61ba456b83a0964715dc58f4b0191b2000445688c50a4e2c8c5804b2595ee2372580c4cb118229e438387e1004e008435b8b0f160129e6013802314f12bde1a3802500462bda591c001115a1064458802500460bec45a829d057a1e643868801004e008c26584e911812c861a386be963f0dd436b4b1d87da2c6e2bb8aeb163329d42804b1790ea202258ac577162328fc28047fb9122201220ccb1108321abc00088ad05fa038c453889f004a008400f82330ee21c1c3fd8ab11182036409a8b0f0095106600088ad05fa009c01086b70a5a14bc46088bd156213043fd87070fc2209420c84ff0b452c4e29688c1156228f45754b11918a009401084cb11822ac43fd87070ee208ca587c5f711992c3636886ee8f731cb442787b88f6321fc3d84b0b8b5e2bf61f685d695af0d1c46e4aa1804a008c398c29d154100060008ad711b1123e246848e8e0b01dc382873095c713042d547e7906622443ef400195fa03ac07480e300011dd62b685408e17009c010876f0eee1c44386888f0fce1b5c27f841a800307140108023023e1d3c38587750e9a1c2441387490e22223c45a8025161622c4571834711ba1ba447085770dae16ac36983770972198c0008228961700940108a71040208ba56fcadf09d12c263fd888510492c1e1db840a960b19cc3694b01917a130420f4afd95fa2c044604b0385f21ada580c027004600840e2811f0e962bfe3838a7895fb132c4624afb838a047a3bcc70f0ef11dce43a877295f306cc148839895ef0b0457aca130d7d2bce31886bc95e30f5c2e14a1394261e52577ca130ff92bb61c4832695d715dc36b4ad7838a2b5a574c4010bcd2b5e011802115ad2b9e3698ae5951e208a571c0250046008408f82c115b21d2a570c29101152b7e3fe85ad15bb1c244134a3d947a223a56dcad90f81123e24786d295b322143c94ad78d52047c43c8751905a1d4256ac4010a352b4e3ce8ad191221efa567c70910e51d5643e8754959b21cc43a87c295971b5c24d86d48eaf21fc3ab4ac98a0212643694ac786a60c9a562c5af158721dc41c85d895830be41774abf866e1afa55ec70b0ee92aee3268068957321c455bc88511052ad638388830d7d2ace28f86b69563009c01184e4955f0094011829d057a0b74556ca290f212aae3838834955315c436b4a7b94f608ba3b6c76d0ee92a9e52782b88f371c3c3cd4aa58ff61c1c551c8710d512a4654886a895431aac43888850f260af254fc70d10012a7615e8a9b90022a664168798952f1f8454ac8850ff52a4e36a8a9190de2a3e448888e951b0f8c2f54a8b8bae2a26534886e914b21cc44ec87510ad1db642d887680032294000889d00ee0854395886d0ed91ea638887a8950f0a7c542c02500460af2541c23314f729ec3ba4a8187ae10fa53fc77714fb1c343f34a7b8e1621dc3564a798ff6139253bc3f10a02126c2eb4a75901221d444a4a738e561f6e43687da8aff15fc1f88500949f1aac527879294e30be41784a6f880217d42f547818eb6213c3c04a6d853e0cf415c4a6b8f2229a6448883294cf0eb4233844907961fac43e87cc94cb171c2e2848107b529762568a5c94c71a14256808a94c3095c3174a5f910220fe448883e94bb0a540454a5b8402079a52cc22b14af20cc448876e94ab0bd417682fb0215294e1e184e094a3215c34a4a4f910a21c2526c0f101de286a525c7a31073216c41c4a498172138a523c38d0b2a1b9a522c0eb05bd290e10582dc948314142718a3f900a28f638887f8947707ec2e44a3989b6136400e4a378ab201a251ac357144128ce314862f04ee11e4034472983d2079a38ec7290df7015437d871c9463196c2ec46f58dea0022517c45b0c5928b600480550dea21f438d4a2b8d560b744378a2991221e72513c8050e22289643786a494470f8c2804a218c92191c0344a1f86fe1b5250ec3470d79286e10882131433002403b86f910fe1ca250bc72900ed285635d8a138e12221a508c3b90c4d) (q (ReplayFast.packedGroup 6 0x13ac4a484fd01360254474807d0d9a24d41f6888f12b2325c2bb8c5c911f1ba461847fd98621ba43fe4809882e2a5c27047fd992a13ac618882b0aae24e45cd807b115601f402d89590d1e15dc36386af18ee22544478b4910ea22441e18a1107b61ff4404882309d214bc28285a70226249263bc4eb1292198c5cf8c949873038c0978924973725244a6865b0dd225642bb86d3111e22444118c970b4e24d42978b9a986b0a745224bbf89822e86318869c94ab026c04a83e307da30e251cc04508391b362fb843f087a0f3420744eb98621ba4275882b186222ac4748a390a92152c36689311742155c02d84d907c2136c64a8bbf09fa01e44ac857716922cbc36b892d06ce086c52a4b498136025444a888f10ea224440488230a022fa41f18b488d9b095c31686cd06552e862758bbf1056325445588e9186a25542ab86411272170c2e283c309c21fe4448888f18ee196433c8ba098ef31dc2f44c359056015c02d86b918692a062948a80994321d43fe84e0993f2bbc2704c9d90ea1ff264dc4e1142b28543fe4c998d261c1c42a4c9792b215dc5f444eb89d62efe2f8894489d725342758bbf186131de0f08a38977f325404d80950dd2256432e85770da62254447887511222024411850117d20f8c5df44eb98ee015c02d84eb0ad131de64a86af129a01ec03e86e912b21a342bb865d18ee179a64ac82b09a624f23a6c8750e993216642889699270bfc35b4c91853a321c5904c8f818e32365a78b208fc721d43f14c8b82da169a644c5af0cda2faa643c8870f420b7a3d3c7cb0f4d321641c85d699071a8c3794c818cb218a263fc6590d25312e32d894c980b1304439c1c50b5920ae02b805b0ac6312c4a0809b012e02544158951099624f42b68add0d4a21cc49a886f124a224440285010a0a0f8c0718c0498430fb460fc5010bae20e44054bf998da1f12415c82b099624f2415cc2112821ba44ac85710d96312c4158c1f112a224c4478875110a224440488130f7e150409d8bf917d224d4511809b012e025421b843d09f20e9435881391735307e60f8aea905715c4412882b110a20b440988990a822bac09d8bf898eb31d44434c7d96b62afa63dc36705d931e62f885e898ef1b4c1f18b1898eb21d44048500950317dc5404bf986ce0dbc5fc4c73944e140260fc36706de307c4984a81813602545404c71912e31be34d8c6d90b62162635c3ed0982105a634c3c108b9319e374868c98cb0f0c595c6a516561382631c5f315e131862b68c5f87da2fa462ecc1b0a012a662fe85c29003200454c82ba98b70dbc36a4c598cc60fb458c86d298af03ac5e0837517ae0b7a62ac01700361372629ca290ff1314634f82dc989f0b7c52682dc8e571cac03b4c4d87da141a625c05700b613ac2b14c49904e2fa2439c87310ea209c623c56d17d931162b88bec98872b942d34c418b5a30fe416882a987b15b45e84c3b8c661aea61cc437126930d6266856894bf297c30b47078e0e30d261bc303059930ce61983270a962f1255ccab90d8930d644186ba98671b2c618c05b00ae15a4617c4cd0acd30b604b809505fa14b46094c2b95ea0ae2614c1c51782309e60d85a6980b30140984c25867a1afa611c0e30a09308602d80570acd307e5e28326983b0cbc35f4c1b8ff6208a60cc693182f223c60ac89110a5304e06c813898232abc3694b5796ae1a9a5accb590d4d303e2d38c0d8d7e302e55b88249813025c04a8101180f0bec09b4c0589f210da601c65b0b5e175a600c29d05711c36386882a97ff1dcc4134bfd873a169a5fdc30101b20c0a5fcc32712611c2641b8709112a1b4a5fbc5f10d1d29ce539807695bb2fa456e86a497eb026c04a8bf3880217d4291843c97e3148c35b4bef8d4e25425f6c1c50b4d2fae10585d897d313042d14be785f62492555c20b0d421764555886297cb0dd458f82dd17c722543d0c8750f412f8644a8bdf90ea20da5eec899153e13825edc0c716992f6619883168e1b2e4c386885c97af203441687a497ab201c442886297a720942d34a3f8a0228fc2704b4d969a1aa25e8c1c50d522f3e2d38add95ba21ca588cb1109c52f362f889491797082c1184bc987c610da5e3c7fb10dd2f1603c8057178702dc0af4bc181d614125dfc43d12692ef602b88ab01620382388c7f901d61c44402850497771ba44aa4bb98cba1b4a5dbc4e312712ed626d815c97670f8c21c4bb1910e1aea5d7c21b0bdd2eb610d85ea975707145714ba995ca1b625d3c36f15511f2652782c08e1f1c3c3e44ba58cda175a5d1c65d173d2e864ac8b9f8aee1b4a5cecb9d09c50e7e0e2839e973b2bbc3614b3b838a2cea5cdc1c512492e6615282de972f0be41654b9589821a4a5c9c4c10d392e4633685d8971f03641684b8d81d62e2e1b482de971318c43674b878416176a5c2c0b909c92e0e19781c517031ab443987090f860e9a3cec79d11221d225bfc0b9059d2df619782ca913b22743a64b7b8cb2179a5bcc36705e91be643f86f896ef07141d34b7583861c7638e807684c7098c1d04b7387c6141a5b8c0eb0a0d2dbe13183a696db1f9c20b4b6b853a0b7a5b4c61d0c2e11a42244b67837a0dcc1d24b65818e13925b1c33107452d8610085d896bf0a7c19882b88e371c6c02a4b5d8d7e2d6e55c86a896b328544394b5790e2) (ReplayFast.packedGroup 6 0x195a478c99d10c2079417648ed8b9221fe0f1887e91d3256c17d897491cf034c46fc2cf059a09cc0fe48cb8a5222ae2fa86b691470da41d0489f8a5222462fb86b6910b189c137862e90ff09ac0fd487d854a0da410582dd10eb2b4c1d0486d841608c45e0804690d716a4434c8590d390076463801c90cf230c4334865916e2192431c8df10c5218646d886090b7238c42d484f91ae213a418c8bf106120b6459882c903f22bc40f481791a6205a409c8cf1025204645d8810901b232c406408b9156022a3fbc8ab0fed1fd645487f4807700a401d4031914200c23dec01f0f79012e014804a809300a40244047811e00cc023408b9146022a00ac0150115004e009808a80230044045401d920a0072433c9010039219647a801c90c7247400e48619232007242dc9210039213e48a801c906323f400e482d91e2007240fc8ed0039205e488801c9027243400e481191f20072406c90900391fde474801c8feb239c00e40818102007203fc07f00390106020801c807f00fc00e403b80760072018c03100391ef644f801c8107020c00e403d807a007202ac7bd00a900263de80088e8f1ef43a347198f7a1c6239ec7bd0e7901de40f80768e03207c3804721909e1c82381c84f0e051bfe42786fe8fe3213c3f847d3909e1f4a37ec86d0df91d0e43687428e7321b439c471790da1c5a3f6c87f0fd91df643f877c8ed321fc3b4473790fe1cda3dbc87d0f6d1dee43e877a8ed721f43b5473f90fa1cfa3b3c8750ecd1cbe43a872e8f972214431475d910a1d720b8c88502e11ebe44288128f5722143d5478f912221823c6c89110211d863e5876084d31f2c134472d8f961cb2055c7cb01551e2e3e587ae8ea71f2c3a94789905a205a3c3c82d10190a1e42d828683bf216c0ef46a190d61a823c2c8690d411d9e43286a08ecb219c35045b9906216e2238c7f508e11d8e3fb8470850f1e3414347618f1e0a1a3afc78b050d09a63c482688ebb1e1413447338f0e09a20efc76703bd1cbe3b281de833f1d8c0cf41718eba05c2396c76102e11c963af817081571ccc05540778e5e01da390c72d00ed015639280548e3f1c7c02a47038e420152004c70300111c0638080088dff1bfc00446fd8dfa0022526c0351499286e01b8a1a9a6b196c5854cc38082330a1cbc5f3072d298e0208a6281eb00d407a40cd804603320f8c02503e103de01a80f681e700d40794215806e08521f9c03907e50fde01c83f687eb00e41fa43cb804e0f2a533c02714cd011e01080468197008c0654c098bee2fc259fc52718112c1e0208b06967b00bc59f44c9805e2cf2263c09b098d103e020840e88130104204440d80821032205c04108150f7e01783de809700ec02544c58136132214cc09b0989037e01580de81bb00ac06e40e18056038204cc09905310a6e04c829a8393025c0e44049807601220e5c097039529760208a5c821300f4084410b807a042a086c03d0219089601f8224843f00fc10f410f807a043a1edc02f07b507fe01681fe838f025c0e34223807e088a110c03f04410f8601783e087bb00bc1ee41fd805a07f20fdc02d03f533d60158cf4994711d46514361805e0d82699c2e304022dcc2f64d318c861712697c1850ad234b603383649a5722545754d29880e17ba693cc170da9349622c86269a4717ac1008d2185ba2f8c36a4d1f88b219ec3134d1d88b212c2422c85b10892a361008a8c9a372a3c5dc479590ea1e5268cc5811395210644288409a2f0f542e54d158c86189c23a85c295732ae43544d13835a0c9a688c24f06491c9e39380769a1f113c3134d0d84de096a685c28505060b721c0c3810afa1b5a391c055103e1c8a684c5810a01341e59c88569a0b18cc35e4d038786105a680c4c118322e7a42cc85910b620a267fcab7100d334e669869299fb2ee467dcaaf187533e607182e08f731ee403b46f98df200223e8c86d0fa133de12a83248f9f21fc3e74cf5815e05d40704cf383ca0c92678c25b064933be32c8ced87c6179a675cc170d29220e318888299d303ac4b14ce794ea2f02672caaf0d79220e44288830d79338e135832499c319643734cdf842216cc2ec4cdd8ae2336e33686d299b3095c1924cd78c66274260ac1b70b552a2654486a4906730544194cd58d2a334e35e8cd1956e2152667c3d50b853336196832502ee28ca665c0770e4e1c4a328c6410c51193e32780670ca11f5e43e87d6906f21d441b85d89993086c17a4ad180ca018c329439787fe17aa1cac397010a0e52402cad11009331e3528bc70a11322e443882719161afa662c3810b0e1b5a642c69f190a1b525e1c32506560e1c5e14cc3870e2972660c28f04b532fe2af855d00d132f62ba85ab1977122c2804cb980ca019c1ae4cb785f6040465c8137085232da65cc17b038e06941774cb78a360bbc17886e315f132d60d983989967130432d86330d2532c616782cb03020372657c337135d2996532802f0b8d32b61528cab86d20b72431c8630d412b8601f8ae099530a7c14e898c994f24640454ca58aaa0f0422f472790fa1c9a651c3b908bd325e4f6852913752f563508bd50a0131de3738367074931760f7834305420ae2618c07701e61cb4427874497370d9c3734b49853e0ae2447c0e30a0d1ff61c482f489d713ac4a246cd8dd22562275c7fd192a))) (q (q (ReplayFast.packedGroup 6 0xaec5a48b4b12e607ac0f480c301720ce46f088230f7e2fa4025852f138d37864ab891f11c23aa43c788270b5e32745018de109c13ac61b5836d1431012e4ac8b77074e37644b981b702723a840254e9986623ac43c88ad90ff61f044518b77074e37644d08973036e14b475086b7121a271c2f881371406038c0808e9913c93ac61988b4903d23ac475a4eb9874e3ade387882e9d6b132c4f285c50b9217dc2f883c3138e280c2608eb387da1404749ce93082d3ac6198829f057602e426f895911c618c432586410c9a132c504806913ca059475887bf16ee0e9c6ec8973036e3a842968e849d630cc414f82bb0ff639245a481eb12ae247c470878f0a0216d42d783e31c8a1bfc50184bf0e763664066865916ee2fe434c4eaf8b4606442d64ead897e11bc3494eab83d23822754c5a3097e1c7c3c78ea78b6a1bf2752c1c30b4d3a8e04f80f49d4314bc4484e9f8b8a17242fb83da9d3b284c6124e9b899613346b14e9987da142274bcc251816168a74ac0931aa93a4e3fd87de9d2317c435b4e8d826a04dc0bd81c69bdb17d45744781853e1e041b7833107421f0c3e087bf0f2a1eac54782bb16920ce418b86d70daa2b2c0b381eb032e15c4335865d120e24fc6f68a168f033a343c04e8f8202149c09b48ab8a5e22aa603c1010a4e301a3c0c539053e34fc2be836f06621b541d0866b0cba1f0c3e087950f560ce415d8b49062e0c54050816703d61e02746c89b0e1e3a2e1b78e8986620e82743c49f05313a1648681389d071ce40664e818b9239fe43f862c9cfb21fc2e24e7b8192138a73cc36f1cef0cc41cf4b89865e2e2273ac13d0a8139ce3d785449ce3011420d4e6f843a17ba736c21705d939ae3d587c09b1700e40198d8b11f539a62f98ae89ccf19043674e658c821722731c29f1c49398611a86289b470a946d14e5f866e0e7a494c92900220054009882c9cbb044c2d34e5b832602940a44e5996b6309272bc19d0aea285a72ac1ef06721e4c1194a4f949e0aea729c7e5082d3946009886095432a8445a4e4f9116393661f85a69c971cfc0794e49813e141208dc4b70b55000601180210002046a723c7990ea2046a722cb490672390e0f58a2c9c8302942824e3f8792271a71ec0c309c52b2641c87648b0b16145644e3b8932140271cc58516322c12247c57b091d38de33189829c6b19744c24e33838a256a718c5770a0938be6cc840514c938b6393872b0dfa384438d4e2b83ca0962714c6fd03261d640a44e2781de1bd2712c3311bf5388e2f8887d140538861b489a09c3f20042714e1d8eb21d6c37e8e110e05386e04782329c330a0c1154e158d5221c454a8e149c2f0ebc3e54e158e4e1cac38d8e110dfa384e0618b4c9c230f1c2704e0f959e1eb26bcc2df1a1635e407a4e0d89a62782705c4e11c130f0c2e4448f891e168a703c0c309c938164968925167e24f23c0c1490f02091a701c65d13e93806291843e9bff16d43b34dfd98da1ffa6fdc0c7073e2b6c15d4df9866237de0de83a286770a7c19d8df581920aea6f9c015002200fa6f8c61708d218726f7c5e91b8f171c2e181e11b8d37b63ab877d048e0c6405081489bd719142e44de9808a107a6f3c4bf0d2537961058be49bc732741e184e486730a7c19c4a9d818e2a745a94de18786377e2f885c69bbb130432e86929bb7251c487871c9bb32ddc451897305f626826ebc4130b4537562da87ca9ba708241028a189ba312cc2d14dcf8e4e1f326e6c1e916bd12ee25d85a29b970f0c6e4c5c70b86371e13a81fa9b8b040417743398672370e0f782b89b831f5c3e64dbf898227026dec4c11b4d361644a8899193a2c5c6c287669b772c242704db9987e168a573c66315ce2fa26dbc3cb01961cf43ea4db5878636ce0f485c69b631bfc3a24daf843e006c0f08a649b5b29d43694dab8e1e226a6d4c5af1841369e2f885f7137d369639c87589b470dfc16f4da18b5e19b43e58d9f91261b4a6cec7350199366e25684089b3317c42f34d978a5610d26cac0d709f5364e31b86fa9b23038c1774d8f828a28b26c6c6f90e8203ca6c5c4c10839362604980910b55361e4ed856d13cd25064a080150022004c4064d85987e14046bd85a29b070f2c00487d49af70ecc24584e309c2030c209846b1af5360614f87ca9aff1e3441f8b470c2d35f637e87589af70f2c3e687d70dea16cc1fa4d798e861caa6bbcd391aeb1f2c4494d73807212441fa80090fb935c64bf856d12f935be4e5856d139135b64ef867913b935ae64e88149ad3285c39b80ca9acf285c6b2c7ed0895358e6b185710aee27626b1c9e50ada27c26b0c2a505b9357e124862a9abb164c2ca80149ab71284255843c9ab30da419b83a09aaf095c6664d55897e12e438e4d53935e0da418b4d5181d614226a7c3d90b913536147829303cd352e10c85ee9a930224253862f110a09626a3c96b196625826a2c4a1098d350e0e285a89a8312ac2074b918b5e2e4269dcd3b1a7f0dbc36b4d3d8cb6185269dcb1f131934e61bf86d69473130451c4d37895e1a3c2cdc0850b3d165e2cd80870b2d2486041807f0b3d24760d8810a92332f5c170491587a610da488c1b1021d243604a804a921318cc4fa490592ce03ac4ca48e7802e239a480cc25130123f62f485ef084e17fa47cc041007e17ba47ac627110a) (ReplayFast.packedGroup 6 0xb6c0e78f8c9f2f1aa456683a29f2b06dc0984b6386d22d8a045c28f011619fc12d4f938cba1b527c8c8b709fa0a74007800d0016038c08781a905be06bc1b48f8f864e20427c6c3e50df1315e005800d001e315c4308bd11f1a219c266880d0ada132c00e4f8d801e00340058c5717b621826a8c56d1781315e45b829d001e00340058c5710c637ec6a888669bf70d1c0638f829aa322dc6fd837306e2002c006800f18ae218c1a381c5185e132c29488c7117e354441384c10b59046e2ba811a9aa303ac14e88a91142007c3ca87a1162e3b9c15c82e107ca073c37c8e57142e0fa46a84dfb801600340078c5710c60d1c0e288b7053a37ec1d188670f86132c3d08a45118d315e005800f001a315c00e8f390dd2238c0e28f890b4e3e2e2b88f849f1320bc7c3c70f07493e16269880c9e7322dc1ba8f3898af22dc14e800f001a002c7c28867099a20342b68c571e713e1645b80eb038a031c08c874b152a2d4a779c3431de52006063880116a53e0e15d87951f03221c5904c2f80ba01846178ee29eff087c2f74f7d8142051a5e3cbc70a0d3dee2b886d70a820d9c09d83268f671c0c3d94f7985be2ab655682ba9eef03c42824eef818e3bba7bac6a70f1e21ba561c20b15861a9a555c65b0b5e2aaa7b9c3671ee315ac3734df986da37e20b6c3a502da0e827b7c46b09c13db67b583a302d6138a7b5c16f09c52e265c483a09ed331bc43b4f678cb21b6a7b2cd0b0d293d8e19b86bc9ec315b45f44f5f8d0a022a797c02f005a3cba7aec2550c513d6e1ba82dc9eb31aa44304f5781c606dc0974f5594fa1f1a7a9c05d005600a409c813501fe071a7a8c20b04553d3e1a3866319a93d366368b929e97221c35e4f498f860e827a3c139026a3d160d181c69e872b945f44f4188763a1c21f4f3f838a2d4c58485a69e7b1ba44314f3b8bea102279cc6e911c53cde4458f35987e21ca799c88b1e6330fc5f64f2f8c623cb62e488ce9e571e3c4404f29825e1acc0984f27836e169a792c1ab07253c8e75b83a29e43069c0e34f1f8c8a190c0344f1d85fa3c6e06c82cc9e330cbc1684f178fce10725b8c20b07da01145b8880b1e2b2af41184f13877e127c2074f1187de0fc450c4f0f86b20d6c0344f0d86d20b7c785c7a70d413c260638f0790021392782c3b7081d3c0e193826d06593c0619b887c9a0f341c3494eff84fa07541224efd864e0cac1468d0c990f0dd414e8c87143906fe1a581bf074d3bee16f8ee906e61c9a77cc69f05713bde1c4832498f7080463d4ef585f20bb2779c0390df60672778c8330d293bbe19e8e1e9ddb164c34186e69dd706a4084419d892e067450b4ee985be0a0417043e587ca141a773c0bb05460aea518c5af14613b96009801500793b8e015802f09f52c1e2568b069dc3024c047841f12653b7e0638a4e9dbb074413082469db7038c51385049db3030c37e4e478046008420c8a851c8e22b276bc11d1dab1d4c4074ed391021e3429e4ed18f162232767c145027a0332766ca9f0f093b2e1de84a508113b263698bb90cc627f2707c3151c1e1a9a5c2c3c317093b1e049869a9577192c55d4ec58c8200b401785c89d8700e401a85069d831c9c38980469d1f16bc3e54e1d8096262c70e8e8f1d7f0dbc36b8ebd91262adc55f4ebb8d721bba1a0c33f06821c6c75ac63b0d750d061a086be867f0cfc754c63d0d79393e58b8c9d0a0a044c2714e1d8096262c4c48e4f1c3a3a3e2b885771c7d3966269897c9c3b0dbc36b889718da38742608b930d3618c432c865d0cc626144c1862910fe260472ac5f10b8938761b786d711361c3c1d281bd07420ccc19a8e5312b6225c63688950ee6249c47788b112f2387434d84bf1aaa1bec38a80470462081c10488e91156260a70ece1d1301394e0e283a49c9f012c4c3898b0d5221bc547836f0dae2bac2b88e3f92fa134c4bf4e2384163582102c5b3040a176270ec6590cba198c4c289831bc319042f981919cfa18a2025c781032227ec74e8e59141a012c4eb8c25110e0cf453681e9193a0a7c15d80c30676255c48f88e109c21d9c1e183af0b8e39142fb8e3e80973a6c72c8a0d067a0a7c15d804b0a5a25cc0e28dd99c9e3092025c0b9067a3094446870f009530562fb83d70b8d06463c08a0f0de227ec60a833112ae247c4708de10f221e6456c87fb153e1f044518b77074e37641d089a112e606dc0e1819106d63a8448689c71d1e27942ba8e570e561d0c74d89d71c7a138407983c90a0e1bec20a8e549bc30cc45a481eb03d20a7c15d80b9067230544ab891f11c23a6c4eb833b1696030c4b98de10f861f043df8c9d0f5638747298a090c8217143588e230bee268448681010a4e04d2729cc9d053e0aec061833b169207a46ff878f1c8a13842d783c30792369c2e34e1d91c2255c48f8e1d1ac6279429c85790aea05247294e9987da105a729c31706d638b26f0c957123e23841d383a1009606442d0836b0a5e149c4e389e50aea395c71686fb0df21ffc1e483e51ca530564fd8331182a1e5c3c88ad918da1fec3e088a316ee0e9c6ec89a112e606dc750890d138e130434d86591d1e279428083e307da36645014c1586622d240f4829f057602e474c89d7169625cc6f08a090c82171435786b10bee012c48689c70f8e04e42608c3f1829378619d8331053e)) (q (ReplayFast.packedGroup 6 0x22bc015802901563ca208dc6b3025d02ae001808b118e0abc02f805d1f4e3e4200fc05f00ba071c0d281a11f61000e005800f001a022c4638c57115e00ac01488610d5221e461f8003003e219c0558131036e3e742d340ab8006002c007800d003e219c77188610116231c354886f14520abc02f805d1f221b2c1b2401f8016003c0068c2f10c222dc04588c70d5221bc514887b0e1e000c461811b0ff621c456c8a95053a22a4450801f1bea052c17085050a0e02ac72b84e3018613847c683c91de60ae20a5c08b118e002c007800d185e204443088b70d5221bc514887b0e1e000c461811b10f230fc62b88af005600a407180ef05b604c40a58f26918722dc62b88af053a0174015802905be038c7968130823722dc62b88af053a00ac01483711dd20e940718f94800722dc04588c7001e003400588610d5221e461f886f0ff628a462b88af053a0abc08d88c3060232f400183711eaf081c16e4003916e0a7404588c70d5221c456c8dc31bea21bc5148f9910f230fc54a800b001e003461788111152228400f8a171c2a1bec00182031ede0b74170814b0b4532f601580290aea32f47ab85049b870d0c6e14ce187160c92406c3430741052e1b386a910ee20e44388a951152228402f800f001a002c2b5856d09fe395c40684e10296234c3738f5f0d0a19e40ac825b0659052e450801f029616cc1d786f8829733842ef40ab916e0a7404588c70d5221c456c8df510de28a47cc887b0ff62a5445488a1003e0b8428285070ada395c2ba87570e56052c3ed80ab09c20eac50d83f48157030c055411b98ae22bc29588bf116e002c007800d1e7a0dc404588c710c21aa44378a291f3221e461f87fb18ae22bc15788a9114200ac01483011f16395c50b83e902363d5c2844f8b855e0c04005800f001a3cf41b384df0116231c43086a910f230fc39b8fa91f163e747524fa98016003c006808b118e2184354886f0ff614147cec56d099a20327c5c8b70116231c354887115b2002c007800d185e204462b88af053a0174015802901c603bc09780cd038e068415d832f064d3cf645b800f001a002c43086a910f61c3c4378a2918ae22bc14e82af00ba00ac01482df01c60c040978f2d836e071c0d281a11af132461a281c31f2d30be45b8c57115e003c006800b06d20cc46488867185e14b4430838187021aa2617c00b001e00346488867185e3cf44304c2f8dd230ba648c8b706d2315c457802b0052003c006800b09be3cb479e88db1f16218c6488f9d01c63e545b14f8b9e5a3eac79ec2af00be0174183835d066222dc1b4808b118e315c457802b00521aa47cb886f036e28a47c881309e5b003c006800b1e5a1aa446d8f3d0f3e2adc7c54f3d98ae22bc04588c71e5a1aa446d852f117e22dc1b4829d001e00340058d6105be03bc79e83311152228400f8c25110e22044468c9d0f2a1d9c3d4870f1eda13845a481d9062a0f241e2826114593e2e3748c2510c53cb645b83310a1b0da41c0c87b0e1e0e82045cc57115e22dc007800d0016143429388610d5221ec387808b11760da41988b63036e3eb2045c08b0702068462b88af0a1a149c04580ff055e00ac0148f528703022c26588c30a1a3cb41c6838111c53cb645b8327065e3e2c1ba8f2d11c53e2e62b88af116e0a74007800d0016143429388610d5221ec387886f145235e416f81b71f513cb662b88af011603fc007800d0016143429388610d5221ec3878595036a06dc1d3450d98ae22bc04580ff010a22dc02f805d005e00ac014800f001a002c0168131036e3c840d281a10a1a238c3738f8b16c62044196825b0c423cb27c5c08b18ae22bc07f8029005604c40d2850d11c6002c007800d03420abc3e187c1159e2adc7c788bb184a3e2c4314f8f80be0174007800d00160c9c1b28f8b8dd23d626bcc8b7001e003400583a316c60cbc7c7450d98ae22bc04580ff0996230c005800f001a00a4015813109a620340db8189116e0a74450801f06ea15c458f88951126226c3ca87a10ece1ebc3878df505be0b740ec853d0a822d8c1da80a51afa051a045c00f001a002c04584cb10cd0e0645b837518ae0e02045c8b70116238c1ba8c570702002c006800f116e022c471837500ba071c62b88af053a00ac014813101c60b7c3d088951f161b5a1c0c4fd115e0a7445488a1001e0034005852710c21aa4709886f151e28a41c086d5159635e2045cc57115e01740e3850d01153ec61938fa78dd20d9279cc2550659143601580290a1a145c098408b9f4e01740e38f39065e022c7d586a318ae22bc45b829d055e00ac01486a910de28a416f80e31ea70c040974f399f4e01740e38c57115e0abc007800d00163eb41b38f390dce218432c8fb106023d4a7d8c6a70a4a22fc7d7c4c11ed13eb645b829d10ea3ea416f4fab8dd2236a7d4cc57115e0abc015802901c604c4097852706013e9e02e81c718ae22bc157805f001e0034005886306ca022c7d3852716ae21827d3cc57115e00ac014813101c60d1c45b829d10ea0b7a7afc6831ebd022e45b805f001e0034005836706d22044192808b0dcd3e965aa87c09f470a2c3144fa1852a0e6a7cfc25507160cb27cec00f00c200b43e08ab7143a18c474f88ce9f37096c1954f99853a0dcc07882de9c8707bc7214df5868a37d27c6c8a1003e) (ReplayFast.packedGroup 6 0xb2c2e285c703021204803c27700d121463828850a00b0bf4024500389b613644325001890606140344fff925a004c008801510c93ff64d98cab133d3fee2f485e707f6086c0204ff991660a9c37e4ff781a6036c0af4ff581923a947f9cb0909c51fc622587f10eb53fc605a891c9fdf249400980150022207a7f6c29d05b93fae25f8fb69fd30bb417881af02153c4e21f8f1308753f9e05880de9fcb196c4c24fe39d12269a7f0ce2305ba0b7c10580eb12d53f7e4c1897510fa25da711c9dd1c46269a7eec42f16793f6e02c805707120d727ecc2cf016232c27ebc3ab0a013c3e03d807900fa1334280856d1281000e0018f0e9dcb000c7724abb80062aea78fc0031e3d37ce0018df29aaf000c6ab408180060202490c003124101fe001807e807b000c01e40838006020a01fc003007d0106001804091f3000c47c4cbf800632fa666c003199932c60018cb0946f000c51b4a3b800628ea034c00300d128ce0018a329443000c5104a35800628d27eac7cd07953f4e0c2817906513f4624083dc9f9f196c6d44fcd8d5e37227e5c5810da53f2623a845c9f8f05dc0ae4fc584d609627e1c17902bd3f0614e8aa69f7f19e42f74fbd8c82204a7ddc1fd05a13ee62c383790db53ede2bb85a29f6b141c24b85049c33082470c85d89f67000c01f803d053a0a7c43287fd10213a760758118919f3a7453640038006233a7d8c6050a793eb633e8f5c9f57189c7d4c4410a793e9e38783a69f4706a40854f9d8b022ee27c8c7c116ed2c0632c8b009f1f0fb47c6c56d0a013e2e07182f49ebf0cbc5bb47b98f720e0a2c1c0e90b0614127acc6b1087d3d3e1a586be9d8b041c17a4ddf84f60882617c22105263e8a46dc66d0da9235e259843891a7160428248bf952a138202ecc0b164100be071836705dd00b62c086d680572ce43e1400f8ada1412006c67f0b1e1b9a005c0fd0609000e016802f0056172c318805d1d8a235c007800b001a234c46d8ddf102e196c001869491771c3c401402b801a234c46d8ddf0bee22fc007800b00ba3b1446b88170cb6130434d8003801a002c00788d311b600ac4168ddf11760d9c02e8ec511ae205c32d800310a6217c547870f1d1220441c48c2e9e5f0a441104ddf805e00b46ef48bb805e00b445d85c691c7071406381189177017476288d7001e002c006881711a6236c2fb88bf00063d64100865b0dd2238c2608b9100bf20cc34d405d801a002c00788d311b600ac416886300ba238c45d8f2f0be23d3c40b405d80be0d9c02e405f91a6236c017802d00be172255ac65b00c30d1c66a402b800600ac01682f9059d017e45d85f10006017c0308655156a3d6635882ec956b003c006806104420224149828b0dce2ad431748bb805e00b42e3405d8016003400788631e5e000c02f805d005600b41c4836311760b444168a1d1e7b2234796c70f1d113ca61d08f278d7a3bce55b87c09dc731b434a4ab58a9e1172469cab511a600b401785c70be622fc6bcc5c90c6234ce3568f4d10ed2ad6017802d156a18c42e44ab5801e003400586a710ee31b44388ab7156a1a5432d884f1d8a1af44314ab5801e0034005802b005a0cbc168882d068e1a9c43188771d8a31b455a4cbd85461f2a62bc101060930be36a88e2956b235c516c65b0d29231e14083a09187075c0e782b8916f2f5c28348b385521f2a00fc3c51459000e007800d0016007c43080030d5221ec38788c300530cbc1d040038016003c00688b706d2204400180291165007e00f8003116600ac01686b3059d22be3d08b171a65007e005800d001e000c45988b7003e0a944088029915e00a443148c3800622cc015802d05a122be015802d11530d4c16840298016003c0068003116600ac0168029000622cc015802d1e321afa00fc003116622dc015800f001a002c016801f06d22044168832f06a6218c35f80031166002c007800d005600b4014c2d1065e0b3c443888d159e1c3c35488db05fa2ddc40f401f800622cc015800f001a002c016801f0f421e9c3e1887b0d5200a200fc00f001a002c00f87c3159e3d6400f88b705ba080416f8003116600ac007800d001600b416782fd103e082c07588d3003a29bc45f87c7015730fc602408b956a1f02014c8db059e0b4417e832f073e207a00fc8b705be038c00188b3005600a4007800d001600b4168832f074606dc09881c5103d000e45b800311c60dd400f808b185e226c38788c28117022c463800311c622a445b401f8116231c00188e30aee22dc1ba8c57115e00ac014801f01561e943d087870f861414071812f036e0e92055c8b7053a315c457801f0006238c055837500ba00ac01482df01c604bc0db81c7034230bc44d870f1af130be45b808b118e000c59188e291531e8444a8b2282972a3c59140ab8296069462b88af005200ac0d780aa8297022c62b88af00ba00ac014800b038e043c055c131025e007e35988b70006238c1ba8f3c8007022c62b88af055e00ac014800f001a002c61788110006007c055838d02952286260869a81570abc005800f001a30bc4088003003e315c457802b00523ca445080ab0f4e21ec005800f001a30bc40882af03523e3a450c2af0016003c0068c2f1022000c00f808b18ae22bc01580290297043c79440ab855e002c007800d185e2044001801f18ae)))) (q (q (ReplayFast.packedGroup 6 0x1ad409850458982214c69a894d205a18a2702c3ed098215dc3318d7995ee214c34d46c3967e38143618d78a03f25140fb901e8d871304208805900fa1b0c0fd86a90036078443b840918da17bc816c6590d351b0e49e894500f601e403e81f70d4a21e461f86c29fb715b48374d799af2251261cc9450c62190461c4e058d4610442fe4def87120bb26d2c69f1eb52f1608082f705e12cfe4a2805909822f144a885f112922cfc42b8da50d3a1a6c31886590cb628ec2e4894d03c618a26d2c4c1128a1a7431885c9177b07dc84b4b3f978a25444a285f109fa132c59d8bdf0f421dcc64e8bbd125a381417c8b3f008a2f34641c1e904652f366589045002e40525dec4cb127225145de8925008a2f325dec9450be225241058097012a0bf42938139026e02e407182e10d3e176c272841517992cee3d0874d1272252427e8097012a01ec03c807d12522cec14e820b218a0b8449280e30a4e2ef40984b3b80fa01ec03c89291c0a031c59d4bc596722f1261cc22712a92f1635186f1187218c427e8c95128a01ec03c805900ae01f464186cf0b920cbc0f484d3212e2f140fb81e312520d747e0832d1fb624b261cc85717252ede4388a9510ae2514113895509c20f0c5db8641129a25145c98695126a196432d89490be637ba5dbcb930d2a2edc49a4c2d87862254413894511ca01644538fb71fd615dc2608bb91fae25341e586410f9a172437a81cd03f52ede32c89450b8617242f9887f129218a46254a1590ee2af44388a95011a229c34e8b9304663dbc84042278d76221c5678bef0d762234387888b187e22043c68887193a089c1578c2d12721ae44a2807b00f2016402b807d142a07dc5db892d05f2425c49e84e301720b341b1830720da25042b68ea50b4e15040e281bd0142032c6d28146976f25141138c2d0d76221c64e888d0e1e28540fb8bb7212e24f25dbc945044e30b449c86bb110e327458b888d0e1e28540fb807b00f201f427180b9176e0b3417e892501d6003c8374bb7928a07dc04b809500f601e403e82c320da25042b6800f178230e250aca15065e2edc16782fd17632ddc4924a1580ae0b2c16882fd01620372361d06d1ec22502113ca1517621b0c4988b5912a201f403d8079125230b449c8795162e089c5a984e309c2249405c83c3205a24f403e807b00f224a435c8097012a016402b906d09b6434485a812f01c638c44ac838906ca33cc17650d1928a025c04a807905f624b40878347053a04c415c86b51b6540b649e8945012e025403d807900fa250400780e3025e04c435a8c8798aa3722113c07d00f601e44948c2d12722d4c27e87a10f2a1dcc5ac895100fa01ec03c8929185a251404b8095124a3814293829d068e287415c82bb111207a405c8c6d0262038c1708c870416089c4ac8949179a2fd48168e2e8d872d644a8807d00f601e44948c2d12720cf43618887193a1e5414f833d0576030c53681e906762514472808d114e13841e185c70bee24d4722d065078a391285ac05701c2025c04a807920c642d409750cf96aa201a866c57b1609432e2b6853ca1930cf435e50a186ea3fb2616cc2d2141431e42b869ca18b082c02290c38ee608c2616c945150224d46168925218313040e2869d217f310442e4c2d80fa01ec03c8c2d125225145408935217b130485dc69d0def1bdc42a50b998da1a7285bcef3114542d6293810ea167038c0074bc98136025407181231792141a5dbc0b9176d42c60f181fca15f0d4c36747b38f660d32856ce950d3942ae12b8fbaa1530d1c5ae8950a14f095c31450a589a2132c0874b9986d22e62851c40f086d42865ac8950a13f1c3c729509d80fa426e1df840ea133005c0f08cb0a12f135c26a87f6a12b0a74170508f8f5e14f2428c4cb211d19de4288676a127006c204509186ce0e2473b8930a11f3c3c49e43dd89f6133c1ee508d8f220ae2845c6b305dd33fe67f86baa113099c1d3508788da16b2842c2f705950de62be83790dad420e11890818df61c54023507f81c604044718924a0fb07fc0f3507b8ae21b4a83cc1e103f941de01490758d9e41ce3188694a0e3349c34a4837841620da837c94120db136c26c87f6a0d715c458f5069877a102a833c3751f0e203a832c3c909c1418e04b809500ae04e409b80ad01c1418617d86b6a0bf18f434a505d8c62189a82dc39b03ca0cb22c3c0e90b0e141271dc49b1c7516163fd8a8f0b0941660fb82d0a0af011411950558756141a829c89511263274828cab7204340842704b3787862cda117c1e9045d413e26b80dd05a11236246849b0d2541361ba8a44a097096431750498586171c1dd8a64a08f031c4925045859e02b465850438aae20aa820c09b012a0f5c21c4a89951234d281fc3c307ae138449c503d8ad62fa281dc70f16ed40e63198c9aa06f3bcc1d15035838a310a819ccb310aa2adc61d5031987e2fa2817ccf3043d40b632c86790d2a18cc4a6501f899e407a815c2a704063d6a814ca1706921bea813cced0a0140961e185c2a04704e409b80ad021d40861e18b370d75407e26887f6a03b2bdc437501b887a3c1421f501986a60c9280bc98d136a32244d7501585e23cbc177501380320372808c369054a228c735ce6b0629403e12b862ca00f0b3c1658181200d4036165900b869e0d440345009859e) (q (ReplayFast.packedGroup 6 0x89c4aa809b012a14bc21f843d07860f8c5d8894917ea24f437484e1162a25625d8c07d00f601e40178929053a082c11586e90ede25645148f5a844f01f403d8079005e24a44a28227068e18c42e281e9176224b457acaf518012ec61138631176224e44a285c503d22ef4492807d00f601e40178929215232563618935128a2fbe17d8ea0977b01f403d8079005e24a41a380c705822a6c5a945cb8786172a5d8c6c3126a2bc44a247f78aea1402388c6c3126a251404d809500fa0f5c265852b2145016e1bf8d60805f1c4444a8acf0fee2514361893500b2015c02d8bb112a22a040178c0905fa425c0fb85c52102413a017cbb112a2325401786c3126a1c4444a8acf0fee327404d8095127a42745de843d12aa14bc5f74c95805e1c4444a8acf0fee32744a286c3126a2fd449e8eb3177a3a844aa8bef9f1624925d8ca910e211fde3618935128a17dc5f74711928a1b0c49a8bb1125a1c444a887f7192a40fc4aa901f0be61ab44a4887710f631b43878c4b20cd407e3fb893d0d8624d404d8095203e10fc2878438a03f1c444a886c3126a25147edc3c307ae2cac49c47f78e223f6c3fb89389fb7407c3888951128a1b0c49a809b012a1aa443787fb218a171c21c81f707c63f6c28050c58e2231944a8501f8e2225445d8892d128a1b0c49a85f30d5a2524438887704162a546368abd0456312c80f50678d9e0cbc1a988a3126140fe5d8892d0e2225444a286c3126a089c354863110e221dc54a8abd177a17cc4a4820b0456407e0f4903f0b912ef611386310d8624d44a285c321a20f5c49c4711976224b44a286c3126a2a042fb8939177a24f47598ea1124a43147c581f712aa3f6c38890d09d6724f417e8925038a25143618935150224e42fb8f8b12aa089c8688631152a171441281f71d653e2e49686cd8d9a2f2607581c520ce38c25decbb1125a01ec03c807d177a134c374894120d625625dec9450d8624d42fb8955044e18c45de4bb1805e2ec43fbc9450d8624d41eb89510fee407c2e447f7928a1b0c49a83d709a2133c3fb81f70b8e17cc356894910ee31b46254bbd977a17125d8c02f12a224e44a286c3126a434c2f986ad129221c443b887b152a31b43878c4b21aa2f245d88b85970a1722625c6311872312c34a4bc9927a00bc4a886ad10f61c3c43787fb128a1b0c49a85f3129201ec2df81f704423e2c17b9015179243627c5c93d124a14d47298a5506ce3e2c28350d9859a0bb419790d786ce0e8286ac02f12a225145a680b9177a2ec616782d105ee0cbc5d850d3805e254449c89450d8624d404d809521a624f4354887110ee2a5441c84e10786170c21c8c3907c610044a68c031291434e017895112721aa44388a9509fa1b0c49a809b012a434c17b853514a610fa869c93912a21aa44388a9510de1fec3618935128a026c04b809521a643540fb8fdb0a0214141f180e308722e1409750d5928a171c5c282cea1a725443548879187e25144928f0f038a3aca017c9450d8624d454085f705f224e46048ea1127a24940e28f0f1d66209c4178c9d162e1c3c86889550dd22564718802f1ca543464a282270c62409427050c5928a016402d85c50596420661c86c90ca93c3e00b81f719613ace7ed85a699db2d544494c19868e30025f3c3bb09960f6a361c94519da30645f384110de21b0c2f885c509964202633c5771d6513ae36784eb0de130665f38c19129a319c361c94909821b0c1e18ced218a24f41f684170fbe1fec78750c5899633b6361841100b64342633c6c3082201f402d86791422189c1ed84cd08b930665f390c512aa1ba44a88c1918ce1b3a60cd0c512aa1ba44a88d330c6a18dc260832f11ca023445386ad10ee21ec636870f0d360e9c330865f16eb06f45ba4be789821b0c1e18945187216ec4a68c1912a21a9443b8be70fca196432d841719da252260cc05b0d8610448688c3900b2016c32a86e9129a18c426084cb183224f26eec89718da3772868c3bb07b543163198226a0872b947db4c67a08624e463286c297cf18c42608d06967702ec15e46c38d8625142e18631167634cc4a84b3b928a1b0c2e1805900b630e432a894d0c62171c5f3893d0996319c37489591bba425c42b81f71675319e36190c500b2016c4a285c3187219542e3807b00fa37240f08c670bd143164a286c30b8618c42e381e917ce24f45c988570ee6415c49290b58a4e411617e86b697cf1b0c4a2805900b6170c3188c39129a19542608be70dd230625f3c9450d86170c2608be7129210448224c1992b2197460c8ba2a10301f426884cf08121fdc837c1e10bd541164a8863109fa01f4352887718da1a4c32c85e7077e10225f3c6c3128a41bc2e14b3f89824112361c945167e24f436189510be225241f68be720de17240fb8fdb0a023f6c58b8c489fb701ec03c807d1fb541be260863118722534822cd3517be431a5f3c6c312a22cfc49e89450be22524702895900b2016c5f385c918721ba432a4be7928a17c44a483ed11ca023402c88a70b7a21fc0fd81e1208a29a43fd8d350a02141c4a685750af2038c31486590bae17742d8820b1ba624b40738be705e141164a285f112920fb403e807b00f216f402c81fb002e21fc2608097012a015c3ef841d008a2494822883b0f0e1404283856d01c6250426680e1025e) (ReplayFast.packedGroup 6 0x402e017900aa10309cc83fc18506c541b601785f5087210d42978048a0d300bc5108628a0cf00bc1ab8355063e01a451b84550aa9252601782f10bd625242f450638d4a2672827c38b064a0a3c3734d138366344a25bc3eb096e1072823c293043d3a4e7498506a0830dd436d503f8c5a189c1478258a05f00bc0098011002a204280fc369189d3fe607980cb1fcb1cdc3a04fdb851a09627e2c839112e198c5cf4fa3894a0ef422e4f918036115c12d4f8b820a0bd27bec01902153c4634286e6977706a45dd4eef8c662612775c33712ed3b962f985e89d67054c1954e2f86920e82715c5430a7a065c7be40f981f201fa608cc110d7537ce70e89769bb716444944dd3837a3a526cfc2350c2d35ce62d8aaf1ec5357610e85e89aab1f2c44986dc9a930f0c81c4c959a7e25da625c977054a25d261cc56d0b4530ce79586ba985b25dc19b8fde97eb06bc1c94bc380c615a25dec1c502392eee059815c976f25d44ad8977174b0da472f4b279642260258ac02f00223b9257fc9cf15c3260c5a9896a95933f944c1449d893a11cc14c4aad9592300a553c32d03ca0882540cbd50d420fc41f787a7189d29561c68331136528567498b5092b30a7407580c7038a29143ce811892ab2ab45224951805e004c00a801110c525363188627121125260d78a5c928b0a4c02b493d9bf6259202bc02f00ad24e601785951aba004c0088fff007e00f417a48a78996413a344c5f1114d1a1e017817500d1159634380890d1115862b080650ac924d634f8ff892631b4470e492d80723c42492c0371ba5239614f8eee914f39a4717485191a2376a3dbc3b11ae51c462578d488d9b16bc5d2419d80720672361c28b1c55089e25290688137078c7e2409781663baa04ac3c30869023601780130022005440b407d964e01e203dc0b31f4501e60178011002a004c47c4059805e2b8202bc0131be500be3618935128a02342fb85f312a22524353887718da2af4625802f125a082c11581e90b920f0c1eb842f162900be1138959128a1b0c49a808d0bee25442f9894900fa01ec03c802f12521a9c43b8c6d189621ec3878057124a2ddc848832f068e0cc44aa893118661b3a02bc9450d8624d404685f712a217cc4a4802f0d4e21dc6368c4b00b2015c49c83d70e22172400d81fa80af25143618935011a17dc4a88057127a089c4ac85f3129201f403d8079005e24a4353887718da312c43787fb10e22b6402c8095085e17240f481fb16be0784498838911ca0bd204ac057127a25143618935011a17dc4a885f312921a9c43787fb10e22a5404b8095013602e409880e30a0e294c52a409b928a1b0c49a85f712a217cc3538871152a026c04a84e50786427421b4057928a1b0c49a808d0bee25442f98949005e1a9c43b8c6d189621c404b809500b2015c26581010a4a24e409880b901c22bfc00b83c31475089e4a286c3126a02342fb86d10de10236366807d00f601e401789290d8624d44a2809b012a02344a88a81192a24e449280c7044e25643db893d0a462fd4269843f129225041e186630ae220ae57f8d9e844f02344a8822717751ede4a2822712aa02344a8807d00f601e401789290d8624d454089390d9a325449286e912b213ae2bb8f3e811b1b0c49a8945011a24e482083e30d5221bc3fd8850811b01f403d8079005e24a404686cd05a6089c4aa86c310560a7c15186a910e221dc437887910f62b3c54a8ad9157a1fec3a8870f09d60b0405c80c7124a229c49e823304560e9c1d08047118e06f438984e10f6e30b41c148e580f601e403e80e3024e38c40078959128237bc0f0906c914f01f403d8079005e24a43618935012e025483f8525026120ae03e807b00f200bc494808d154e13ae45386a30d9a01f403d8079005e24a402b832f066224c441584eb002e078c0f0811117860c142698fe889d713ac415c6cd00fa01ec03c802f12520cc4498822712aa0cbc4a2805900ae41b44158bc31cce096a275c07d00f601e401789290d5221dc63686cd066224c4113895506860d1419788a7011a078c77b8a150c6213aa453c6a910e22a544a282b194a6171a046c6cd00fa01ec03c802f12521b0c49a894503d2171c1e183d71272239404682b50562229c64a892515fe3e42472c07d00f601e40178929128a1b0c49a85c707ae24e436683c30f322b6454f88710d52254464a8b651249023636689450d8624d40f485c707ae24e42e28c39129a0f0c318808d114f2edc4a8408d80fa01ec03c802f125237d4472808d114e325449281c5018e370c57f874b0f82215408c8e5303321a5434e86611aa92ede4a286c3126a07a47ed85c68d9b1b344a886a910e22a545de893914a600bc36689510d522ef449c8acf128a170c3188bb6977b1b344a886a910de1fec3618935128a41041f18850962b01f403d8079005e24a44a889390d5221c41808aff20c6411a366c92d0d8624d44a2809b012a2c540f485c51872253436689250a5e10f41f18bbd1292312c4198c02977b00bc4a2892d162a07a42e28c39044e255403e807b00f21ba4364839b1c3a1a34498902f0bd12ec608c875310051b36496822712aa2ec4366893c976304444a2802f0d8624d417f8c08962b251403e807b00f200bc49486c3126a2a0449c829d162a2a744924b15928a1b0c49a8a811272))) (q (q (ReplayFast.packedGroup 6 0x134c2df917f00360f6c8c18475201e15542b283230bc2079a8c7c57713c1462e378917f8112006c1c4858f23161bcc8bf85f70b7e17c411284cd03ce0f6c19184750aa945fe266801b0b1e0d84370917ea31b272481c89dea317462422690f6a313155418f86cea30f263c4cd8cb31331461614e8aaaa30716fc00d83db08ea11ec2aa84b1064610342f181e6a3031e7c43886a5133a25bc61a89e0a2ff13341f083df08f6108c258517d86ae01a28bdca1b05b93ace8058eb2a2f306bc0d4832ca2ef0a441cd437d835202cc087437b86f60df450b5175908220d28b9c1bb0b4e066c08e5171841219c42ec514b8026452a556c5af155945be156878ea2db19e4373516b8cf22ba259bcc6d0fca1a4c59b8416a2d31eec1c14dd39ba60e926c7c13d1b1d459e148821ea2cb0d8421c51638b2a164c02b516181f60c128afc63300c145764dc915b89823da43565159835a0cb4689826d04b53e2e51c8970927344f42c986e30dbe24e428cc21d05ea3e2c28c8d4aa27b135c89e86e7229a332426a803f05e944f61c783910dc244f403c84d501053b467688316a2af1e543995155871e0e4400a51539cc625aa86dc68321b5453608391269f173b1417a8f8b224e453401e4ec587223b128a8c3470745453e4a285eaa29b10142f7514b8022005442d5149895e06cc14a8012a28f098c1194729846a1ca28a2c4d709aa216a8a1c67d0cf62c528a0c1070722332426a84d700fd44fe22d903e9b3f367c192513d8436004c3418d28a27700540088013003944e63198ee2a26f027c07b5135866a3a52015c02b1ca544ce19b808b1cbd44c633f86e6a25f32c406e912d80c607f2895c1f7059d44a610e838f05d9449e3418685162944964868136a24724342988134a2430e243734da98cda36a25e3cbc70d492ff606a82cc96b715dc5ad86bf0d5221bc43c8a8f187e2ff4575511f868e0e82676c3750ba233b288ec7a10ece16c4627511b8c5e2214361511989b2136c40b4adb87422b6c15c511785f60122688c3551a214456197833115da26b2676cced0da9444e136825ca2230e3c788510f96ce3a52384c66d0e122e42886c6430be236642f48fa303ca18ba6cdc5e91b3617aa885cbe91371437e0fb85c898fb012421b41178996045c4f190df18fa269a884c2530025441e3c0897c822f132c08b89daa20707cc1ac82d0822f132c86f89a709a2133c00e811703ee25f40f491018d4e21c456c8b5e822f132c86f89a721e225f414f8117220219044ef910313ba44162d78f74a207132c08b91010c9a437c4d384d1099e007487f81e70402086c4c986a710de28a465650ff83ca43fc12e51018d9e13c42e450ff81123534707c5ef0bd217cc20441178d92045a6a7c5af21a5045e26590df134e43c44be8d4f00c60594197829f099a276426884cf003a073449d8903118a137c2e485c507860f5c4dc90ff03ce08d470789e509821ab4438887710f22b643d587e5187e0aec18a8319083e105c1b5814507c6045c1f389dd1f7e17bc342825c822f1bd437c8735033a033408b85aa9c1f0dbc7074d4f899643c44be90df134e1344267801d1576353c2e485c504da0f5c0f390ff84021a8c356886f145243f44c983691fd943f610d85fca1e343c41ac835b1a9d43c616890e309e62aec36750ed865606ac0af50e381b60b4286fc4cb0d5221c455b90f113c6438c26684d10996133c00e86a910e22adc4ed90ed21e2278c87e85c907b213d487f89df0c66341450e832f21bd43fe12b8629201e19fc22e50fd83ee2c844be50f1a1da132c4ed86a910f61c3c43b8c6d10e22b6426884cf003a133487890fd03d207840fa81f7197e25f487f86cf065e0d5c1d08b7718020d9c4b28993065a0bd407e815ea1ff18c432085bd0d2a277c32c865b0bd2277287ec4cb21e243e4318864115762e8434a89df06ae130432c865b06560c944dc89dd03560e2c87dc5f300f943e62e483d909e243de36790f586ae0d5403450f386ae2aea878c4cb09a2133c00e825703c6092c0f289df197e353c1ab86cf0c621a5432c865b13ba17a42f98b93137143b626586a910de2a3c4f290ed13be3a6c5dc50ef88861c726a7c0691576353a876c4cb13ca13344ed86a910de2a3c4388ab709a2133c00e825721da0d9c36a86590c5218c432086bb13c543b600e8257064a0cb4666832f02ee057c78f8087010a06a4807868f1f9233242e4899303d207dc7e0897ca1d70dd44c950e988f2195a873ce9b0dad439632c8694a1c718c435d4bfb85962fec16850e18d061b9c25585eea1bf0b444be50dd84ce0e82800c15f00d206ac1aa824b064900be0179000a00b00bc8025007805e401a806c02f201940260179008800700bc0014abb805e2aea78fc02f1e3d355e0178d56802700bc0094011805e004200ac02f002932de0178cb6997f00bc65f4cc3805e330a666c02f199928de0178a3694c700bc5314049805e012252ec02f14b901a60178068946700bc5194a21805e288251ac02f14693f0e195832503563f0a515c20b1455436e1ff85eca1b300bc02b8011002a004c02085eca1ab05f478d50d3853e3dd2868c32d218b05dc0af50a984ea0b42728c02f002a3942653c02f0b1e16446534c5d8df2317437d50a3805e32fc32a509d94d228a45c390978d3e0b82848c4d70211) (ReplayFast.packedGroup 6 0x2624917c3312425489e26683e0a44b2afc4d552139366267c43e8a00a3f71b943e089ab1ab2265a797c4cd1e5d1b968c086e49e5f2fdc2164da9939a2cac4fb4bf789b21322372cab70d7627e2216c4cd23f610b41b386e51e5e136c5fb85f7079a48925fbcf2f036636a48fd91d50dca10b41b3921d0c4e12bc00a8bf724253cbe3728da923f647542df8f2f085a0d9c26c84db244e483c041885b08aa487474f85f31ca202343318a928dcb36a491786e50a9e189a917cf2f071a0e246d491fb23aa16fc21683670786136426d922710ce020c01f804110ca11547df8e9f011a39445158b2d1f6602e4494922da0160b42915c5f50d1d489e2aa83230c59484e00892249e5f13346d48f2f085a0f0c26c92030bee484a907c4db00fd480e90e918907b53cbe2168da9099a0d848e68f2f23d60d8400a83e12313019c81f4f2f852a189a6d4c42d23f6483c90191e51e5e1b3c1aa835700d211d41ea83cf231215ac3718da89e5f1334797522590b615ac9134f2f885a47ec90191e5241e48942f884db24563cbc1cd4be197c2236a797cf2f09b247ac88c886310b6213c01e866d0c6629c40308928a457136c1c491eb1ffe00544a8808d109e48a68f6865b0c663bc2912c42d23f6489490152278dae2a4443052258b7e48943764da989a6136c041921f10b6007442788311b52205a912d20f07860e2c912858f194e00540088b2b10cd48961c5920f06ce0f0c26d920123d6155400a89511ca20c7c43386a510f62cb438780b905a2447c4944e71938227f44ef8e7112d9488e5048a0f138e40cc5015017a02e26b2910c4c50961487e34680789c6b38d44c5521d88ea0ee41ed521b8cc626b2711ce231325480e907842d240647941cc52199362261c14f8316a20f441c4d34e7187da39c2000c0011159480e26686e32405485e26c84db10c6213c81c8866a42b1364909c4db2423219c5958860a41f021c65191cc97b30a7c5ec520d82620b9c09c520b930625e48198984a41338744da5207950e22e2901c42d2406136426d91e500fe0e4a902c0890725480e8fd85bf085a0e4426c84db007e00ec01e920105e215548e0815d00ca05dc0b983db1d3e0b4421781310609480665183b9010547fe21191fd876e10228fdc42d23e947e626d8812a3ef00f480a51f589b6136440951f3a3d647c600a91ef8022204a8f6c20b146147ae26c84db010547a670e89a4a38302bc8e05193a326282a8f3c0b30216470409c51e589b2136c04051e3993a2d4a8f0c06500ce0d8a8efc423076e0f7a8eec347130110b6266842ca397144c2045181921227e2216c42d003646048e585bf239e476c009815903661554651845504ae0f6c31485f30d1d476e14891d984a2079a8e7c38b071a004a8e5d181085a006c1b3836107be403c21191cf0366004c1c58385239615ac2fa89fb0dae225456791d38d4a27da8e7d00f06ce15540ac8013052a0e2c1c28d4b239727ec644c9f313ea265c46d8be11911460621691cf084610c421783c323a616fc2f983d50bee472c65191d5002606cc8ea8013035e146c8c086f0a3af1b5c36a866322fd46068ea8013034a06bc1b391c7044a079c12680690de61b3c001832f03023f7c0989181152a2b648eb89d316ca25ba8ebcca90d520aec43d870f2366475c0638a2b1321475e515895ca3ab0a541468628a3a710b400d83e106c24734032801702ba15548e984d30b3d474e00b815d0dc615528e8ce5312b9473e00d83df07b616fc23a91cba39647360d981ab0aa9472e009805923930a340f351c787220e3c00951c5810e02241cc51c383e601a28e0c17502b946fe4c1897d13163f142c5442d899a10b28dbcd35235720cc659458b930625f44c28d3512f110b62c58089010e006c8d585bf085a113422c8e9f07b610bc21885f3236d46ee4d68e8913052cb659686a4a36f005c1b386f30d9e000c1c9911303ce080417582e5237a46ec4e991b70d5146f609a813702f603828ddd1b70d5226c44b791b99cc6261a8dbc87710f620e438791b31462261474489aea36b16bc2ec51b3935a260c73b896aa36327848d7c9a713ba277c6a7897ca35b27442d789ce885b162c0448087085a0e62384c9d10e12273a216d1ab0b7e162c04480870036005c1b383c30b1e46a409d815d00ca018c0ba817702e61b3c74f83db05a210bc2188423085a17cc25886590cfe09740f38201044a0bac1728137235a282c0158970a35b464c35488710f5621c443b8a9510722bfc2ec869f0b5e32bc18b89aea357162c04480870036005c1f0836100ca05741cc91a98b1e15528cfc9f513b627cc4de83ed0d992d6e5ad89dc8b1713342c5519ba33e27128c5ca0f0aee278a8c1c57713b545fe2bb89dc8b17462c8bf801b002e0d9c8cd85f70b7e17c41ed9183121a019423a856b0b16403c37790af0d9e3c84070831d0d5e1ac409c81e70402468c7e786630db622545ef8b91234f17744e091a587da277a7e7cfcf13c9468e50189dd13fa25ac5d191a19b56394a8cfca0f13c6281c500919d9f8a34d26a3cd4712d93f3e4e38a091f9e280a8cdd18b22fe006c1f0836107be019c23d900f084617d48c8856b1d7627e485786cf03fe0c740f3820113f646664fa870913e5465e4fa85af13e5465627089d6a327281481c89d2a323403c2b284b0a307)) (q (ReplayFast.packedGroup 6 0xf841b08625139a27e464fcc9f2569189603384db0c4a07f40f181e10c5a3bd48fd89f89e0f215434a488f878610b40ae85f7243a16fc74f84d309b618944048067111d20264d189ad134a20244d3488f9e0e13844ea89cf111e22fe19b88be9e0f1ffc64e87e5110e4ad495948bf90fa2642447c9b7139e27244bd83ed09820a7c5568e9313a2038c937862c8c4b01948f084f785a20b2c17e80dc82bb057431292450aae2cf42f984310ab628dc27b85bf0786134c91d88d9129e26c44ff89d313c222fc4ce92bb130e0a7c1988f0709c21fe440187fb0f361c3c5a482bb074e3a246fc81eb0172030c0db836b125a223c09852bb86b24aba45fd2b7117e1e7a91dc55b146e155c91d86a52576136c2a48b2b10ce273c4bd92711a9e274295dc359255e0b4405c887110de2a5451484e9139e4adc4c852b994ea2d42922c62502ba133492252b7841632b295ac6bf066e2c844bb52b39402278c63589c4a4a70cdc1a38976a48b11fc2df83c30ad2491450589d309c23274443924324a5491691d86a5248a21c454a8ab7184a490c94f52b18d7e1aec3198caea55f136c92452ad9b56316a955c57716a1189631286f0a55337145e6412185da048417a52a786de268a952c4e113a14a8e36b92a324bd0bce02b8b1505e54a8e3369260a52718cc34a40b3816600f293bca7d10b9388671089b4a40706c4901518fa31e2832901c1a90aa946962bb89a69e1348741ed92030c4e18b493e8065002e49fc043868e970327f44e08dbf234a105a312c15d0de61b3c21684cd09a6136c3128b811f8e32842b5858f0dbe47fc47c8f090bf946c64ee8bc112d543fe4ef8bc112d93c26197842f08620f5400190ff136228144ff898710fa16bc14f899d0f96201c78450ff8d5221bc43d87fb0e1e3c240878fdf18960c048de92a11dbe25b44b58aab12b93c266a980e30a0a46c26a9c2f500ae4a3c01f4ca18dce49dc2aa4b81899a0cbc0ae85bf085a00346a985f307aa000c5c086270a9e1b9a5c0d285128a004c817808d22c24a4a312c15d0de6136c216859121fe01fc373916d0bfa021426686cf065e16fc21683c307aa000c312862d03ce154c1128b811362274c4c3829f1e1225bc07e81b5036e0e9c65087c297034a8c07e81b5036e2e02951c6a910f61c3c59592a196ee258a123c319062e09fc12346258c4a09342aa814f00d1202626083ed10112db65b685dca53f13844bd50ff8b22021404385bf099a134c26d86e700fe1a2c2f985e107b6079c03390fea53b263c4cc899b1512264a542ca8511613a664c7899309823a6294dc6df11f14a661f68b86a52f269c4c983691c454a564c78b5113313a664c78e9913314a4e43e9002a52349cc8f2528f842e0bd2946c2a517a94a2e4e789c916a226da942cd4d23c9354e90e920324fa004a0aec6f1099a05748ef92848c170da44c8415d8de6497426d84cd02ba01fc3788085010e1b3c1978361085a16442aa86e7027606a432c868b199227dc352887110ee26ac6368d530c161a526a9c2a5132d182e3d587cb0632182c6a9415d8de21bcc266836124ba136c1f0806502ba15548ef858f0dbe23e42fc5289854a2672943c2a50f9523e603c8d4b11f14a1621692790bf14a0e077892ca50302b401e527f82ba44242578554a4fb189c147862c9abf1a046af527b810a1a3a124c681049218a293cd16d1a3e164436f8fbf0c520a2c03c52778952328a93ac375131949ce8848628a4e3093431641578352055c17a81e500fd458617a82ed22c200f2937c6c305e947068e082d0a4db0da4515526b93c628045a889c4989732a4625526985ea0bb417b8ff0a4cf277c92f8aeaa4cb0bbc176803d042e2c52931c36f135549861b789aca4bf0dbc4d7525d8aae13226a9cd53133549664d989891cee25c2216c4d9085931c66388f2f8cc619744fe4c7198e21b52216c42d08fe3cbc92e85bf24b14976216847f244d3cbe26c8f2e9f370e147cd523f849e18b261ac9e31312267c61a89709e5f13347974d1d8b1e19fc68e4f2f9e5e1bc290ad1d5049e4836314862d08b21a3a8c9c1af1629441e319899aa10b2c849254f2f885a132459e85f3086216fc27b8f2f0786134c8428549201e485255ac633156942161c4838b01320e3423f83670786136c2a5810f220e0c0484291bd146e48fc1aa827904962182883c47f0786402c921832b00d2092c9068860a10b0c042b4908502fe408a842d23f23253cbe216847f1e5e16fc26c9259210a1bc27eed10713c913de27b8fdca4b713046335259899a3a7a92bcad31ca549566168988a4a726c46128986a10b421421685490dc2189a928cbe9136d493e4eb898b1e7e25ca926c9b913be40cc4ee508589b24212925cc3b1309492616882cb05ee0372783c9d3136225bc4c380c7053e3c1a923c29f1dbd491659589d4a487060c0c282d0a483269c075895ea47b281c4e289e31a6a2802842c4cd1e5e16fc216847f167a3f7474f84310be64214378523b96562692842c47f1d3e48f484283c3247648363528b2b10ee27444e78991237320e48f650858ab628dc23f83c30722071c26d91b901c203740019084a3730d9c906923f13a626c4430896f220646e291fcb2b0056258a91ec47f1d3e1bca91dc9b12473281491bc9ff133a48d61528aaaa4670bdc16752319366) (ReplayFast.packedGroup 6 0x1b4c3318ce2a5ab26444ba8b5312b94b4e4e283ed13c5485e1399215242e399a968c87f0c514b3e1c3838500254b3685781f9146d4b1e0fd8273257f21fc1924e51802239425e1c06717854ace193832b051a096a954c5c909b207dc430428999e60a225fbc8a1138d06161018e1482bb13340c28bf702b94a961a3898685130a241104f5386de3882384c90d1ea504b6001812c885b27744ef8993041646d20c2c18509b21c220c2c42d02ba0614951ca370a963c0a94ec0810d1515a626089b6830b13340ae847f085a15a40a98185064d49e680584f6a4c7082c4c8525d940a2cac4e8525ba36a17741f689c0a43f1e5460c5217a47e153478151df808200f428d51d9940628244d09235136931be6378828a383268c62f89aca37f268c4df92b7131d0a26145828882bb13640ae51a385f649fa8cfc4af0d19466e7e391c0a3230da44d54fc5a5461b4a738ce7113813a664c289d111c625b2144c28904f1319e5dc8c669ce327f45a889de98cf2c7c4cd4b6d93b627ec7e2919e952f37ec4334321864218b23f3c37513351bb60ac832c8dcb2ee432e8cea8c4b12ac25785ee86c30864009415d82ba133426d87e706c2189480788128c4b1f9c26683e10c4a1bb41ef8431085e01941b0901709b6134c21686e50d622db49018a9696db03840e3813902162a5e17786878d0e27ea53ece7114051b9637684cd0fce405c37486e48fcf1334376901709b6134c0ae842d078617dc90e87e7201e189c01f8831007a446400e865905ea0fb480184c104162db23f3c6ed099a16fc74f847b00ca134c80b85f7081a487426d815d0c4a10b41e187e70dd21abc3588a9714fa27044fe89df141236fc6334a7da37e03844868a7d02b2480c2aa91bd05de15ac6828e7117724b1c44a4a7d838e3a1408582ef1a0a3cbc73885af258e2254369856b232247641008a31107620e453e8e99053a1d92738cce32345341650189c713ca26845b88972952f134c26d88312232007492d885a8fcf1bb426685bf1d3e11ec033806509a6405c2fb840d243a0574312842d0786477c3f38a96994346144d04a9789a61334911919b231a3cbc92e8b81242e2a5c0ac8327065a0cbc6504b819c0a270254bca97065e1334269919b24ba488c7979217170215441968ca1846a297a5c0cb81258e221c6824a97864e33cc2a8919123b11f9e26684db01c217dc26983c319421abc3588365038e0c941938e85046a154437386590fce2a5c90f920a952f39c454b92a4a43f485c1a38a5f8c66297c68247e7a5661f9c91e5217a35a16bc81c8a00a403353434551df89b6134c416803f106200f488c801d109e0bd41f69003053a2ab280bc5f10bea0f7a376c6ed0bf21bb437884cd07c2019c31281ff23be0d8426d815d085a49e480b8812a2c30204041807f243d1bb626984cd0dda10bc2984ea79d4e1caa671c37513311bb626d84cd0c4a10b41e192010be62434671920122c213342f9921d0b7e0574216900f202e1bb25d8c0eb176146368c689e2a02f328480b8cf321c247628b0c4cd0c4a136c2f983db00ca0384269842d0786485c4308867105a00fc01e9161165a0c040639123103d485e0ae86cf099a17cc90e85bf085a403c3789017a02e0cb40f385510bc21b9a908c3471a0948062fe815d07aa43dc3794b818aaa46440ac8b8099c72184433882d007e00f417a8b2d018e207c18091bc9913095c1964817a016338c9164687932e0dd46444625899a057421683c30c4a11fc2648b3d201616fc2fb8325064e0b440ad868704964842096c2d1025a0b2a312c15d085a189426d90af102e0f7c90085f51026403c372d18113e627d432d86e51e0d32860ac859119412e06009821723b1205e0ae842d0c4a136c85785bf240217c42fb8e9f00ca13dc37790af0786134c40b9217202e079c5c09262a02f0c841288ca12352405a931c22503ca353419685510dcd2e0656082f901c60b3c05c8b80a4bb273c81c89fc97032e0450089e324ba27125c0d18d1702273c4db925d89820fb47494b8189ca1ffc3f290391701205e26d900f0c5a20c440b801d064215542b58c5ea44f196c66a520182ba42bc37951d9a3b2004a80bc59100252eee80780830c4e49f4347482ba53a2672312c47506c2402c2df8325064e48b40ad8687049e092c900415d8e124afc92e86cf02ba32e4913415d899a4afc384925d02ba1b3c1ad800308ea0d6419786b10c4a10b41ef85f5177617d4415901724c632225ddcac11dea038c5dd820120f21554954856b1a6e446c8cb89fb1e5e3b2444a8b1717be1764965ce3113b94b2670e89aaa4ff480c085459b8112166a915c21d05d9405e93e8627207e18b426d922b010e49fa784d1e105951c2626692bf02ba17dc2f885bf0c4a10b41e18e9f167a487403280671e121b3c358832f06ba134c16780b90e1220ac96489ad202e3f144d352c99e5e316c44a889b0e1e4b1c4518998a58f1f8c5ef8b8117221f8c1058e98905726d4501887d13411c265608ef5177608042aa856b1f9e3cbc4158708a58b0fb47e2820b0cc61772961cab725614b065f58974a57f189437752bd936a280c78089a08c4b057495e86250be217d426683dea57b1ba40ae526f8d624052922cf01132d48ee8f689c08c4b133431251fba376223e1b489988c4b10b40ae83c3111e))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc42fb920d09a634044f189c5141e4b144cf4d01a5e228bc90692bd145e17dc33192db278a18c498f8d731a02269a6b9c6310cc635ca98fd31f18214f162e481f903ee40fc22c91e50d1e4d8a955cb1725562722906d2db05f24ba426d84d90b9248340fb803d14e14f0e58a8a70a78348345388ef5035e4efe8ea8398a5e34bc44fc53bd85f2471c5608ef524ca078407e8bcca5e326ac9de918125e227d29adc01126b54ef64d58b0d145e27ec4e6924527770be426d84d9244a204c4438c9d09c602e416782cd03c207cc8f08ef50cae34948e34b7f83d22dfa67dc9f513b633ec5d153b9910e2afa9dbc1e1007d19b64f2866d13bd4ed64e8866d13ad48de3d08bdf246d2e1e4d989c5170e267a954c7650d4220e43d3923795fa46fa517ca2f0de53f7e4f089ff0cb616bc4a7891711b20a7c7e38aad0ece1e3c1b683f110ae1e44393869506760ce4528c6350e3528be7ef85f90de228bc4d88a0513fe16bc96d84db09b221849d18a510dce2e6c91b939b04ba3f1c4c381f72552079c32582e5200d3f1e14f8e890e1e1a8263eca4b23d929462fc92db09b23f7c26d8861274628dc4ff8a2f140a196c4d885af271231f4254938b0aaa261c7e3829f0d9e1d9c3188a5098fb4e2496d93a3146e1a2c6a685bd03ee1b3c65c8fc7194928be2fc92db1fbe26c44ff86f10de6190469285c925f2261c19885fd10fe21f451786290c5a2674340845509a639442078391099a136c99c886118fa07849d9c0fd05e93b4604f83370d7e221c64e8881053e2d4c064878f0b661bf437c87590e3e1d040a4863d1da203ca9d8ca370a92192493853ad86d2398a991c29f0d421d943c5884517b234f409d9322a37720fc4294f7981de030c7bc4ed1854a0cdc7b183691da13f7e3798fdf0bf24b6c8dd9389253a4e8c51b93ad271607dc942868aa75b1bcc7ef85f925b646ec94e93a3146e196426c86a510ee31b49d28065275215540bb9074a74719340fa85c8a377134c26686f30de23f7c2fc92db0dce46ec9d685fd27622aec2de864b0d924e8c1688555194a035424e84a518f94ec626d84d90d9e17240fb82c3241e479401e901507254eb651b86c703f217228ddc6f10dce0d9c3798fdf0bf24b6c352887110ee21ec56c8c6d0e1e4ec49d98631276a46ec51693aca76b26b451689aea76700a436753b189b6136451b86c70b9207a40fa91eb23ca01fc9cb53af96be26129d6ce8913094eae4d2897711c6257a9d4c4a908bd4e8e3678abb0b7a4e8a9d3c9fd256e266a9d2cabb0d9e1724139835ca74705d416853a1838a25b29cfc9ad134626bc69a89a6a53b136c26c91eb25394e7632d89dca40b021c902539b871e1b9a9ccc3910dcd38ce7448e3307493f7e37985f90c821bc496d85c925f221fc31684550c521a0451781e91a4a17f424e84cd09a6154c2a4840f1cce1aa463e832f04e61b8443881fb00d22b64009817d036a03f462582b91fbd4e169c289aca72f24a45af902ea72b1b8417a53938bb227ca9c8d30b271f1154313538d85ee042a9c5c4db095247ac2aa81f723354e2604380850d154e1e4d689a3134e2a244d74d258cfe349263ec53518f94e167a8898ca70716c42d986f9125a395c2805381987627f268ec08908b24dfc317862704b2190c00d84c51a3a134c2064d3d8b5e34f29bfc45911094df678f936491eb116447a537b87e24de61f78a4ca03f0a9480f5377946609b41b15375834a06bc09b53739366267c152878ea6e301942418bb4a6df27545a98988a6c34d844ff4b8787da4adc5258b86a6db0bd402b821723c94dae4d292631ac226429b4cb5f067237e419d81eb1c294d9e74789cea6cb47549b1c629013617229b0d2b71339398619b8ab70f563d8c18a86311cc14d7e32c8beaa6bb251c98e8932a6b7004c00a8812a6b319648905355a6aa26f29abc5db05b21e3a9a6c9db132e4d344b4535593e62d444ed5353a64e25e29a8cf6313554d3e95b8996a69b071474e534ba44a27e29a4c38b1aae02029a3ca1d12ed4d1626c933ea6334c644e2534393c62afc4d3534189b2219a99fc4db262e218a99ec38d239e00540088866a677199c34a4eaf8cce1a447578a16a673127414c84a30c4d4cde2bb9040a66b115487a4b1398b62c4c4c6533394421b3a998c6c909094cbe14c8436a65b095c0f3532b82f605f4166516fa2de1bd2989c1fd03c64c4a994c28d064d4c9e14f878ea64b05742425323888215525dacbb50aa94c864d3829f12f94c7e2bb89b8a63b024c047893b07da107289fc01b227d4c6e55f89aca6332afc4d15317957e204298ac455201d4c4e75984550c593ace7598068a623093c51b530f808e08ca986c2ad12594c2604883a4a2fb4c24688917ca617000c3675309864e0c940a99304a60f024c04885aca60b093c0345303807200dc2ed530186ee1b5297fc455090937de37d87b31bee285a858c26b21614bf60e185aca5f34be40fc8a371ccd4bee49685d6a5f309cc32081f70006115481f52f7946e1b3a97ac5a1074d4bce269917ea5e3196c97652ef81c63132976c33719a94bae07d803ca5d316f43219006a5cb16c42eb520d985e4b9410b920ca5cf136c40852e583ca30ba971ce1d13594b8632c92df91da18a296ec23b0e3549b6152926ca5b716ec0ae52d98aaa188c19552d78dae) (q (ReplayFast.packedGroup 6 0x14bc359878b1e1e3c04801478b8f164f6c6258dfb24a91e2e19b93dd1fce136c3c58c4b06be0c5418b823502764f84373800d0d024f947f78e6312514f96625878b066e0c5c09d810d234a06d40e5817f0aaa187c2e193e38786327a9f0c6e10c5e18a42a48f1f27bf061c0d281c8a7bb312c35f8887111a1e543b3870f0b5e2edc5a5896ca7b70da44ae478b8f16223495a4e5f8c16397a9ecc95912ed397e4e4899112c6397c569cad3171b0a945c653d587c612cc21a53d393660cc49e2897105f6484a9e2c331053e20029ddc9f9278a4eec17c923d13e54eee9e286ef234a1adc4f989cd244a221c5ef93d30a4e14bc4ed89bd1a6a27d49dd923ca7a74894446870f111630fc4d58969038a2e942d68997098226f45f8931ea7a31af49e5cfdd11194f264d689cf130623944b553c589a64f2c4f953c1856a138a9bdc52f0d6d4cfe3b38f80a087410c69f531f89b613647f493b7196102be057817501b94b1652482cca46f24b428051f7a3ee2692918c95f256a48365778b52a3ef27544eb89c90aee3afa8d2c4cd00bd35ce4d389c91cc62592517c9b7139215a44b183ed145d2ab61f684c1145f01146b9405f945e017c3748aac8d6b1ad421b4aad80be28bc55684d318e13f7638792a0820b041480a4c718bee3f742fb92db235647dc8ec8b8119c636f46384b819e5e2e042d79237112a319c62d91a4a3ef19049e251aba5b60be426d84d923ee07dc787912b221f172406a8abaa08736044494aad955a4b227c5cecd09c12ab655689f29eab26f44fd918318b2276a722d37b0a09388e97f930a985b47345da4aad985a134c5564d1d84ea0b2a616cc2d145e134c66bcb87135627ec8cb8c5b112a2c5c5ef85d9040229c462ec0e31c62276a616ca2f00be134c358833d155b0dfc4d54a97a21e1a721bfc9fb2306265c1528de4867b136c26c93c11f7a191c51086c9200e0b340f080d51fd1017e266805f135a28bc1bf8983152e369c4e78a01067a0a7c4a3890f11a2309470f88870186032464e87951c8a13821bfc05f145e2a5c6d38a0109820dfc4fe8633187642e4444437f945e017c54b8da7098228041bf92db267e196464c86310b9207dc88c4a6b9ab226621bfc05f135a387402f89ad140628041bf89fd1e5e18cc976437f80be26b45018a6b13320dfc5178a971b7a134c4ee904323ad2a5e02f89f294d7017c517920d13e5162e4bc858b2356261202fc4cd00bd292e42b869a917710b45258e228207335c976405f80be040c9188a2f27a217dc9e984d30206017c6258c2d11764f2445c892f134e23dc4c689a31012470410583c9078a0d1c70f80c3019221d41b383711cae1b9c37c8c5d0cb229ac66f487590ea3fb245dc33d145e4f246128887111632743ca87a1187e46fc26085ad036e2d2c45d92b712b922ee48686b10d5e292409c410380be28bc9e885f709a6040c4d989c513c6262414f83ed117623a65568a06917728bc9e885f727a6134c08189c513c60fb402f898913660cc49ea82f392e23e2c7aa8b76820728bc9e982d300be4f442fb84d311d2040c4d289a320660d1c4d793d512be2d4c45d8b768207017c51793d10bee134c16988e902060a7c19e8d01258a4c7c17d880112d9040e517805f27a217dc9e984d305a623a414f92db27aa1ac454b86590d021b8433f82ef05e6040c26c8fe9007a07842e4863100c12a5e51785f70dce34741c7839122aa471c7f78011152d4f5651786af05f64f5434086e10cfe4f5e17780fd05e54f5651782fb0bee24343738d1d071e0e4458a8011237923a6486897712f625e44be833709820fb455f88871116223464e8b17187e1c3c27185070b5a2ddc05c80e3036e256c474812ea7a7134c02f8a2f27a217dc7ee5277a4ee10727eed2091c3a3f742bb91c0a7a313349e8522fa45e26ca9e8c05f09a64f329e7c38f1cd94f364fc93cb919a242c4a189cd135626044ed9225066e0a7c443888d0ece387c58b870f01863a246fc93c786d64e0a9b7cc9d09d14cbe33189faa4f7021c93d52f1a6de25c295ec4830cad017e266805ea46f2f7c91b842ca553210469e5245a7121b9a91ed24513553c260208083265d2e1e797865b1411017e51792f125b617dc02f89b3138a4aa42698a0713c648f42d783ed10761e1c28380e3170e0be480a81f70b923c2480352a98bee271496d91b7133e082c95b87a318da2af411581e9177e17228dbc2f92579017e978805f09a628bc2fb86b1258934064e891b7136d017e2698d0125e24f1c99f8659145e4b6c2fb93c92552269c4c689a307da082c260805f0bb94aa69548f01131d4cfe51786b127954aa626c84c1193218c42e481f720060a9499f8887193a1e843f18b1717be4d7494b83ed18be4aa42ba85b11562141c52685dca7974b6c37392e926c94f2645f89a4a78f28bc97885f705f2134c95e92c5921a4b1498fc65b0c6640cc97689a2a36f46dc4e452c5938227444ef8caf07da1afc6df88871116327458b8c3f09c6141c2d680b901c606dc09793a0a57b4b6c97485c909b6136478bc1f723ed34062698d009ae73c5c2eb4d019a0228bc97885f71ae6278c4e28a0f140e48f41f685af10761e1c28380e317c22e1a6b9cd01145e4bc42fb92231e5e2e043199033263d2f865388ac104020d9c5f08a3097032e044ef4d01945e) (ReplayFast.packedGroup 6 0x235c8d28b810c82170c2e283d503d24ce4275852f10fe18a4316865909523c1421e804317de38744d3898d0aee4104547876f046513ae32085c307aa4ce42758b65246238dc331836f22a513ae4d289a712be13ac4bb4b658c82170c2e281e9079a0f0c5b284db276e3fa488b86b310fe10f432884ad1e092d969188c5b1ea622546b98c9d0f2a2c5c9fd8b6512ba4b8e1988c0097034eec9644931a776235c0cb91a5126227ec5b6c64125f2171219ec2f9067924c69dd920891af134c46b93bb234a24c417d86b70a5e2e049718b6d13e54b8e8c5901501f6467626c803c97034eec97188d712620bec8d286b70a5e4eec5c08e1d134e26bc8ce89a2970327945018a09138e196c69a8bdf10ae2fda498d3bb11ae469449882fd23b23cbc5c089ad1332316c152889326f6462c88c537ba32e1f2a816c4d914c9363617e92ab1d4226da5c0d1a52776235c49891d905fa2e02498d3bb1896363481693bb1262363650189b5141238844c585af1f8d235e26991a51b1a4dec9ee93c9135a26944d3895f135e25dc2bb8ba3038a031c62c88951132268c64e874d162e30fc5b2811f0a0216ac1e1804307c6235a9e4d3bb1c394dee6c693bb27ba4f226c6d3bb1b1a4fe44da4d8da7763d4c9bd91d711361c3c6c693fd9ca625926c6d3bb1ea64dec8eb88950f42226c38791d1054a2e346c6896a9a2f1b2468b8002a7f7256c4ba80eb1c614dee4f28a0312e628244d085af26f54fe64d3895f131a26bc2bb8ce717454fde8d88998a7eb27244b18b8d13214dee1528f0b171940b64d6902d134d2e069bd8b80a7e7327496253f183f217129f6cc5b113230fc2bb93e58b4e4f860e28968a7a727244b189d10aee40d45d153c993ae26d44b993c513154eee37481969ae735cc4be4e25932225d4712895c99d333a44e4538593aa4f4c4c45373a56e267a0cbc4d3032d47ee23c85c2a31707dc8044095910e220464e8af709c20f8c04a4d8d9b1a25b24aac0c712a940b64d78d8d8aee3682628c20b0f5b31445f542bfa43a39fa0cbd1a52776065c15f87ad140240b46c6899ea05b26cc26c8a6503d24adc10587a311072af411547ad93c626cc441899f0f5a29ae1b488e9a4ae2e323d6d24512e10afe0cb89d513c6246c46e89b313120a7c15f8a0f2316361469f42bf832e26cc4c4829f13aa278c500891b11ba4eec8d293d30d6e29ac16993c512e214bc4e283ed11d2469426093c506620a7c15f87ad10ae47ec1b3902d0dcd47ee2608331053e0c5411a8b930d3618c464042bf993a0afc7a4cdb509c129ae9dd91a5032e27544c48a0127a61adc4d989e3133e0da44ac89710a5e29aa78bc36906620a7c62f85751e923b4664e87a109c20f146274a6b93c626cc4c489c507da13044cf83690662136453281e918021e5c3c88b3714524dcc2e88fec832f4eec8d28197135a273c98d888b111a30fc3878ed1137e13042d681c512d63c5c17e880914d53c5e4d693e513053b460cb931b111a1c3c44387a113ba26b49dd8ed1110626645c6924512d53b464d693c917de47ea0cbc1970ddd0d063d092b6832f0d049dd91a5270a065c6c6c2f91013136c26c8f1714c9065e8d293bb0682065c4bb89a310120f0c2e18631217929b67a68888857f0fb43ca8b170ece0afc5a885070b6216cc061819b1b191e0e1f692b5193e221c1e483c5193a2c5c271858b96a2141c0cd8ed0832f4eec1a08a6d256a221c58b8c9d1102222419b91a50a72162c0cb93e512f9065e3008c6d09c23b0c1e185c30c623c7c0b28b9315621ea44bc9353053e38f42d885b30dfe0024380875b0faa1e0c1e5805308d6091c74b8197029136c607985b31b61162e95a8887249a162c14f87670b5e27046df93e0a70b0d049dd91a527da268c26088090786171c2e181e90c621a749c287798ef2217a9f6ca6d06824eec8d293eca7df3c044c953ed957e221c4448c9d0f4231b427083c30b8618c45c991bea7d726bc59085af1e554fa63d087670b5e4e9a536c3412776469453684db09b2219c9f3c1f714c929b61a093bb234a34044bd89a509b229945368887143a18c42e193e3a43a49f693e809b0c5929b60f4879514d94f861f692b51112223459b870f0cb21b9c1b38e8886830d0437750458a5e41129eec2f9263d4d7e4d289a7136a25dc95a857711023cfc547895f17de34ea918c9c913ae25ec3c5c96306de39e46d58aea86834eec1a0878b2462491617e8ea0a46346949dd888327c2136c26c88111e1e1acc80293dc8f170d044d293bb12ee1e2c5f792308f170d044bb8347134e269447b892f11724eec8d2898d27c2312c6fd8e1f12be030c29793dd0086082c11888750ede0d9c1b8837314d21fec373938326bd0d069dd91a50f16220c19b834117de136c26c924527c64edc7f491170d663c4c1ea85c126723494207843ca7c74f8c2e35245a34a1afc4438c9d09c20f0c2e385c304ea195423c848326e24734922488385f23a8498f4341866e23fc49b88c10f164eec4bd829f1106224417d896325421f0c3e087950ece2adc77385b10b661bd41a04883866e1e2c9dd91a50a5e136c26c86b310ce3fa495081e10f82220c2e2478ba776469445f878b11224f849ee900524aa4f964678db5193d4f865a1829909464f6a9eec43d087e3c1425693dba40a1b9a3c5d3bb117e))) (q (q (ReplayFast.packedGroup 6 0x2d8c1528c5f131d2d8e3c78bd511020fb498c493da4aa24f417e8ea1247924f649e895d1e662afa49ec2a50f1e220455f48bf83c208822c5c1970ad6012c4bd858b0b36275c69f889523ee32d44e68c71117e0be477a918b044122fe3d08d8d27e9162e2c593dc901324f445f82f9236e2024750931e927b0cdc68086bf26924f2a2c5c1970b22163c9e488bf067f0be4124c38f029339b48f2404b809627fc19f85af140a27dc4d889d313c205242b582af0a722d942c78591194e1a042c5864124e609222c5c9b1127a282a19fc04b13c226c4795833f029227fc29c82af16ca282c65385910b1e0a7c2b587850f0e1414071858b16c62814320938b0493136c124913f10c12d8e4e989b104f63f7a2c5c29f122e253c46c899d06d22a0219fc04b13ed0c5e4fd8641141106466768f5a812b2d2c4b4404b829215ac29c81910d3e012c48789cf11a227744d6809506621ba450192611a7e3fd444a8893162e1eac7188501062e0c541d98e411cb607746be4095809627744e7856b140224f44d6404b812a1a7c2b582af23d2012c47b89a7117226d43318d850da5091e3208ce7013618a2025c04b012b1ba482185910b1e16bc2b58247134e26bc04a89b2848f16cc2d885af0d3e0abc29c833f193e231448193430662221c440888d20821e543d087a90e1e264c6008b8b16c60da413181c30b16091a64fc539067e0abc49e938513f23a849a28f16927b0abc95a8c9f1d2e221c0138c9d162e35ec280433f8d3e4d049f5827b127a16cc2d888e51bb23a5c49188eb115a06f40e1833f1d294d067f78dfb12a1410e2c8858f0ad626948d689cd20864f749e4868113920abc9a48569136e4a2c1f6880710162adc3f28a1d082e18c41e19273049228ea821c6e9268227520c8c149032226b42b593e32086280a9f1c9ad1e564f363748a00a793004400a93c8a55311049545041a686222c61f8be913722fbc9e64191829215ac0c893e3134e4fb49fd89b520820bec4d58ea118b2268a820c663125e22e4654898d06ea410444a87a1162e3e6416e82df0a02084c1089282a7f71ba44d953ed934a15ac79f895ea7c70abc70e814927c606442b5858f0b224fb49fd93ff8dd2278a9fdd3fb27fe0bec5f786e9268b2544935838f100e39b455b9344a7ff1ba478bc2af11ba254c9c2891b133e3a8478b89c4a7f71ba44fc53f9802200540098830a7db05240c893e30dd24fae9e28970a7c715ac9f189d706de34fc796889aa7c706449eec6e913a94f260098866a6bf196c4e841918ad60abc79589a7134a3cfc8e0895f13562fbc65493eb26be02564d2856b068e26ac8e08f3f12be17dc29782af0b1e1b7c68a8299012a1af43188190a78f0fb45ea53bb88fa0a629a0c5910b1e397c26d891d26824e2e00991c7251d4d265f788bea6730fbc5ea4a5b908a1d922c5ca5b0df9091e3ac877f1cb6091a19fc33f110e2c5c64e805309c638f427086f50f9a0f2c1f6858aa6471c6c37a8a5b81860aea3c1c36d17b105260cb89ff14b616bc50289b1122e253c46c89e113a6017c15785390292270c3c1932294b7065c4d88f2b032e26c4157814900be282c52d9323941613ac4fb5001802e40024aac29d12a94c7e269931e820b005c0824519871e14628acc1b322b145ee16f80f101de45ea6fbd3091bed45fe048917e90db2d4443652bb80c64aea97dc087271535ee01c8d7a996f14bc65b4f0980763c22800d00102c138e61f88e38a3cf06a48f341578356055a28cc6850a31456604291589d0b3a84742509d84164272107c5b3041d205e0338816a2e316bc8b84b8b853a2e2a953c68126912e1e2e68b86a39713f408b50a38906428a7a9c3071ea53fc625591ca9f2302247c845178a2e3fc27e4c3b91f9100be13b802ea46f1bec38d8a17041e1bd2795c29f1e563092918cead079548662d083a496df09945b785a10d393e5e1b681bd1f2d386625c85a29b0302441d34ce78c8217123ccc6a910e246b46c0414999ce065c8d2853911b2245c4a789ff13a627844c3829f0662296c8d88e190b6216cc4fb86410b8a170c0f483c305721e443cc8ad90f521fec54f87c109ca37e406186ff0eb605249e39218a363032470f517f837a168491b51538af241160de85a6841f199c10785d89c330cc414f89d313c227fc4a788d913ee19042e285c303d20f0c1e682b90f2e1e6456c8abd10722a7c3e084e51bf2030c26d8861039a078c3148e190cb24bea7f4c667118e17627aac665142d296e0cb89d313c2261c14f8a0513fe16bc3b28839264e1e443b388430f86196c198853916ca253c46c8df905762d2406181e913ee3d543188abb0c2e156c11a824104864c8c4968b9b0bbe296c94e4f55a34a1712673c1970de52e061bb86750db52d9646c891713fe27844c38a0d231e0a7c198836f1a7e22544498899162e1d9c3d58c3f1c6216c42d992191d4a396c7208d7c8ce319c410991b4926315dc66d48d7934a257c5ed8976832f134c0cb433da54e25e47318960832f065c46b91a5067a13ac4f9819711ae4eec19e91a51eaa13ae32085c327c6171219ed1a509d641148d2819711ae13ac5b6893127760cf45b289ad134e257c4c686630aee339c8204b659ea62d948eb917f1332225458b91b0867b065c46b93bb06792d964ed866327d913ae49893bb032e) (ReplayFast.packedGroup 6 0x23fc49b841117de26449318f991d8208c2736c34727a1363648c86a30096273c3ca8d8d13ae4aac4db86ef0d7217dc2bb8bdf0f4225ec1028e6d1dce2fbc76a4ee79322498c8504ed58aee24dc4608963038a3b541a18c6f068a38e2637c4bf18de169a76acee7074e1efc5478af71f722e044964e6d8d2a1b9442989d1151e190436d85c306ce0f548be4e39926e2304391884b0c7e18049e94d8d9b1a25ea6ecc69517f20e9a6d0c4bf0b46302c50e4d8d8dd232d403089d4996b2754318863313a2116c6928aad18b24f2237bc63b097e1bdc3494919930232d448c86b90d46012c4e689fb13e62334485894313b6460c9978d7d10ae225434a8ba30db618c44fa836722fa136498a91f89afb3fd43ca8b1717be140410283ef0da6225c44c889b18da30fc387869b0d2a3fac6bb90dd2112370c1bb82a322fd35de391871b10961bd431f82a31b4107060e085a69ad345f498a84db0039357e17d82f09a6f4bf437d4d178566138a66bc8e31daa141265ac6e912312ec60e291531d2a03145d884e2923324644c04cb3996624a248cc9190ddd2abe5908aaf173d246648c89f899670e3462c49198d46012c29c89cd13b60d1c638890913ea287481c888712322e72638cb1d18e124664fa92111112222c6368845187e454c48c4c71954e31649ad845b88b6056c7cf4c5982b2322462c4aa78716473c1c691f092332c5c4f98943119a465c48c876700ea15d41508aa698b313649074b638d023d7222dc68104aa4a9c22d862e963b116433f8808955b0e2c99e4aa78a023924496491993ea24246598a671a7921861b89382905b2f0c95e480994c247aa2c5caa705e90d0626d8d5709b220b219fc6d70da60d9c32c8d5685630a7499f419781e24a0a07dc2a51aed017e54a90508097065c37881970096261c4d889ff13c2274c07d85af13ee28140a48a0b192a136c55f856b09b2221c02f8861193a07dc15841498c824be45b6813fa5b6172207dc1970096261c4d889ff122e253c46c89e10a720cfc50583410b1603ec2b58ca70dc61b7c13d814905ee25bc09f8a050c820dfc9c8413f8cb604fc60f80e901ce0fc41f78a17125a1fb4121820522ea2da207dc1970096261c19f8a0b13fe0d042c589e100be2db4502865b01f60bdc4b7804910122ab44e1480985ee14d450289ff0f3a202416186cf0b823c4a404c65b1a2e1b3c1688631015e1a542aa92a910a91e762ad8a370d9607e495740fba316405498f80fb033f1364430413f8cb6307c28283ef10162c5c6368839104e1a5434d9171040a3a9423686370e363a5437a81bd06da04fc0cf458b93c226c44ff8917129e26742c591a50ad62d8c653458b93622db491c4547838a2e343ce8e9c86ff151c51b86c71abd0d060cb89f6867f065c35c86f28493082c0758918832f065c2b5804b067e092448789cf11a2251c4ee89ad13060d042cd8a03196a34fc44a889911361e8458b8c3f0e1e38c42808feb1d4a038c1d98ac1133203bc81588a30dfa0ccc38f43418ad6163c2c8808d04f61ba44a3890f14024c6c443888b193a2c5c61f84e30a0a3a948a985a30b4e027c25c81c51ad1092619f81970ad6012c2d7837f134e25dc4d289ab135e09244da866318b21b4c4d185f716da414c4d94249832e15ac124834113190dfe19f85af0d3e065c2b5804b0b16166c65a8e1d0dde0dfc6388b6d13be28247e28895162e38c40718ac127d10dfe2cd8cb50ad6276c4fd8d3f112a2c5c71880e315820dfa2c5c1970ad6163c2c88b1d0dd2065c2c8858f0ad6162c4f18d3727dd162e2c5880919ae34de17c84db09b2499402c838f2785335e64a899f127a25c4922926b101e1e9c95b4c958b6616c419b86bf110e222c64e8b17187e138455884e316a23b0c28285a3013e3dbc6c14809901227522c5c9cd13f2250c466858b04f64d6a58ec8b1124e25f44bd892904f6162c37489888b1716cc19b86bf110e222c64e8b17187e138c282850122a6027c496433f832e15ac025833f13ba26b44c1858b0b36280c65a8d3f112a224c58b8e3101c62b0494389988b17273c4d681970ad6277464f93cc867f065c2b5804b067e269c4bb858b0492166c4da8cb50cc62b040718dad1c61092617c81970b1e1644124902e8b1726344d381970ad626ac1a0d1c1185249144af433f8096162c1a08197067e166c65a8d371c3a0be477a8ac10442005c0f28b45123a035409186b70dde46ac8348cd68683012c2c5833f032e15ac58e89e513264b5c1a08894963b012c0cb858b067e32546be8f530ad614e46c68c7116da47645c392d7163a38e444a88931132226c3d08b17108230fc38791bf274e38c476185011b123fac20c83ef1bb249148bd91d09bb30ab415586fd0dea1fbc75292dd16d13636025858b067e0dfa64ac56b1316312c6ba8c949afb1bbc19fc6e9067d33b64b4893d132d2f5e5268a30927b2f045eb8b8c867f065c2c8858f0ad624f46768989067e2542676c1970ad6163c2c8893d19da25f419f913a99db065c2b58c9e99972a5460ecab7183a4b1264fcabf110e222c64e8b170ece30fc55884e109c63b0c7eb82ad05563a942d386f5038a1cd4065493d927a278c4a9891b12a2267c5b1c27b256e1e8c3d287a1157a20e43c387c314ee21b45b38cca927b24f45b189b926862d966058be896c7)) (q (ReplayFast.packedGroup 6 0x198432f8a171abe266414e8c010ece37fc0e986f89abf2fbc890903d137d2abe14486a30096246465a89830f261ba45008347153627f435f8887193a13841e1888918da1e545578633133230040f485c71b7a1a4a54dc45b15360e34046867f08b2298488c4aaf93061ba45008389153627f49088633110e222464e8c6d15c22fbc5ca89be9537116c0068c5901191e4e351804b14061e4c54d8a0116422204547858515d60a146af4a9b8cb23cbc32086270c5211541278a9a8f27280c3c98aaf14011e4e50187930aca190426c84db1776152422a90f68f2715dc48788d10f2627f45d188951132327458b8c3f1fd6138471e8be91b0a3f5c66bc2a11b051e4e320862904ae44621a0c29d1f321e3c15d872b0b6216cc76c42898d46012c48c8289196632d46d283410f251ff602b8b150ffa3ffa1a0c6a30096196432d834119ae261422d8da10b1e376a6d0c45b0dce0e34404892899af19943338659068e3e0464e87a1162e335c04980911b023adc2d64cd79d863e64270829d068e387c061802323621cac3e88cd70ad61b9c1b38fed042238b431e8e2f1de6287266bcc5f1fae0f2c2378da08683196c351804b0cb2335c4c2897507120d0266bcf81193a1f8c55884e116a638f41e18cd71b66248a66bcf81162e3b0c33286670cb2335c28285070ad615e41f69121125a263c0e685f71b91335e1a38c31037a454c0cc8f228f27246c4a988dd1312196432d86670cca281c6d8899f053a1e4c3d08b171f3244743b385cf270603bc28347939312281c6d8899f19ae116c48d895311ba1f0c41388570f2615ac3738367071a0e944a885a1174234923c9d15318be3fd42d1879306863a5266bc0eb12b23dcc66b4db18712136c26c8d5710c53696351804b12320a2465986ee9abf15dc5908f3f110e22044458c9d162e2a3c61f8e3d1d8638c458f91531b1230c2659c6e90cb2196c3318b87062e32cc3138629243a093c12b8a3a901311644044cb38c821ba42fb8ce70b860f5490b8a9ba1ea4bda400c3450df50ac6781825a85131a8c02582890dd20ac444388571002262434a924b0c62116c6928cb290030ac442b88a105121ba41588cb51536221c59088dd12a6246c14e88570f861a5434d8d5f10021e4a6afc4bf053a0d0c1a2872310962aac31f4793897212fc5b3829d23620e841b887270f263a525cfcc6f1d292a6e48c82890562221c42b87c30d46012c59086e9138a267c27285f712e21a545bb8631065e39f477b42898562225454d82b110ae22841588289112a221c5cf8bb19642283a2c3c34716ed0a261588cb512321a8c0258289112a4cdc48f88e1138e215c41387c30d2a1a6c2c38973038a31bc8448bb08b0f215c34d86950c621f0c5b385f70222170c1e183d521ea1b3c51b858704be16846378b81874e0d1474a458790ae1a6c25f8ec704163fd427087f90ffe29a45148abd1d82337c84a8e271cd90a2644a88570f86161c5c08d5f0aee26844b98e530d2a2ddc1b38631065e0c9c19286cf00f621fc51b828905e9357e79f889510ae25cc34a89310db6292c318896d06ce12cc688917d146e0f5497f4b81917a23ec4e389610d2a15dc7dc8b81038a1a6c7fa90891d291e4e6e187931cd931be1b883a495372e7c4c54861868e17142e183c303d2138454d8c008b0f2e7c57e44e5933e2fbc4e242b1996a246443082b113162c5c2bb8b5112f222c4477892717be1e84272895b17de25d4960820b1b4913965ef8205162e15dc28083ef07e22d447188773193a0714073858718de24946c18231022a139257ec9c717de2682158cbdf1d8232d44308b170fc6327455891e31b620ac41f68b51189a4c742ee85750aee038c1008a4d1abe2682158d1e305622bf2760c3ef25c939b6389871b008e07bc1194db3a6ba2fbc4954afd97be081458b8ec3193a2ac43b984e11c7a3b047688afd0dea1bfc02881bd0e261d1402380f304623ed449242b1962e3b0c64e8ab117be138471e8ec11da201441584db1993a39b458b8ec3156225cc49185771af9218665a891910c2327427083c309c622c4477892717be2c5c3f18ec1040a36c44ad8db312f20fb45a88c4d0bba15d42bc809f124936ce3b985f717de25d41058db3045536c60e280bd15fa28e61f68a3895fb1bd43e68d83246212fc85f48618d46012c48c86e910c2254c46e87a115fa36c44cf82b1041603bc84a4db1962e0e2417d8bef05de4bbc4e24afd993a4bc2430ccb5193a38f458b8ec309c22d4c5588e7b0d46012c5ef87e30dee3b0457e8ed108220fb498e88610bba36c410082fb1bdd3b461028d8295fb2f7c76087951246081437a8d830e362bf434f8dc29d830fbc1d785d69b632c5c7618bdf252a263c2bc8afd189a0f146d84861962e14042ba85070336327471e8ec315622f7c14e8a1b1da221842ef42b197be08143d0820b1f3217747f683711259064614e8191056139b65a98aaf12e5363614e8766996b2464351804b139e25ec6c687c310ae221c44a8cb50cc639b44eb4e39972626da65ac6950d3615a471c8bef132232d499b89d6996b1ba465a4e398d3612fc34a897b25423b041a18345068e38e44eb4ec192f639b637489d5196a28726c6c91912f61dcc3d08d8d0d46012c4e7866313ae1ba465a89d50cca199c4e78e6d1d8242f44db4ec18222) (ReplayFast.packedGroup 6 0x33ca88cc4a9094a179a879c4db09b24edc816503d8bd212b42f5454da07a43cc2e142bf801a17c415f9119048a153288cc5f1179b4a8c85f81531576170c5e686ce8a9b190467391190d9621fc2a6862ca233190473385c3179b0f5487a42bf801a17c49518bcd048a0afa5e6c4db217e054c55d85c50b862f348fe90f7a76e17aa85fc555194a11d48fd42bf8c82339c15f85c2a0a70d1c5204955871a0e2c1b38929155a1ff44a8913b12aa3fba828c07b05dd410e2d7861692ab0d1c4aa4d75853a35d2820cb8106c940f695f85c69fbf0dd414e8fc58416198c6904fb993b626f44f99299132d339667286d69f3f3d741964f0393ca2684781898a9ee7006c6e44f5d89b6094478bc4d901013c0e4aa89729dfb3bc42e1847900d132865048ca113153bc62e382750b853b9e14e8f829db3278c50089c512e22dc44cf4ed580ca018c32b4ed1852618ba766d3b5139d3ace46a891312961c7273ec8cd1216250c38e4e7789061952713c8312066213a6ffcbe31a75376e98d8a009b674dcc4d94db1a6520caa6d2c99712d2260414e8dfa9b432c844ba447b887a10ec23d82989b3f258c4bd8e7713490cf619e89a29ad32dac4bd4d5f9142268a6a3d3a11b7e16aa698c6310d92367a5dcc9f5137a2ee4680cc17114132d6367848521e9246648c8ce31232336c3f34cb3906647b2372c6e5133531c65f4898e979b170c36783cf21e90036269800c94cf09cc0ff48db84ea07fa1b2c27706c9207e01e803f05e11dfe2a6923e85133b345a94123a1620c92006c123001a276a00ecee31111003609186a300961dfc00e8289001a277c4f189dd0a724934319903318764914444888b12ca211461f81c51a7a169c2498a6723191dfe37781230d46012c00e828913b5048e3bf89cd0246207c3bf88db0dd22f344f94c59987e454a5e6c99713f22eee91489f4973b3bcc5bb4a41a30229025a2d3a1074d29064f989f9244e27d2091c81f0efe1a8c025801d11b61ba432782f9071237bc5608a41002e006c0f281e1168a4ef4196900d179a163c226854b0246448435b84a32649290600e86a30096236c1c48ac101c60be46f7877f11be088405c8293224215ac5204b91973a27e2557c2a90df9236e377877f11b6207c34348db91b60074351804b06a6207c2b2877f05f20b2c0f981e303c228dc7599019065629c4857847906ce4b3c2a880e308fa12c41f1850710162c5c41c8895155e280c6018a08955f460c48c48db8dde136c351804b003a0d4c40f877f11b6054c27b81fd04ea2a6e2a590ae92333cbc36d48dba5660cac0338063216249e240fc81f0d46012c3bf8c70903f1dfc351804b003a47d43778257002e0d4c80c832b02a6288427b921526251e4e32d87928eff236c351804b003a1dfc40f828909b624640fb8b910bee4b6c2e48631155e2a6c17e8b8109ee31645dd8a00970301945c04c59865e1b14444888d18da1c3c5bb8d46953707dc89582cb01720cbc54d8b9d1777271459f8a06972317142e3848124f22e0603186549233136c26c884f2006218c914911891b70074351804b0efe0e2417c8def0402207c14484db11b6136498f93b7277a462c8958cf317de163c96d80b9065e44842e486590c622464557c9cf1a02275248cc91915372e7450049199de2496a40fc28908b62a6c26c84db1232089458e900323d601fc40f820b0bee4b6c4188b711fde0bf436692e908aa17245578626963b07dc996481f89b61364801886310ce082c58e881f0ad62e0411581e90b8a34c478f900b2486054c96c4b8180be1dc258ec6cd248a34546988831155f19640f488a10ef208aa48cc2f9236e246240fc4d909b6400c614881e9233462c46dc2f909b6467480a47939de247b23bfc01d0d46012c14486ee8d9b0bf41bbd00b201a0b340fc80d500d10a261a986e9048a0a241bb86c70ab64b3426d84f686ef0d4c8578abb0c9619340a98eb3158e3bf4128839b0366021c6524289848a0d4c17c91ab23160b2c9668abb02a63bf2122c641259a05762e4815d0b890076351804b12320a244e4897d003a1ba44f18347048a264c00686bf110e2f7c4ef91ed13b9003622d800d071a2c7489d42458dd2278c1c4800d13be49349088bef110e478c4b2400d88b6003462c913a803b0a244be89dd12322794122866313c627245908887193a2d4c4b28881151e240c49d88c50da61b542be857b06ea0ddc26d8a1713262fbc71e89b909b2138400e83c5039a1be2122c28913ca24644e4897d13ba240c49d88c50d46012c1838cb30d9a0dd414e879313be16bc46d88951126226c3ca87a11bfe2104459870f1bea3fb4406821304221bf43bf871f048a37c22a6c54d06511b3614489190d46012c4ee8cb313ca25f44c9879313be1b341bb88db112e226c636870f114226e45f793fc8d9b27244c98aaf0af615f4481893b118a285c3958743170232743a68bdf1c7a03dc471896517de0bec4dc8b910d9a08041f382ed05e21be41c28387162a07348f54b818afa240c46287c310ae1a5434d86370b422e02557ccdb113230fc5f485a7137207145f789648f27190426c87931ad2485451b47938c82136473384db266a2eea144c9190d46012c65a828911a2243c4a389830f261ba45008347153627f435f8887111632743ca8c3f15c238f48a98aaf0cb2)))) (q (q (q (ReplayFast.packedGroup 6 0x4c7610c91e4a63715ac3528879187e36244e6898113ea1a9413d887b0e1e21dc636887115b2233448589ab1fea37e419c93691d2a4c6632f869a9663080459885009ce313342c6856b0aa24c6402593870d4a21bc3fd8e7115ba26fc2d79352a633163c2c685911f3f36948f24551871615447cf5315939226dc69a89cea62702140448a5d22d94bf6024843ea5ef0e3437352ef80ce07ea972c38f251d4b769a789aaa5b32ddc4af4f698cb23da2957c5f31de13d769c492ae99c33d7467052cd871e0bd2854d30b000642a2960c46b0b454afe65c86ce95f72bec4ae52af83561b9a6f5c1f91bd54aae2d89338a5530bdc17745cb83f2172a951c90d025d2f664c18bd9135907d60fa85c4a5332aec03486cf04e61712943c38b0dcd09460098251239e0c92651d1bb0d252e0688c8ca30b862e0477e5279a3022adc9a889f8a4e72adc9a5526b9146263a92dc58f0b2201e2926cb9312f1492e502923d9a6627025dbc9f71a6626f25d2cba5111a1c3c88f8bb6a473267c4f189b311d225c2913d121043d485e0e183a2a42b0ef42f34a6b933e278c4d98a6b12e147ee34193da9e0b3c1423d51f996ee25a28fbc07b05e947d62c7859100293b9e1a38ee6a3e7477452051f18022005401d4ba5920226aa569cad31749478e1f684c11af1457e7b19346906720cc45048f58cf623d2897c409223940b65328dc903f6019c1ed4ee3935e26cc8af8976994b44641de911c992744bc46f467d8c62170c8c042bf8cfa18ba08dc00d007e046c0438591071a0564373916d0dd2196426d82bf00360c9c19684d3194a078c0f283511dea468c37682fd08120b3c2f580b90be227348c084e31dc61ffa15fc159071a3cea08dc03f001a046c64984db057d324e1c48cc90436449c6f786b10bd10afe01f811b05a6003415f8c930b1e1ff4179c6b122510afe08d82d3007e00348f1858f0ffa1a146ae411b807e003408d858d0b1e0afc2fa82f31b4b006c00984090d0a352a179c03f0236003415f85f10b1e47949ad42bf807e046c2c7800d05e6136c15f46ed85fa22aa179c013239e1a1437642bf807e046c2c7800d23ca0054264411b807e00345c884db023617c42fa890d1926004c34182bf0dd21b9c35786b106ce134c0878da51a5e3ca409b8cb103c2078c2f7832b07c60cbc1794f29a656071a697c90d237a34ba6d2c90d02a60c7c0e38137015e0b34697c9f91b4a2732649c00d0be2003401f91f317230e2c788411b801a478c01f80130d0640f403e81e1205a478c009800d007e1a0c2f3807d07c61b9c1b3903d03ca078437482bf2302046c649832b065e0bcc17e82cf01722e444e642f3a3023ca417989c49927054c18f84f68237478c009800d007e1a0c2f38407021e40f403e890d03ca1ba488c8c931a5e054c67a91f1038e046a697c5551a5e0caa8f8c15319ea071c0984c938a66324a8f1c03f001a474626491b714ba3c4400a51b78d06100c2f3517d8f422daa79dc08505613c0e02f88070a0124862808992836712ac25785e6807f00fc0068f0309b6248400d84d30aa246dc04281b319121a343768f3b22f9248626d803f09b2134c49051b7802609441968a5d052a17d42048d4a85630ac4196505b85160a3c2f44f03807e00343128089010e47ac2a8821b20b534b60f285ee99f719744e04ca59a5e329446dc0651a590afe22c91b6807f236c781803f0112021c15f800d0736086c8c1903d0be2134c67d91b78cf6298246dc2bf1e06003446d84d3007e0224043839b043640f42f885f5236d15662ac8554a30712a42528bae8ab3156451b90f50497092c1954f03a3d600fe01f86ee9773136426d84c894bb447402c8a5d0bd100fe15f8367001a136c01f801b259e134c46d91ab230617c42fa890d081223e42f78159035e06940f2832b139a0cbc1ab835301c21abc09889f517723c0a8c1c2bf001a00fc46d91ab0bd201640ac9182a3570a543465183801a0afc01f84d311b64b3c1b3820103ca0cac197835321ea156485f9183131621d44d048dba0ce4ec412b86cf0656054c510403f89b6236c26c91e5007a00fc03f839b0d620bc28d1c10d039606d246dc4d9099300fc02085ea87c326e45d189c0857f134c46d8089010e0afc00691ab0bea0ffc03e84a307c247ac00d84c920d90f8646d800d0112021c8d585f500fa128c81e820107fe0afc26d84d90106468c83683e10902474485786eea3a327ec8c1c9972382460c5f24cfb93f633ec4fc46e5932615dc37251c193020a744cb51ab91b600348d582bf236f27d44fd8bb98cba2ee28d1c21b175e332417684a923452ee68c18bb8a357136c33d84d91aae020a8cec015002601048a748db91b61bba8c6c5eb0bce0a4c346514fa29e23e246dd2a311b5458632e89d091b70afc00684db0642236c2fa84d922c21bb43468f5d250a0c941aa901903fd1bb62f4821903ca1bb486c48db801a0c8426d82bf098e136420483df22c245f43468f9f1eba4a142a98cb52032236a8bec5ef11f20794376477f93ea19744fd455b8ab243d451b855b1442093c3bf513f93b627ec4cb8577227d0c868be864708aa1b3c1908554a2eb1924367513f96324cda88ec5eb128a179a15fc4d3057e1bba879c40921ee299215fc00d0be20afc0438089207a43cc1ff90fb094641b41ea91eb21ea) (ReplayFast.packedGroup 6 0xdfc266800d0dd21a0422d827b0b1a15ac6a58e191e2e4d0c4c98fbd866e42da78bcd4b099a15ac2c6827b0976116c340837f001a1ba47308e19066e13340068abf110e222c4468c9d162e30fc38784e117d2168c1e1926b0966288c8364e71806a30c270cc8f7125e269c78b83e30a02201c58b8a95156e209c70c8e709e2f36644d54d4b89760dfc266800d0dd21a0422d858d0ad6278c4d9899f054a0da491c8d4b07c6140440787a70e1e0b7416f8e89074a08040718989036e17a437682fd1d531abc8924d4b899a00343408d4a9cc312ec1bf84cd001a1a04730821d0bd217c44e64e61899a0dfc25d845b134a1ba44ea83370d02264430582a5114639843e0419790e221bc3e587fb0b6614040cb850486ff0dfc3794e71956226cc75284e122a6168c9608e9520523aa224cc9c915ee26921bfd01d1ce24b9c25d837f1f7a13342b5845b0b1a012c352887115b24d149a080390d4a21e461f8d8910f61c3c43787fb0a0a038c972849907e23c5c169827b268e2f446185347837a0db41d24f17813a3c5a24cc6a510de1fec282803905a621ec387887718da09ec4c18331053e4f146fc8a4f1c9230c425c84990d354d16352886f0ff621c456c8501268325f45af81e913b604fe320813f19cd4b9e25d84cd0b1a39c480e837f0ad6116c02586a510de1fec4d3850501c64b9426c92e6a67b16cc3c7437fa67a13342c684bb08b6012c352886f14524a5c01c84cd0ad6163413d84bb08b6012c352886f0ff621e461f8d89266e28a44388a950d0216442c78ab106fe0fc41f7901f200644242a7862e86ff1a9443c8c3f0ad63a9443d870f10ee31b4340827b13320da4744898306fe4e443188b93267212e424c8d06a67b13342b5858d04f612ec22d804b0d4a21bc3fd8879187e362499b8a290a02248495b89dca66f22e44d689a7131a140428280ef01e224b42d982a71ee9407625d845b0b1a1334738804b139e13342b5827b0b1a272422d89a515ee3ef4352887110de21ec80e8ad90ff61c3c99b4fbd86fe0e3c340858d272249a426d84d9042e3ef299bc937118225ec198829f16be0aec6fc8e4903d624b257bc9371182264430582a50d5a21bc5148d6105be084407780f1125a2bda894c5ef2252276a99ac69d16ce4c761998e94a03b27242b5901ca2533b9426c8408993f325464f50299d4a454c8144e5f8b5e327a5ecc9a51cbe275225dc4bb17b2133400686850be24c742f44c498dd2281a5ecc4bb099a00342c6811b17b215442b58c490dda33b68948ced13b544a64d3898d1852257a624c5510d0a26ac4ed89bd132e0da41528c4916631e8458b8b3105b92f66342856b17b217d44d58d5d132e0da42f4898104020cc443a4efb8dd2267a5ecc6e9137a26ac4c089f909823a5a2a8c2f9225112ee738858d099a3bec2c68e7117b215ac25d89dd13be4e743528877107228c410086e30aa20bb417b8bd112c915463528877107210b225dcbd91ce20abc266827b0b22163c2b584bb13a21a94489894b13fa21bc43c87fb187e14142808b511d4a038c1f883ef0aa2266c1c7936c8aa31a9443c8c3f10de1fec5e080f101de285c39b87cf01962cb496083ca897739c45ec827b0ad64cd4352887710de21e463687fb187e14142808d89105615442d7899901e24cf425d482b8d4a21bc3fd850501c621dc41c838f05de0bd417b820114622f444b545518b1a39c499a856b0d4a21bc3fd850510f230fc6c4850110e22a545588877107231b45ec82af04f620ac208933713323a9499f855113194cfe1f7865b0d4a21bc3fd8ec310e22a54558887718da1f2c15682ab0dea24b439a87cd01d2032c9188b2ca66f1a9443787fb0a0214144388a95156221dc41c9337267b10443528879187e21dc63682af1d4a4c6499cc6a510de1fec28280ef01e22f047618501142e1cac39b87db01960fd47eb8b2c90571404282882b01e212ec99bca7726f228c225dcea5137e12ec1f48b930c6e214299ace71099a15ac4e7932598e60fc41f786a5126e230443b886f10721fec51882010a0a038c52692cd13212f5e4d6898d14ee2f5a738d3250b1a1a142c8858f1ce14c964fb86850b1a16442c793251ce2276a992c6a510de1fec2b586850a020f8c6a5cd4b23c93e7e69989a29ce34c947cf4bd9899a16347388bd91df715440254e0787de0fc477d82111f321f3449692311c0d4cbe32d85af183e0fbc1f8894f11b2201c41a85051462038c1008a4d05ea26728d7c6fb1edf3dbc2d14bd98b1a39c42a891af0aa239c426687990ad61a94438887710de21e454a87ab10721fec61f8ab10a0214147618d8901c62f644c28ac913063b048da83f104022934966897497b315ac3fd8505145209ec73d8bd913fa26bc19883f107de0a7c9e28f97149e407c0618c3097b315ac3fd850501c614e45ec85af14620fc41f7932704022934966898c97b326b41988f97053e4c9c9e28a4f076616dc06186f90dfa1d043ac80f31cb60da45ec479992f61e644d2531989724c62994c29d05ea266298dd31b13021a944379197264e26aa98dc38b13ea1a9443c8c3f1b1221bc3fd8877107223344ed89f30a02141451883f107de038c526820105ea265a738ce710d0a154498d898713620cc44fb8ee5040208744ce836910e94c6e2a886851ce2133498d93259dca)) (q (ReplayFast.packedGroup 6 0x21404486810c824a42014c4cd09fa0dfc24c802900960e0c179827b100a1a944388ad917ae373c73081e9275e07dc8f24e6185e6479494286e7052247226e7c6a510de1fec7618879187e21dc41c8c6d0b5e196c5448d4f180629dc7608ec71f2e1414752933e97af133427e837f0932012c352886f0ff63b0c4388a95156221dc41c8c6d04f624bc9cf89af082216bc32d8a3114ee3b041008f970a0a038c9668bd6900b46944d689fd121e251c46884fd04f6021404486a510e221dc437887b15b231b43878a4b18fa20144cc4c7d90de28a443b8c6d10e20da415282df0f9603bc07885b50b6e1be498c8a169497243c4a388d113060a7c1988df9264e2d7c52785b50b6e07a406186f90b8a285c31884b90cbe1a4a415c4db0f750e0e26684fd06fe00a402586a510f230fc983827b099a13f41bf849900520bcc02583830d024e6c4f986a510de1fec7618871152a2ac4514882b1356265c41dc57506d2407c00281ce905709ec26684fd06fe126402582f30d024e6c352886f0ff63b0c4388a95156228a4280933707de0fc480f89968f0f2ac43c38a1687070e0c4fa4805a736136c4a2838f0f770bb49c682f48707126426684fd06fe00a402586a510ee20e48cb886f0ff614e44f98a771d8621c454a8ab118da09ec32d8ec70f760e0c352887718da196c7638839180628c44388a95156221bc3fd882b1c8a265a3ddc4fd0d4a21dc636865b1d8e20e48cb886f0ff629dc7618871152a2ac413d931b070715e438287f31b9e26aa014c49906fe021404482f300524a1c4a2828f068227fc22d8a050cb6253c48b830704f61b4440285790aea01dc39387bb10761f0441a885523da1a6c1c192189077261c32d894f122e236418386d1152a2b6473d883b133a0e0c6f78ef7060a0cbc87a8111074211943e1877317be2c2c736483b8cb60a748f68dc317be3a54525480587160d044c3845b140a16bc32d894f122e2364183827b0da2307c9978ff507e22b6463e80770f7620ec4ce83831dee0bd419780e3100a0e8241dc29d23da370c41d8e951b7131f60de8c7d133a3bdc17a832f01c60e9c402c8050a0931f663e8f9886830d4c670402987160bcc943828f2032196424c845b06fe1a94438887710de2a5463687fb15623b0c7308f170d4a21bc3fd8ec310e22a54558887b0e1e21dc41c8c6d15b20e2c80c845b060e09ec3688ec7203a26142bc85751cf601dc3dd834105a600a21a0c98513360d0466f83431c294076352887718da3b1c41c8ec110de1fec761827b0b5e2c2c53b8f978af21c143ea923116553c5e13d89fd130615e473d8edf8d2a1a6c31b8e949cc30dfc24c86a510de1fec7618871152a2ac443c8c3f145221dc41c838b05e64a1c1479019011202144a2865908b609ec28285011b12038c76f8e611e2e266c4c28f9919be4a0a78bc4990d4a21e461f887110ee2a54558886f0ff63a9417992870cb23b0c636827b0d2a1a6c31b91531d293986352886f1452260c4cc93291f32398276fc08501124db2730c6a510f230fc7528871152a2ac443b8c6d15b209ec6e18a2f9d2a1a6a2c7c2f30dcd0d06514899b0682261224cc4cd0b1e26941bf82f3234a12642ba89cf11fe24dc46089d31a9639844e88a2f0cb60e3c70c89909cc313344d2868116da339c9cd897b03d226441988fc0945f13344e989a505e646944e788ff126e230427e8085011227448d687990cb638644c8939b128a0bb417b8535009228bc7828f129c331ab443b886f107228a4760901e9b9f196c352887110ee210441c8c031d822da43e582432619352e26689cc9847182c9b54591893a45922c7c27b099a23fc49b84990aea15e403b87bb06fe273c4e982f308b646b4266845b13a2196c183827b0da21a9443b887b10721c3c2ec9287051e498c8f680299dee0e0c01444998b1e0dfc26689cf13a613f413d82f309324e6c340932513a1163e1bf84cd139e274c22d89d118e60e2c49b88c113a61a9443b886f10721fec51882011c8a264461182f486ff022427e868505e63c4414884d91c1e0dfc2c789f70aea15e426d85908f0f3db465341cf8aea15e4354887110de21ec54a8a290ff61c3c5588ec31eda4c2439389ab1ac21e1c5c6871b0e421cec354887115b22a540298b4d1c5a032c0e78b5e994f4c2437d878786660e822c8c08909fa1a141488e0f071e0d9c13d8085010217bc0e68da507c610445e38a83132e1a9443d870f10ee2af44388a95006a03bc0758f6d26121cac38b8047228e38b22c7c2f309fa3c441488685011217bc1f184d90a02383c3c3887923a50dfe17984cd13a63c441c789911722269415288ff126e13f4146829106ce1a1413d80890bde0f8c356887710de2af451487fb148a0b7c07884d923ca14040f384090aea07a4208872b0e2e4c3a179c4cd0b1e164417991f50022004c020837f001a4d6c2c6c5f122390dfe2c8858f05e647d42c6913b0ad6329c1bf84cd2792023400980110fea1ef401886a9169a21c443b886f10f22a5441c87fb187e13845a885011c92454c7eb92c107e2360c1e5820f1b9d12ee14f8ff50d520cc4438886f10f221ec7cb8edf152a2b643fd8c3f0e1e0aec282850101860fc461880f306d61d0440691ae86ff0bcc36f925a85e712ec1bf8d4b099a0034340821d05e617a26a5ce610976) (ReplayFast.packedGroup 6 0x215442f87a10f561c3c65582df07420e9410080e3065e06dc5eb86e1036a04ec0a7831b157608d43678a3703f209e216bc9b105ae1a6c26089c30be62ee40fb81e70b8a193412e42d7933a0da4100821f03c235843cf87a1152a1f0c1d08e53065e25bc16880b901aa0b5c2744c6586d20bcc014834103121964330865f17ae285c1008d610f461e8463687c302da329c5e3c4bf0c6a1a72308ca0513620da4152894f122e23644c3833123623de47448fc720221f142da85b70476184463686f51055294631b86949057294434a47b58e4e1bd40778fb485ab0b5441586a910f61c3c43b8c6d05e600a400591fb041a0d040c487b5054a312c47988b51336400c0fb8b2d07420cbc5db82d0965b0d9c1b583090dce0e9c32c81c31dbd1ed616a882b0d5221ec387887718da21c454a886f05e600a400591fb041a0d040c48b2d0f6a23cc45a899b1eda1e3c1d08333178e228434a898f0c6213842f99024978f198430190ac8f6b002c10682f3005247ec1a0882b05aa2cb4354887b0e1e21bc514887718da062465582df040200dc5418bd70cb21ed2596c6a910f230fc43b8c6d03120bcc1b3836906d61b9c4c988f3116a24ac4cd86591eea16d445086950d3618dc25c8e951f2e3a921a0c011002601e48e886590be60d0216ac82b0d5221ec387886f0ff621dc55e8c6d041a002c47b892f134e26345e38ca91896136426d881103ee0b5401583a112be0cbc16880b901aa2cb416bcabb1c110b5615382d506e20b5c115850516de395c3b481f0978f00a400582f323f640bc0c4898d135e23dc45c882b0d5221ec387886f145221dc6368871152a08345e38f6d05ba08041038bd70cb23b7a5ebc4d91c1d2f1e43b8c6d06ce1b9c32c86951abe18c42f9895998ca170a415c4cd1322002c4d282a513a2182c01482f323f64f244e488ff126e230410686a910e221bc43d87ab14521c3c16f82dd01c6080426c8c7d1c1e090463786e1063606dc09d81b48f6b0e84103869b02da4c72106c9f7099a002c4e689f50a721aa4438886f10f62a543d58a290e1e276c4d589431216265c46681591eda0a9416f82dd18fa3dd40778241041a16d4714831a860326bc1b4899a830b00e401a8bc7120505668c8899680170bcc014818505a644841c486830ffa0564563832d05620794664800b1bdd061601484cd10560d9c1c687b50dc201e487d848717ae0c04670818512b2274a670c90d0a62408c0e3817b09b6043c8914bd7899a0d4c26c91eb03ee299445482cb25b6443c18141858a620c04354887110ee21bc43d8a9515b231b4514870f17ae4c2467088d51226277c4cd898524963db47cc8fed21ba081c0c24ce18d5221ec3878871152a0c1c35c93091c1a25e44588f6d19c234ca706c6a910f61c3c43b8c6d121a3834330869b074a06dc8118e61898207144b04e0d8d5221ec387930910f21d4443b87e5121a362c01583a1074a05b41a181b7037a408c50b800112c21bec31a8d3299230f245954bd7918224dc47f89c913a226442b489b712f61a6c648829d1f3234cc3308dc30c6a1c723dac7b5105613341b389cd060e1ae45eb82af13ee250c4fa88cd0d4a21c443b887b152a31b43878df79eda369634a8ce18742315e31a86370f652f5e41587b506ce276c4fb890b132e23348e089810d4a3244438887710de2b646368a291b861a6c7f68f99040e3a523dac7b513ed2c967b68df68f6b20ac1c68b25099a00a41b389cd08220c1c2e686b90d4a21dc437887b18da1fec3878bd7055e4d6c4ed89431216265c4fa848706fe19841d0816d074a4ce403b85a10f6a1a7431b834c97af20ac1c684cd00520d9c4e686a510f61c3c4378a2910e22b6454a894326b6276c485899713ea23348e08981090e3db47cc86611b86061416e4bcd89661a72592c82b071a00a422d8b24976f02e45a64b2593ee0bcc2ff802910560e3486c91b706ce1a9443d870f09b6020c88c8bb70ab2152c5c4495993c226744c3895912dd20ae17986e70d0620ac59285f317992c9617986e70cb21334014845b0312056479d8559158e0cb41938441046a0cbc4ed89cd13ea27dc3528b2510e221dc437887b152a210463687fb0e1e18644c08ec3132e18dc73d83a10d360dc474a482b89b6136417986e70d06196401484cd105643cc96d834102b23cec196832703c61b242e4482b85e61b9c34184d9081200a49ad81591e760cb40f285ff0bd5116e341935a868339448ad93f88053134c17984cd005200347888291099a00343428085011247942f485f51b4900a61a080291c190d0637984d305e60d0422d80290d0220ac4d3939b132649b44ee482b85e6116c340939b068200a4788828d20d218a40b2863109a609ec4628903134e264c352887710f631b438793351145116e26983410052021417989df134e116c4ee86a510ee20e4518820117ae0e3c6a7882b12f92f5e4ef86a510ee20e4402445b81123c44342829122510d06379838b05e6116c014808501120d045eb91210cb225146708def05ea0cbc354887710f631b43878c5704f6231448189df074e070c0de8ede97af134c5eb4c4d9142263a5ebc2f300522e4435488771072116c4ef8805a73a10b22e7c8a1137d12662ba85b10b661be40778c4d178e173c7cb43839f2e39121bfc5791eed00a637983830052))) (q (q (ReplayFast.packedGroup 6 0x384c5a98b2b01e64154918433b8d5221ec387886f0ff60e242bc81bd0a0a038c0cc91eb05ea0e8c1978cf280eb0bcc014800b00ea1334025819f13fe2674502833b106a47b219dc487099a012c4ff89e1152a0cec1a091b910150d064ff837f0cb613344e9894f122e0d043d18c6d107234d43388ec10e561f4491884e08683261c18384cd13a6253c48b88d90d7227dc1a08367069a059455d84e3215e02e451b81f911510d3632d834d05521ee441e8bdf0e1e215c6d2434d8cb645ec16e8005000e3b041098e2d17be215c5284341958e054c55d8a9a867727fc14e8e8e833f1a2c97b8e5080eb002c03a89df133627f4354886f0ff6067c106c3f10fed067e26689d10d5221bc5148877107227f41068cdf1d82067c140c21306e21eb20cfc86f0ff60dfc43b8c6d10e227f44a5891311aa285c39586f9126a067c459420d899a2744354886f0ff60dfc43889fd1296244c46a82f30cb2199c50b873705021b9c1b3820d0baa174428382d90f950a06354886f0ff621dc636829d1eea067e24c819680eb002c2668539033e01d44d38993273a0da445d407580ea1a940c2887110ee21bc54a884110721fec55882810cb616bc7608a77067626343e582ad05561bf43f78b690482373a19dc6a510ee31b432d8ec70b5e21bc3fd883914ee3b045188a8910e22a545588213149a3e5c28242818d4a21c454a8ab110de28a40c28947135a266463e888f040e358203ac8c1126e23fc4e789a51322196c70c80750aea2bda0cfc00b033e264c9ce89dd0b5e2b0a0cfc19f001606142668b290d5a21c443b883910de1fec19d887b0e1e31b454a82af060e1ae436883410cb616bc5858ec114ee3b1c8f682811eda0d347f48c570d290d363568871152a21ec3878f6d10ee31b47638879187e3e5c2d381bd150d0d062668b290d5a21c443b883910de1fec19d887b0e1e31b454a82af060e1ae401482f3128e26641a08487069a37dc7148b2c869b1ab443787fb06fe251c43d870f10ee2af44388a95055e0c1c35c82f30cb2198450b872b0f621c5c37383671eda0e84015834d04ce451c6998046841b1ab44388a9510f61c3c7b6886f14520b7417182a901d608321a0c68b25ee02320cfc00b05e61aa443b883910de28a41a087fb19c221c454a8ab118da0c1c01486d1033e121c5178ec7173631944c189751512300c7608a3104260e0a632c6a910e22a5443d870f10ee31b443787fb18c9364e709923698b3316443c4c659eda3b1c55888a10d2a203431a80550d360e943ea85a109c23f5c9184b9b9d8e2ac4140837f165a39ec271898301821ee67608a1b14610a06763899915123b0451882811f2e14140cc87b8965b3b1c558837f06e22a1e50b86950c6a364a517c00b0d5221c454a887718da20e44378a290ff60d046708ab115b2196c3308ac913320a747cc8e7b145e370c8564a2f8c063dd20cfcab10d164bdc7ff80130022005404689290fea3ecc544865b0b5e300c7608a3114ee084c0cf4341899a0cee4e791ed1321067e5268e068133196c4f9400b8132002c17984cd00520cec4e98a05136227dc1a08987053e0cc48d8882b033e39443418b9b21f63a244e187c10f8a13043d58c6d062a1a7430388a0833f261c26d83910dce19640cf482b86620a7c1b582411cd63a220cfc1890662245c46c819f0f861f143ca8c6d067228ba0cfcb7712de03f4664819e8c23198434d433b8c220cec1a0c09909b6002c179802909b220ac8f5807f068120ae266821b03ee079c95d825c8677002c26686a910e221dc437887b152a2b6463687fb0e1e0cec4e888d51226252c4ef89af130a4ebc73d8df91d120ce40f5836b1c2a3a5471d869a86771334354887b0e1e21dc63686110132002c17980291c1a06241c886e70cb2319419d882b12ee38cc45080fd12f22cac66485f31b9520ae354887b0e1e4c2443787fb031221dc6368871152a0b4c7f1869b14a20e940b68ab10b42071441585051c26392a19dc6a910de1fec670887b0e1e21e461f887718da21c419d897712fa22c4493836b165a1a6c5288e950f96228425c8e0886771aa443787fb19c221dc636887115b21a6c5288edf150e0cec1b58e949dbf21dc63686950c622af44388a95117239ec6af8e950be60a042e28e6d83d208aa632c6a910f61c3c43c8c3f10ee31b44388ad9118223fc4d2897b18ca0cc419c869b06d60e9c74a85a11d493836354887b0e1e21bc3fd887718da21c454a8341090e1a0c37390fb06ce4c246328ce11c1a25dc4bc8d33114218d433083a5037a1e1a706c6a910de1fec670887b0e1e4c2443b8c6d10e22a5474483a1074a05b45588343037a3e7c6af86350cc21c72632c9a51d1225ea308c4cd0132002c179802918ca4d6c4d589cd1c1a184272bc0fd255138361c881891c1a27d2714c1c31ed60e9a706c6a910de1fec67086e70cb2276c354887718da3b1c1b5887b0e1e21e461f8871152a2ac434d8a5111422cb425c8e951eea382675285b51f2d338601c80350a0e240a632c4cd0132002c17986830dce0d9c4d589cd0c230b54354887b0e1e0e84015832f12d20bdc16bcbb705990b56354887b0e1e3a244c04279837a0e92106c0cb1699026616a8a05001626c44ce8369054a278426689d3129e245c46c82f3005247ec10683410c22026463282d710ae) (ReplayFast.packedGroup 6 0xf0c05c843f05a2478414c44c9a4e61e7c3e0845b1ac23a244ba445b931a3fb44bb430d84f2002c266845b0619040e08189d488b7196408d845a8977490c27b4499877a102222dd18124f23c1a186c00b00f2021c13c84cd001a0bcc3738391035e136426d8409121a17bc2f393b70d5e1ac49ba8cb11a5d01e6269830d0016133400680290dc201e4190c5f500f901e6266800b023600a418683930dc209e400682f309b2136c03c80830436460c81e86af0d622434178845b1786097483f81e703fe0b3405c832109c63274443934a88b71554616817323cd0c868c089d5256222246368e38861b002c266800d00520bcc22d86e685ab17d426442798dd2002a123c9c9134a264467488b727e9067e4198bea8017134c005415b9ad226420a4ca8b0d49012e16989388017002c0ad82f3099a052402580290de645b433c830d13ed05260a486f282af079410f4149801605240ab86411a49055e005815b029226ac17980290cfe1b9c1b382d508b219fc043937f0c5e136c51b809b233646a20a4c00b05e6056c0148157134e091c0e791a50d4a21c456c819f0292339c6e6897c848f055c0ad89a700160bcc4c982a5033e1aa4438886f15b228a46558201048e46940a48ce712fa07a497142478cf22f5a0cfc9db02af002c179815b0052067c0ab84cd039e05248d28ce703d2091c3208958848f2694880897a82af002c0ad819f048e1b8400582f3033e352c0c2815b048e09e426c83211356250c3528877107219647608871152a2ac443d870f10f230fc6368ad905a6055c22a861f241e07342a4855326161b3c4c0832f053e39ec5af84bb012a1a545b780fd264606d40db908682af055c2aa84db276201fa190c029162a4db213cc2f30052073c4f94157829e055c510862c848f0bcc01481cf234a1b9c26c91c70722091c8f741cfa2da19e41c88078833f002c179815b099a073c33c91a504f219042e183c30d5221c454a84e1033d09e600581cf0cf2056c6a58185132e1a944d5887b0e1e0da49848278839f056c005802905e6163c19081cf234a091c4cb815b0d4a21ec387818506ce4c244d5827984f227ca0e7c15b001600a40e78641048e4b6c9b141cf8642056c2c78367132e1aa443d870f10de1fec514887718da26ac1528cab05be080407785ef07c614040e78d0b074a0d062d0869a8643002c2c7802902b6352c186c64126ca4b6c12342798d4a21bc3fd820d10e22a545588a292322358470c82130baa20ec280419f939e26944c883690d5a21bc514936a82b71bcc179800b02b61b842ad832082b70bcc005815b0dce190483386292622399a0adc2f300161b9c4048aa682a701d42e341278e3e1c6c37e87b501de3ba203ac1f71771002e3798127099a00a403a800b00960bcc8908389033e128c25489e113fe27dc94e855902a6152c55d8cb50d9e0f0c96d90f50b8a0f540f089c305ea0fb426080e31d25049e03a800b00520bcc093815b118a240c4ef939d13ba269c3528d4f10ee21ec4be8c6d10721c3c528830d13b61264373836704f10cee0b68dd2861b1a2c9cc913a82b713340058075024e056c1798029234a0cec24385cb0d4a21ec387887718da0614186894b135e1cdc3c3857909321b9c1b390770cce1a9443d870f10ee31b41a08b89097e1a723c3c075099a0bcc0058127234a056c014833b0b960c344fa47378d4a21c456c93af03d227d42e383c324b90c3629c84870d4a21c454a8ab110f61c3c43b883918da2104437818505e61ae42d7865b1d8e2944760830d0e6e0abc4d584990dce1a541b391710c6a2c9239bc539090e0614352886f10e2210443d870f152a2ac42d7865b10ee20e46368ec71d820c3439b8976861b1e3c15682ab1d620c3239bc4870d4a21dc41c865b1d8231b45288ec70b5e21c454a8ab1030a39ec62c86950c6a364a2e5c4cd001601d4093815b05e600a48d2833b13a21e644e684990dce0d9c32d84cd11fe2304356887710f631b441c870f14a209e613c869b22e205b474a430d855a0aac00487f316d20c341d04499899a1e7497d433b8d161b9c1c891c722aa40bc00891f10082213c5448d4f106224a423d881f05ee14d20adc2f30052056c24384cd139e27f44d6890f128e4694352887110ee21bc43d8c6d0e1e0cec4c189f3178e12642bc92fb0dce0d9c83b4579946e1b1c2e58b2a8933196433086e706ce0d0643d870f10e22a543c3887b0e1e09e219dcad913fa0abc14f8e8926f60dac525415b8d164e64046412780ea002c01482f3099a44841c4865927121a2c25684a302b60cec4be89c913be2774354887710f220e43a891b5040237bc17a80e311c62594092812713b60d048ae433b801601d401482f322421964352887718da1a2c25184a906761a5431889f5253a15642a586cf196a43d41ea83839142270219dc4cd001601d4014838905e644849c4815b06761964352887710723b046368ec710de1fec3458487094612b42d78a8914624c0c1008def05ea038c1c1850522e23e5a1c1c4cd0d4a21dc41c9315139a136c0858125024e0d0621e92db086d0cee01482f322421a2c32c82d3099a273c4fe898306760d020adc35320322b1c0a9815b0f7649240f2834d84d6096a1a0c6a910e22a5473d886f0ff621dc636894711a2294434a88a10c6a1bec38f87410fa2)) (q (ReplayFast.packedGroup 6 0x3bc432692af1e1215b42fb85c9011a14ac72881e903f23fbc4948b390d5a209c438887710de169c0e085a315b220e43fd81bb097e1ee47c68e950e360fbc10786f49b9f018c12790689b9b0054009801115d62aa47c2913a9b9711ec251843c9b773ff44d982a5133d36e64bc8961067a1ba464789c4867b271c4bc84df12c20cf401f89bb0ae23cfa6d2c6370d39364e10d80ac9ad30bf46038dc5034a3ca26a5c40117e637b4251918c9a93366469ad0470bd534ae2e092fc89f311fc168924309f2158a5c0c9a717021e84695493d934227944b9893d136934be60490051c0119be222866f0c29349649f800b12ad124e00280a10a861504249844a9a3f15dc2b689a100162652667c1c302d20e9a658c9a118fa15c4655cdb91131324e265899098fb26644d0866320f5295652a8a3898cb130402281c50b5a209c41487730fc631b4118841d0baa228262fcd99080a39a42f8868903c240b262dc4cb13c93166031856698af35444b44c3184820c52616ca0f0ae227ba60bcfa30c4d2b0e0e28ac297eb086c4a4c94905d92dfe5bf811e97af13645dc821b1b3502b646f80ad19252f364b8899f13de27144f181c51aa201140758ed6978f006c6cd4bc386560c940d58fa0974b26444e489d719d2272c4698a750da92e6e7108f5324e92e066b0924105c52da648289d896770dd44ca4b2d97da2592594c7af0a812c967a98d6095ef07144b14ac39b76169a274c6d5112a226464e8c3f09d2272c622896287d7082c1f586650bb92a6e0d081c695172c7c1ba917d11292a262b88994950f2fa44d14a778a5a04e409a84fb02fe3d1252cc101237929563ef87fb1f1d29360fc8068949724f44d04a2f83c2366a4accc9d16a6275a49cc3e707d6286247ac4d5276e0b2a474cf3f130110a6214890c917716dc3e548b78a72315243acf1d01b21b2c00183d309f5216e85882ca909f305c62d445fa232117a41ec6c31da120ee38287dd0a0a1404618800507e920c61fd83cd087120b60348abb199d167e4f18b3313dd16662cc800b0b3d20264ff8a3114091fde00586f08f770dac72947b985462cea2e5c5f30b85054e06c80b90f761bc44fd85cb02a61ee22e5c6ed17de47620a9c0d501b2003437686ef02a62aec1e185ca8f771bc44fd80d9007e02e492287b993ae358c4e387b917d20f0c9b788268f73358c3948fce8f63133c3d847b5921a1eb23d8c4d110b51eb606d82fd0a5a435409c479d841629645f5479983ee1cdc50185f7138e45143c3c9e51ac6317a39bc4cd00191ca62f885c70b8607a43188b9310ae21743b98c3f20ae2fa44b990b51ac5054e00685f102a5172e4e386f109821ca45f485cb18da1f9445084170cb20f8c6cc8a03001a2e1c6b18627243a437c8a247299b76275a2e5c7ff232915664d089730ab2152c47489b48ab70b3480680db04ea01a22acce210a97133401f45498be240f470744c9868e3e941d0445b801626a222cc7a11f0111564c690c912e90ce636f86e103690c360c7818d05bd0bce5478c6684f31a049cd41cfa2da0e3c0e7407998da2f32014c0150022004c427400b899a0bcc014800b001a01e433c83391b320c340e784d304f10c36266800d07fe152a13cc00b0672133400685f100f219e46cc811b05e6136418684090bd200a410f81e10b8e0f0c0f286290c6209e422a924514d6326c5ec445580160ce4266800d0be201e433c811b05e645b42f48029043e07842e383c303ca18a478f8631223615241c981a51e4a08041b3827906be061c05c845908aa139c2c7445986ce267c4c48a5510e911563fc8c9d1452221c7b1845a8673134c266800b023600a4179800d00f245b433c827908b20e4c26c8367067217d42f4820109924734907845509b607940f086290c62195c031827709ee046c4fc8559110e457a2acc7a108b635844cb44c9978620b4361862888b345b40e7839108b2347c9b888f4867309e4266800b05e6003403c8679023645b426c836700520c345fa8393081206947df85e70d5e1ac47bf890d026e005c0f08cb1174a27e203cc4d3099a002c006827900f217c45c0811b0052132419c8bef09b63fec341855907222ee4664821b24063bd45e18e770b860f0c2ad92b5110e223464e870f09c24a7c1a392a08ab727544d98971278a262219cc4cd0016003413c80790be213245dc811b067218c42e281e903ee172c88392b51dde487c4434339899a002c006827905e601e42f884c900520c342ac8bb90ab619640c4811b0b1e172c35d88871112223464e879518da1c3c3948337067249140a98d4916890ce662583371ab223cc45a899b12ea0ce441591b11d2a1a62394c98d09c20f0c2e3815303d230644bb45cb9366267c53582a506d21bb44c4833110ea2b6c80882010e51163e4ea89a5132215e619b8f271ab1156e179800b099a003401480790992156426d84d904f217c45c086e71c1e47349db8bc31cee17122acc5f100fa298c2c644c980f2002c264854b899a00342f891b7207a299426d93b689931334005800d00f217c426c84db21e50c36266811b23f6003203cc4d3099a002c08d8279230201e432c92731e0d01e600584cd001a0c342fa8079010e09e408d82f30dce0d9c1c884d909b617a410093b7139a17d426486ed009232c491c86b32562221c64e84e109c6) (ReplayFast.packedGroup 6 0x42bc1a984ff0f321ef41ee808d00d2194c06d90aa811b054c240847d099a01247ac808c87bb42bc37483dd09961334267808d0d622c0c6cd868687bb288432380db07b91ef61a9828b03ca34347dd80db14411e661a986b310b513fe1f590af0dd20d4c80c832b035613fc16684cd1fed19d64b58bab137d13fe19581ab05f2401435886b317860e6c8bb80892776133c26584cd0bd2406c7fb8fd109f5125e1f590af00c609bc266804087d71ba40a983530d8e125c7e183eb197e09ac27982d087d712ec0f1826b0ce613fc0c183eb059a1ac41dd85c289ff037403482cd1f7611fc35885c2892f155c01f43eb80c6060c7dd415386a60bf416680cf05963c6c08d80d50082078c339826b00d21ba424b815309fe358c33a808504b6288422986270cb21b4c44a8c9d06a60bf416680d51e36046c06780410596078c13586e9092e19d4042825b144219cc03490af08fe021c22986270d1e1ca435785c309fe0faa394ce91216119d60af8db107360c9a339c083010201fc01d44ff85fa0b340678f1b0236149c26a808300fe16748ef41538dd20d4c17e82cb1e36046c16680d5019e01040f1914502a501061a9804082a71ba41a982fd059a033c06a8f1b02360b2c0a98a21215e3f0c2b1847f2162170c2f88798892f1ba41a982fd059a033c06a8f1b02360b2c169867503c609ac40f8069092e42c455d83cf15fa170c3948798892f0d4c17e82cd01aa0b2c78d811b019e19d437484971ac613fc33990b08ceb0d4c80c832b070e057a339c35305fa0b3406780d51e36046c165837703ee07e455d881f215e0f3c23b85c30be2405407e815f064e3e6c1b38f670c4d13fe17e83531e36046c16582cd019e125c3748d6301aa225444c8b17187e13fc1bb924503ee2aec40f83cf0b8617c480a80e30a0a442a27fc895193a0bf41a98f1b02360b3406784970dd20fae6b180b907d6138c4e5449785fa23d45e243eb91261ebc1a982fd0596150409d83e7a1620caa046c35305960b3447390b101b6010687690188063356c23d40299b360efc2f54015a0ae3aac6f44013a16a149c6b481010852146a008c011002600540208029011a4d6c47c914f0cb217cc9fc8faf0061066e63688a080af3ad437d403180761aa47284029802a004c0088b1500ae00c44328b7900763944014914b0d5a21bc5478dcc806300ec728802922961ab44378a29151e21dc41c8871152a004c00a801100821fd43de8031162a082c1ba902b05c63d6c34f82a9163e0fac36a85db0ad613fc0cd86752276285c28d86f907ce0eac9fc851d09c2219a1f5cb050ce6125c2ee4029802a004c0088029102500f632c88a0805300ec72880150026004401e88670d4a21c443b8a95157a0fac43188110ffa082c27180b9005239b4454402980260054008803d10ce002c01d8e5116560f0c1f588630d4a21c44948fb31d1e00a432088830b924bbc22e48838c823a02408c03b1ca2004c00a8011007a219c352881110ca21ec38785cd162a015c59583c311060bd480a836705ee394c7f7488380260054008803b1ca21a9443883eb10c62b6449493971f6607a43e585af0b9219040144811802a00440098811007649b472843eb80763944009801500221a944388ab7262e004c00a8011007a219c0058941007639443528871156e1afc54a84e302de1aec13387bd0fea2cac237871b0fd61d5438f87d110ee20e43d78031060e1ff471583ad126a0f2c74783eb089500f601e895117ba1ff4169803b196a0cbc441834703d22fec4944883841600ec72886a9110621da65ac03b16ba39425eec03b1ca21aa44388ab7002a004c0089316807b00ec72886ad10de1fec00a8013002200f49fc800b12823e3c08b4b3995761934320835719e120de323938e8f73131c97f458d84161b5469088950d3e20da16ac8d30b0236b201dc58d27f2004c0088015008200ec16a847b0bee204a16ac2d50016005400980110f7244ec4a0856d0b1a4fe458a80570a5e14a47f7886718523cfc59c42d58b1a4fe40098011002a452c16a808d0cc6452c3dc913b0aee16343698895193a2c5c9fc87b92276004c00a8011008200ec58a805726b617dc23d852f0a523fbc4338bc116a62ce64328a71125116363dc913b0b1a023459c8e0522952ce62c6808d09821ee489d800b128215b47c78b17104e168a2c6c01300220054020858d10251ee63dc86af0f72149c7f7852327f22ce4632808c967300448ce47b99672004c00a801100822c5428d87b90996219c2b5803b0dd225445ee85a7036e071409b8fee97bb209c4128c9d156e138c35f8b2101720cbc16689289673004c00a801100822c5428d87b909a615ac01d80570dd21ac436f895108f617ac9fc808d17d2389c412935b1a2a2adc22e905d0d751ee60098011002a010458a851b09a6167212fc56d185106ee5ee906a81d31e843e183a4807b020c03f808107ae00f40dd80e900ca019c325882d18c617242fb808d03f6394485788110d5a21bc51492b70d9e2194161901481d306ec041807f01020f5c265913b00821fd401d87bd05323c2421c85290a5617cc7288fef011a1fdc4a0845d0d5a21dc43788390ff63e34007857f07de039c0748925146200a432085c9196a49f20ddc08300fe02041eb84cb22761fd43de80310aae32fc2ae894104be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x714785422986d2208c3b787bf1872454c25c84bf194e1c5450b8047040e08a27e7cf6110b321644504fc784f238e493448478f12211a7e1c523080201247d74cab995634fa6b8c97d1ae215dc005898a9f0b0f8c7c24fb58ee61f8c6368e149f67355c71c4faf806211ec28d808721212fce29185f717e6100473484a308f53e9600d93e69f3f1ac47874f9b92be31944d14f978ae22b9a7c2c6591b313e0693e91191f913de66b18fce9eef0d6c55d4f73a06a34fa7b5c36700553d9e06a82f7059913e627c86ce9eb7002c2b140d181a20b427acc0d100fd3d4e32693f08e1b1c347b04f459c7213549f385231cd21004341847a9bbb22844db4ba39bba2e8a68dcd1b10453ce607182d49e4b258c0e292a10dde1f1c0058c3f1666272a526ca4d05953c8e41883fb0532128c6cc4f1d97fa03440a893df064d2ff617e8bfc9e2f39fc08d845d09524b42427c84f11413c2e7918c049e13006c1e0903e9dfb17dc4164ef38be23bf276fc4ab0362004276bc5c30b8a49f443f8ed19f9212a431447b18c0227ec26687b11da63b4418b8a0e9da313343d88ed11da7095c2e18e6b1f92403a768c3470c623c7c50e888d0e1e0e841b38eb199b205dc6444eaba07a17ac6cd91fd1ee52be600689f11406004c4f28c6115f13a4e58b88271ec12be61698afd13f5004e17d8dc5178a2be40094e2f802e2eb47fd84ad0d19015e3e188871c5e3d3c02b4153810e054a740c2a51e163582735c629095218b2694c67b1a510e6e1cd808904aa0c9414a8e5189aa134c725c6290c5e11e422e439b87360b2c16690b11c960caa1cdc2f90736095c71c439b864a0cac1cd81ab012e00442c9867f0d66146c252862e9c97132c0574d759aea2c7a71cc4d709aa01fa482c5010a0e15b44824e29870a3ce2713c52d05fa036409a48339406271c32d883323d9388642b88a08ab3156470cc2f9263d372e4c58041136a25cc26f8dcb0ab20be498f830b838a27c46b185a7104a20bc3d7870f0a822ddc1858e528ab3279402085589b97262c70c89c70bea1bb429184010092372c2f34e199316386485a85f113f538662608973180a209c41487730fc631b44fd8e158d3a18c400a4559927a15646b14e0d801a1e1a60ec827104a327460e4e098cce228466588549c0f3cfc4b2439b86560c940d5839a9c0b150429e8feb0fe3454c2d1814709121fc2474c8e912d137de1c6838b0021374e2ca80109b9b26dc4e589c91b5b3d8460d8b509a9b21642d14d2392b630144bc4d059406268495b89b499e32c5c64e84e3251532d617c918b17ba4054581851102152d3e5a786ba97bb0be480a8085035e088477a4b8d89aa2de626b92a700fe0894996401f89c6138483280c5017a007a58cc25706552c5676986ba960b16c43e54a8da70e26c253ec07b0216068c0c34a75843235342f44a6f92e619744b6495184ea07f24a0c97312ce0b544b24935811219ec825461f88f23e8c30f465784ea195a494c571138d23d64fd857113cd020e26d808189b201fe03f80830102004230fc61f0bcd239e27d8537899614da469c4730c4d219e4d68999171a25aa432c9e312ca25f4431cb210b0f3bcc2c3481f8d6e445c6ad4813934e0a944c9481185ee37123fec6591a451fd60f0821e8f7b00b453a88d28f33160458c802c8dcb1b0c317468780161a1c31486271fb6019c7d146878016190c3228fa31fb618ba339c035006e4254479455b8da60a1436b454b8982326220dcabd0fca08c4546841a89ff0e440084095866202544e644e98f424b721f5ccbf09e6440a1f3c163011b07240c3404180821344046415381120e6a046c08d008202c4274408d811a17341f38041002e1ba40a9835307d601242a5855b1b620c9c27f8e670c82005c1108019016202d41668a710d621acc1cd85c3010e3c1459e455b816e01022a5c4d7008113fe1a9832b2566018c27f408d8082135c04644ff80ce09bc2b190ae89d30f9c020801706a63eec03380630ac642a2046c08d09d113de17c82cc89d3054c4b283e70dd2358c0208353016e2cb4193882f06ce427a1f5c4d1008102361a98041011a02c4166408d86a6054c374804107ce358c1f5809d060e0be40468367016e2b1a1f5c973038a13444eb8c290b4e268441382f927e50f9e374854a811b02344b38bc913290f764b68c291335023601688951126226458b87af187e14047528c3922a6150429e848b028e0ec43ac87db1ec20fd2020c15306a602341ee804105960b3405783e680830f74046811b07d642bc31886e902a60d4c17c90050d621acc02082d109ee02bc568832b1b62188412b821f0bd219cc26a83bb1e263414274896b13ba2f244cc44e99ac64b5c44b8c6d0cc61a52020c35304ea42c40fe901906562f0c020801b03560194568839b0c5e022422e43dd86a613a416686b307b913a61f590af0c9a19041a9808d023618c43748153017202bc1958327256608d41b3801b1e1e07dc0f286b10b8e29941e184dd14de125c2748a09170e410c8dd8a2c89d33cbc838449794063cbc27443dd82a60d4c02483eb215e1904046811b0c621ba416688a905f21ac40fb85c10ce613541df8d631a9210ec53e8fcf1e5e24643728895162e2f7c91d8b51085902361f590af06a6023455d864b01b6156c45486b30b8213ea046c49707d6) (q (ReplayFast.packedGroup 6 0x4482d821904e2196489f483384ee1ac4266800d0be217d4367832f001600fc22f930b06b6114422680dd00fe0b3c26981e1263e10242f786590ab22c4c44d87978e1e47e213bc4cd001a002c23c833d0be2194c13b86b11a3a117e266800b007e4b2219ec33d242a117a346c4050bcd0cf6254868d275202146524317830209cc164835c85d316ac60d8bc0844f215c63687a119f20cf20e4c1090996134c26b84d51c721ba40e482271376271c4bc8929137e263c14e8de4844f134c374810905d2134c3748e3909aa135c26581090392089c4bf89f113d23f7c4ca422789821ba40848e3909aa135c26984cb00ba149c0e48cb10f2e15ac2b88a03241220cc6508317160e089c12b8e6b08ba146c328806501fe3e840af8c888f2f130465884cb17d2209441187af151e14f4835844114062c1c650458d8522089219ec7ff1052138c2d680b91f2907260e686ef05d217c45328e7f276e31e481e85eb0cb21a341f1827b0392262c4d089d713e2271c470891f12ae0a742608b370ffe1e5c3e288291cf638f46e18b671cde2fa20e4c5f114ca4edc63c865903920cf459d8d27114107262f88a6503d225e44c7829d06ea2b6c70e832f0392268a19ec57110b22fa2174c9fb132e26f44f388f51e8641aa084c05d121a042214bc5cd131638dc1ba858c839317c453293b703c62f0c63c41098a4e132c26b82fb14b1017600f84cb09a601744ad897f12f625e44c584c105d230144138fb51051017600f84cb09a6400c26984cb003e0cf414b805d0392275a02ec05d11d215c40848c2c91d33a645b28b2080bb40bc4ea805d24a10ba62b888e8852f007c26584d520960a5c79a8a64852f132c00f833d09a607a414b89d712e62c245a9429785d2258c8b0829685d3130417480c712ce29bc2b88d4d11410ba627187f910062a3c3c6879b05820cbc1988b0912ce3dec4af429b904a301214bc8a10ef2415a0e4c973241a2ec2084cc8f12cd025e19690c50649007e71c84d709a6132c7f39035012e1ba456f903f0dd215843708367039a3274084801f07120e441af81630392061c14d8297256a22343878d9f09c6138406383c326fa25a214dcd2313123bac606401f993a4b5414d892711de22c44ad897b12f226247858349003d0a6e3d0829d14850a5e14d89708213327481f86e91f3e16bc14b81091b1a4b52084c389193a3e7c32d87950dd2042214bd20b13110426771833102060a7c5a58961052e25c204bd03509960ba404b859322621ba456f8c9d02124b5256fc827110e348c590840b92e230144e24109a07e32747cf85af02124bc214dcb5313a904266c6920a812f0ba481a84cb09ae135471c840b05361b9c3748adf0a36038c08480972712322482992b5110e222c64e874d0f4230fc96a8d2317164eaa829c971133e26244ea93ad13652b7e32c86e90d5e2b7c3458225207e41dc84f905303d2079c532825720b9427e4ad8c6512f1414e1a38b21110e32743ca8c0125a92b7e35786e90cb21a0483b86af207e482c8488db9052e031c56f9052a123258c63289b68537132c81a903f0b2a15ac37486df1aa63a64905829b136e27449af908b8c66152a74cc97113123cfc4ea429b9b723cfc14bd03312d909c614b81e704e20a6a6a9ce3922123942174c4d709aa0ba42ca85930a2e354a174d03509961b9c374865905d20bd41768ec501c61ac483b8e9920f719fc3408010a0ef25c44c489d513f227140638ade85d3132c81a903f0dd21b9c83b867f095a0ba417780e31d3225c463289c49d3340fc9058b21110e1d3455a8e9885d31acc174851aa0ef13542058945020e422c28d50359c7240d4776907b1e22004483b821b1d8941de81a8eed20f61ba426584d709aa0bfc83b85f11d22299428790f6a0f7135c26a85150b2a4a6a83bc9f90dce45b432c918120e3007435d50359c721b8481a9067a38e101c5d750358dc240d426586e90dc6135c71c82ff1d2227e482e91cf071a101c084851aa0bb4ad4443888b193a30fc6918499139a23944b450358d5e143c2f34f9fa06a274279ad04b0be238e42658f9f20ba18c426584d3207e0cf482a8b8709821a4c79a885ca0bb38e42658f9f20b91dde54f8776a0bb132c26985f1209640fc19e905d20a90cf619e89b6a0bb2e1c00ac4c11142215c3b987e3002941564b38f9712e5412e32090470be2132c006904b0dd238e426a84d7160e4874732887f1cd618a422e868f00ca11dc042829502be32249d24b0789aa38e43208883201e2f9c59e8cb91ccd089e320822711062c1c313504b8996411c3588f0f1c71411e2658e7f8c82170c67384eb243a010473f4adf838a13046028adf104e20a43a68b37082a047a81fc96b139e26fc5708b099612301281ac96d16a62612737c56f1c5912664d2895f16a625da15fc44521dd0a361468e6f09320afa48ec2ef05da247400b82209d030da4740502f8ae2272a525c9b5149625ca814c36f135140764bf802d12f938966258e251319403679f896aa00723d447489cc9fff26d414f898a9ffb266c83589ea9ff74a8c29944e989d227ca7fbc5230bea100437786df0d6e146c8a6912701fe0bfa194cab70f5e1afc2a0832f02760ca27f7c5b30f96075c2ed4fe386d60db41999134827f1904732813f09f134d669a85e6974f0dbc8d08ba69e17) (ReplayFast.packedGroup 6 0x3440d386430c8218c42e3886503d207840f18a8708161964340867f0dc200ec17a9179160f494c66a440b8c5e117425386e722420d9c2054a87940227bc4e28a5512e1102e2058825105e2adc387915f24b1102e2058d23119e26a42b68a86895b2fbc2fb82998a520f5c0248f12821f03440d38f1f0c86043c2fb889f0a520f5c17f8dc90b8e132c26780d703c613ec017817916320a6421a8fa3081e12b4317410f899603443208631021e278c4be90bd1371043e3208f1f034e034459b890d0c622e0458380e3021e2ec4443925522be48ba087c37d09a2133c03f810f035e32225d8cb170f42003c4f489a9256e26525c0c6411e3e069c0688b370a5a035c31881b702fe05f40b984fb07a2134403f8b1924aa48bc92986bd169f3e9c4464b378c62219476c8b3703ea2cd42b689e916e2259a59bc911100e202c55b8c6d143a493259ac9bb12c2097c4c74b0781ae14b40984911a7ee4a542828b5101d6258241ec7a1162e4a5c5a88866822b29d408a89b3140225c46d9836924ad045635d8579110e26b44af87730f42082c11882e1022a138a310c369226512864c989e313ba3c044d340d1946e069c78f86430c8218c441e89110092034480584a10c4217dc5838e390ffa158478e807f07760efc78984390d6612cc16680b916962cdc59a4b4b93c62d3c4e44b378ada272c34e8dfd09c52cd643485a2960f07dc58e8d5723b60892310c0d1146e190c80584a1122220f40d386410c62188466c86e71c7215ac5e68adf160e26644b58c2913b92c1e5838b0998ca2592583ccff16a12b7e4dc89611852263a310c643146e0344262900b094220f40d38f1f0c8216341c6838b0dc62c7400887fd0ac23c7403f83bf078212c2250c6810cfe188401d838d0649034606886b125d10346488883d034e3c7c320863101a22b7c0fb8fa521c6132c197921309423d2a574d26b13452b7e71c8bcd0d76221c250c7a1162e46fc94b886707da2412068c911009220f451b81a71e3e190c3208631053212841b3920515be148c2948c5517b203442e0909b08712b7e0248631203610fc26583c314ea1384568c9d5134a44cc4b14a758ff2327451488871bb61aec6d944a18c8628dc41e84a1053224440248a750d66356c56840d18b8e0f0c1e684e100fe32740688887065e1af49094ad18d661b7c80d85951aa529d64888049107a28dc89886e70d661a04310901b1a5608940f38e3889432444024883d146e190c80386b72316170471c87fd0a660a6421c83bf081e350453a42998532128453ad20522611ff626887fc922320f451b8f1f0c86190431886cd01aa0bf49228bfd25d24cac35b8a790f6a3fec19780b52426043c48886bb035e221c44486e70f4231b432c8b95237d20f651b86450c860be4974918b17ba405405a8cb500fe1b341e08a75071e20f47e34a7584b200ec33f862e8b0316048754a598ae2259a51bc6410ddd069e32081a6927b3d641664929802219ec03e48f98c960f642ae848491eb336471c48e9868e0a745908c8d1856221c06480c3193a1d9c83285b11c85041608082fb121a04146b491bc91c3133c2ae8cbf0c9249c41268e6b08b920ce4868e2705fa14b460981a321491ff6267807e8b370364919455998c60f5c2aac6c71b2a2aea2a9c35b0599153e1778137026a4dd406b81c68a930d1c57a44db803610146a444bb8bea2ba43748ff688bf17d420087fd15d1114617d8101166a38e2226c5f5072b10045d68e38867b03647a34277807e1bba123c375131507d668f8992834f002c377403f899a00fc51b81f508be0d640d341f5807e28dc266800d0be219340fa8bb8843317c47a941a789b2136c25d81f300fd053e2608caa80eb38741389208807f133403a814f034e134c17d800d001600fc26c84db00fe086c17882ed01fa471420491ab11f1069e269800b00ea053c266800d007e2e6c10c82470be209c40d38e1c84e326bc4d1865d1a023e4a123cb9b010226f444b889b18da1c3c5c48b928433002c03a814f099a27ec005803f241200342f881a79f4a2ee20a7c4cd001a002c01f86ed11560bec5cd8c4b09a647a470e8977117223dc4d39209010203762bb8d8481033e4c933407589b61334006800b007e02042f880dd15764a6436785c500ea32e206ec4cd001a02042f88219001600fc06e801b029e06cc81e85550402086c9db84d302ea05dc5cd82d1241238745c0898c829f134c00584cd0432020400680dd0be246341f1803f24fe069c85f814f0022297453a8cc903ee2e6c1238e1d1ae638949ec895e834f0864266800d0102037400d85f121e609c4005918d07c600fc2b585990b36069c0a7919f1c5e061c2a48b9b127a091c05c93b70dae171c6f1889484e3006c266800d0be2002c0bb86c90aaa17142cd81e1233e152206ec5f11771020600584cd007e4b24040806515a24c2a040c081099a0374024800d09a6440c03482710d9e0b34168848108fa1ac435981e1087e2f1a138c4cd01ba0864266800d0036002c01f910300d209c480b85f52662131c6a28087176909c6266800d001600fc2698e1917361564138808703662ed2138d18d07c62c6c4ed4219899a00340058833067a019423a8ef3001613340068833067a1134228807f231a0f8c13b86cf007e32e426985530a9e019470c83952346))) (q (q (ReplayFast.packedGroup 6 0x4c7a0afc6790c4d034e9d8808280ff034c03f415182a201fa0aac15500fd033e067807e816f02dc03f40b1816201fa05ac0b500fd027604e807e803300640af410d8032043200bc01702c1235e00b815e82c7005c0b1410b802e042a26bc96b20ae26fa081c9cf134a4d7c08140e192da40cc4b040978996135c71c84d5012e0bc417792e5276e471c8b180e11fb21c444868d6911e11c461fe85250a35038604b82ef0e220e4426b838906ce132c46b80e1038e23a409781330a4a2432474c8e913a6261c4d893c512dd23a6354887110f62a543878e3309311c4604b82ef0722135c005838902c60bc471c92e522c6471c1b384d5276e079410d82010996247416588d711e20ff428d85250a221c4447486a910e221dc54a883914623e7a474c9d3130e23a44d8491d812e0bc471c92e522c60bbc8e3838906ce135c26a93b709960cbc0c082cf0702235c4e98987136223a4478d0fd14c923a61fe851b1cc614944b748d79812042240fcf2d10f514462e08e6a812f38e426b800b020e025c1c48def03ca43446794097812e144471c84cb02023c3c40f88d7020e135c00581630202145c26584d511d21b9c17692650cb2449c33f820111e2260c4c28ac50d4923c64788711053e44145ed89d091e3256c4b58d4f12d923a61b386a910f61c3c71940978a2238e426581011e1e207c08384d509ae25bc4e98987012e4f144d8409780160b4c1c488f1012d207e44881088f6347141cc82951aa51dde744895e8e23260c4ff89cf12d6445492389ac8b2b146c2ca85931aa51b160fb8e388c4711ac59545c1803e19043794279811202142cc82788b7b15b44b344ed93de15b44f144dd8dfa12b61b8872a88571ec490444218da634fc90d410f92c229645f440df9f8a27a2012c24712e9007e32086ef01be007c01280d10c82495491792530c62043c2c78a7518963d24615440b811202143408d5286bf266445189ac804b007c06f864101a23c7c0b28631189649541af922e803f037c01285bd171a007a1afc5f706bd0f9e4c18dbd21750d7e35d8887111222343ca87a10fc631b43878d8b08562a145c98f6512f2370c54b401f804a007c06f810f01a2069c32086310bee1ac41af840b1db20f9c81f440b881610821afc9e308162192012c01f01be043c06881a71e3e05943208631095a13b42e383c3079a2de426e809d06be00942e08953131228044ea89ef133e278c14e81eb09c21fe43ff8a290ff631b47cc8f8d1eca24b22e0c6bb110e327494f888918da221c3d08c9d004a19cc2e084e1132207bc34e829d1f323d9474a45c1910e327427089c886bf0d7c64d8a01133e082c27085498eee08aa276c1a70c8a3c7c2e081fb18aa13b433f83fd14c2127421a44ed802e006c953803b239e2e02256c0d101be007c35b82ff0c82043c3188115003629940f4835f121a12b44c48a01133e271414e820b0982089c5c944ad8d76221c444879518da10ac60c924c88572e4c4c7435f93aa25ec2a48990822b40b41dd8dc8803f034408a835f0a4e007a1afc115021e03440d386410c620d7c4ea842b13910d7e62a835f084210ac4ee897d118a24ec48188e9137110ae62a84ac884328044f789e318c2271208ac10f0a4614bc2fb80df0c82069c0688f1f0c62219408a8c551b920f0c2158421079a01fc0a884ed064e0cbc79284e1152a327441288870d7613442cf44ed8c620d9c37086e312aa12c4311832b065e3c9427087f9193a28a444386c5186904566258a750b1e045496a40df834e043c06880df09da17dc2918c551b920f342ddc07f016a1acc80a44ed81a2042406f82d3021e03440d386410c6231541afc35f09da278a1afc53306be12b6256856d0d76221c64e8b17251613841e18fcc86bf28042dd89ee81bf0b4c32081a7021e034431880df06be0bec5f7840b140227bc4f185bb98c21392205c40b09db26e453686ba8817243420584ad92fe42f44dd440b8ada1aec4438b1719e2003c05c80e302690d7e08780df0c82069c0688631009221941af903f150e0f9e84f8a1d068e221c445888d193a30fc38792a116a6259c7b0896086bf069c08780df18aa0d7c2fb80d10c8a372478280890cfe1c4412c86e70c5e1a1c24e843c86bf17dc06f810f01a2069c1c48c551b923c1440f913081bf043c06881a71e3e190c32081091c722fbc2fb80df07123ac206fc4d701be01242b0863106be0f9c0438ec5277631a488d843f0cb20f0c256840b09a307144b844ad881626244d983311bb1102e929915f110e223464e870f09c24a82087c4cb021e03440d38f1f0c8218c425685bb0a5a134426784ed00fe2474357807f01a2069c32186410c62171c43281e903c6102a48ec865160e2a1a2ddc641021e12b406881a71e3e18c426884cf00fe24742dd84f109ea1adc17d8865150e2c1c53b8a7d8712355a53bc35f14fa29dc1c883e694ef1b9c17a911b094e3f2248ec10f095a243478f891d01ae0bec53b491d899e13440878643095a131406881a71e3e19043188b37099e1034268807f10ca2a1c583891d02164e2c5d8838906ce1b8c258844117692ee68618886976b494c35e8887111a2c5c38791b3176a15b47298966976b2c545a889ba97631ac4177491d810a0e4437386b112392c1e32c86810cfe471c01d8b07170305346444b3780fe) (ReplayFast.packedGroup 6 0x4b3c008917919912f4e58a860f18652ec6265897c96eb02d40588134927b0bdc78d492fa06e1afa47bc5931ba522ee7d484b09173433c280483b97c62cba3d6c75b1c551a1e3d78fb08c73046c2adce1d00e9126615388ba891f18e473e445b81b214b43d68f46843308640d488d6843302cc0d4801883e7168c2d3846d16e9066633286911a6e3aba0a5c2fb1155037602f882480eb26ac0a589b500ea263424c85f101ba06644d38523160612ea0ccc075131a03745f7895f029626d424c85f1001626a40f989a50dd226cc0e2856d00be2f4a06ec14b136a268c0cc89a70dd203720ccc075131a12642f88451185a257a0a5c14b135612642f88075131a06642b88218833326ac0a589a303e6269424c85f1033226cc03a898d1762086647889a88333268c24c85f103e613ac4d7803f135215c468d8be8829712644d585f100ea26340f989a50b9a24bc47b841117de257c586819912ee2d4c0a589a717e6148c88b86b683332fbc2f8821905f23bf48c5804900ca0d6c791893c829715dc3fc8a95151e1fec412848f1c622bac0cc855b0b4e071441d4075893201d42f889aa80eb052c37789ab03e6269400589a908b6052c4d98075093222e48b586791346366463c8689176207842b586870dcd22e64af84992562222c61f8c0500922fcc4d1445b80ea116c4af414b80ea257c0a5845b88b6269a0a5c07505a612647e180750dd2257c4d18c05105e1c3c1698b9b1ca501d624c807512ee42d437689a71346130406e86e9136a3edc0a5882281bb07cc4d289b30dde002c4d4856d176101d606e8ca513660a7416984990dd226d45cd845f194a26cc37482d317360abc03a9047135503760f989a7194a26cc14e89a5117223dc37489b501ba2c8a652c9ab053a0abc9298c2b03d2171431881f3055e494c35f888d0e1e222463689a51dce032414e8c2b117223dc0f784c916ce0dc48564c9b98be31e20f9c1f3009212644d585f112be09c44d18c2d980a2c1e20d882884e317c429483d7087610fc1ff8c4683e7126429681f305f63a444d541f383e625dc6258271160e26cc92989ab18562efe0f48c14960f126413889ab0ab314b42ac4271934612640f98977189609c44d9925318562c844d581e9111217c42e28c6d177d09c6658898d093207cc1ba8271135617c432084cd1dad07ce24c81f3160e304e376883283730dcc0dc83a4960f07cc4c6895f160e116e5e4825f08b507ce24c82f911962f344af81f3134613041e18de90fca20a46024bcd85f2232c29680d9121a04d43d68c1301fa071a0f9c2f9179a14b406c81f309f530363fe8bc385f2086c5e14bcd979a12620f9c7fd09e60b3416786cb03e641fa5e6c2f909961ff453b8bc385da29c45cfc1af02152e0658b9026955707840fd457b8be213aa20dc045157a106c6da905689332f344d28aab12be00344d48499104e32744128ab7038a2f0c4da89ab0af617dc3748b8089332f3400689a91556257c0e28bc3136a26ac2bd85f7117223dc60685a70b5a15cc37489b30932200c64e870f110e4ad47a786bf16060d245cf898c89332f3400689a91556257c0e289a50b4e15b44d385ad096626ac2bd85f7093213841e18d2e978715c46218bc2955715ec4d58aab248a25da555c57b13562fbc4c685f7179a00344d682af19522aac4d7801f1dad15ee2bd89a3179a00344d489ad18c2269c61681058a4e0412616cc6512bd15ee4c6857b1896268c5e689a5001a26a44d689ab09823e5c63089b5134e326c24c84e10a4e0f0c4868c2d0416007c11392e10d35326e4d68bcd001a26a44d18f97136a15ec4bb8c9d110e2c849fd457b93462f344d2800d135226b44d588b9125e23dc64d89b50982329417e890d18c2269c29386e9136638245d8857b0ae6285c0be8a95193a209444380570b5a0e7435f417d89c602e40be4bb197d2209c4128c9d156e1ebc5d8417d85fa3a147a3817d258932967cd89ac9937268c5e6800d13523e5c4d64c318bee2bc25e6c4cd1936268c61889ab135a2f344da8ca5160d32c637489b4980f06dc6034ca587da002c4d48e931f19326e61889ab186b2fbc29483d70bee012463a4c31935626b46188c350a52227c1eb85f7200a31d621f843b093e311e9dd8af0986b26344d1883312be2dc45834c31935a26344bb8c311fbe26d2618c98d12ee312c4d6820b13561ba44d992530d7e30ac7738887111a07a405c87a10e1e305484a92d9074e2434071852d1f2930b64d689af0cb61ba47714c278ada309c7c74c0d8a5e148c4af8c47134d2f6e93e815c97b314b435b4bd793463e3c4d345d38d3e174c1704bcd935226b43318bc3112e31b434d8d5f096617dc5f7852907ae4bf25e1c571084115ee2bd856f08b7116c4da4bb58a4601242fa840116063eba5d8c8b909c61afc0b784e10d7611bc49782670e361fac3aa853d075a2e3661d8072970326ac81089b280e7150429e8493028e01cc2254b79a1e22cde0fb87fc964b19ac9804b078996269a562c6190c36198432f8ea6952f16dc30b437b854a1bf437c872b06f630c2543c56d18e9104e20984e094ef086c3fe4a75a60648da52cc6b9148104162288104822b1ff408a491189fa24424aac6b923e524761698b24835b06b47ae466f8b5e19ba478c4d317ad23a60aa8f3a91c3034c4704161899a)) (q (ReplayFast.packedGroup 6 0x11441b0807524a60c043198cb507422fe492643618cb20d84039430180ea0da422a8a6d131d094603986691412094422882fd130a1ba45038ca506021322128c669141209446248a6f12d909463348a0900e640142f689f480e719a45c380730dd23312039c2510cb602640398ac914de0d1c590896d110e1e543328bd905f60e0c4cd8c01177e29ca332c07303d62b22039c669170e196c005809900e625b417e90b50d6e347429789c080e719a45c3811100e6071432c85ad0b4e1a442b586bb0dce22341b38f8688b72e7435f40738cb620bc387896d00e632bc5bb40738cd22e1c005865b0cce209c58b8825156e27ac5908ac90d7618f431d87af193a252c46a8665060e116c4ef84cb0f6a3d3c27184e11d661c6c2b987550fd614f41d6807288b7002c4f5856d07ba003c17c83891b2109463348b87001627f44f4863308b625ac12881c513ba15b412f85a71332209455b87af1ec61b042a089ad065e04ec576445b88b627f43198669170e002c4f4809915920bf485a86b713ba1aec297856d111640c468d445b93fa18cc3308669170e19641a38b210992221c4448881111a29cc1b3879518da1e3438783a7038606f422d8bef1726346a22dc90f128e234400589e913320a746e186e7057e15ac29e42518cb625ac02488631592116c17c9381133219a45c3896b038a026432c888b111a30fc3878c051ab20e9c1d28d1b135a0cbc1b385231f5e291c19383f907fa094405b445b8cb619a45c3800b13d2197c33080990d6e148c22d8d1a994b19641b0ca47013238e42f385e9080e0d82537c8631309015e3e180570372285a3f3c63d172519a65868099007e19a479786d10fce347c2b8804914de09c43bf4a6f8cba1b445378f2f19f6380c5838d468fcf00fc68f86d11e5e026433485710cba19645ec82fb05fa266c71a829d1c0632945f24669807e347c334866b0cba3cbc32c91611a46349c4ef87e7029633ec7b088271c062c5c6cc83e31a111f9e2b8894b12263ff44cd87e7112a224c44c81bb0f7a2c5c3d78c3f25823f5c0788d670a79349e01f8d1f1e5e348c2b8865d0cb211446f68ffd1e8633ea691c03f1a3e458432e86d114de4e842b885a71e7e20bc71a870f0082497c7294d1f8cba27aa04cc0991e5e17c470147b5a6be273a04cc7b50dd2026268ec65b13d631844ef4a7393e6196c4fa47b5970e17c43bf445b808a130461d888711161f8c61f841d1bd2362c7b08be9260e0eac22d83f684cf29b461d409984ce17c404c83e7a3020f9c4fc445b8ae629ca1f3c6bb111231b45c989bc867b0bf422d426781323cbc6628d1b1a3a24345c3800b0982099c4fe86330cbe198486083e71a3e0cf44b542678982243432d891311aa252c4f58c6512da0e0c4c2833d13a231844ef852702fa1ffc54a8c9d18da2094443869d1d6a1afc133819887072c841a38889111a31b438783a7038606f41c1433d8a5a0bf43da833c970f2e1c5014d1f93d218cc4e786bb110e22244459039193a31b461f83c909c636945f485ad0ae605ac4284d1d813217ea68dc9bf0cb6270204cc5f713ea17dc2fa8098998b280432d8a0696bb04046e2901504ae4b3c3889149094e18ba26dc5f109b52a4e2f885c295230cbc27b4a3b8276150a4aac3d70bee14a463a45ed8be2132c7a245d38bde0bd434184fe89f332fc1ac84f88b0b0f442e444f9997e155c36381f9096b13e42e443e58ada397400742db8ade12d42d1419d80ce192c51d402592ea04744c3802512fe0f9408e898705b6260c4ad819d0cb2261c5e8856b152106764ba820b12b6249c45888ef0d5621dc437883914522fac2ee8cdf0d3e16c42e982dd01ca0dc437c819d17a1009616d8983023a261c005802512ea082c4ad86a710de28a417180eb1cb10b6e08e898712ea0b6c353886f151e1614835898a8b0b256c08e89870b0a262435385ed10ee31b44ad8955130a3dac8b6495592aa2a467b586e692ab196494945ed8ad62f422c2c2db023a261c4ad89750b0a25f40758a27001d161635c811d130e256c4ba8927116223bc0e2802b0d520dcc1b8836910ee21e443d8c6d187e1c3c5bb8d230b0a17b40b784cb169a25ea2f6c7b31d2a421c34e458584ce1a5432c8e6913010f964c58a9120d50b6e08e898712fe38fc16d87a710f61aaa16dc97512b603ac4c3800b1316255432c8025124e22c4477904d20560b8c154820105061a9c4378a8f0ff616146628507142e0f8c37c85ed07ca25e42f98980823b0bfc549897512b62d744bc8045038a348c413882f0e9a1dcc387811d04620b6c7294bb189820ba25aec5f50d6e148c4be8d7118512a4e17f895b12ea2a4c006897f13022d744bc8c0904be25f25aec95b18ca260a549c97505fe26044c1895b113e25e45b88bb092ab1b440128a92852f1b4414b41eb956a274426483470d7e223438783a7031e2d74502888918da221c3ca8c9d055e17344aa88811226252c46a8f9f03860e0c5f7899b053a3b9c60c8dc30f1e030c0f585b11a350e0e4e0838317261994333863b0c7a3aca68dc34726461be466a86f69a0305d410c4cffa5da262214bc983052e25d267ccfdf13f933563338f5499730a548c94cb59e7a4842658c8df1fb202c48969012995336bc75548e593a225b44728984994b080463c4c339f5a1ff480782572306) (ReplayFast.packedGroup 6 0x47b422184470b5e4c0c34a82a1125622d45288ccf1aed05ce4688947121e2664671829d1a42081c5b3880d1bea0afa092c52f0bee01cc2b882af09be00fc02b8e9101321b4c44a8c55193a294c6e440998802352c8c6812503661c42039c9fb01322224636805717ee17dc13b8ebb141e01cc0b9409981321bbc0b9c9d702e606545048a030b5e00fc02b84cb13ca358c1548c21138d0aa65048057082216bc4fd8afd177e1e720cac1731406275c62d803f12e601244f88a55138e25544fd417393ae05cc2fa89c7007e27c402b88a110ba30fc2658f6113c905ce01f805702e6115402484cb099e1ff410d8d9b04e227ea0b9c4cb13e227946b1817313f60654465855905fd06564f28fcf138d05ce0208c13149502665048099032a0aa4039c9fb00e60df426f850f1ac60f9c5f78973249e0c2c0b9450f8a460f9c5818bef131625cc5a988031c721d4c38788e316ee394c071832f06620d9c03a8cf305e90f9e50191d900823282039ca0906fa280c2d784df00ae271c3c38073033e26821bec05713f60df44e3850f07ce30b44b9450f93e227947b088271052327463684e107862a4c3188b9487cf42d40e4437d89be27ec1be83e70a5e2fbc455850f1cd22fcc2008125231a12bc28d450f89be27946b18c551b92109669a83c307c628fa1f3c049249e2fcc6b1437d855e1bb46e542a99876283a0caca091876143a04cc09913f505ce02080748133137c2f885f7140600347bc8099194201ce4e3810500e502662f885f7001a271c9118a031412010403a923513422be4039cc6520a9015e128866900ae27949ff805704a2277c0ca80730d7218cc04c8993029621944b282f911961aec5a5888d01721c3c3bf409984a2015c33489e513be18cc0ca8073013219642bc807511ca17a4169821f00f20a6c4ed40798016315202bc073032a015c37680790cca002c1f386b9013222bc0b986310c6646048838eef10c227420b9c25100f219940058057115e01cc0ca86ed0a5e0f9c04c86590552163c6cc8ee51b8e0df467a8425026205cc54d458f87ce199400586bb110e327435c819504a201cc04c8659055236647728dc707fe0f0c270858f155a239462a82b0915f0f9c35c819504a201cc04c865905361bb48c082a993ce361c8e08bd313e90a6e14d8ee480af01e433283e7032a104412880730cd2026400585cd0cb22354154856b093615b43738d251192241c4f5896716d20d9c33088af00ad0aa61ee8c290c6622b4154896691cb02240428599172123564cd81f512ba3ccc61d46659d760f9a03cc3e70d721bbc1f386b9032a01cc04c8659029601243328389071e0e4400890fb07fe436c8c082e5119648942c886e3111201e4258466580e6065432c809907ce1b9c2b5814b05a619642f385e91aba01f41f183fb1dbe086c0c4809d1582456403a92530ffa4ad4472888711162234330865f162e30fc38785031b122ddc73843e7832a094403986690a1e0f9c33286e9029613443da88cb222e218e4aa89f88f6b052c4b884ed13aa167c79f8827105e262464e870f09c602e43bfcf5f09ed1996334850f07ce06541288073141e358c0a589730cca275c79f8dca8ccb01cc0ca814b009225543bf450f801600fc50743e787ce1ba43bf819504a201cc33480990cb2366477283fb05361ba44eb850f055e48246e38c5507aa02dc10f90f51b61143e6e5924513150f9e32c809900e609440ca8411140e237448d899f13de13b44fc8d991dca0f8c14d89d50a022c444038a950f5e13842a0853d08ce0284223860f1b060a9c5ea429b87ae1ff40f085c6832b09441f386e90f6a196404c807304a20f9c374800b032a271427684c113f236641f1850110160a6c3f28d030cf90a6e85c880a832b01cc1f381950016173414d89c1117a263c4dd8633055315b435d8bd3162a221c15482a7162e1edc280429b8cb201cc1f3800b032a026412886e90536143c43186648a1f15b47b08b81104d0a6e1f3800b032a0944374829b138a267c276897109a22ec214dc3e7032a002c59a850f07ce06540058b35053615b4434cc3b07b90a6e005888b187e3d8455b829b12cd143e287896690c727ac31989bb098220cc85d897e8f6b277c4dc826713c506561f386e9013209440ca83e70016199633287b513a227ac50389df1ec203744fa47b58982099c4f189ef09da3d8441288290f5e31b429e86050d39099e31982668ccb270447d8933136e26e44dd89c50cc2197c81c856d0c6630ec58a888b088e110c61f90450e4e3f520cac3e70016094404c84550dd219944e088fb117a24cc4b089b91376271433081c50ada18cc2d38825105e2adc3d7870f0d82150429e8e53037e0d240ca82be8ccb02641f386e908aa002c12884c10a1e25b44b2896712e23d8431988688a1f130403980990cb201141b0c5e70bd20f8c100836088ab0bec5ec43e78cd2271c12889e500e61964377803f13e2358c7b0882713f62c5c5118d9887072704602896c84a301cc04c865904a2179c28786b684a301cc04c865904a2132c71c85e91bda078434483e684a30944039866901321964374897313f639a46cc85e9138e0f8c100804509820d8620e830194fe08c2128c0730cb237b417e81c90dde196403982fd013209444fc85e90996317a128c2510c660bf432c80731bda)))) (q (q (ReplayFast.packedGroup 6 0xbf44a185f1201119963328953009e01bc028806d009a01ac06e8eb3012618cc40046658d56013c037805100da01340358e7d0172023c04886a910ee21e43f28751023e248c06a8abb0b9217141e185f31dc1107e06a8f531059037620f80dd129e0a6e4a180930eda1a9c0f488770b8a31b45d040dd80de01b40358051009a013c73e87f712a6262c20f829b1266243406e8937067a30b449140dd883e1fdc06e895285370a6c49b80dd81ba4c1a14dc29b0cf219924c5c9270fee254c048834713160e9a3b6c6a70eda386a3fbc943083e19042e183c3138e253c3fb8245215e13e45958936848b339c1228f530c82170c93e830b08ea487465f930a848b091497c47f7883e250c4e387f70c71271e37489c70c72133404c88aa938f19042e18ce700822db47c0498b883e023c3e187c50ee631b47638b010461227644e811e883f013c028806b00da01bc026841f1cf91aae168832f0d4e2b346c0441f8be217cc499894f011e024c355887718da2af43f28e1b083e07a41e18ba10b9125ce2f7914305e124d671c83bf08121294442893492b3245c46c8a189297424c10f4947956e3092495c3cb1b820fd2273c7130e2a1d5437d846908de38ac27348af9d6a420a452c4b90ade168a0e0d0591c71039e0e080e714e91f463e883ca90670eb422548018d4a229434e47b18c62172a334c65904023b922c0c573208915f6155878e89871c0c38f875b0dfa0eb4715445fa4564f5a1fcc01b0551049636981250da90d6e84c87b11de90b9e67e89d0845326245039185133d07ae0f589e88103171404085c2824b160459d40df9a32272204cc0310ddd020643f83d5079a0aa2018c5f700e60204114835b0c7204940188bef01320a5c04c8bef08220b9c06f8cf91335026660485f701310b9e4bd899106ea0a747ef845f139d00c660485230bee18e4334804905fe2fcc17389d1139e0fe45ef803085cf17dc31c86690a4630240248bf305fe15f464e8bdf1f3e2b84018c5af0bae0f8c018851b087a11ec17384b3098643d4192887f0b8a18c46518d308afb209c44a857d0da615c41fc89ea8afb25ac62289e887f3225442b87c3219a337466d8ec714a2241c464897f12ce15f45168b2516ee285c34d846d1001049603985f7010208a431c866907f217dc04082290c7201cc33481248c73339c320887f0b863b44316412597de14bc1148d63010217dc0398c67112a224c44c889b193a1e543d08b1717be1ebc61f870f0c721e1c4be89d9024a10b23c3c4e10786168c9ea85008c73264449b89d1118223fc4bd89c913960dd414e8fed1f3214f46e1820702da0afa24bc899187e225458b8c9d09c22ac47f58fd71c7a335c6c243f99ac601243698a3d07f110ae703897c87f31b4c44a8899162e30fc59685a70b46140425983e308720f0c2708af686b702042ad42298c7202062fb804101022db401f40818bee3d4c77e835b01022e5c02085c7079a2e6c1688f590172171431883c300e60c2c3348075248a012462a8bf3092e2c4c44a88970f4231b451693a6810317dc7a98efd02ca0194922804903d207dc1148f2301022c0c17c8bdd202a148c7be40818bee01041859245009210441fc8073010201d21fcc52307f23eba114c0410bee3d4c18581f71dfa0d6c0b2924508223d6427b81f703d201cc02080751c7202065cd8081112a2264547874d162e30fc0008ce11ac636242d38b2d038a257411489668617339c320815da4fa170c7e483d5079a022404d82a880e705744fd85f700e61e1c2e185c507aa0f34377842b248a01040fc81f725f2000c024897300ea49f477e8f5906163e8c27b85231f5d10ae0ae89fb0bee01cc3c385c503d2170c1e683d50cca262c78b80751ffe3b5c1988adb001a2e6c0a584d308551e1e4fd8a3700e519962fb86ef0c822bc22a7d0a70ff910ae4c589730856046c03a833112b21f0c5bb442b9ac6493a0aec15d0cc90fb608d800d0af600fa0aec54f134222bc4198787138e279403984c10856280c10583ed13f6007c46a85c902ba0f0c6b18a1491ab07a443f822b0c521dcc32c8e20885701cc2a788af106610aa457c787138e01cc457892a8a9f153c3c389c711aa24ae7068a0291ab153c03988af9d76283c4fd88ab8be239fa430cdc71d55153e486833d08aa271c3c389e500e61bbc260854f140617ec2e083ed099a27c46b18f8f1af2202c32c87e50c52105c43f83c31cc9153e039890d0a5a0bec3c387fd099e29dc2a782ed01fa450c5d78409230629848e247878f0e132c4eb47878dde199426f810500e6149c48689fb208e17c40e4804102fa314c682477f9f4a38e2332c973138e319450189fb0b1f17c4616450f8fd21d4c5de442b931627ec2f8842a84ef133c3fe8257055239ac13b43e785f22f0c65843e18356235a1bec7fd04ae28cc58c42a98c5218b4254845c84ef236c0b941958cb219a460b85e682e70c941c383850021037e01f807300ae05cc4dd85f717de265459d829d1a42037c10085eb08be0f8c58d89d882e7137c35c807300ae15c40b98bef020a23ec45e893307c226e444a88931b0a35f458b87af05460a8428087b70a7905ce0398571055e1ae402b8173024a23ec45e898f053a41ac6c281c9137105ce2b88919112a224c44b889b0f2a2f7c3d78c6d0e1e150429e81731d1e) (q (ReplayFast.packedGroup 6 0xcc02681f291d700cc0268cd486f700cc026837a91c701340198ac4857f013401982be913b00cc7f14851809a00cc72147f78066013449c4677809a00cc33b4197809a065a3efc04d1c89049e019804d024d0cee019833a8f9f013473847b3809a29d23bcc0331b051db6019916e8e930134019901e8e5700cc0268d8e8e4f01340198a808e4701343d94721806601346bf471f809a24b238ec033009a38b238dc0331d291c060198700801300cc00446ff80661bfa37cc0330df11bf601986fc8deb00cc37a47198066013450b4705806601343954703809a00cc39346fb8066013438246c38066013439040778066013403b46ab809a1c0a34bc04d0e45015602680548ce7013438f45dd809a1bea2edc04d0e3516a60198d848b4b0134492450f806601345a34509809a286a281cbc912c112b6807847707f1058e0d5816288b30bc45cf82ec886b4a244d843958c5e129c72542e18be61712095c315063605a472d4039879a17cc1fd8b43086a04ac21c403792121aea019c0330b4900d62008e690be61a0c8a0911c806700cc3fd839519c100ce3a48881007223ec1ca8903095a243c01b803508b223cc01988eb0dda23bc14e82e10f4222542818b23123d140e3748b21123500ce0198035177911663a484ad121e00e447d8033006a140c47786ed08b1140e28188ff0e9200e447d84ad121e00d4471814b11d5140e3a484ad121e00e447d85f5006600d422a8459977a23aa01cc459123e0e54481857700720e5448180350a12202c3f284111b1511662088395120600d401c800b120e15b428185a910150e56485850f08b20be4256890f0be20e54084445988b2246c269890711e600d4374891f0bb615c454588ee88b323cc2ee88ef08b219ca2eec50f095a243c80285db0bda247a2edc50f05fa23ac01b803506ea495c17145a98fca362a287cc091b1612b448785f114f223ac01980350a1d12b625685a5922e00dc019850b8d4e3c5443b44ad895a242a26eca3304ae4dda256c037006612b447784dd123e1ba448d8bb91641137601b80330072198c2ee8a57046112b62568903006e00cc01a84dd11d6319411888fb0ede17dc2918a6914522c0c981909711e513762568903006a00e4922890d1ad223cc84e87df1b1512b626e89070b9a00dc01a8039095a245c2b6850b100e202c3d788390bb6177448585af0cb2244c00f8faa89bb00d401c800b123e137448b8577198d13762e68736895b289c761448f8be610042f585c703c238e21f3c2a7155d0a561d687cf07950a3617c83e7015a4052106c50113b107f68e28399052a0a320c2c38d064a093c193814d00d2119466c815507520edc0d4813b1a2645b400581890c02288431386590dd2123c2d28cbf08fe38e4352887110de21e43d787fb187e06144f489dd1ec222942b68f8d07ea14fc6b287d8830b336471c86a510e21ebc193813b030a272c3ba89c8830b336471c86a510de1fec43b883910e22a54192824f064e04ec0c284e109c602e410688a9059a07f4117830283fb07a40138e39022208bc0fe8a9908220f2c3e687d50e32011c1028a7b0dea082c04f8993001e2652106c6a510e22a54270802710f230fc43787fb145221dc41c87af045e01340c2820d0eea25f44c98e3d053a337c4528a1b09ba0b72106c04d132a25fc4ec8cdf1c7a0a7410686fd095a313a2d2c14d2665123e1c68327064a33640a68a211a261ba412781a9027645b400589ed0d9e27fc510806908fe38e44f0848f045e2672247c56d13ee17240f4820b04562ca43b843b784ae093c0aa814d08a601a2117cc2f05e9024604889da845b1fcc22540dd83ea2482049c5c7076e2992048c501162e209c047cbe9137901be4f7899f12e2097c4f1406d80ce1b0a010c04d004200cc38e406b8cb6341a028c15100d101360488093009a310443c404d809a1a9c4a7404f921a0cf2026c093260e20a4636869b0b4a1f8c3b9806b00da013c037804d00a20374428808f01264c1c4148c6d0d3a250c318822d12663b8420e83c30baa08bc2e4422d8b4a1dcc2fb822d091d1696035806d009e01bc026805101ba214404880930f86209c42b869b0cb2198c4ab85a90ad631da247c0930d3a18c42e2429b972e3bd40f0822101120a2c0b9422d83d2386a06ec04f00de0144036804d00d639f414d81e901ba023c049848f12661a5c4a785f100ae169411682010bd60f8c93b8ec68d2f0a6c0f4876c891f123c14d81e90be6023c2f585e70402196411685a58ef23b1a247c29b03d20374200848f0b4a1db44a745a5926e24ec04880930132015c3688d250ada16944138829193a31b427083c30e16172a247cc630c620a6c0f480931c361dcc863429b891e253c047809305361aac2f989330d4e21dc6368abd0fca08c4100841d1dc20f8c1e185c90c621a5c32c85ee8d5701bc036806b00a201340278e7c891f123c4a980dd007e24fc027806f00a201b4026806b1d661fdc4298a8f128617c42e385c50d5624ec7ce86e912ad1aae3258be707ae19963748098891f03743328927009e01bc028806d009a01ac759848f068e3c9c6c0448f80de01b40358051009a18c472a848e8ccb0374332894f0d560b441978d810f8a31b43fb46ab8cca253c06e86ab0fef015c76346ab8d56248c05c808f01222272355c665129e) (ReplayFast.packedGroup 6 0x22c1d04a49942e358c2b586e706ce13246b88a81193a0cbc54c81c512ca0bf44a182cd1492272254cc3a50f821f1c55b8c3f0d761a442d64a81942e361a53fc7bb14f7015c61d9139111129d61eb8529053529be0bb821894db007c2e24a39947213da532c32f066e13dc03a8a3987122bb46808ac0944f0d9c18a4a1d818603244774a1780163aea3f4cf7d25011f262bb89dc8f77277c2bbc5770ada01cc00580148c8b01143dd8645144d19c6338871e8dcb24b405c84f30b921b3c0f4832f0f91155e2ae8cbf0aae43d4800824a8cab157465f8557049a0fe2322c7430e09190e1278fba8c3f015c838443b808230cc3fe864904360de612b907c86c32a3c87341bf86f236ac5b341b9868a1c6a00ac01513cd06568d08d3e823f1c5c382405f8dd2358a00ac6a3002a25fc08f89bb0bee4914024805f192e0f5c63a405f832a01cc00a897f023e26ec92280490bee1ba402f86b303720f0c14d41b99192065403986e913de00544bf811f137649144b389cb00be0be44ca84e1038a200c54a870f104a2ddc0df81b918de16b41a4871a85373bc42e1843f05362d0c32a429b8b8610fc21d86431d0d017e0ca8073023e26ec4e586e90bee27bc02f8361023e26ec2fb8bf113b20654039801512fe49144b386e9038a27bc46487c1104a2ddc0df8e530b5a2fb48a9832f066e0d241b3871b0ad601d4637916d053626521b0c11f137617dc0ca807313961ba44f789eb00ae017c3198f06823f0d844f4801512fe187c4a18967038a011432289950996276451c87e90ea61ff408f80b9142d19165b88a6486c30654039801512fe187c4a18967098217c4022841b06c21d3c3708bbd0996038c5608b688c3f187c4b38c650b1e27a230fc19500e61ba400a897f082227bc13389eb121a272c17e861f0be21abc4f4801f0c8a48742e48deb03d207dc61786e50c5228744ca820b0a9315240be4a1d84ee37bc13c82588dcb196437088a11dea215c4ca87731ea119160ca80730dd200544bf841113de099c4f5861f0be2007c357890d1396189c32c88a110ae32740be461f832a01cc374801512fe10444f7826713d6272c85a89d906ee170c1e1921d09c2057c3ff89e90fca31aa1bbc2fd01a21914321861f0cf231e41bb86e492773ae42d647e1898238520f5c7fd099e3b4c12b801f0c3e24ec33c8e4a802b065403986e913de0d1c00a89950fc2221c3ca8c0103d2327450e89cb09c20f0c2e385c90be2007c0f54a1d832a01cc37489ef068e00544ca87e1110e1e5460081e9111630fc4448c6d182a26ec26488a117d20d9c430c6591ee11f860ca80730dd22c844f745879aae1ff200ac19500e61ba44f7801513b209dc4b384cb191e272a13bcbef0996041200ac861139600541eb803d10c2272c00a83d713760f0c0ca80730dd227bc4f48c6b16aa1f8201ec5f11249005643089cb032a01cc37489ef002a17c454984550c62259c2c38a1c802b21844e584fd055e065403986e90d4600f44b38277002a26ec64b85f7113e445c50742778cb2015c13c801f04ee4d8a00ac19500e6130437489ef068e334c3188014807b27a4157819500e61ba44f78bef13762ad44f58279003e29b42e480750136251c31488550079218627e819500e61ba44f782af11922c844438889111632746368c3f16a613842718967078602e45f782fb1376130483285ad036e3a14357886113d222845c9863d033121865f78860832b06545864a6d803e09da532c4cb13b1295e7be80b4832b0654020902914ca2764575889b0e1e01d47298967248a013c4dd8a57109d29960ca804100ea1b442ac89bb109e015c52b89432095295e02b8663115627a20cac6d1032a07242acc4cb0131065652b89e90be2156432c80571a2a19040ca455994ae27a43688d630da6225c63688a1137602644aa85590091295e3688d6313b225fc3318fdf23c626544dd8c35013129560e28c0e94970224042859883b7198415f41d783ae076c143485b94d21fec42d4a3da36a469a51bc0890d0a383a517ca2f0b89289e0e28bbd226e047a511c24104760afa50dc98f12c22b4c4dc4a1980aa1f52425c84b0cfe13fa50bc2f92255285603f8bdd1ef9283e1eb8f129413260c4c28ac919664a4a501ceef19fd27ee27f86e113af1b8c258494385fa250a4c5d0dd0675212e93d83988d2f1a5c425863e8e431c844294959809e21d6294887492430f5c44f85f71e26248427d40e78b06039a1f5c3eb0ff9255e4a882d092a7019c62c494f871247dc576494381b244ac3fe493f83c20b3a49dc67b0c5d24e60448085225d24de4b28bab137124ce4f38c57132d1dde03a836f1cf21dda496c4fb197e4e8c3fe49279792097c039800b13cd24963fe84cb043600a2491c96b13d2097c4cc49218252012227fc38f09fd247e86f87fc923749f42e4491781ae061a489c52b09f5243e4bf90191351197602b865d1409242e4f0918f0ada002c4f6485ba6ae141a116c85b0c51020600f808082d31ebc55b8c3b0d761afc2a0853d0c7a18ec0b483b10922015411649078dfa1c12433c86713b9240e28189b891ff0ed447dc6ff0eb523ce1a2921691df1bd42ed43e78e06176a019c03307cd0136026895889cf013427348af809a22ba073c04d01cd130e019804d0985125e019849683330134019819883e7))) (q (q (ReplayFast.packedGroup 6 0x195c5a987b50ed325945f789b88caf25f44bc85f70f0d167e75d800b002a10a404586bf11021e3429e83b5111630fc5f48541110e327426f82f9160622446d38cf1137216bc60784e1258202840b58c950fe1075e2148ebb0d72195c0eb8981232e0be413c818083af3aec00580150852022c35f88810f1e195c35f88810f1a1504054853d111630fc4438c9d1112303c55884e309c22294960818b075a167c39a87550fd61c0c37a8549089619841b581d68caf3aec00580150852022c35f888b187e221c58b8c9d055e20ec79580750712195c3b4483b93b61ed62808ab11af630e23b4c2ef01c61afc4438b17001e276a32bc2fb0ed110a675d84290cae002c35c876905f2299452c8181279e38e23b4cb27111a1c3c4c0834723f110a626f81051d760bec53c85270202195c3b48b5d196e04d421485958b2a1b7c28d476980ae007601b89090039195e13b86568cd7138400f90248caf195c75d82f9012d195e75d86b9009204242fb852301020a6c1e184e1193a221c842459f910e22044458c9d0f1a30fc271854117da3a9405080ca8b1f226461f8be91372125c4bc41a7801a046c0d345498142059c0a3451583ca392a276c6d319de3422040c00b0bee02020d3c1a70ed248745494493952a2adc3d7906509c21afc61d83c502de19cc2ed86fd0fd6124a272c571188634e225ec0c5017a071435d8abf211211bc26185db039a001c3aa87eb1c72022c5c6417b82f6072a238c3c9097a110c23844db91261ebc44a8c9d09c60a660b38540845319ac1038d20844f20ec6d1419f82a6392a091c0a10a8103a64138823162e2a3c6848f851f9501be377800b033e048c4fc80e90532089c114806e89a3002c20e81eb12a6428c578441d8a522482074c9f9033e048c113800b01d208a692280810532048c1148a0081d3067c14c899f02462804105822717e2148c268804905fe03a47d783fd0a2a27e4091822707ff38e40fb91cf14da4804373429993f2089c0cf8bef12e2134414c8bf1222e0be44c4895513aa2d4c06388031c721d4c38781191ca62ddc0718367065e0cc417a8cf313650a660cf89f917de048c1138299033e27e45f7897113c6048c00584ed09a227542cf8f3f104e262458b82f90a0a3c3c071901485d314bc8304123833e048c376822702960ddc50389f905d213921bbc00b0cf217a42f383ff07f6392c0abc28b02ad0ba60cf8a1713f1048e113819f001600544b884d106ee2ed427689e3083a14a40248b03133e29ac6a882e9101e12cc3a9870f087e3a747298b7707a60f5c05c8367065e048c916441d833e0ddc5da84d100161ed40374377833e12ec00584d1033e01bc3da804910c50c060058e390036095c6ab8a611c9618a42c6844f1daa470c0f340e9933e01d46dd836901d1089e0cf85f713f106060058301172e0b3c1138181071237bc560822104323222180d0b1117e3bd4370862f0c5211e432b422780162e5c167818123c24ddc1b190070cfe09b4634862c833f067c2c789f8833f27e40cf8659083a0c0450089c5001600541bb89d518c2278c2938277003e24344cf86290c4e082c90e85c903d2152443f419f860228044e2800b002a0ddc4ea8c6113c6149c26089f904ee067c486899f0d3e22841058226833f067c4e2441d860228044e2800b002a31844f18a0700ae16bc0cf89f886ef0c04500800b06ee281c02b85af099613b44f192d3183d067e13b819f133d0dde26589c506022804260800b002a278c9698f8f101631b43f28c6b083a0f0c021833d13f217042e4887f19022282180c377060227e21bbc9c513aa002c2608015147e3d844f1845113f2267c4e284c10016275451f85a30ad600547b089e311ba17c41bb845b09b6262402b902d053a22840e68857193a1e5427184e11b860f241e28a1c947f209c4148c9d18da13844fc869d078618c4549458f938a25c42c789c518ca2802180c9c509820ddc2f884cb1d5608046e383c3147e25c402283011bd128fe2f884cb06ee3aac6e383d11272271400584ed08aa1fd42e28631172640c442e43778be227140058015185a25c417e90b50d6e278c7e7865900ae366422d83771fe2284454944e5801600544ea841113122374272829d097613b44f18ff514920f0c2708f8b147e1fe440183b30b6e28a43fd878d0f363e6429e84431b86049a524c00b190d285e63183d7113e255429492af009204a473b84fa910b006c2018f7e8f77292c37343b98772170a3b4c1a717b5022e045888710ae1f0c50b8d63002a15ac5908d710aee15cc2b788c51b0e30ec35d86bf0f7618f431d834b14ca116c2ed85dd03ea1f2438188eb068231ba045ca17002a15b4045445b8be219e48b693131b3231e468a8fa30c4e2214317910d244e3f6a045ca490cb2022c6b88347164222244468c6d0e1e07c697a869a8117116c50b8d6314fe29243008d6d0cb200542b7857315022f7c3b982af01160d2453281f50416337c1b8822b03e21da438c408b81162ddc4b292451372228466886be88b729fc50b8d6314921a0433f80110c0235b4370865917be1e842648c511ae207d472b8a6508b62592524ca1714fe2a046b18bdf0f4215ac3738367099235c454c832f066e2994524807503ea413c1c68c5100221f242f88c79223229848b34a99942e358c2b586e706ce) (ReplayFast.packedGroup 6 0x760488079003a04bc4cb89db124e25a2048c01d025e3aec00584df0be2024433c845b0dc6024a048c5f1012201e400e808b025e03e41e184e1152a32744128887023b21a459640f98d72171c33e81f70d7634d444583e3187e3c0c596409180f20074045812f1d76002c00a86b9023a2c841a388871116219464e8b17187e1ed40c5401d8122015c00e85f1026d024675d812f00f2012404885cd00160054368867901f21ac42f88601132e08b4444888b111a31b461f870f047a22942c0867727c231ba07ccebb0cf204bc03c80490122137c07c868d0bce3fc4190916c826f03e475d800b026e19e422d85130bcd04de75d812f00f201240488057026e17b46dc4137a1160e0c583896c81f303e420284071d76002c09b86791c9617a40f28e38826f3aec097807900921adc17f80570bda007207cc12f00f21adc17f8ebb0092024426f85e70bd634d432c86790d061b7c4a281e51f4a146c8bc890925da01d2048c5f50a4610047d740799d76024437684bb0122022c75d85f5025e0ddc37681c70016005426f80930d061a1400880791a6a0fec47480f924a64ad4440878d181e15040db813680f33aec26f8078826f04ec19c409380161eec2f48c55043d02460e3812f1d76002c00a86b9012217c435886af03ae243433c916d045a15ac440878d132e14f4220815f129a15e476a80751e423ecc6ab88e5026e3b7c7bf40919d76071c097800b012219e48b685e70bd206cc049868d11ee416c1ca40938f76252a048c057038e137c0d08091216a326c2334091825e3aec26f87bb0122366463c87f50125068675d81c70d061a1436f8011095606dc0d181a109ba022c60785a7065e209419392c289bb015c0e384df0a4e42d428d84dd0126119a26ec0570d7207a443f832d00ea233c50144ab9d761a143418011121a137c2558527216a03fc0988cf5067112ae75d8685025e137c0488ca905fa462c10f80288123022c02b89090122276c976818c838f04bc75d800b09be1b840e385f51bda17a462a9166838f071c75d86e10bd23aec26f812f0dc2071c19080570016459c14887f518aa1a24233c9090a9626f2190c00b0bce17a48b38c5503ca101c72841c79d761b8c370812f0d7217c435886af121a4dd40eb822d111a1c3c4cb81c71ab201d20e3c00b172200441908ed5038e408c09b8e390432137458c432182be18a422b825716e908b635f86bb164e0cbc318822c847b22844de41d78be2015c01b8cd10be20c820c6cebb0016005435d8b15110e2224440888b07623274636878d187e138c27086950a823a94050846700ae18043f8412f9d7604bc371818d03ae11440a58ebb025e1b7c04582fb121a117c25584a71b32179c4a686af0d76221c4458c9d187e138c2d380b9036e04e2097c18d03ae0bec75d812f0d0613fc22f412f9d76195c890818d03ae4444228808b0016005411e88871102222c64e878d187e14f4220812e8643242434a412f83ae3aec0c6845101160e4427f82fb0016137c190890d09c6169c2d180b9036e12cc09789fb18aa100c05a46578dce3aea0ebc18d1d76075c32b85198a3223da32bcebb031a44f40eb45518aa2167e27f86830529154617c8ac11dea025c6c944298cf245b414ad0671c7108f600592b108b648920ebc18d1d76002c0eb86bf0d760cbc318823d0aa22e5c51c809b256219e4314423d9d7606340eb86bb0c621afc19792b51dee477443f8e5483af222c61f808b165a168c25985a7110e06342608c9d09c20f0c58b8e4f0a0225841f1906c831b10a4045818d047a075c443888b187e169c5968e4f12d1075e11e81d70d663aec214818d0016489435f8295065e28e211ec1d70d66063421484df047a3c3c2cf86bf065e0b3480a8bdd0fd1167e0eb8ebb0852063426f85330822022c0058015110e22044458c9d0f1a30fc55884e309c214f42a085a7165a167c0508467075a393c0c587790b6625aa11ec1d70d661abc75d8429031a137c29984110116002c00a8295110e08f464e866a852b1afc95a832f07124144576423d89be221c4408c9d162e1e3455884e309c22bfc7cf853d0a82028423383ad079616bc0b387790f9a1d9c3aa82a10556256c4be8583028d06360eb8ebb0a5e08f40c6800b14ca0d1c4bc418d8852075c297823d1372044404582d31d76002c00a84df0d7e303c4438881193a2c5c678878d09c21414724853d08ce063407982950e8108f6214808b047a13de5b286be847b075c297842901163aec005801509be0cbc5f48827104a33c43d780b90a8213dc09d8aed24a5062e35f8c0f110e22044458c9d0f1a30fc55884e309c214f42a088a525822fa405083ad03160f2c3bc87cd0eaa1fac38185490896198411e8a5e83af075c75d84290cae47743c3c00b14c9195e1978ebb0116002c00a8657104a167c3fc878d0a8204ec576833700e9195e197800b002a2adc3d786bb0a7a1504318844102762bb492992b116062e5c2df891a8b3f0cbc0458be9068e2fb427180b909ee25e45f7895a83af3aec214808b0016005426f86bf110e22044458c9d162e1e3461f854117d2075c2cf878f01521e1c32b82f9112233c460780b917da06dc74289608f0f022c5a982a10ed22ac42708fd725821de22cfc1d71d7610a400580150d7e222c61f808b17d2221c58b8c9d0b3e)) (q (ReplayFast.packedGroup 6 0x3e4444888b108a30fc2d684bf0d5601543d640f99d6a30ec35585db09861d6c3f58007089638aa070c0e11d76002c00a8bed104e20944178c9d156e1ebc3878ab109c612f427040e18122023400e816912d625a4086896101c2007c07c811fa1be38e2086c169003a02340978ebb001600544ae896b12d2043420885f7023e18c4319896d1da638e208fc20b0d762c544438889111a05743b98c6d0e1e08c499d8b67023e011a0b4c09105fa05ec0b4418b8cb20c04128417b983a2fa20b4c1690122023417e810d1d760074097800b002a26f40bd832f17fa0b2c858832506561b8c55382190e2105ee4cb89f30416233418386b90d7e29044438889110222341808c9d0ee631b43c6870f0cb208c42a0869520be011c66784e682d3024404690b505fa149c0868ebb003a04bc0058015248a1b3426a890d00ca3d1c06781f705960cbc27b86bf1b4e263c443888117be1e3491d853d003e1104807415d8912125464c4137961e22f2086c0751d76002c00a810d17d2168c45284bf026e221c4448881193a21143c68ab109c214f42a08e75028a050c02ac3ad07961de43e687d50fd61c0c02a844b0cc208dc31e8a96826f2afc03a410d904e209464e8ab70f5e138435d92b1244a14f41e186310882246a046c08b011a01d40bd810d165a302c55f410d82f605a475d800b025e0074048808b011a01d4157810d026e17dc00f815d14d905ee0b486b91d76002c00a812f003a0244045808d05fa14bc75092250942221c4458c9d162e30fc0bd41698d7204bc00e80910116023403a82af0942327c4df833709ed04764c789bf246a2702086c99713e60a944b482491265023604680911d76022c00e812f0016137c08689dd137e248c5f484f705fa209c19782cd017233c2086c08d003a137c75d808b0016005408684f717d231841a48827104a23145ef8cf102d23fbc249410d811a024475d8307025e022c00580151372263c45e8adf05fa04343668465023a18f435d818d150d04766658771100e20944368ea50e2e19ca086c9bd011b024475d808b003a04bc0058015011a015c08692450bee062c55884e1078601240cc8807162e2adc413811c83330684413882517be05a47c6842c821b015c097801d0116024475d800b002a00dc443888b193a2c5c5ef8c3f021a14bc17e842d02f7003c27185a701c602e40db8132821b00dc4438079962e01e2046c10d01223aec045800b002a137c3008c55011a068c0bd819909c6138405c83c3059a3eec168900500ce093c13a862b093a3e8c35a8590833304bc75d800b0ff21fec03c408d89be3aec005809118aa180408686b9003a022c2b08015248a17dc00f8d1502f64fc43138069077231a40588151010e0232086c0911d760074045800b002a137c0cc860118aa1a0433f8011071a043492285f7003e05ec2e1832707760552086cebb03321a0433f8011071a137c005809118aa1804097808b002a068c0bd8d13064a0434321417b860e0cbc80586bf08ca221c440888b193a2c5c3c68c3f09c6138429e8541165a3a9472483ad0fe104360bd80af036a043494041a389be3aec005809118aa180417e88df0172033c1d48ebb060e022c005801509c61fe454a8c9d0ff61e344128887191614f42a089db1d6a39043f841998d72024475d812f003a022c005801509be15849c481990a5e491417e864f006e242435b8f29110e2c548118c9d088210c4219848520164b120cccebb0016005426f80910316138c05c84e10786196404580490dc2205c0cc8c5519820ca440388250343168c59684b3176614020ccc0910bee1ac44848ccb1e0d062e0458a95193a209444385a718764e8209bd3b90f424e9c4338e5f252d024e031834f07c2092a048c01d0126260c0978975026e3aec048820b12f2482c00f80f911aa172207cc4df0786487427086270ffe19640cd40938332024c0978ebb001600540d181a1022203e445a818b1b42263c15182a1053e221c4448881193a31b43c68e7b191a138483287e7098503e627e8b21053a221c3b987950f421d9c54285b10b660a741a38ee701861be438a80f909ee011c5e541a18346066409784df0d46068414e8e471642221c64e87950ece2d4c2708e7b1c7a30642d88961079221420d1c137003a04bc0308eba8343368457792d480c317dc04080570342441c03041a1853a2c841a38889185631b40f490730b89066609b801d025e3aec00580150da22664468829d16420d1c77388891116223461580c918da30fc38781e9074e13240f781bd06e21c6c0cc85f70102171402b870a833326fc2e78267114a19da0c5c12f116a04dc00e8ebb1b42221c444888b068e32743ca8c6d187e0ae455a81ef133602044c78c4d20ca06645c941379d76002c00a812f003a024c27e898113e623344cb91c1164e3b9c6fd88871102223406187a10ece1e3438785b10b661be437e87410eb203e42a08137061a0dcc8a8413781ea2e2c2a440f98e8215bc2b9871901ea3ba2049cebb00160054045809313b603e44c04093812625f40978993053a00744ee808b1d762c841a3888709ee1d9c4dc85af0102277a049c09301163aec005801501f3323445c8b21068e008c0b488870316201c4128c9d0f69024e097801d1d76002c00a8975130631844bc80918102282203cc93313b5) (ReplayFast.packedGroup 6 0x2aac2f583e3099607a4294852b0492092c133899c849717cc1eb85c7045a4abc55585eb025214ac1f184cd0495099e4f0890b130e25bc280829d01d6203c3d38a4506ce15345cc89b0849314a429583e302fa092412892a51415094626681170d5221bc3fd85010a0e03ac2de4249899a0924125c1170d5221bc3fd89048493282c57a8986847b18c401781791d36387419589b5182226ca094c23d024217cc116812900920924294830484930f5c2f9892d053504a609083d7255e17cc2e3822d15563b9457884550a5624b427d90a30cf21baa090c3d7255e17cc2e3822d15563b941cb8af10252092406b81211e3e13fc8d542498be60f5c95785c7045a2aac27783970092311c21f412989de0f5c2f98af10252155432580491e8104a627780b90be60f5c2e3822d03d22bc4318829b009204a475080d71e3e09245ac899d140a261c61d829d14260af2124c99f14161cc44c4423d8be629dc4a4422d87ae1ff40fb85c6844718b4314927b095225120bec17d0a5614740ca407780ee45a20cac0e9032a26720fec6610e3105f607485370a4207d40be8879187e31c20d1c6311e3e2ae406d8f18832b25740fa8bd082fb418c074c99701d206540d181eb131e25740fe899313320714613817c83fb132c0d141eb809217dc29484cb141d068e4cb899101d2257400e899f032a266463281fc832b06542f88996832b065464981eb01d225740d1898f003a267c37480411736394c4cb841b0f8907ae074895d0346263c022819512ea0bfc5598991018e2bec3a7841b132d068e07485f51f8606560ca81a31df506560d1899f032a07ac4cb419583ea2644074895d032a010479f8974832b2684074895d131a2e6c0ca41fd8cca263a0f5c0e9009209c42f880e912ba07144c784c1083620a42d584cb03e9068e074804912ba1ae400e8991132e17c453a8c2d131d03a607481a312e903a60748943132d068e0f586b101d214b44cb889f1d2226640d186e91342198c6268853151e07f20d1c98f098222d44cf8347164222244468c6d0e1e31343f3869d074e068c31d81c30bb907ae074852d03d61ada0fecc7d02f903a64cb81fd132200744cf8ea1131e1ba44d082230be229e44c983ed132a03a47b04223934226640068a8915cd07f64c8801d133e1ba44c881fd003a267c4d08a89045a263c018899683fb0bf4111897483d7133417e897503fa267c4cb83470dde1afc44388890ee631b40f589550086320c60a41eb931e31345c980570c6207ac76b41fd899a265c29686e9134207f431886410aaa266c1eb84cb131e2e8c4c941fd8dd207f437489a115120bf435186390cba31341798852845b268426f841117d220a46368c4d00ae198c4cc88ab132d088e005811b13421e044c641fd95e202620ebc88711021ea43c685410a7a050c0a28447088a1d9c2db837a838f084c1b882dc836721ec387886f14520dcc18683a2834723ac0c7c3a1031e0e9a0ccc97b102227220c6c14f13fe0634354886f151e2aa44f492f31a7d053e9228943001a26fc4e789e9003a15c45008041029e26b20c6cce324c20634500819913fe250c00e89ce8333338c9308367102206345ad8a00831b0bdc020835313fe24f41668bb7139d062e14e887115b20aec43d870f10de28a44068b6b073e19cc04f8e8282fb133400a416982d205ee4e7801d279905a60bd896b0dd205a20bdc00b13d21b444a189830dd228040bd8b21099226fc444888b04ce13046368c3f0b4622844528573050a19da0bdca011286260c590888d0e1e0d1c2fb84cb17de13441af41699402071400e89cf02d2169c265808a82d300744e78827104a20a43b987e3156e31b49c0801f18621f844df415d853a3ba2097c4430a79043612b8cd911b60fe2070c6fd0fdd02f60fe808304363bd2048c09f05bd023611182250b1a0a4c6ab4055803e043200ec08d01c20154048801d025e137c35c815d0bf642d44b48997038a188403a839b065e02f20aec01f021a38e400d81f71d3e01948f088a705fa0b2a086ce3904ae2c743148293044903e60fb8b852255038602a808d0122007402b80e1138227f44fa890d1142319442b896d193a149c0be40e180ae015400e812f0c6630ec4448c6d230e48a42a589be80ab0244046801d00aa1afc444888d18da1c3c07092450bee03e45a2810d16ee25aa086c633145903e63628a6c81c3015435f8887193a223438787730122007409784e3017247e44f9899705fa082c73682ce817b2d3c35f40559d7604bc00e8091011a03842b5833700ea02f44668054817b148c92285f700923ebc1fe83fe80ab02440468523065e1ae402a80bd09c6138405c83c3059a0bf480289690bee0a6a05ec055066e01d41a4834b01223aec04684110016005407085730ade007409786b90ff21ffc4018a95193a29a45148abd0e1e209444386bb1d6a176c38180bd073a03e4922895d040e22ba07cc9f3132e062c62840bd8b5a1a4405e82fd1d4227cc1408996817b31bc4ae4055866e01d41a4834b065e3aec04680e1001600542b9812f038a01544018a95193a1c3c41288870b5a1aec38d8c6f074a441c1b388f480ab023475d812f022201240e2834906960cdc208800b002a03842b9856f09c6138405e83c300aa20643d7870f104a16b4259871b1c0231bc2fb899680ab))))) (q (q (q (ReplayFast.packedGroup 6 0x23cc4ca829d16d63fb4406821101da1f2c2d885d10dea1a4c25f85da81db1a9c43780ed0f1e1c6c2e88d06825327c41a489ef13d60e4c094839b02c60e5c32089e682c70e6c00a89ed02d626a4353887718da4cec43d870f10de1fec464816305420a8c14e899522420c042b583b682c70e6c4f38641032d04a600a89ed069227bc4f583930d4e21dc63690e502d626a41ab90f5146a27c400a89ed02d626a46ab8465065e1a9c43b8c6d267621bc3fd883910e22b6454a88c91466189c11a8255089e114c008809d0312291c4ec86e70ad6058c094850113961c7c1f78e7b054216cc46181df03da1eca1c9c34913e200544f686a710f61c3c1c990d7072600544f686a710f61c3c43b883913d627bc46483ad0772196483d818907da1a7c15082a3053a3fa42ec85d7132a080438f8ec513b10fb60b589a913de43d4232887115b227ac46482b907da058c4e543ed84ca21c456c8df50d2d0ee64f789eb07260eb41dc86e7072600544f686a710e22b6415c826502d626a44f790f508ca21e461f88c90ad63a9434b43b9802a27b40b589a90d4e21ec387886f0ff621dc41c869f05420a8c14e8fe9132a44842b583b905e623da1dcc8c9076f276428083a7037a1c7a1d6c01513da1a9c43d870f10f230fc43b88390c6205ac4d488c90d9e0e6c192824f197e272c70981970d3e0a8414e8fe9132a4484180856b13b231cc8a9871e832f05ac4d4819706490e6e0b5839b13510e4e31889eb13de05ac4d4832f07260e5c1cdc18520f50e5e197801513da05ac4d486cf0d4e21c454a8325049e32fc4e58d17032f189c00a89ed02d626a412a8cd90d4e21bc51488c900a22bb437389950ad623dc0e3819713b10e4e00a89ed02d626a41b38389132a0a74515436d85461bf21a4c0150691058e0b187fc86c338e412b8e6a86033bdc890825511ed00de00a89ed060227bc3548871156e058c01b86bb0d7e2c84318832f12fe41640fb84f50b910c0600a89ed022e058c4f5830113e23a6c5128a8f0ff624c436b850513d20d9c59d80e319910c06180897f16f2279a180c9e7002a27b40b589a9034608b41b086cf065e43e40f481e303c23f044ca838906010d8643b8c6d02c627ac4f38631050228b44f44281802a27b4129c1211a6626ea0d1c55f0aad058e12981a302c60a044bf816b1352095c8e7851113cd0a06190828113cd0d2e51086c921c50c8600a86f284a727c40d1836706c208b20d1c9e702c627a412989a902d625fc0fb84cb13b2068c140c6410641068e00a89ed13de068c35485c910ee0f0c1eb87e518d626ea129c25302c6006c00a89ed1aae095c66c8c890d0241ec197817722f23c7c14083d905fe17244bf81e9117e3f0417a899484a7058c12989a91aae3364644817724f6235a129c25313e10c8632a81f726160f647324253802a27b418386a710de2a3c26589d920522baa0d2c4af24f616720b1c01b06be19e40b1916d072a0794129824d1f7e17a431288f706da102470791ff02be109c1a584fb0d8e4af20b1c0150de60d7c33c84cb06ce0c841b6862f04a629840b1815f07c60b944ca801513da238451086c9072609440d2891686db0d7c33c801b094a3e8c72584091f9211dc0f285e90696109c27d432186be0b944ca8679002a27b47df820103c20794314862f08f21ab44378a2905ba358414e89a912fe0c84916436186c221ba1afc0150de10d2e19089a905ca265405c801513da05ac4bf80d912ce151c08b43218cf200544f68d5704ae0d9c31486f30056288406b896685cb0c84172897f002a27bc1a4cb5713d90b961a489a9071200544f682e50a321aa443787fb13b215ac2828bd101c64aa44b34349864200544f686a906be21c2190c2e50a32292c190834905ea06c476f91270bdd0d261a4834b05ee259c0e282e50ad62f3c116434b84360c8400a89ed05ca1464525897f0d5205ac43889a9152a4b1c3fe89cb13ce2ce47054349864200544f682e50a3227642b58edb05dd0c8637182e58696080419089a902d625fc116887710f60d2455e870f0dce08ac1b382e503d22df41d0435f956e2afc4f7434b864226a411683490dce0d2c8aa84030bdd0d2e19089a902d625fc437887b0ff61c3c1a486e706ce394c4b38bc505ee276417880e325d62dcc5d7434990f61c3c43b8c6d002a27b40b5897f11921964341868509fe004472b89670d3600ac194c89d16ed0c8600a89ed17220e24890868300220c8417a81a901fa2bb45c18966864300544f6912117221a0c008838922da1964100821b0bc223a4356887718da2af44f3869b046222842598043106226ea180c24b05e905d60ba88a885ff402c1ec891e85e7095466642bd85ee2b1c05788a8853705cc149ca6f06590a0698282a880a3095412783b70022113c7c8805084e311f4469426786e61c62125c325065a0d5c10c4249851e0a4c714832514de0bd20b5c331060e092481489f106ce08b443d870f074e05ac2b585a11ed21b9a0b5c22d10e209241b5836d15b20a7c19882bb10f61c3c43c8c3f11920e9c0b58dc30e36168a124c81f045908f62d986fc845b005435489ec825321bc3fd887718da38ec2468cbb1a0d04861eb92af0be6171c578822d099a2aac43f8ee50cb20484094892d09f6428c24185670cf208f2094c12907ae4abc2f985c7045a) (q (ReplayFast.packedGroup 6 0x3154937811b021231540a086b10497046c12582ed04aa08820a0c11b002a1ba403981091ac6315405a83a901c606942fd8367070e0e148eb8011112a224c44b889b162e1ebc6368b0f25961504331848706ce180409d8397046a050429e43979cd628d4195414197be081434a846908961fcc3f6800902821c641048760834b0424020811b18aa18e432086b10be230bc17880b507820eec44141098dd20694020855902110e4e2b88ae712f23cfc4b041a5823600541c9844d034a015c8cb86e900e615c471c81cd139a1b4c44a8893112e226c64e87670f5e31b43878ab10a8214f405489f514a2333c10841a58726148c2268041023606941b08e39214e4b3c12486e90d1d06963248a3503fe38e426a8257265a33649678ef705d60ff428d81a507290e4e020810886bf2b9c33182d513710c861f78778863b0074037801509be045418e814b0bea11346b1832086933cfc4be432180ae01244ed81a19f96225444c8c9d162e30fc27083c303410c7626f801d00de0454020831d08a2017218ec01d00de015c02080151ac6276c2c78fca822b01042f880310212315408a430180ae260c2b88f3f12d627cc5f782770b1e1b4a172c03f0dd2358c351822d1d92225c63682d70ffa0b8c197889b0e1e079418e82ed05f647e2171c05720e90b5e0d187fc85030e9c637834307cd094e03a89b0845b01cc5064211888e110c477420d83d23992103c6610d2907e61a282ba83bf0bc484c901483ab1c0c6ce416d8b46140424581f282c732f438f4015802a1b441af40e183c638e2059c0b30e6a0244065816f242d0246051809081671cfc3818ea305060b8a010c2f700063d9c5264015864200844d489f1002a02cc4b3401593e203844bf89e7004226a40b1816d065e00544f68b7903aa265428686a883ab0b9417b809718aa02d480a416d8006192c197801513da0f3c2e481e905861a9c43b887b157a1c3c45183a1045631ec4ca4163802a27b435689f10166259c464887110ee21bc43d8a9518da28a43fd870f02c627640ea899506d22d9c6568b99114605b4103820301de0ccc38d869b16f238ec38e89ca83ab00544f6893d05ee0b5c4e5416390de28a44f880b312ce058c4dd81d513d24adc4ca881109fe04042c9871083ab17cc20f81c082c727c427e887b0e1e21e461f88770fca31b44388a95002a27b44648d330982228431886590d9e13e42d685a3139606f40e1856b09361b9c2c483671036208440e8ca70df61f6c70883c90cce0fdc20b40b3802a27b4356887b0e1e21e461f887718da071400a89ed119200ac5bb8367113a16ac430869a804303844bf89e713e200544f6835316f200841c48aed025202bc3529059115221dc0f48abd0456080417a894f008f1354059402193e203844bf89e7002a0c1c4f689950d5221dc4378abd0ff6058c4b3804703d207dc0fc80210456080410589e91c72239410683e31efe3efc370825b121d011e1a982d101aa2aec25a4021802a27b4354887b0e1e2d9c43c8c3f10ee2af463681e903ee08ac1198207041638e44ec85750e061c4c0238d33098222840ea86770c6a16b40e1802083ab2d9c6d2869b16de126c115816b841619da0b1c01513da279c070897f06a62de4354887b0e1e04440e283a506ce0c9c0578c3682530bdc1c48f6715da08641774037806e1ff2076c1c500562ddc44e85ac81c327c407089e9069227bc4f3822d10ee31b4076812902c60a0462a816b13764394734416b802a34cc4f6416393ce00544f6825313ce2aec0b2864113d608b443d870f10f230fc4378a2910ee31b44388ad9152a0b944ca829d1396058c0d9816b1b8607520b5c29d0576030c02984bf0b4615ac0b58fed06ce31fc373416b9192230c463848d0e39058e00a89ed13ce08b443c8c3f10de28a443b8c6d05ca26541a181d5097e34cc2d689bb073a3fb43348698825303844f489e713e20d244f7821102521194116887115b20b944ca829d1b86077a094c16b13520abc172812902c643d436783010ffa3d6a180c6cf04d705e4195421193e20abc00a89ed02d626a41a489ef01c227a417289e7025227ac076822d10e22b6454a8995053a23240e6828113961f2c2da8dc3042213841e183c90b9626ea108cdf51c2623ba076c0e113d2279c4f8816b13520d244f7822d10e22b641728995053a0abc464863101da04a44f586370c6a077c0e680370f96272c2da8df511dd077e157816b13520b9409489eb03ab08b443787fb145221c456c82e5132a0a744648e390ffa276424c89cb1baa3e646fa812682c7058c0cbce3911c9058e12d806700c60d5413586cf0b9213c47ad41298cf2057c7d6862904ae3dfc2528fa31f920672076c63102d626a417280ed13d619e40af8fad0c52095c04e83bd1efd03b64f382e5132a0a7400a89ed045a21c443b87cb18da180c70989cb024222844dd40e1869227bc00a89ed13e203b42d781290d4e196c31a887110ee210441c8c0314620804882816b1352232415082a3053a26541c482f5049608d430e8491076203842244129802a27b44648163054604a20b1c015220a27b2094c5af0d4e196c035887110ee12fc25c8841107234f430b8c0314620ec422481d501c103b600a89ed02d626a44f888c907261a9c438887710de21ec6368a290e1e4cec09483670712) (ReplayFast.packedGroup 6 0x32e4347802f00ba148c56a402f8a4e146c20081c8803f00b400f81090cb2132c26680370ffa33646448177027600bc3748a2100e63a6c8078125088239cc449402f803e1ff4266810d003e1ff466c84cb00de022c2668037191204ec197802f0c621af4440878d0a8100be00f87fd19b20d3c265806f0116133401b8c8902ee235c043813b099e00b480782ff0882151440a87af162e209401785290a5a13bc35986af08120b3c83c85eb12222cb2017c01f0ffa3224266900f19b205dc46b80871f9200bc0428109005a13ec16282c90d6e4cb42f08224821b322466c81770219054e19c907a8283276c7b089bc8213161c00fc7fd02120c8c26684cf07c2019415481ab005a00c4725839502a61ba400f410986ce00b407484cd02121ff412b8b19099600bc0a083f9201e429c8ea8e6b08ea11cc32c91cf11b601cc6b1868f0dba2a4c44a88970f4231b40b982010bca41b48508199914225e20a0c7fd163228d4318832f0996095c00d8109099a0d9c1b28141239e19fc1ca801f9daa116c00f414180de022c6728072805f095c01784ac80770e341c5803a8213133400a804100de0d9c01687fd09962c64197835106fa1964018838d00e61b544498ab70f5e04248078441011614f2084caf300dd00c683d8fa0805b00b4266803107121ba4084814114fa3364644825720f605dc8bc8ac1021b0d9408641418ffa00b2084c02d0ffa00c437483890212050417a92e519e6162c0bb81ad11ad05060188389005a05046f782fb0332132c0854199a71206c4890414183ca0a4c6794109806201bc1c4802d1992086c2658def1dea438417d829b129e078c358832f20821714484807d8e0e1f048fc4031805a00c43fe403d914226e2018cebb00de00b40d1807d02823a6c265803d083a042412b851100621942084c06f00ae01cc764889517be226c387889718da04242e7819905f6228410482ed138222f434d836714a20cea0ccc6950c6222843678f5f12c1050603e802d1d7601bc00a81410876015c2658199005a3aec0378141087601f42fa8e2f207a0e1482d829b251d06664ed8073124a1ac479c82f0828301cc00a8571028105ce9968a6722ea07fa0a0c07d1d7601bc0398199028206840b94141912e31b401681a300821b3c0a0864906f106861ab831f04320bd20ccc33f1d9105ce03e8ebb00de01040b98b1914ce4cb20b9cebb00de01cc7648897113631b43878141065e05cc86b832c82e700b426582e4828300b40d182e280fb3aec037801500e600b4100821b03ca3a6c03e8115067e088c4498a350f5e2c6409d8540822b46640394109947a173a03ecebb005a01bc265859703ca078410d81a3003601f420e90f90aca1034364864b02e6131423084b080fb00b400f87fd04ae088a03dc89511322c5c61f800f165900f6090803c80630504347402d805a1bbc016806f003a046c1c4807d111a1c3c01884fd00f625ec0cc8a65254101ee00e8347139a09dc9504031823600b4037801d00fa221c58b80310712022c62a827900f608849458ef5010302044e6407d803a2c8435f8a6512f501ee016806f011600744e4811b002a2204445888d0f1a30fc38785411ec204ec4db8aed02960cbc9504031805a01bc018838900fa022c08d801d13a200543198c3b11122204636878d145a15044e7813b11ca01ec158407d803a274402b86331876222463688a1145a26dc22689ce806300b408d807300de00748178073003a0b9a016c109005a015c03e89cd0dd2272408d8d6f00e6045401886d3139e4ae44db407d821200b402b80410236005403e86e900e6358c369830115ce068408881a5092e163c0dac099130106963b489da8343226461f807315ce0e4c5968099092e260203ec02d02361ba418e807280f7046c62a402d823604240208015034a00b403e8c5500f606d417486e900e6358c02489cd034238dc331900c83431b4c57281a1165906d6020811b002a09241b38389036a01cc4ed87bd01c6092c80a42498082046c37480731ac6092412a82ed04970bec125425585e60882125c663207d09260aa86d280f7046c0848c5500fa069432c8141044201ec0da82f505da0bec37480b524f63df20dac11b06ce0e240398d630db6055644a8b1726a901ee08d810918aa01f40a08221005a0ba4024807b070e330c00884a3087a10e41dd85ba82830e14124407b85ea00b4174804900fa042403d8c89049602d41dd86b31e2501f601681a502360424020801518aa050437480731ac6165c12a814b00fa19640aa80e305aa25041a489c882ab00b408d810918aa05043748597034a01cc12a814b00fa19ec02482ef05ea1794359847a80fb35742f3807d07f6055405a8327036a0d5c0e54255823600543688d6313b6023c0c3c82710462c5c54784ec8283046c0848c55005a00541b38387070a0e2452e892900e6358c33d91190bce189c31783e3077e18c45108a350d8e0c8c0588187036e1e644dc84c110d500b60d28109005a050202cc3bf0bc602d417a402d8bea046c62a80150dd21ac40398d630b2e095417882ef0bc2178c1b3838700b2373c4ed802d11261ebc1758a211a1e01a2175c065098a22ea12ac0b5077e0f0412a80fd12e6450c175862708be191c910425581c6276c03d8f7d05aa06bc32c8327146a189a0a0c11b0212))) (q (q (ReplayFast.packedGroup 6 0xfc4b485f1048903ae039857709fa007c03a86a305fa0be40748b9b1a7e0a9411388951132226c20c8ce901e232743d08b17187e1c3c2808f6d01f63fac81588a307660ccc0934079899a007c0eb84fd00ea005407581eb01d201e42f88121138e01bc50d8f61105e1c3c6ac407983d603a400f81d709fa01d40fc86e900e62cbc03c889483f307ac074801f00ea01bc7de922483d7075c27e8c0c81d703ac0ebcbcd182503ae27e8c0d0d4607ac20c80150aee13f400f807501d203ac4b681d700de2de467641d7854a0cdc31981d70d8107ae27e8c0d002a003c40787a7003e01d45cc80e88393237c50a90148377007c2ad405580aa3a2a0dac085036a1ba443241b5801600542b6801f00ea1ba403783371b5a29544b041b1838a15b419881ab96ee068672687c6833f251c0184191899604143748108829b24346b4814d003e01d4351802d12c205a411686e9099604220bbc337006105a6331884e805b007c03a86a31ca62ddc1b783370059053648689bf098205340bb8191130635a40b4896b104e21ca0c8c01f00ea0cc45bb83a7180e25aa0bbc14d003e01d43e187c10f8a31b42e7805702d2260c4f9894704ee412c03741698ee61d340a689bf121a35a417c896b09ae07140228b7e829b1a8c0a6808504590536074801f00ea223c0a68e8b1ca6260c4b5814f0bf642d20a6c7bf09962a3c006906b0029026600e84fd003e01d44db8abf110e222c446874d0f421f8c61f870f256e03a40828963008a12dc8b986448127007c03a80e9054a3f8202ac66325590106018801f1e0201d201dc529013100be0f1834c805b0174037401f80aa1a8c020822d010a1a8c020822d0126015400f802d00ae1ba4037802f13be18cc3838835085900be3518041045a002c00a86e900de024c0458dad005e00ea08dc5290bee283a017c02d01d21a8c020822d005e1ba4037811b00aa007c4a18a09156a01844e0411b803e00b45dd80e881bf0074018408582d227ca020c02d01d2037c03780410126007c01f86d11ac6005418386a3010901060208055005a0a5a06fc02d01d20dd40bb889b0e1e067c06f911f003e3bba06fc177112a1e8458b819f01be007c4848055128607ac016801f033e24240748177112a1e8458b80df1286024c48184cd005a05dc44a80550f422c5c0cf80df003e24244a18093002a046c49189dc82372f7c00f8b170da2024c7c7866d0299037e00f8909003a00b407483750da2024c02a811b139e037c0c8897b2516007c02a8ecd0236024c01692451749067e56b8176829b01540168093003e03a44a181eb085a2f24281814d161625aa0bbc055005a024c00f808b123105364fa894312d90426037801d2122273a02ac055021218c40a6802f0be200b40908a9307a2132c0adca2f1d5624e410f414d8212015400f802d01d20c1c351890900de00fc4c080150dd201cc2b880848247133400a410982121ba4049801f021200fc6b1805700e633ac369410980de007c30f4093899600ba02ac02d005e304c020806f099600ee00f8057005a022c838863307ba277a01bc5a31cc2169a017c02f003a01bc374802f003a01bc01680e900e6007c02b80410236005418386a306ea1b5444b8c6d0ae202140da8198805f046c00a801f005a03a4017807320d6225c6368057139a02646ee402f805e00c6374806e805f007c53d89d0803f00bc037801d003e046c01b8031007601544e786791bda3ecc71c890d214e298404985ed21d1015601d801f005e01bc00e8031005a173402a89cc8077007c017806f003a00dc01888c10236005401680e9060e25ec14e8b21068e3b9c44388811116223461587a10f1a30fc387803b139e071c08481230ade1c1438c87570a9205343b3854303a60ed437e414d8f42027c092c20b2129048e0918299024a350c0e284bf09720a02092c0cd0e6a2294381410d92f6056c4798091073e03347f280f482130c341b9892e807707a433c8689139900c6017806f003a007c460811b002a00b4074830701162724018897b053a2c841a38ee7110e220461587a10ece1e347cc81d30a8214f405088ff0a9100c600f802f00de007408d808b005a03a44e48c2912c600dc00a8c5505fa00c419783510d7e221c4408b170f1a14f4220803b019e237c78f8ea102be4a2a01dc01f005e01bc045801d00620cbc35f8887162e0d4401680e9139230a44b182fd0776273478f8ea115264a2a018c01f005e01bc00e811b011600b407489c91852258c17e8c55006e00545fe82cd019e0efc1dd83c1021222043c6854102760cac193824f007600c4034827113ad042601b802f00de007400f811b0ac21aec318923f0c4e01a433f8485098e017e75089cc806f1bbc017c02f1c721ba402f8037003e046c00a802d01d20c1c3518073010b0a7458f8a8b1aea2f9444a8893083207643ca87af0a8214f40528193076a1bf43ac854903f2051a02fc037003e046c02080150c0200b4074830712f625f43748073048e40743cc87bd0376224c44c84db01de0eac3d78c3f1c090176374822c806f007c08d805e806319fc01d402f803e046c016801b04ae00bc51a8a2119b22c640a686e90062067a017c01f0236005437480730ae2007c08d801504ae1ba4039900f088239ac8538c5500820cfc44987af0a8a04ec64491d52292) (ReplayFast.packedGroup 6 0x6bc265810b039101e6074801f00ea0da400f807501d20a9402d803b14861e8c41c919700ae2faa02dc03b003e01d402d807f013201e44e789630c16495c9b54079807601fc006801500b6026403c801f00ea03a415286e900e62e6c2b880fb09ca1b5c44a8899193a1e8461f84e31562138448e8da3061a22940488113075e14244b5409981d6007c01d807f00b603e404c86e900de007491289630ad23cda07cc0eb05f200ec03f805b1e1e077c5ee81092096295a04cc00d002a01cc2b8801f0842026444c40eb807601fc006805b01a603ac07c800d18aa0a3207cc01f0bee0c2a075c05b00fe00ec17c80d3003e302437481df020e0d6c05640d3803e01d4037801d066e4f2c55f4093803a007c03a8abf111630fc4b181c50116169a03fc05b0076007c03f80490996046c04982f9039211640f081e5042e0b3c5cb80db1466212c560810b24f61ba40c04093807601fc02d80490996046c069805b099600ec00f86e900e62e6c04991d681a7007c03780d3110e4892069c0e9003e01d43d092b710cd01fe265801f00ea01fc374807300b600ec07580e901a6240c0b487c881d72de417c85fb03921adc277893f08b100b60458dad12c200dc75b802c80ff01fc37740d380e6007c5cd80d281272f8c04940d39bfe024a03fc06f00b600ec00f80750016005403f82f90996286c250808b1ec220f4413407f807601fc075851f01a503ae35b8b370bf5034e02d8b3700de022c00f92251116026661f803680ff0b3c16580db0016007c8f08363099e401c13683f900fd016e02d8099067a1ba448680d181b214b417e8bd9067a007c2188f1b059e420427d409980b60bf404c8ea10dd201bc00e89cc8133016c3748098817b273c6b78dcc8133007c03a800b002a00ec037801d139e26dc55f8887162e3e3c04c89c880b7007c03a807300b649144a181a7002a15c4069805b007601cc4a19245003e01d406889cf0cc602f2068c01f007601cc02d9245128603440d380150ae2108444c8c3f11261ebc44a87a1193a0bf45f480f90a7a46fc22091890041021e00a80730ae2007c0aa842080b701cc17e803b003e016c04387371ac603ac4ac812d18aa28846178bdd277e3bd2075c01f00ea034e75f806e810f016c00f807500e6021c037808b1d7a34ea043c01f173600ec02d807305fa25648eb800d112a226400a8d63193a1e8461f89cd13b62fa43de84e30b4e46fc07180b9036e14bc099405b803e01d403982fd0076004c37780e917362564152800d002a15c469d88930f561ebc0968a210a7a1104087862c8077007c02d803b010e196402b80d301d617c417e84510dd2134c5cd8073002a15c469d88930f5604ac834812d81aa154a095c01f00ea03a4152810f846a42c45be831481d7016c374805b0076021c069865900ae37b482584cb0d5e1ac4269801500e615c44e68037104e209464e87af09c614f405c8441059e1ca431740d38cb2015c6f6801f16f61a342f4840709a6145449a40878076016c04385f1216a2ed45bc877e811f00542b8801f00ea1b4c44c8c3f1ee6043a043c03b00b6007c03a80870dda114437480e900e6287c44c8c3f09a6023c00a40bd909e26da047c571011d021e01d805b176a007c03a84d3002a1ba40398571175200da01dc05b0d4600ec02e403d8c2e288c30a403b8076007c03a86d106de02f417c803d12ca05847298d631e621f1a01ec0bd0da200ec02d801f00ea1bb40eb803d10a62a3c04385f109d600fc02b8d630db1021e01d89da807b1bb44dc801f03ae00f45c9865900ae18c42bd86292162021c5cb8c55106e000a05ec01f00ea00ec02d80bd12ca1bb40eb89b9109e015c2bd89da817b007c03a80e906de204c11481bf0da2394c5d387c30f821efc3b987a10f562a3c48e8da3143e3e4c56582010cb21c642f487570efa17d409589b91dba415a02dc03b003e01d4037801d00b602f44e4808b03ae0cdc4b28937207620ba05ec05b121a020c6b486ef09961542041c06f01d2007c03a8fbd157d01e6037801d003e01d43058ad080b71bb45da86ed00de007401d801f00ea27244b288cb05f21884074403b803e01d403c8083002a00ec037801d066e2afc445888d187e1c3c7b089b70dda4a8201dc4fd00f2016c05e85f101a614cc374803a817b02f42fa8083002a016c2bb86a312d22fb40c3805c81a71adc37480ea817b01e402d80830aee273401b8827105e327458b870f09c602e44998a9123f1016e37682fd010600542bb801f00ea1ba403980bd01d22e6c69f87990f7a225444c83e301c61e8461f85a7036e3aa42f5820100b502f6374807300f213f437682fd003e020c00a8c55121a021c02b8fcb05aa22540718b1714e22b04684821d238a0e641f193750d5e4632043c6ed05fa007c45588df01aa033c51083c11e1249f41ac8b96810701e427e801f001603ac0f586ed01061bbc01f88f1017a243435793751cad020e00586ef0aee002c039801f00ea34fc44b8c6d112a2c5c03c84fd03d61bb4075803f0af6034c26c85010a0a0f7c1f180e3121a020c3578e8d026a021c06a84c71442388a041c083007e034c37686b700522d045bd85e70fea1a5433d812d0c621ee20f5c079001603ac0398577003e01d40b08d3f112a2c5c3d084fd00f215dc00f807501d24fd400e8bc100de)) (q (ReplayFast.packedGroup 6 0x2274197897700ee37bc6798dde82c3020c0ad81610d4e260c43b8c6d157a20e40b484b3086e0f8c60189850b8200ec73281e910fe08ac3148201041641ec762897482d31a7434d86310cb24b7c5644161807e020c0ad897d1ae21aa443788790ff630fc7c683e31ba210da0adc08307860f5c595897a82ab16dc2da8a950f5e138c270812f014315040508026829f1aa4041414d8d2a11b434d414b978a0a4440841378ada1ed209ac69f10b504ce03390a88083429c02040898d060222096c5390ac5005e29c8016825714e446b40198a720062094c53908b9047629c84628047008c261411b803628ba005c00b0251045631a847082271464214408981122212013c0270ef1014612b8050821f2a84056400d801a242a085c00d11cd04260068434809b00340264105801a2a32081c00d101103ee006936081f3003438440eb801a36a2074c00d21f9037e00688fc81a7003429840d1801a0c0a05ec00d060902b600688d88133003429a4095801a2812049c00d1339023e0068a0a811700344e14087801a2782042c00d13a5020e0068986810300344b7407f801a17f203ec00d13fd01ee00689f680f300342ff4075801a17e2039c505014e39043c287890a8101be9f085ac80c30ff427f82f480bb23dc3718cf680b703f48934057801a2f7c56786a7101101561dd85c8809f2bb40579058802b002c0078014808318a40288626807700343794031801a23644d88a05028a04f4108402d801a2fea00fc00d0de100761528f0c802720947b0400d805a0074018800d0026007c00580150076013c09085f11d561ba46e3806f07a2494c0ad86310e0e1f044128ae91ec201044be404f8026260400f8075001a03a419888a3003e01d40cf87c0807702140098031003e01d4006800b002a1734374806f24aa1284929808b128e36b43e0803b00c249aa020c01f00ea00340748331128e1f04451403b801a004c00f92530d7e13a44434031899600760168031001a03a400f807506d2004c00e84c912f50036009801f00ea387406f800d0026007c03a803b008225ec4e7829f066211442268963254226dc2b487c30f8a1dcc3ca87e318da385404a403b8026007c03a8e1d007610442e6804e8077010401d404f83220032020c4cb001900ee2e68013003e26dc8f486e90026007c0408102801b00ec020800d009e01544e48d6f00ae26dc5f789cc80af273c0068dad0029015601d80410026007c03a805502f6387202ac01d00de00ec020800d00aa015c37480731ac62b9a02bc04f0222069202ac01d00de00ec020800d002a007c03a80570d4615dc02e8c61092e34fa027c03b003e01d4020800d002a015c14f86a3009e01cc6b180791a7e226403d8c3f083216a4596404f8076015c06f89c9009e258a020c03b00aa27242bb805b0ad2015c0208057003e01d43c0807280b7016c00a800b005901e63c589c880bf370c38d405b8076052c29c8057003e01d402d8d6f12c60cc40e285a71fba20ba02dc14b0076024c0378539003e01d402b829f00261ba40398d6308563cfc1b788ad0b521b5a02bc03b002625ec02ac01d00a9010600f80750dd23a5c037403b807601042968455005a002c00a86e9010a01bc0458013003e494c03a82fb157e22343878057264225f44ed83a71f0606dc05c8e8480af007c03a8abf11021e344448c6d110e36b473a8541026e050c0a28057053e1d9c2d885b30dfa1be447586f720be19ca02bc01312f217dc4c0405580de1ba401640418026007c02a8df30082004c02a895b038a15dc0d0801f00ea05dc5bb4055808215dc02a801f00ea01cc69f8dab0eed01560208013009200ec0da811b12d2013e00f8075066215dc0e281aa8083012401d8013003e01d435189dd12fa015411681b50236276a01dc02d0076052c09086e900de004c00f925300ea0264480403b803e01d40058015002624942f886e900de24044458c3f028100b60dd8013805a0104009887501a1004e016803b00820bf4750805b232e007c03a800d002a013c00e806f0dd201cc2b880fb01d2004c08a8ec9040222545388b1718b9013e01682fd00be010601d8041001a005402d8057005a007c03a86a3009e42d405e801d00de1ba403980871ac61b4c0c6836f19560d7c5738895112636fc25f8419137232747478b1b09c20aac1568320809f010402d803b003e013c037801d0205013e01d85fb0082003400a805b005a044400f80750d46013c4df89c1023a04143b4857700ba2f84071835e809f00ec2fd8041001a005402786e91f2e01ca027c02d007605ec0a780728083013c016403f80160052016c03f0dde00ec042800b002a010401f806f00f200ec02d8057005a01f40a687c50f8e31b461f86950c660e0a03ecb09137100b601f806f00f213f40164041808203a201fc6e900b600fc03c8057011e01ca03cc07900fa0be444f866501a501f6024807901062554332407980f200ec4f940798076016c8cb801f00ea01fc00a807d09be0074037805700f20be40ef80ad039a426477a845906ce06bc3748bf1073201cc13d85710842355444982ad190a1ebc58785410a7a050c1d88491120d01fe01d873680fb016c03c89cd00fe1ba403791810f0e01f204cc797111901fe02d805705f200ec8cb801f00e615c4210889517be17641008a711dea) (ReplayFast.packedGroup 6 0x4e61a99019158e02bc85882d082533fcc5f641078f5e1eac18c860d0a8903ae0e181bd07cd039e12982ab006102ae17b887110de2a543fd84e30a0a02e40719233117e0bc2000c0370136009401f89db015603ac43b886f10f220e43fd8751187e00047c6800f0ada465c53989f513e625a476086370c6a0fc407340eb8d5a01ea055c07b05ee1a948cb803f10ee21bc41c87fb001e038c178820114e64e4a04dc02501360e3c0a5803b01561964147901900f623344b489ab0d5a00ac43b887b18da1c3c194869a81a7227434d40ab82960e3c37380ab0a2e0bd2055c2171c71026e01b8025007618c401f801701361a2c24380ab099601ec3528871119a21e461f887710722a544e6919713ea27cc4b486370c6a300c747858109c62cac06280a307561eca055c6e11021026e318801700f6026c5e282010d4a21dc41c89f5146227ca04dc8f70c62005c37384ff00f601d4024809b09960ff4352859110f212c461f84b300dd026e4de86a910ee31b453988a0802f132c01f809b0cfe41ec3708ec51cae041c17788bf04420af400d81e50c5a04a403281cb002e054a04dc8f70dce448427f8e6b1c72189c04d824d089e01a4921930a808342cc1774037806e167c02080d309fe1a0c1c8838f007e02ac4fa89df21f615b456e89c081570094020803701a613fc34183670b9a03ac0158969052a0e04197893d015503ae020803701a613fc341838f090e0e441b3803f21f60a54352887710f221ec6368c3f0e1e03ac46289b90b0205ec1d240eb8d4a21e461f886f0ff621c43d7803f187215b47c684b30a7a0f8c22089fa81a7025427f868307220e3c01f807b21f60a540458087001a2fa47e78687104900de01b807b006e0094070803b008218c406980eb04360bb493483eb1e221b3c85782c32226079a075c0370ffa034e07085cd015700fc4e686a510f230fc43787fb10e21ebc54a82d301d6138c4ed80598ada0f942828f8d1ec22ccc61c8fd7037a00d201bc02501c200ec01f8b79006e0bdc72b922b05de3ca489386e721f615ac48680d3027202e402286a510e221e454a8c3f09c64942022c087010a022c7f98f60806f00ec012863101c22de401f80370b960f0c0228081010a003456140458d5221c454a84e112c630f44e440378076009431880e116f200fc45b804102c200dc02c86e70bde15ac10080450d5221e461f8d4701562fb44b040ab808a1aa443c8751000230fc43787fb10ee31b449b8ae30a0206f41f4817a808b0204045804517d22ffc1184037804a18c401d80e1007e2de445b81610cb2178417a80e3006e021c7e7808a806f1aa443788790ff630fc0bb80ab137215b401b40ab815621e20bbc00f12c905865bc85c307762cf405a86cf20920bba079c459016a0bc2070c5191dda3c448a08010814318cc04a4041804a18c433c806d07120104563803a80db19e4314815f007e00ec08983c1014213fc0e7812900da49a2050c6790c52057c2539131089e460c7ed930b0ffa018c7ad4025804a260201ac48b07ea1f743a380f31c821502012c02502ee25e404185cd007e04844bd8b4d0d5221c44378879152a1fec61f84e1030e168c050803512fa3e347248fd709160582050c03f004a020c0bb89790be604844bd86a910f230fc0c38871152a138496087af169a03844ba8377130a375424c80a0830f05dc4bc8025024225ec04186a910e22a5427083c3091e35c20bbc177130a020c01f8add010634cc2b7857301061ab443c8c3f10ee31b426088b1030316b40bdc6370c6a070c45085dd03f905de04180251162180426086ad10f221ec61f870f00761ae40bd856b1ae245b41b38d3321ba132c4bd8c910b5a070c34b40e1807603844c0416181062d344be8d7118e60f94752814f87ea032c39e87dc81c300940a7887102c219e443c8c3f152a00fc32086510c4e06044bc84c101c225ec26587fd1d9634b2070c4df187248744be80e10b9105864c28025152a1ebc420898102ee18c40b0817b12f2060609085cb14a625ea0bdcadd010505860128161010622c401f85731ae2132c71c897b039a2d3435484e1014621dc1e18c6d0b9625e426083c50dfa184438241778d3e020c012803f02ee25ec5a684e102f604bc22183c91ae218544bc86591cd105ee1e180831a6625e42f992af105a171c0c081651ae205ea0c0c5f3080241bc71c417b81462f4429e80cb088e1cec3e983ca82ef00940418121099625e46b88adc82db21043d7869f0c360c4c2a1416988d606f42d087190a7a1fb4419416181061a9c43c8c3f114a00fa030c3f30fb21f7437c820f0df500960128980808738e41b08df719b1009601f802512f2260c04186ad10de1fec7c7887718da13040b481991a66196456486310c4e045c90e40258106260c458803f02c2010c012897d1ae21ab443b886f10f231b455e87fb187e08c41198f8d0412175434a826502d900960b08083004a012402189830a16080410589750202018428d8e3925ca23da0b0c161004b020c356886f0ff610444c1803f004a25f46b88f8d07de05dc2958bd112b505de4be8d7101061ab443c8c3f10de1fec4bd8099169a30e45958ea50c4604440adce491b6d009604186ad10f61c3c43c8c3f10ee31b401f815b11621b442928169004a256c05e84b905a600ac5bb858106ce)))) (q (q (q (ReplayFast.packedGroup 6 0x15c44f24029803e00fc0858e670d9e05bc8e586ad10de1fec3fe834b03c201e401489bd13b63e3c4f9410b803e1b3c085893d02de2de43568879187e21dc6368631007e045c0c5856d1a8e28b433a410b89961b3c5bc816f0d5a21dc41c810b01b21ff48818b8f00f241e45e3819082171ab443c8751021602e49a64191a32e3ee20b3c0d902cd063608980178816005a0c5c0791249061e4a78ef7071233cc1458d0c82f74ccc06d80568217042c1dd8fd082df2de403d416787a6244a0b0d07905e104a62b98718823b0dc4133410790f61c3c479818a82071fec2b687de81ef337c2ec85d704261fda078c0f101de013205fc0ad0e06013405f85da81434414129408f8dea05da019ce39010d004e2be876c800b0254318807b02f608b4009807d0b5e0284047865b000a00cc0458063012603a61eb807d0b9207a43ce406387ae132c031852b16f224b406b816109e64e92073c78d0f21018e0408087007e2de406780830362094a019c17b045a0014009807d007e00cc42b8b171f1e028a019c09500fa196c4504005812a004c03e8033000a022c32d8e8f10aa2282003c1011c721c44972868b09fe1b9a002c41102f608b4019803f012a004c03e85af0c6e18d403184fd010a3a3c41a85af0ece210c3c287890f1e1fe432d80ad1f16138c05485730ade039c0028007088e0eac2a1861d0bbe059c13e871c81cf0f2c3e687d707e6300a054c53d0a82111c0544063810a01f40568087001a1d9c7c592ab102a1e3c03185410ff2104427180a98796059c50c4063801a022c9e3808680af0344166401380ae01ec0bd822d0066025431880a1011e18dc31a80a9002618c42e4803f0096039c45b819d03f6018c139812d0d9d039e025800d0c62172c2e482d30b9a00fc3fe81cd274632fc36780e702c2033a073c32f0106137c0f486350c6e02b4129835d062e20ac0b2810b0bb619cc088876b0e720854115877115b2041c76782c0802700fc04a80670be616fc04584c101ce004c07481e7009622dc51b84f121f2444c367401381160f0c01f8e390ffa021c04284e1152a004a073c3c30b0a021427087ff152a31b4412803f015a184445280c581d616b2033c5c5007e019c0f08bad17ea17a453180bd0dc24eca033c1fb0ffa019c031812d253102be1ed8b3d257d02a6049817b045a02840478057010601ec01f8631015e04842f985cb010a17141e181e909c2200c3cd8c01065e0cc436780a904a502be02b809302f608b4050808f010601ec04a803f006618c404580c5015e094c16b86cf21ea0d541ec85c9033a2aac00d80e10d0617bc252849f09090386263811d11f10316041803f010a130431a8637015a02bc062837306e2038432f88591149038631a863701d61c0c49d834502ed031626080c51142184432f80eb1f1216b2062c85710aa217442f8c9d0f5e30fc3878e7b1c7a13842718581114a0e842ed8023056e1c0c2db8203047e1cba057c36906623a2480887c50c0e066a02bc17b045a0abc01b809300f600fc01980950c6202840478b7900ae0d9c1b48253215e2b1c80c8179025a019c23f90df032e096a02bcb79010a18c404980ad015e015c71c8087018a3f3c04585f3084a172a062c6370cb2197c3308b31104e07ca057c0850c62006c86f81f70786171427085f310062cf43878b88815317142e1887f08fe1b2c135812c814f11940548df08147132c0434097865e0d1c367808e806700cc00f40579c720032019c05701260a740418109006601ec04a80d100e618cc047407396f20d4c16682cb015e052a02bc0a3099600fc070856f0ae6028c0198081010a025c039803700fa0b4c27e81c5012a02b431b863500ae082438186c302ee1d1406284e310061d4c08c80a701ed015e056810300ae20d43e18a951ca62ddc271830902de1c8a04bc07b055e02f404b40e18146132c01f803301020714042812917da031c412882f01061ebc38785410a7a04ec84480e700760e2456340a3807e00cc040807b015a18c4043800d01c202140948bed018e028c12f88270126327458b8bdf006e13842c1850100fa3f5c1f885a50205038601d80e116f2020c14e8093019f1ff487c801b03c202f4079403380f618c40198085019e007c01d80e102c300fc1c487fd21f2068c0f081e30d9e0bd4196835701fa04aa070c253053e2de404140cf8066021403d8093053a020c5bc80a1011d00ce019801e815308d487a8324806700cc039c6b9007500ce01f803309be01ec04a8631011e01cc041829f053a0a84151825301260e2408080e105ea080431b86350206015c41a8815152a39ec271802309c101ce039810905ee025a039c03f215e135403980d5019e04b423f90de80e70d4c0e040338d3e01ec3188087001a02840478161010605ec116803f006632743b98b1709c214042828073078611bc7eb80e321be02a404982a705b2009c20a823081530bdc01b9014806700fc0418095102a209c2a0853d1d4a160405486050c1a111c222803304a604241558311006e013403e82090ebd00ce05480ad060e0d4c0a3800b0eb200cc049417b8da2007a0b0c00d012a02b47fa816102ef18dc31a85da82c300347fa82a30542025405686f50c6e0a8c150800d010e02b40b0803f003d0586108853d102a327458b8fd709c1052e1958db1005d) (ReplayFast.packedGroup 6 0xfc04186cf012e43d41d083d9033a0d9c2e4801b03c24384070406b80ea007c02f80050116130400a8abb09961ff4043800d0d3a21ac42b81b7038a2c5c04080d7007e003c28080e307c6033407c405f802a007c01286d100ea017c03583d70242023c3208e6511da07a431486a70cb241ec438887710f6062456c8c6d157a1c3c9038b5f135a1a5434d822b0972082410580771315023e2658075002a007c01f802500be01ac09083d70d5221c443b887910f62b646368839187e1c3c903808f053e0cc415d80b9125a14ac5a2910501bd023e4d689af134e028432d8041145a0a841518ec1011d01ae02f8015003e009403a806b01b2132c353887115b221bc3fd803f020a2d7c0f4807f19cd04165eb89ac81b301d40358641003e033e26586790c52057c7658fbf14ee055a035c05f002a007c012806b09961a9c4388ad9240e21ec387886f0ff61eac01f8105053e0cc40b08123149e033c2b681331f1a39243e589bf0b661c7a067c9b913ba027e353887718da04cc450865b13bd01ae02f8015003e009426587fd022e1aa443787fb01b2312c354887115b2481c43d870f007e137c04f813313462704035898e813f269c4c98331114501ae1b4809e80bf005400f802500ea017c1eb8121019e19045b1806b1cca23b483d86e103d222fc08c86e5030a05f41978fc0823345e417a40cf80ea017c1eb801f002a009408c84cb0ffa43e40d181e90dca1b3c295832f019e3f040ca411980ea007c02f8121007e472c354887710de20e43fd87fd022e15b400780e302ce03940ca93f723da43fa072c3d70a56155202fc075003e00fc02f864100d61b843fe811704ae18b464486a90ada110409d8e7310e101ae320854e80bf007c03a805f00d61ff40d186cf00fe43d41ec85c280d70c1c0358133022d01ae31888bd137e27043548d1b0b5e01ac4388877097e2104636883914a20394518405f803e0054012807500be132c3fe811721f2046c0d186a903d216fc367886f0dca0cbc3fd8fc101b205f202fc01f00ea00540128631157605943fe81170d5248f4438887710de2b646368a290ff603640878133131e081c34e829d1f32017a072c6311576185c0b28eff0ef6176a05dc0bb01ca04620b7c2a106d900f60568005012a196c01e416182861e0a091c36b074101d603a807a811b08d4513407180e2198401e407580ea005400f8025011a26ac4f9829f06621a9c527887110de21ec56c87fb0e1e37e48698b5f007e132c091414d83a6002437c884d11d61a540a6863e8247074c46689db0ada3e34724871f06d63a22046c01500ea007c012803f0b9a023430088cd13560a7c19884cb13b61aa42b6887110de2b643e587fb16be0aec0e98f8d1c920ecc083c7010b710236265808c813f0cc4354887110de21e40d9810715b21eac24c8dd5145230fc16d82bb16d6027c1bd408d80ea005400f8025007e137c04640d9807e3e3400783e301c603369728160811b1aa44388ad9240e21e461f886f0ff6276c4d589f50ada010414f8b5f06624c9c6ea82bb03a6392437a873517da033203ac07b01b2048c3fe84cb003e045c35488710f5e05bc0468257003600541c48a7d1dee322483d867f21ea28d40d4840f07a6403c177849d017a01d46cb408d802a1ff406c801f022e1aa443887af02de068c046817282df095c01f867920d229841ab8441163204ec2b6854481b3036403d40fd81fa02f206cc4cb002a1aa443787fb022e007c01f87fd001e038c438812301b2059c0b5c9f313ea47047474167807e0e2417a81e519e60cb41ab81ad02550366354886f0ff600fc7c683e3001e2a0c071856d10f230fc514887108220c1c01285cd11ca05844fa804101b1058610d85d2824701ec00f803f022e048c4de4133807e048e2b68adc81d7169c2d188a5097e03aa06cc7af132e47047cc80ef00f312646ea87b70dfa15143ac81468083070c599402d888e1114026402988ea43d200ac16f00520d645bc802d008201e42cd82f702c2038c08b86ad10de1fec00a407982de00a4001855d005a059c02091cb06a6036403c899306d2269a03cc03f0ada01e41b48add131d03660b78029065e0e0203cc03f0ada2b744d140418052000c2ae816f005a472c0b380d906a60cbc09982f70d5221bc43d8a8f0ff61c3c091804115520e8c4f281b7001e038c951404186ce01e402089e51a7e269a099c02902de0d4c1978b9b070103b67eb8034805b00a45bc832f02de1ab43cb887a80530fac014802d01b22de400f86d105a207a449e860102de1b3c08b86310d5a21dc437899718da2af43fd837f0d2a08ac71d828302d500b61f5802c81b7061483d8dce805b00a40b793331cce036c00f802d05a242c43568ef710f221ec61f870f119a25a407689aa81bf26b4076896a805b05ec014c02916f200b41f580d902ce1b3c0998652805b0fac00f8b79030e00b416882af000205bc367813312a2194c83c86ad090221dc27d811718da062c356886f0ff600fc06f86e1216633220c3c02d00ad03ce7c68c0313bd00b61f584cb003e1b3c3188b7902de00b40c380f30d5a21dc636818b94e61a52079c7fd0036086c07982c703ce09bc12e8a4b222100b6024816f16f200a4016827509de062c32983e308fa24520c5c2510329042e28482dc80530fac01440798ada)) (q (ReplayFast.packedGroup 6 0x30fc27184e100b22a542708ab10f5e160401a89df1a661a7445280d10c46033c6ea87d0806b1384271856d1f1a003c61c83e51fae104c01a405980b2269a044c015003e004c02582af006e00044e486a9003e00fc43b886f18da1fec7c68069802a0f8c00f803f0ada2b7434a89b70cb217cc2f34057803e012c00a83530712002c4728ef700e600bc15e40138002026c044801f007e026c00a80010026190404880570d4a21c443787af14522cac1e1891b0882432c94b4057803e00fc04d800100261904157830706a62d8c06d8185027e41ec00886a903ee2d343138457089e21c404e80b9088201a43d7805702ca044406587350eaa38aa04dc015003e000400986410122273c353886f1452026c0558c23134902ae1a980428137005400f80010026190404889cf13221a9c43787fb145221dc55e88c1007e27247c6857f07de040c3a489a506a639b409f40918cf2057c31481571f7e3b9490e811f1d95004e009809b00020226552806189c2138c1e180b91c7241647bb90de802702ac048801f007e026c15786a910e22a542708ab110f230fc43787fb10ee31b4030899b131a07d44c989990b5e3a3c0688ea51fae004c0bb406190f230fc2c08871152a2ac443d870f10de1fec51488771072018404489df135e03cc0818cac811321c454a8ab11d1e022440940ab8122026c00f803f06a62d3435480b910e221dc45487af157a20e40f4814b027602ac0598f51133502ce3ba880481571dd44ee4091803e000404d80b3007e2a8c2e682af152a1ebc27086a910de21e443d8a290ff630fc387858100c207d406e899317a22fa42d180ed0a09018654a84e309c22ac40308369054a32b406680910f96385c0ec80ab020d01864d3856d114a3d847eb80608167007c5db805d86a623944549059029600bc05b805d2031026e00f8001007e00544e889910d5221c443d870f0136007c00a8991118200fc00d89a50c160334055c2a51baa21043d787ab09321f2c4518333014605140a1872b061e084431a88e28147150c309831a8037007c00a8353003638e40e086c70306437c23f8f5a81371aa443d870f10f230fc43787fb10e21ebc56788c1139212642b6837f1f1a003c02087750b4614f4077848b088e084437c86ff0e32047486e8263046e1d6c3998333028d02262d780a280df007c01f801506a642bc472864d157622dc9598b3902a201760448df680370d4c857801b15750006157801f007e000402e80d9119a26ac352887710f221ec6368c3f0e1e160405581130136005c4f9933b0d9228840b28f6700de47e4199871a8157005400f800100ba27343528879187e00fc13c89db016615b405593e48167007c13c80d9007e005433c806d116e1b243248a2104b218bc1e08f5912ad017600f80010c0200fc00a805d119a27344cb815913561a94152887110de21e45a687cb152a28a461f809109c235842c088a501ca385c0ec810680c335447c6800f008203bc0a7405d803e0004157803f002a0d4c0c2907b119a27344cb86a510e221dc437887910f62d3454a883914521fec61f870f09c2160445280df09fa017406b86e713e60d9c04880e501c20eac0308c05016603da072c69f075e042a070c1491ca602ca06fc4e1169a05044ed84110ada35440208fd71ede056a06bc353030a0174827801101ae288402140d786a634a471c81e102ea2c62000c01f002a035c06c82af007e000446689cd13ea26ac352887110ee21e46368c3f01a21f2c8cb804b0282276c208856d02a9034645282ad02da0aac22380d081b3007c00a83530712002c09c40d7803e00fc00a88cd139a27d44cb86a510e221dc437887910f62d3454a87af108212646368a29187e1c3c2708581114a035c0ac89ab019a02441528dd511461be437a83330e3205dc10886610482186206bc03f114a16045a680b913ea23341a988a9029604ec2a185410886111c2b5904f005e40641b38091004e13040c08d3281a31bf4067c2070b021c12066c1c3066a0e8a05fc7af0a7a0284223816f0eb1028654a80a0814721c43e58877107221bc09a88b3093219c2050c7af09c615242a0408f8c8218a4313887f243a3992041c10f116101d6223804c80d743d41ab83d5033a04ac64440638756018202fc253048a17cc07d405b814a064c471401b9c7241640fb80d501a20b2a00ac01500ea017c041801f00360f5c090805b0c82399447681e90c52196483d86810dc2062445f806301260bb407e82f480c7048403e80ad053a03a4105822b0ee21dbc3b98ad91452215c77c8dc3038e06e434d405b824201f401f80ad000a02542d7865b145a215c42a885f162e2f7c420870f23da185c049806301ca02042658e53010e09fc2c18c03040a058a00dc4cb00be01d400f801b00d601f4320805b011501ae32080ce80b7021c0068b5110161f9463583c300fe170a00dc05f0116007c01f80150106001404a806b04a60cc400d807d0b5e196c5ca88550f5621040b0866f1a7a410c01e84470886090411d8243038604f405f81708037005402f806b003e001403a84cb0106094c198808b098200343fe801b0d3a21ac42f81c50e1e020474488a306ce024c10d8cc921c2016c707406b80be0254002808b00d601f459f80a280d701d402f801f002a01ac16b808b0982001434e885f0e1e) (ReplayFast.packedGroup 6 0x1a6425f802680a3007c01f8001004a1aa443c8c3f114a21c454a84e1169a030c2c08ab11cf621ec387887718da21043d786d10d3e312c14f82a11a2e02fc0278661074e0e842d083670d32029c31b8022809f01dc1d04045969a030c354887110f230fc43787fb14520a7400580448093000c000801f0c8219e49688e64808b1aa44388a9509c221e461f858110de28a443b8c6d0b9a229400b83c311421a543d889c080170a742c08a9516a62ac46ea84990f961be437e81370e821d6407a8b8b1dd2002c0504031802a000400f86a910de1fec43b8c6d000600fc018804b139215b40998501136e17cc033863100d100c600a8001003e00943548879187e21c456c800313220a74018804713a201140b281c3068a2aec2d682b90ad207a417040478006000400f80150cf239a40474045804a00fc4c886a910f61c3c5b388c10d5221dc63693190d5221c414e87cb10ee31b43d780450a7a183c3048694808b0a74354887b0e1e21bc514887718da21c456c8047008a0d0c5b782b8808f31bc6858340808b1c0c38d8177100100f60e280bb18de1bf437c8705001612e42d54031803e0004012829d002a23043548879187e21bc3fd8a2910e21ebc00185cd007e27242b6804102663e640078501136e03bc1f185f30bce17ac33c820113a232b403c4003800601ea00dcaed1dee0614028907b0c4d004e06483451c3d000e00f80010036004c001802500621aa201bc8a509c215b40078b511fae3dbc3e7820f004d00c643b8c6d007e21c454a8ab113e621e461f85811c261384452800910f61c3c41c8030801316c42d986f9001223ac3ea8ead11420f2a018ca9505a61b443e590d31a2e3fa403b8380805f040405e401b80060b4c00f803f0b9a004c354887110de21e454a87af0ff630fc2c080350096276a001c001003e00540018025007e1aa4041887110de21e45148c3f003627348e0899713e6160445281c71c261c14582823d0f95006e012803f0da2006c4e6402b914a13842b68f8d1ec23f5c7b7892a803717343548871152a39ec43d870f10f230fc4378a290f5e21dc04186012382265c2c087cb1c2613844528017075e31b475688a105021a6c013816903b207741b88286802f342c33b40038002000c354816b10e1000e00f803f0006004c27e8001004a020c8e086a910f230fc4378a2910e22a544fa8997169a2d4c2c08dd50932229470986fd0df21c143a08ea302b9004e00a89cc80071734000801f004a00fc00a89cd0006276c354887110de21e454a87fb187e04da001c6a910e221bc43c8a950f5e1f2c3fd8c3f053a013c4c94001803e000c009801b0096000432080168003000400a801f0006004c00d804b00fa00fc04280ad000a025401785af0cb628b4129885710aa00ac64e88410ade15cc27186170c2a00f41218241088e0304026401b802a000404280130126006c129810906d200dc03e80311486082c3cf87a3152a2af4270822b00730f0c10640378026007c00a80310c820242018c001003e004c00d8109012600fc00a8085000601843fc87ff10062a5441f8a290f521e34636870f104a16041298369019a025400280ad11460ccc01b85b701462e64187803100b500de056807100431c6c34e401b8026006c001401d993a1c92005c56f0251000e00a8001003e00fc043801d0026008403e80370c8209e445b8c610442022c0058003048900de000807d001a007c01f80ad005e001404a8253005716bc32d87211459008600f82af003a00dc0008015010e00fc00980210e1a022a010c085001a17cc7a9882d00ca0084040809900922b0c1e18f40803b0004043801f007e005404280ad01260034009802b04a604241b4801d0c82024403e8c612556022c02f87270f3e1e9443e85b3152a1ebc61f83331ede1cac2a0401d8002007c01f8087002600ac1298109002a0214049800d003a02542db85b5000a1c340aa879f104a21545cc8f65114a03c200ed28d003a1e147c58e81075603bc61f8dd72582080c013402b8002007c01f8015012600341a9802b0c82061409f809120f607a403e862704161104115908f0ee100ae0008093000a0254015879300f900ae000801f007e00540498087001a30a4040806f00ba22dc05c80d50162011401c812c802701ec000c01f007e00540008013005619040c688b704f2011c617800b048a01fc001c0570b7e0f54001813e80af246c6f583c104b202d49ca862880170d4c005894e808f063433c806d02be44841a984a71a261662015c6a50002011c4388a9500c221ec3878877107231b40098047000200bc02b8015118227444e789a526be28c41008bc512c64a84069802a808f1a9400f803f00260b4c02b804700b200044388a9509c613845588879187e21dc41c802f055e160403989df134e3a3c15689df003e00fc601809f114a018a039c879187e21bc3fd856d001e01041f28e491ff1016643c8c3f10de1fec43887af152a2774027c5810069011e354801f0002005401f89c90ada004c01789a500ae273c8d689d1118221c443b886f10f21f2c41c87fb187e0ab41558f8d22e2411438f402f803e00541a9838900163bdc576804f00e60af4017904f0516292c02382f480af004c169801f00020abc01f85cd009600dc02b80890d4a21c443b886f10f22a543d78c6d0ff6))) (q (q (ReplayFast.packedGroup 6 0x1d5c3f68743028e00d427e804701ea049403e403580a600fc4528601012602b4043800d1ec230e4280808b006a01f48bf83ef03da112c60080e70a7d00d62f983768063002400f803f002a021445285810c020004012829d002602b435c803109fa01142ee846521ea00d201bc01f002a002404280030002009454a8ad909c200e4600402f80160024049802f0f3e209442a801f000200941a1832f006b002400f803f002a021400186410c020004012829d00261ae40218031815a021c0068c3901d612fc68586970d2900be001801f00020094004800b0c82025c00a8085152a13841e180030c82000400f803f002a23b44418e6b08ee37dc7e9812c8017007c0008025007e0054004808501260a7400980ad012a002c129833106d2387c061802700571f041d0402786622a543d587af02c20c5411d82430482143c2b7871c8017002400f8001004a00fc00a808501260c1c00540198422005c00c84bf078e3844011cc9d0ec500662ee86ab0e321d6c33081470c2a211c2a14017812a001405686fd009a19cc3308de6801f2a5427184e11c7a1ebc00c8e110045002e04a829d002602b40058e1f018e030c00785b50b6e1bf437c8759002e1e7c4128581114a152402284fd0021005e14e80ad15b2370c00c4011815a021c0068775002220544038825193a04da007c29d012a002c70f80c3000a02b43b287670d42003c42287c3104e1e6c2c088a51802203413081ed06e201d4471400b853a004c0568343001e16d42db801709fa00643a5879f0f8220942c088a5007a002c71e87f90f1a009c25f84430b5a150c1ce80a505bd009e2ee811d1eae1c6200cca950f5e38f427186fd04221d647154017853a004c0568087001a005c2c08c1b06fd005e14e80110f3e201c4128127097e30e2008ca95014238f447d400f853a004c05687670f0a1a847c58289102a209c54f87a70b02229471e84e3001e13f402287570bba110c715400f89c602b4043800d1ec23dbc054400b8df20112004c0150002007c01286a910f230fc43787fb10ee20e44388ad9152a000c01f800f00222d345a98581018613841e1800b05a600243208e6503d22d7c15c832f1cce005c01b8019134e246c4af810108ee04b40bc817f02a64b4200cc38919b24b1a00bc00f003e000401286a910e22b640018a95007e004427083c3001239940f482b9065e2d7c320800b05a6009c02c80431359002600f8001004a1aa44388a95007e00442708b4d018621e461f858115b2003c542887718da0024000801f004a1aa443c8c3f007e00440138871001e22945a680c3152a2b6473d8a8510ee31b402b89fc8017000400f80250d5221c454a803f002213841e18b4d018621e461f858115b239ec0078a8510ee31b401380030da2002c3008e6503d20ae41a180090d5221e461f88a510e22a542708b4d01862d4c43787fb145221dc63689990056005c0228ead0bb9002e3548871152a13845a680c310f230fc2c0886f0ff628a443b8c6d0016002600487ca801727f400589988023000400a801f004a1aa44388ad9001e2a1443d870f10ee31b40138003007e1ae44e78011005e18043208019149e0ae405c81e91cca339c01489a51bf22c1401a80af086210bc86992a11b860e9c0a681b7013a00c4098403594220f3432c8ddc8053000c7328641003e0e2402a803519b200a48074035816a08ba00cc003003e0004012803f002a0cbc1988e67134a0e24576818519b202dc0bc8018805f00544e78e8f13a100460138015139e000400f80250d5221c456c800f150a21ec3878879187e1d4443787fb145221dc6368003007e26440e3936713a219040088a4f057206cc0f48ce7006a074c73285b1007a258c017810d009e0da45b189a4805f0104017404f9322272408688f706ce1b9c32c907b114203fc4db8423085e165201ac00f1ee9004600f8001004a00541988011134900be2b6857f1aa239240ea40118006005400f803f0002009401386a910e221e461f800f15b22a144378a29139e071c9b389d10c820cbc1a180eb0ada010c4e4400f8002007c01286a910f61c3c43c8c3f10de1fec43b883910e22a540138003007e1b4434f829d053e003c5a68b530b020acc27083c3002200bc452804f04f6231c1d08367050a17644fe896b00b2399408088bf265100c608088b6805f16044cc88a51fd2013a008c01f0002009401f80270d5221c443b8c6d107221bc3fd8879187e003c5a682b30b022a54558829f053a21ec38786d1017e15bc027866103e1003e00f8001004a0a7c14e869f000600fc00a89cf132226941c4802f13a219045b18011139222dc00780e3045d00be00f8001004a0a7400a8991053e26941c4803f146208046f782f501c6003c01789c8802338e41b08a7d002219645b08ec4804f009c024801f00960b4c01f8001004a1aa44388a9500622ac473d887b0e1e21e461f886f0ff621dc55e8c6d0f5e17343688b4d0b0200d406189df114a014402bc7cb1baa16dc37e86f502ee033a028c29f1a2e0ad402788c7045501260018001003e005432086790092057c6f0921c808b1d0438c80f502b9009e00f803f000200943548871152a00c45588e7b10f230fc43b8c6d00061b445a68581018613841e18049008a266c45280511baa1f2c2db86f90dea1c640bb86611a66) (ReplayFast.packedGroup 5 0x3419880ad02460082008c331038639ec064813d0039003e00f8001004a00240058005000e094c1988003002a021454a8ad909c20f0c73281e91691001e024807d0006190400f8015007e0e24688801b06ae001c2e1882d243a022c8078c610065001e00f80030c82006c1c48d11009200a4000803f002a01fc963806b15563b1445b4005803e00fc00a8009010a02b40008025000a02540078253053e0cc40068007047600443e08825114a387c09187190186004c37c81ed22ae0ae2009c03f012a00142da844714b6186a008c23b06620a7c0568a950f5621043ae8e3d062a07b41b5802d11c500362c081610f52208a003c01f00020094004800f04a60cc414f8095000a00fc00a8085001602b400887c1104a22940158e1f0246004c063871b01d616dc1218081018a15ac006802f009620fc00381150115004e4528331053e02b470f812301860afc38d871d009a008c0624011853e00fc0568a950f5e210473d8e3d004e0dac15f8d3d0a7a01f4025800c801f007c01f8009012a001400a808500160b4c00080250da20c1c009800f0f8220942c088a50056005c1d08077050a08dc00c8e1f018600c42db8307007e025400280ad006216bc2da807d0dfe012c3ad8147002100c652d861680331a7c30b8843109232749e08268802f005c00a801f007e00040128009010a002c183800f10aa20942c088a5002600ac01a8095000a02b42db80310f1e07448464017802a007c01f8001004a0024042800b060e003c42a88250b022294009802b006a005c0618e1e802f025400b85b5003100d634f82a305420062015c03f012a00140e18e7b01923a943fc8803001a20fc396804b0a7634f403e4019812a0014056801880470f1c011400f810a004c01f800f006a00ac0c78eb70b0100ae1508307012a00fc05680bf0ade00aa01acad91b8500ae01f8a9509c638f44208307012a0014056869f056a02fc3ae856b046e44840268659088e1852007c03f152a138c2708e7b10821ebc1c48307012a0014056800f005615cc2c0812f10523d34054402b8b6e00fc0178235047e0cb415f8a3a802700fc04a8005015a0cbc1a2834315da3bdc09d8235002620942c0802b060e00fc04a8005015a00c42d785b50b6e01f4025801080631d94422802f8c2e076c30d402b85460a84159821109c635ac2a14013860e00fc3d78841001e15042db856b26b2185a005c009003e000401280930016004c129833106d200dc01540138016000c00f8001004a00fc00a8009010a024c14e8013015a0c1c0178e1f018e030c01b879f0f82201c41288550b022294018805305020e841b8811d0e0a)) (q (ReplayFast.packedGroup 3 0x5400480850006007c00080250d72002c00286410092001c00787710f82201c4128855001a004c132803f04a60cc414f807d1c3e048c1d083a7153a2d24061836701021e4499e80108027002435c8015003e0004001800b000a19040248007001e1f04403882510aa003401f80850ee20094129807d06620a7c70f812307420e9c06380c306ce0204008823903da455c5a44011815a0044043810105ea08040f7822a802345fc61c400d807e0094042825300220cc414f8601015a003434b84bf08de11a48438c390b4613840db81c5010e15ac3fc808102021ea43c685430276054c314808d0dcd003604282530022) (ReplayFast.packedGroup 0 0x76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209013 : (runProg 6 (evenMask 217) (s2209013,get4 s2209013 0) p2209013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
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
  intro h20 h28 h32 h44 h46 h48 h50 h52 h56 h58 h59 h61 h84 h105 h122 h123 h125 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u24 := (R u56 (R u32 (R u20 Z1181 20) 32) 56)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,Z4156,Z898,Z898⟩,Z1780,Z2700⟩,⟨⟨(R u71 Z309 71),Z3873,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1127 7),(R u70 Z1950 70),Z2847⟩,⟨⟨Z510,Z3958,Z510,Z510⟩,(R (R Z1423 u84 84) u96 96),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3325⟩,⟨⟨(R u70 Z676 70),(R Z4056 u50 50),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1553,Z2394,Z3522⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3757,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z947 u84 84),Z1827,Z2730⟩,⟨⟨(R u1 Z373 1),Z3897,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1225 57),(R u71 Z1993 71),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z556,Z3978,Z556,Z556⟩,Z1462,Z2253,Z3376⟩,⟨⟨(R u71 Z714 71),Z4076,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R u32 (R (R Z1609 u24 24) u28 28) 32) u64 64),(R u48 Z2444 48),Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3803,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1019,Z1852,Z2784⟩,⟨⟨Z428,Z3917,Z428,Z428⟩,(R (R Z1295 u28 28) u58 58),(R u56 (R u48 Z2028 48) 56),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z593,Z3998,Z593,Z593⟩,Z1491,(R (R (R Z2299 u41 41) u46 46) u61 61),Z3424⟩,⟨⟨(R u48 Z752 48),Z4108,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u105 (R u65 Z1684 65) 105),Z2586,Z3615⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3833,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1063 6),(R Z1903 u69 69),(R u56 Z2810 56)⟩,⟨⟨Z472,Z3937,Z472,Z472⟩,(R (R Z1346 u28 28) u59 59),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R u128 Z3246 128)⟩,⟨⟨(R Z631 u69 69),Z4020,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1530 u96 96),(R Z2376 u112 112),Z3458⟩,⟨⟨(R u65 Z821 65),Z4129,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1744,Z2627,Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3719,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u20 Z905 20),Z4161,(R u20 Z905 20),(R u20 Z905 20)⟩,Z1794,Z2706⟩,⟨⟨(R u71 Z313 71),Z3877,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1142 71),(R u7 Z1962 7),(R Z2854 u120 120)⟩,⟨⟨Z521,Z3962,Z521,Z521⟩,Z1429,(R (R Z2195 u44 44) u59 59),Z3333⟩,⟨⟨Z686,Z4061,Z686,Z686⟩,Z1573,Z2408,Z3534⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3761,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R (R u20 Z972 20) u24 24) u28 28),Z1835,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z385 1),Z3901,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1232 57),(R u71 Z2000 71),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z567,Z3984,Z567,Z567⟩,(R Z1478 u125 125),Z2263,Z3384⟩,⟨⟨(R u71 Z723 71),Z4081,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1640,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3589⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3809,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1034,(R Z1874 u5 5),Z2788⟩,⟨⟨Z440,Z3921,Z440,Z440⟩,Z1312,(R (R Z2063 u112 112) u120 120),(R u128 Z3199 128)⟩,⟨⟨(R Z602 u5 5),Z4004,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1496 32),(R u105 Z2307 105),Z3432⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4113,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1704,(R (R Z2592 u113 113) u122 122),Z3619⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3840,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1079 u24 24),(R u6 Z1915 6),(R u56 Z2814 56)⟩,⟨⟨Z481,Z3942,Z481,Z481⟩,Z1356,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u128 Z3291 128)⟩,⟨⟨(R u6 Z641 6),(R Z4025 u50 50),(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1535 32),(R Z2381 u112 112),Z3489⟩,⟨⟨Z845,Z4134,Z845,Z845⟩,Z1751,(R (R Z2642 u113 113) u123 123),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,Z913,Z1799,Z2713⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3881,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1153 71),(R u7 Z1971 7),(R u56 Z2862 56)⟩,⟨⟨Z527,Z3968,Z527,Z527⟩,Z1440,(R u105 Z2200 105),Z3341⟩,⟨⟨(R u7 Z695 7),Z4066,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1579,Z2424,Z3563⟩⟩,⟨⟨⟨Z88,Z3773,Z88,Z88⟩,(R (R (R (R u20 Z976 20) u24 24) u28 28) u52 52),Z1841,Z2753⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3907,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1274,Z2005,(R u128 Z3096 128)⟩,⟨⟨Z575,Z3988,Z575,Z575⟩,(R u32 Z1482 32),(R Z2270 u112 112),Z3390⟩,⟨⟨(R u71 Z730 71),Z4087,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u1 Z1653 1),(R u57 Z2502 57),Z3599⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3825,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1041,Z1883,(R Z2801 u120 120)⟩,⟨⟨Z453,Z3927,Z453,Z453⟩,(R (R Z1320 u89 89) u122 122),(R u121 (R u105 Z2100 105) 121),Z3211⟩,⟨⟨Z612,Z4010,Z612,Z612⟩,Z1513,(R u105 Z2315 105),Z3437⟩,⟨⟨(R u1 Z798 1),Z4118,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1727,Z2607,Z3635⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3859,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1095 70),(R Z1926 u46 46),Z2819⟩,⟨⟨Z493,Z3948,Z493,Z493⟩,(R (R Z1372 u89 89) u123 123),(R u105 Z2148 105),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R Z656 u46 46),Z4030,(R Z656 u46 46),(R Z656 u46 46)⟩,(R u32 Z1539 32),(R u48 Z2385 48),Z3509⟩,⟨⟨(R Z870 u50 50),Z4139,(R Z870 u50 50),(R Z870 u50 50)⟩,Z1763,Z2675,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3741,(R u65 Z32 65),(R u65 Z32 65)⟩,Z937,(R Z1821 u44 44),(R Z2724 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3885,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R (R Z1214 u84 84) u96 96) u120 120),(R u7 Z1977 7),(R (R u56 (R Z2883 u24 24) 56) u64 64)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3974,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1453 u61 61),Z2214,Z3359⟩,⟨⟨(R u7 Z703 7),Z4071,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1584 u96 96),(R Z2430 u112 112),Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1009,Z1848,Z2762⟩,⟨⟨Z421,Z3911,Z421,Z421⟩,(R (R Z1291 u28 28) u58 58),(R u56 (R u48 Z2019 48) 56),Z3158⟩,⟨⟨Z579,Z3994,Z579,Z579⟩,Z1486,Z2276,Z3415⟩,⟨⟨(R u32 Z745 32),Z4103,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u65 Z1673 65),(R Z2511 u50 50),Z3610⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3829,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1051 u69 69),Z1892,Z2806⟩,⟨⟨Z463,Z3933,Z463,Z463⟩,Z1336,(R u121 (R u105 Z2107 105) 121),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z622,Z4014,Z622,Z622⟩,Z1525,Z2363,Z3445⟩,⟨⟨(R u1 Z808 1),Z4123,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1736,(R (R Z2616 u52 52) u59 59),Z3644⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3863,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1105,(R u70 Z1941 70),Z2843⟩,⟨⟨Z501,Z3952,Z501,Z501⟩,Z1405,Z2161,Z3319⟩,⟨⟨(R u70 Z668 70),Z4051,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1544 32),(R u48 Z2389 48),Z3515⟩,⟨⟨Z889,(R Z4151 u50 50),Z889,Z889⟩,Z1774,(R (R Z2695 u84 84) u120 120),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3715,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z900 20),Z4157,(R u20 Z900 20),(R u20 Z900 20)⟩,Z1784,Z2701⟩,⟨⟨(R u71 Z310 71),Z3874,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1129 7),(R u70 Z1951 70),Z2849⟩,⟨⟨Z512,Z3959,Z512,Z512⟩,(R (R Z1426 u84 84) u96 96),(R (R Z2192 u41 41) u44 44),Z3327⟩,⟨⟨(R u70 Z677 70),Z4057,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1560,Z2395,Z3524⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3758,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z948 u84 84),Z1828,Z2736⟩,⟨⟨(R u1 Z376 1),Z3898,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1226 57),(R u71 Z1994 71),Z3052⟩,⟨⟨Z557,Z3979,Z557,Z557⟩,Z1468,Z2257,Z3378⟩,⟨⟨(R u71 Z717 71),Z4078,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3577⟩⟩,⟨⟨⟨Z141,Z3805,Z141,Z141⟩,Z1022,Z1860,Z2785⟩,⟨⟨Z431,Z3918,Z431,Z431⟩,Z1306,Z2038,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z596,(R Z4001 u50 50),Z596,Z596⟩,(R u32 Z1492 32),(R (R (R Z2301 u41 41) u46 46) u61 61),Z3425⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4110,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1693,(R (R Z2588 u113 113) u122 122),Z3616⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3835,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1074 6),(R Z1904 u69 69),(R u56 Z2811 56)⟩,⟨⟨Z474,Z3938,Z474,Z474⟩,(R (R Z1347 u28 28) u59 59),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),(R u128 Z3247 128)⟩,⟨⟨(R Z632 u69 69),Z4021,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1531 u96 96),(R Z2377 u112 112),Z3463⟩,⟨⟨(R u65 Z824 65),Z4130,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1746,Z2630,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z907 20),Z4165,(R u20 Z907 20),(R u20 Z907 20)⟩,Z1795,Z2707⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3878,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1148 71),(R u7 Z1965 7),(R Z2855 u120 120)⟩,⟨⟨Z522,(R Z3965 u50 50),Z522,Z522⟩,Z1431,(R (R Z2196 u41 41) u59 59),Z3335⟩,⟨⟨(R u7 Z688 7),Z4062,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1575,Z2419,Z3539⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3762,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R (R (R u20 Z973 20) u24 24) u28 28) u52 52),Z1836,(R Z2750 u125 125)⟩,⟨⟨(R Z391 u41 41),Z3902,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u57 Z1234 57),(R u71 Z2002 71),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z568,Z3985,Z568,Z568⟩,(R (R Z1479 u89 89) u125 125),Z2264,Z3385⟩,⟨⟨(R u71 Z726 71),(R Z4083 u50 50),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u1 Z1644 1),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3591⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3816,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1035,(R Z1875 u5 5),Z2796⟩,⟨⟨Z442,Z3922,Z442,Z442⟩,(R (R Z1317 u89 89) u122 122),(R u121 (R u105 Z2093 105) 121),(R u128 Z3200 128)⟩,⟨⟨(R Z604 u5 5),Z4005,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 Z1497 32),(R u105 Z2309 105),Z3433⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4114,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1716 u50 50),(R Z2593 u122 122),Z3620⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3841,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1089 70),(R u6 Z1918 6),(R u56 Z2815 56)⟩,⟨⟨Z484,Z3943,Z484,Z484⟩,Z1365,(R u105 Z2144 105),(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩,⟨⟨(R u6 Z644 6),Z4026,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1536 32),Z2382,Z3498⟩,⟨⟨(R u20 Z847 20),Z4135,(R u20 Z847 20),(R u20 Z847 20)⟩,Z1752,(R (R Z2644 u113 113) u123 123),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,Z916,Z1800,Z2719⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3882,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1155 71),(R u7 Z1973 7),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z528,Z3969,Z528,Z528⟩,Z1445,Z2201,Z3351⟩,⟨⟨(R u7 Z697 7),Z4067,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1581 u96 96),Z2425,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R (R u20 Z977 20) u24 24) u28 28) u52 52),Z1844,(R u56 Z2755 56)⟩,⟨⟨(R u65 Z405 65),Z3908,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1275,Z2011,(R u128 Z3097 128)⟩,⟨⟨Z576,Z3991,Z576,Z576⟩,(R u32 Z1483 32),(R Z2271 u112 112),Z3410⟩,⟨⟨(R u71 Z732 71),Z4088,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u1 Z1656 1),(R u57 Z2503 57),Z3602⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3826,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1043,Z1884,(R Z2802 u120 120)⟩,⟨⟨Z457,Z3928,Z457,Z457⟩,Z1322,(R u121 (R u105 Z2102 105) 121),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z616,Z4011,Z616,Z616⟩,Z1514,(R u105 Z2320 105),Z3439⟩,⟨⟨(R u1 Z802 1),Z4120,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1730,Z2610,Z3637⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3860,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1100 70),(R u70 Z1935 70),Z2823⟩,⟨⟨Z495,Z3949,Z495,Z495⟩,(R Z1373 u123 123),(R u105 Z2150 105),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R u70 Z661 70),Z4031,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1540 32),(R u48 Z2386 48),Z3510⟩,⟨⟨Z876,(R Z4147 u50 50),Z876,Z876⟩,Z1768,Z2676,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3752,(R u65 Z33 65),(R u65 Z33 65)⟩,Z939,(R (R Z1823 u44 44) u52 52),(R Z2725 u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3886,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R (R Z1215 u84 84) u96 96) u120 120),(R u7 Z1978 7),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3975,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1454 u61 61),(R Z2221 u123 123),Z3372⟩,⟨⟨(R u7 Z704 7),Z4072,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1585 u96 96),(R Z2431 u112 112),Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3791,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1013,Z1849,(R u56 Z2767 56)⟩,⟨⟨Z424,Z3912,Z424,Z424⟩,(R (R Z1292 u28 28) u58 58),(R u48 Z2022 48),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z580,Z3995,Z580,Z580⟩,Z1487,Z2291,Z3417⟩,⟨⟨(R u48 Z746 48),Z4104,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u105 (R u65 Z1675 65) 105),Z2579,Z3611⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3830,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1053 u69 69),Z1895,(R u56 Z2807 56)⟩,⟨⟨Z466,Z3934,Z466,Z466⟩,Z1339,(R u121 (R u105 Z2109 105) 121),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z625,Z4016,Z625,Z625⟩,Z1526,Z2365,Z3446⟩,⟨⟨(R u1 Z809 1),(R Z4125 u50 50),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1741,(R (R Z2618 u52 52) u59 59),Z3645⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3864,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1110,(R u70 Z1944 70),Z2844⟩,⟨⟨Z503,Z3955,Z503,Z503⟩,Z1411,(R Z2169 u122 122),Z3320⟩,⟨⟨(R u70 Z670 70),Z4052,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1545,(R u48 Z2390 48),Z3517⟩,⟨⟨(R Z892 u84 84),(R Z4152 u50 50),(R Z892 u84 84),(R Z892 u84 84)⟩,Z1775,(R (R Z2696 u84 84) u120 120),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z902 20),Z4159,(R u20 Z902 20),(R u20 Z902 20)⟩,Z1786,Z2703⟩,⟨⟨(R u71 Z311 71),Z3875,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1130 7),Z1952,Z2850⟩,⟨⟨Z516,Z3960,Z516,Z516⟩,(R (R Z1427 u84 84) u96 96),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3328⟩,⟨⟨(R u70 Z679 70),Z4058,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1571,Z2399,Z3528⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3759,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z949 u84 84),Z1829,Z2742⟩,⟨⟨(R u1 Z379 1),Z3899,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1229 57),(R u71 Z1997 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z561,Z3980,Z561,Z561⟩,(R (R Z1476 u89 89) u125 125),Z2258,Z3380⟩,⟨⟨(R u71 Z720 71),Z4079,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R u32 (R (R Z1612 u24 24) u28 28) 32) u64 64),(R u48 (R (R Z2457 u44 44) u46 46) 48),Z3578⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3806,(R u20 Z161 20),(R u20 Z161 20)⟩,(R Z1025 u5 5),Z1866,Z2786⟩,⟨⟨Z434,Z3919,Z434,Z434⟩,Z1307,(R (R Z2061 u112 112) u120 120),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z599,(R Z4002 u50 50),Z599,Z599⟩,(R u32 Z1493 32),(R (R Z2302 u41 41) u61 61),Z3427⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4111,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1695,(R (R Z2589 u113 113) u122 122),Z3617⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3837,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1076 6),Z1905,(R u56 Z2812 56)⟩,⟨⟨Z477,Z3940,Z477,Z477⟩,Z1353,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3257⟩,⟨⟨Z633,Z4022,Z633,Z633⟩,(R Z1533 u96 96),(R Z2378 u112 112),Z3481⟩,⟨⟨(R u65 Z830 65),Z4131,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1748,Z2639,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,Z4166,Z909,Z909⟩,Z1796,Z2710⟩,⟨⟨Z315,Z3879,Z315,Z315⟩,(R u71 Z1150 71),(R u7 Z1967 7),(R Z2856 u120 120)⟩,⟨⟨Z524,(R Z3966 u50 50),Z524,Z524⟩,Z1433,(R u105 Z2197 105),Z3337⟩,⟨⟨(R u7 Z691 7),Z4063,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1576,Z2420,Z3540⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3763,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R (R u20 Z974 20) u24 24) u52 52),Z1837,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3903,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1235 57),(R u71 Z2003 71),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z569,Z3986,Z569,Z569⟩,(R (R Z1480 u89 89) u125 125),Z2265,Z3386⟩,⟨⟨(R u71 Z727 71),Z4084,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u1 Z1647 1),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3593⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3817,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1037,Z1880,Z2797⟩,⟨⟨Z443,(R Z3925 u50 50),Z443,Z443⟩,(R (R Z1318 u89 89) u122 122),(R u121 (R u105 Z2096 105) 121),Z3204⟩,⟨⟨Z609,Z4006,Z609,Z609⟩,Z1506,Z2311,Z3434⟩,⟨⟨Z792,(R Z4116 u50 50),Z792,Z792⟩,Z1722,Z2594,Z3632⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3854,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1091 70),(R u6 Z1921 6),Z2817⟩,⟨⟨Z486,Z3944,Z486,Z486⟩,(R (R Z1370 u89 89) u123 123),(R u105 Z2145 105),(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩,⟨⟨(R u6 Z647 6),Z4027,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1537 32),(R u48 Z2383 48),Z3501⟩,⟨⟨Z850,Z4137,Z850,Z850⟩,Z1754,(R Z2645 u123 123),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,Z924,Z1803,(R Z2721 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3883,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1156 71),(R u7 Z1974 7),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64)⟩,⟨⟨Z529,Z3970,Z529,Z529⟩,(R Z1450 u61 61),(R u105 Z2207 105),Z3352⟩,⟨⟨(R u7 Z700 7),Z4068,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1582 u96 96),Z2427,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1004,Z1846,(R u56 Z2756 56)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3909,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1277,(R u48 Z2013 48),Z3098⟩,⟨⟨Z577,Z3992,Z577,Z577⟩,(R u32 Z1484 32),(R Z2272 u112 112),Z3412⟩,⟨⟨Z735,Z4089,Z735,Z735⟩,(R u1 Z1659 1),(R u57 Z2505 57),Z3603⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3827,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1045,Z1886,(R Z2803 u120 120)⟩,⟨⟨Z459,Z3929,Z459,Z459⟩,Z1333,(R u121 (R u105 Z2104 105) 121),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z618,Z4012,Z618,Z618⟩,Z1516,(R Z2326 u125 125),Z3441⟩,⟨⟨(R u1 Z804 1),Z4121,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1731,Z2613,Z3641⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3861,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1102 70),(R u70 Z1938 70),Z2824⟩,⟨⟨Z496,Z3950,Z496,Z496⟩,(R (R Z1374 u89 89) u123 123),(R u105 Z2152 105),Z3317⟩,⟨⟨(R u70 Z664 70),Z4048,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1541 32),(R u48 Z2387 48),Z3512⟩,⟨⟨Z878,(R Z4148 u50 50),Z878,Z878⟩,Z1769,Z2681,Z3671⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3753,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z942,(R (R Z1824 u44 44) u52 52),(R Z2726 u61 61)⟩,⟨⟨Z368,Z3895,Z368,Z368⟩,(R u57 Z1220 57),(R u71 Z1988 71),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3976,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1456,Z2251,Z3373⟩,⟨⟨(R u7 Z706 7),Z4074,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1590 32),(R Z2432 u112 112),Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3792,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1015,Z1850,(R u56 Z2768 56)⟩,⟨⟨Z425,Z3915,Z425,Z425⟩,(R (R Z1293 u28 28) u58 58),(R u56 Z2023 56),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z590,Z3996,Z590,Z590⟩,Z1488,(R (R (R Z2297 u41 41) u46 46) u61 61),Z3420⟩,⟨⟨(R u48 (R u32 Z749 32) 48),(R Z4106 u50 50),(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u65 Z1679 65),Z2580,Z3613⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3831,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1054 u69 69),(R Z1900 u69 69),(R u56 Z2808 56)⟩,⟨⟨Z469,Z3935,Z469,Z469⟩,(R (R Z1344 u28 28) u59 59),(R u105 Z2112 105),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z627 u69 69),Z4017,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1528 u96 96),Z2372,Z3452⟩,⟨⟨(R u1 Z811 1),Z4126,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1742,(R (R Z2619 u52 52) u59 59),Z3651⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3866,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1122 7),(R u70 Z1947 70),Z2845⟩,⟨⟨Z506,Z3956,Z506,Z506⟩,Z1417,Z2170,Z3321⟩,⟨⟨(R u70 Z673 70),Z4053,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1546,(R u48 Z2392 48),Z3519⟩,⟨⟨(R Z894 u84 84),Z4153,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1777,(R (R Z2698 u84 84) u120 120),Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3718,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z903 20),Z4160,(R u20 Z903 20),(R u20 Z903 20)⟩,Z1789,Z2704⟩,⟨⟨(R u71 Z312 71),Z3876,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1132 u24 24),Z1958,(R Z2853 u120 120)⟩,⟨⟨Z519,Z3961,Z519,Z519⟩,Z1428,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3331⟩,⟨⟨Z682,Z4060,Z682,Z682⟩,Z1572,Z2401,Z3530⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3760,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u20 Z954 20),Z1833,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z382 1),Z3900,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1231 57),(R u71 Z1999 71),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z563,Z3983,Z563,Z563⟩,(R (R Z1477 u89 89) u125 125),Z2259,Z3382⟩,⟨⟨(R u71 Z721 71),Z4080,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R u32 (R (R Z1613 u24 24) u28 28) 32) u64 64),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3579⟩⟩,⟨⟨⟨Z163,Z3808,Z163,Z163⟩,(R Z1027 u5 5),Z1869,Z2787⟩,⟨⟨Z437,Z3920,Z437,Z437⟩,Z1309,(R (R Z2062 u112 112) u120 120),(R u128 Z3198 128)⟩,⟨⟨(R Z601 u5 5),Z4003,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1494 32),Z2304,Z3430⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4112,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1698,(R (R Z2591 u113 113) u122 122),Z3618⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3839,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1077 6),(R u6 Z1912 6),(R u56 Z2813 56)⟩,⟨⟨Z478,Z3941,Z478,Z478⟩,Z1354,(R (R (R Z2142 u41 41) u46 46) u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u6 Z638 6),Z4023,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1534,(R Z2379 u112 112),Z3483⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4133 u50 50),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1749,(R (R Z2641 u113 113) u123 123),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,Z4167,Z911,Z911⟩,Z1798,Z2712⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3880,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1152 71),(R u7 Z1968 7),(R Z2857 u120 120)⟩,⟨⟨Z526,Z3967,Z526,Z526⟩,Z1436,(R u105 Z2198 105),Z3339⟩,⟨⟨(R u7 Z694 7),Z4065,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1578,Z2422,Z3543⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3764,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R (R u20 Z975 20) u28 28) u52 52),Z1839,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3904,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,(R u71 Z2004 71),(R u128 Z3095 128)⟩,⟨⟨Z574,Z3987,Z574,Z574⟩,Z1481,Z2269,Z3388⟩,⟨⟨(R u71 Z729 71),Z4085,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u1 Z1650 1),(R u57 Z2499 57),Z3596⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3823,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1039,Z1881,(R Z2800 u120 120)⟩,⟨⟨Z450,(R Z3926 u50 50),Z450,Z450⟩,(R (R Z1319 u89 89) u122 122),(R u121 (R u105 Z2098 105) 121),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z610,Z4009,Z610,Z610⟩,Z1512,(R u105 Z2313 105),Z3436⟩,⟨⟨(R u1 Z795 1),Z4117,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1725,Z2606,Z3633⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3858,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1093 70),(R u6 Z1924 6),Z2818⟩,⟨⟨Z490,Z3947,Z490,Z490⟩,(R (R Z1371 u89 89) u123 123),(R u105 Z2147 105),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R u6 Z650 6),Z4029,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1538 32),(R u48 Z2384 48),Z3508⟩,⟨⟨(R u20 Z856 20),Z4138,(R u20 Z856 20),(R u20 Z856 20)⟩,Z1760,(R (R Z2646 u113 113) u123 123),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,Z935,(R (R Z1820 u44 44) u52 52),(R Z2722 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3884,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1158,(R u7 Z1976 7),(R u56 (R (R Z2882 u24 24) u52 52) 56)⟩,⟨⟨Z538,Z3973,Z538,Z538⟩,(R Z1451 u61 61),(R u105 Z2209 105),Z3353⟩,⟨⟨(R u7 Z701 7),(R Z4070 u50 50),(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1583 u96 96),(R Z2429 u112 112),Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1008,Z1847,(R u56 Z2757 56)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3910,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1286,(R u48 Z2016 48),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z578,Z3993,Z578,Z578⟩,(R u32 Z1485 32),(R Z2274 u112 112),Z3413⟩,⟨⟨Z739,Z4102,Z739,Z739⟩,(R u65 Z1670 65),(R u57 Z2506 57),Z3606⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3828,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1048,Z1890,(R Z2805 u120 120)⟩,⟨⟨Z460,Z3930,Z460,Z460⟩,Z1334,(R u121 (R u105 Z2106 105) 121),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z619,Z4013,Z619,Z619⟩,Z1517,Z2361,Z3443⟩,⟨⟨(R u1 Z806 1),Z4122,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1733,(R (R Z2615 u52 52) u59 59),Z3642⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3862,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1103 70),(R u70 Z1940 70),Z2832⟩,⟨⟨Z500,Z3951,Z500,Z500⟩,Z1404,Z2154,Z3318⟩,⟨⟨(R u70 Z667 70),Z4049,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1543 32),(R u48 Z2388 48),Z3514⟩,⟨⟨Z880,(R Z4150 u50 50),Z880,Z880⟩,Z1772,Z2687,Z3674⟩⟩⟩,⟨⟨⟨⟨Z35,Z3756,Z35,Z35⟩,(R Z945 u84 84),(R (R Z1825 u44 44) u52 52),Z2729⟩,⟨⟨(R u1 Z370 1),Z3896,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1223 57),(R u71 Z1991 71),(R u57 Z2927 57)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3977,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1457,Z2252,Z3375⟩,⟨⟨Z709,Z4075,Z709,Z709⟩,(R u32 (R (R Z1608 u24 24) u28 28) 32),(R Z2433 u112 112),Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3801,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1017,Z1851,(R Z2778 u50 50)⟩,⟨⟨Z427,Z3916,Z427,Z427⟩,(R Z1294 u58 58),(R u56 (R u48 Z2025 48) 56),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z592,Z3997,Z592,Z592⟩,Z1490,(R (R Z2298 u41 41) u46 46),Z3422⟩,⟨⟨(R u32 Z751 32),Z4107,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u105 (R u65 Z1681 65) 105),Z2583,Z3614⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3832,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1057,(R Z1901 u69 69),(R u56 Z2809 56)⟩,⟨⟨Z471,Z3936,Z471,Z471⟩,(R (R Z1345 u28 28) u59 59),Z2117,(R u128 Z3245 128)⟩,⟨⟨(R Z628 u69 69),Z4018,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1529 u96 96),Z2374,Z3454⟩,⟨⟨Z814,Z4127,Z814,Z814⟩,Z1743,(R Z2620 u59 59),Z3652⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3868,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1124 7),(R u70 Z1949 70),Z2846⟩,⟨⟨Z507,Z3957,Z507,Z507⟩,(R (R Z1422 u84 84) u96 96),Z2188,Z3323⟩,⟨⟨(R u70 Z674 70),Z4054,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1547,Z2393,Z3521⟩,⟨⟨(R Z897 u84 84),Z4155,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1778,(R (R Z2699 u84 84) u120 120),Z3712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
