import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2466228 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3195157) (lf 548869) (lf 548869)) (node (lf 8412526040113757855876) (lf 116558433779736) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 55530236715075) (lf 2105505)) (node (node (lf 1302663) (lf 3457347) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 128658162139236) (lf 11611234469) (lf 11611234469)) (lf 12175328519692063703115) (lf 1117020815994978472)) (node (node (lf 2080563219) (lf 3285391) (lf 2080563219) (lf 2080563219)) (lf 33538661720085) (lf 16174948553) (lf 1957999)) (node (node (lf 2214846487) (lf 16643981317) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 50033349713947) (lf 16712130745))) (node (node (node (lf 73733) (lf 3178785) (lf 73733) (lf 73733)) (node (lf 26940786663433) (lf 131952670539816) (lf 26940786663433) (lf 26940786663433)) (lf 125908377182403) (lf 15772442787)) (node (node (lf 1204243) (lf 3195211) (lf 1204243) (lf 1204243)) (lf 11879702699) (lf 6241755211) (lf 130307900137643)) (node (node (lf 10330428900450345598984) (lf 3449251) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3422871575) (lf 1531274456545771588) (lf 132507192090799)) (node (node (lf 2214846489) (lf 13422362631) (lf 2214846489) (lf 2214846489)) (lf 68723570860061) (lf 68725718605909) (lf 140754468831452))) (node (node (node (lf 1630343) (lf 3260715) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 119859250413626) (lf 1400875) (lf 1400875)) (lf 5302181955) (lf 125909316706469)) (node (node (lf 801725406134829203) (lf 3473751) (lf 801725406134829203) (lf 801725406134829203)) (lf 7583703085) (lf 15906480325) (lf 59930565189677)) (node (node (lf 120407060603027) (lf 3441023) (lf 120407060603027) (lf 120407060603027)) (lf 8120639513) (lf 1540278906820018198) (lf 132507192074417)) (node (node (lf 12013838499) (lf 16912449543) (lf 12013838499) (lf 12013838499)) (lf 851282596235411612) (lf 139103053766813) (lf 141304157634800))) (node (node (node (lf 1679505) (lf 3473719) (lf 1679505) (lf 1679505)) (node (lf 837765199746654370) (lf 125358553464916) (lf 837765199746654370) (lf 837765199746654370)) (lf 1477224663142154248) (lf 196819158614054)) (node (node (lf 99516339626131) (lf 3506533) (lf 99516339626131) (lf 99516339626131)) (lf 483379) (lf 13893198023) (lf 139104127639781)) (node (node (lf 6241394717) (lf 12482723845) (lf 6241394717) (lf 6241394717)) (lf 136351858458792) (lf 1745097) (lf 203416228479026)) (node (node (lf 88253503491431971867082756) (lf 14630469649) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5033730115) (lf 12913148743045081579550) (lf 3178761)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211543) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3154452519) (lf 128653061865496) (lf 3154452519) (lf 3154452519)) (lf 46734412161093) (lf 7181475939)) (node (node (lf 1695903) (lf 3227973) (lf 1695903) (lf 1695903)) (node (lf 15906250925) (lf 131957099724906) (lf 15906250925) (lf 15906250925)) (lf 120410282221763) (lf 61030211084331)) (node (node (lf 118207768879251) (lf 3457393) (lf 118207768879251) (lf 118207768879251)) (lf 11363464594523139899412) (lf 5704933443) (lf 925807)) (node (node (lf 6375596055) (lf 139271) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 12765570287405265141786) (lf 16712016057))) (node (node (node (lf 1122437) (lf 3178789) (lf 1122437) (lf 1122437)) (node (lf 10920724719606218145800) (lf 109963242962996) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 125908377247941) (lf 59930162520101)) (node (node (lf 5570207763) (lf 3375437) (lf 5570207763) (lf 5570207763)) (lf 11745452199) (lf 7315529805) (lf 1071986469458690218)) (node (node (lf 6789122479188201341064) (lf 3187075) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 170428060712982) (lf 1531274456545656852) (lf 131407344681134)) (node (node (lf 1335331) (lf 14362001415) (lf 1335331) (lf 1335331)) (lf 8389107757) (lf 68725718556749) (lf 139104060407996))) (node (node (node (lf 79791760605864921497911300) (lf 3211569) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994520702001000833058) (lf 136351925076026) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 118210990497987) (lf 130307497435301)) (node (node (lf 46731190509587) (lf 3391835) (lf 46731190509587) (lf 46731190509587)) (lf 132503030849709) (lf 5436465227) (lf 62129722662989)) (node (node (lf 120409073901723) (lf 1105925) (lf 120409073901723) (lf 120409073901723)) (lf 31339638497305) (lf 16577650887) (lf 141303419314385)) (node (node (lf 15235080355) (lf 11274616849) (lf 15235080355) (lf 15235080355)) (lf 1135011022027194524) (lf 16980353229) (lf 3219847))) (node (node (node (lf 1417373) (lf 3391803) (lf 1417373) (lf 1417373)) (node (lf 1417261) (lf 138552693194836) (lf 1417261) (lf 1417261)) (lf 128107132035269) (lf 132506789388489)) (node (node (lf 117110136316053) (lf 3424615) (lf 117110136316053) (lf 117110136316053)) (lf 3959840787) (lf 16040845519) (lf 139104127639725)) (node (node (lf 10805813403) (lf 14227767301) (lf 10805813403) (lf 10805813403)) (lf 1414163272303001642) (lf 14295834777) (lf 16510632114)) (node (node (lf 125905424130211) (lf 15704342545) (lf 125905424130211) (lf 125905424130211)) (lf 6644359235) (lf 122610245099727) (lf 3195149)))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 1204359) (lf 1204359)) (node (lf 385063) (lf 98967321215016) (lf 385063) (lf 385063)) (lf 97926090784102505085681668) (lf 811075)) (node (node (lf 139273) (lf 3211591) (lf 139273) (lf 139273)) (node (lf 8707709976289488486564) (lf 138554572243056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206509461699) (lf 13355938164705535475786)) (node (node (lf 963857191810515078) (lf 3424627) (lf 963857191810515078) (lf 963857191810515078)) (lf 103916265447573) (lf 5839151123) (lf 7584210991)) (node (node (lf 10671579287) (lf 10200743943) (lf 10671579287) (lf 10671579287)) (lf 4094124085) (lf 122610245001371) (lf 208915598770268))) (node (node (node (lf 1105927) (lf 3326245) (lf 1105927) (lf 1105927)) (node (lf 101716705222821) (lf 125356405981236) (lf 101716705222821) (lf 101716705222821)) (lf 8412670172895966150788) (lf 1603340847750594596)) (node (node (lf 3422773267) (lf 3375445) (lf 3422773267) (lf 3422773267)) (lf 16040452263) (lf 100344827939109294114947140) (lf 1071985919098699946)) (node (node (lf 50031738740763) (lf 3416479) (lf 50031738740763) (lf 50031738740763)) (lf 3825639465) (lf 121510330671253) (lf 1657386792662171728)) (node (node (lf 6644080675) (lf 15301640199) (lf 6644080675) (lf 6644080675)) (lf 95509714816837451367415836) (lf 14832853205) (lf 3129438))) (node (node (node (lf 237573) (lf 3391797) (lf 237573) (lf 237573)) (node (lf 129204361732267) (lf 119860189937736) (lf 129204361732267) (lf 129204361732267)) (lf 963883583311200390) (lf 1062975421309026468)) (node (node (lf 46732801155093) (lf 3277151) (lf 46732801155093) (lf 46732801155093)) (lf 1080961229026328720) (lf 5302214727) (lf 68726792429645)) (node (node (lf 981886983952621714) (lf 1089553) (lf 981886983952621714) (lf 981886983952621714)) (lf 8120639529) (lf 16711868629) (lf 9445818464107210014896)) (node (node (lf 1351717) (lf 12482723857) (lf 1351717) (lf 1351717)) (lf 4094042145) (lf 9298154428528259072156) (lf 3318163))) (node (node (node (lf 253969) (lf 3350935) (lf 253969) (lf 253969)) (node (lf 7315234859) (lf 131955757547606) (lf 7315234859) (lf 7315234859)) (lf 8560226109437932765320) (lf 128108474212521)) (node (node (lf 7822230218758660702340) (lf 3359083) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12550824099) (lf 62127843434569) (lf 139104396091597)) (node (node (lf 10805813397) (lf 14630469637) (lf 10805813397) (lf 10805813397)) (lf 1414162721943142426) (lf 2039961) (lf 3080313)) (node (node (lf 99517413531813) (lf 16643981329) (lf 99517413531813) (lf 99517413531813)) (lf 13624713411) (lf 17248805085) (lf 3326221)))) (node (node (node (node (lf 1597587) (lf 3195163) (lf 1597587) (lf 1597587)) (node (lf 95668720124038) (lf 117659019165736) (lf 95668720124038) (lf 95668720124038)) (lf 117111478853827) (lf 15772459235)) (node (node (lf 1187977) (lf 3408201) (lf 1187977) (lf 1187977)) (lf 7449485359) (lf 1053955576194228418) (lf 13355938164155175485482)) (node (node (lf 18143619768329) (lf 3252619) (lf 18143619768329) (lf 18143619768329)) (lf 828761849185206420) (lf 51132995625029) (lf 7449960495)) (node (node (lf 14966579351) (lf 12080021511) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 120960977551514) (lf 141304224653533))) (node (node (node (lf 581639) (lf 3457321) (lf 581639) (lf 581639)) (node (lf 8560081976655523119240) (lf 138550545711156) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 4899528771) (lf 130307766132963)) (node (node (lf 12013707411) (lf 3490133) (lf 12013707411) (lf 12013707411)) (lf 3288719401) (lf 14027432133) (lf 62129722712141)) (node (node (lf 10404369013426366930962) (lf 3539325) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 466969) (lf 47834326425623) (lf 141303419363565)) (node (node (lf 3422904355) (lf 16107044871) (lf 3422904355) (lf 3422904355)) (lf 139100906021037) (lf 121510733455565) (lf 141304224751857))) (node (node (node (lf 630829) (lf 3522869) (lf 630829) (lf 630829)) (node (lf 102816082649251) (lf 136352864600136) (lf 102816082649251) (lf 102816082649251)) (lf 44535120437257) (lf 7449665575)) (node (node (lf 83418980840616371454885892) (lf 3375461) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 434227) (lf 7449862223) (lf 132507057873125)) (node (node (lf 4093878299) (lf 11274616837) (lf 4093878299) (lf 4093878299)) (lf 136901614280873) (lf 1761433) (lf 9445818463007429755056)) (node (node (lf 29140078370853) (lf 14227767313) (lf 29140078370853) (lf 29140078370853)) (lf 175925618933792) (lf 6376087631) (lf 3482023))) (node (node (node (lf 9961593105864873607174) (lf 3522881) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009381) (lf 128657491050586) (lf 4094009381) (lf 4094009381)) (lf 58829979639883) (lf 136904835670185)) (node (node (lf 47830433718291) (lf 3178861) (lf 47830433718291) (lf 47830433718291)) (lf 31339638579237) (lf 16174948559) (lf 8855504637150434525356)) (node (node (lf 14832607389) (lf 15704342533) (lf 14832607389) (lf 14832607389)) (lf 103916399648923) (lf 52233044189259) (lf 25233924152)) (node (node (lf 6641602578041397330052) (lf 92369177608216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15235375299) (lf 17248805073) (lf 3260687))))) (node (node (node (node (node (lf 286739) (lf 3227925) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 117657945423896) (lf 1368103) (lf 1368103)) (lf 46734412128323) (lf 1153043565163184288)) (node (node (lf 1433735) (lf 3490115) (lf 1433735) (lf 1433735)) (node (lf 12684992683) (lf 131956697071716) (lf 12684992683) (lf 12684992683)) (lf 113813212455107) (lf 1117024664621220008)) (node (node (lf 5838659603) (lf 3375473) (lf 5838659603) (lf 5838659603)) (lf 11363464596172608782372) (lf 8855378520966094717072) (lf 7584211051)) (node (node (lf 6375612447) (lf 16644087928) (lf 6375612447) (lf 6375612447)) (lf 102816351084699) (lf 12765570287955625001034) (lf 17249018089))) (node (node (node (lf 172037) (lf 3211553) (lf 172037) (lf 172037)) (node (lf 26940786647049) (lf 136350717116456) (lf 26940786647049) (lf 26940786647049)) (lf 117111747322053) (lf 1053967672365564066)) (node (node (lf 1543675923) (lf 3244363) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 7315497035) (lf 131407411765419)) (node (node (lf 10330428900450345582600) (lf 3473785) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 170428060811302) (lf 1531274456545771540) (lf 131957436268750)) (node (node (lf 2214830105) (lf 13422878792) (lf 2214830105) (lf 2214830105)) (lf 4094074925) (lf 51133398294557) (lf 140754468831420))) (node (node (node (lf 40134926082057) (lf 3309867) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831877675) (lf 125356808634426) (lf 58827831877675) (lf 58827831877675)) (lf 5839052867) (lf 130307766132933)) (node (node (lf 1220629) (lf 3490135) (lf 1220629) (lf 1220629)) (lf 7583703081) (lf 15906611405) (lf 68726792478797)) (node (node (lf 120409073885339) (lf 3473791) (lf 120409073885339) (lf 120409073885339)) (lf 3825639465) (lf 1540282755446259734) (lf 141303419347177)) (node (node (lf 15235063971) (lf 16912539772) (lf 15235063971) (lf 15235063971)) (lf 1135011022429913260) (lf 14832804045) (lf 3162371))) (node (node (node (lf 1286277) (lf 3506487) (lf 1286277) (lf 1286277)) (node (lf 1053937981860438178) (lf 128657088397396) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1477224663142137864) (lf 196819963920422)) (node (node (lf 117108525670547) (lf 3539301) (lf 117108525670547) (lf 117108525670547)) (lf 417827) (lf 14966972619) (lf 130307900350669)) (node (node (lf 4093878293) (lf 12483338298) (lf 4093878293) (lf 4093878293)) (lf 136351858458776) (lf 2040021) (lf 2023651)) (node (node (lf 88255274378863047984037892) (lf 14630920282) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 6644342851) (lf 14967070935) (lf 3211529)))) (node (node (node (node (lf 1204357) (lf 3227927) (lf 1204357) (lf 1204357)) (node (lf 3154452519) (lf 131951596797976) (lf 3154452519) (lf 3154452519)) (lf 55530505183301) (lf 6778806339)) (node (node (lf 1695919) (lf 3293509) (lf 1695919) (lf 1695919)) (node (lf 12684992677) (lf 136355146301546) (lf 12684992677) (lf 12684992677)) (lf 129206375243971) (lf 59930565173323)) (node (node (lf 711652314142883974) (lf 3482023) (lf 711652314142883974) (lf 711652314142883974)) (lf 11363464596172608667668) (lf 5704933395) (lf 7584211023)) (node (node (lf 10551960966121102983190) (lf 1187847) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 846779546229620890) (lf 122610379350219) (lf 1153058410315186360))) (node (node (node (lf 1220741) (lf 3195173) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218129416) (lf 116560312827956) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 7822338331541218279556) (lf 55531981545509)) (node (node (lf 1812127763) (lf 3178833) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 6241755205) (lf 8781713157805590528170)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (lf 170427658059798) (lf 14832804037) (lf 1974385)) (node (node (lf 2617548835) (lf 14362402902) (lf 2617548835) (lf 2617548835)) (lf 8389107741) (lf 68725718556701) (lf 1153060608667254972))) (node (node (node (lf 110512261243017) (lf 3260721) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994736874783114616866) (lf 138550948364346) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 927851487757353094) (lf 1062977070778040516)) (node (node (lf 46732801122323) (lf 3277149) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 5436465223) (lf 62129722662957)) (node (node (lf 120409073868947) (lf 1089543) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119913) (lf 1108007568553853078) (lf 141303419314353)) (node (node (lf 12013887651) (lf 11275477032) (lf 12013887651) (lf 12013887651)) (lf 12819316910) (lf 16980353181) (lf 3227907))) (node (node (node (lf 1679517) (lf 3440955) (lf 1679517) (lf 1679517)) (node (lf 3288703019) (lf 119861129461846) (lf 3288703019) (lf 3288703019)) (lf 15638012101) (lf 132506789388457)) (node (node (lf 117110136348821) (lf 3457383) (lf 117110136348821) (lf 117110136348821)) (lf 12550840499) (lf 8781650092566125297862) (lf 139104396091621)) (node (node (lf 10537361557) (lf 14228168788) (lf 10537361557) (lf 10537361557)) (lf 1414163272303001626) (lf 16711852185) (lf 16712130775)) (node (node (lf 99517413499043) (lf 15704662122) (lf 99517413499043) (lf 99517413499043)) (lf 6644392003) (lf 122610245099679) (lf 3244301)))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 1335431) (lf 1335431)) (node (lf 96218610196643) (lf 102265856147496) (lf 96218610196643) (lf 96218610196643)) (lf 97926681079912863791333380) (lf 811043)) (node (node (lf 270353) (lf 3227975) (lf 270353) (lf 270353)) (node (lf 1433647) (lf 138555109113976) (lf 1433647) (lf 1433647)) (lf 129207314800843) (lf 13355938164705535475754)) (node (node (lf 1253401) (lf 3473779) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 6107586627) (lf 909419)) (node (node (lf 12819095707) (lf 10201653272) (lf 12819095707) (lf 12819095707)) (lf 4094124077) (lf 122060556427466) (lf 208915598770236))) (node (node (node (lf 73735) (lf 3375401) (lf 73735) (lf 73735)) (node (lf 128104984289445) (lf 128654940913716) (lf 128104984289445) (lf 128104984289445)) (lf 8412670172896167501956) (lf 1603336999258325028)) (node (node (lf 5570256915) (lf 3391829) (lf 5570256915) (lf 5570256915)) (lf 16040583343) (lf 13758980293) (lf 1941613)) (node (node (lf 50031738707987) (lf 3441021) (lf 50031738707987) (lf 50031738707987)) (lf 3825639449) (lf 120960574849172) (lf 1657386792662171696)) (node (node (lf 2886000675) (lf 15301927012) (lf 2886000675) (lf 2886000675)) (lf 103916399665325) (lf 14832853197) (lf 25636487262))) (node (node (node (lf 368645) (lf 3424565) (lf 368645) (lf 368645)) (node (lf 102815948431523) (lf 125357748158536) (lf 102815948431523) (lf 102815948431523)) (lf 1646665) (lf 1062977070777794724)) (node (node (lf 46732801187861) (lf 3318163) (lf 46732801187861) (lf 46732801187861)) (lf 1080961229026295952) (lf 6375989323) (lf 68726792429613)) (node (node (lf 1286173) (lf 1187973) (lf 1286173) (lf 1286173)) (lf 8120639513) (lf 14430150809) (lf 8892402629997261095088)) (node (node (lf 29139809902627) (lf 12483436602) (lf 29139809902627) (lf 29139809902627)) (lf 1441184869865881632) (lf 1826911) (lf 3350935))) (node (node (node (lf 385041) (lf 3375425) (lf 385041) (lf 385041)) (node (lf 3288703013) (lf 136353804124246) (lf 3288703013) (lf 3288703013)) (lf 1663051) (lf 136905372803273)) (node (node (lf 7822230220957885309060) (lf 3391851) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12550824083) (lf 62127843418185) (lf 139104396091565)) (node (node (lf 12684894365) (lf 14630821978) (lf 12684894365) (lf 12684894365)) (lf 105016045559987) (lf 16711753881) (lf 25233924152)) (node (node (lf 125905692598437) (lf 16644186232) (lf 125905692598437) (lf 125905692598437)) (lf 15235326147) (lf 1827025) (lf 3162383)))) (node (node (node (node (lf 1597603) (lf 3244315) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 119858042454056) (lf 1384489) (lf 1384489)) (lf 125907571876035) (lf 15369789635)) (node (node (lf 1319057) (lf 3457353) (lf 1319057) (lf 1319057)) (lf 3154468903) (lf 1679437) (lf 131407546245347)) (node (node (lf 18143619751945) (lf 3375481) (lf 18143619751945) (lf 18143619751945)) (lf 846776247694688404) (lf 51132995624981) (lf 909391)) (node (node (lf 14966841503) (lf 12080701492) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 122060489179290) (lf 141304224653501))) (node (node (node (lf 1122439) (lf 3162411) (lf 1122439) (lf 1122439)) (node (lf 8560118005452542083208) (lf 109963645616186) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 47834058006599) (lf 128108474425541)) (node (node (lf 10403111059) (lf 3359063) (lf 10403111059) (lf 10403111059)) (lf 7583703087) (lf 14832771277) (lf 62129722712109)) (node (node (lf 102815008792731) (lf 3359103) (lf 102815008792731) (lf 102815008792731)) (lf 991289) (lf 52232641372183) (lf 132507192107217)) (node (node (lf 6644129827) (lf 16107233392) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 139103053766869) (lf 17249050873))) (node (node (node (lf 9887797121271134814212) (lf 3359031) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361715875) (lf 138551887888456) (lf 129204361715875) (lf 129204361715875)) (lf 1477224663142154308) (lf 196819964149830)) (node (node (lf 86321931657363) (lf 3391845) (lf 86321931657363) (lf 86321931657363)) (lf 3959857203) (lf 14027448523) (lf 139104396091627)) (node (node (lf 6241361947) (lf 11275378728) (lf 6241361947) (lf 6241361947)) (lf 136901614280857) (lf 16711868617) (lf 811091)) (node (node (lf 55528357437477) (lf 14228267092) (lf 55528357437477) (lf 55528357437477)) (lf 1441184869865881632) (lf 6376087583) (lf 3514795))) (node (node (node (lf 1302673) (lf 3547567) (lf 1302673) (lf 1302673)) (node (lf 7315234853) (lf 131956025983066) (lf 7315234853) (lf 7315234853)) (lf 58829979607107) (lf 1117024664621449416)) (node (node (lf 2080579607) (lf 3244397) (lf 2080579607) (lf 2080579607)) (lf 33538661834789) (lf 14027432137) (lf 9298240007368015970476)) (node (node (lf 8117414157133615939732) (lf 15704563818) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399583387) (lf 52233044189211) (lf 141303956300009)) (node (node (lf 8412490009117514285188) (lf 98966247473176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1017924579749298371) (lf 1810641) (lf 3293455))))) (node (node (node (node (node (lf 548883) (lf 3277077) (lf 548883) (lf 548883)) (node (lf 2751782947) (lf 119856968712216) (lf 2751782947) (lf 2751782947)) (lf 55530505150531) (lf 1859683)) (node (node (lf 1695879) (lf 3178821) (lf 1695879) (lf 1695879)) (node (lf 15906218155) (lf 136354743648356) (lf 15906218155) (lf 15906218155)) (lf 120410416455883) (lf 1925227)) (node (node (lf 5838725143) (lf 3408241) (lf 5838725143) (lf 5838725143)) (lf 11363464596172608782356) (lf 5839167571) (lf 7584211051)) (node (node (lf 2080595991) (lf 16912449541) (lf 2080595991) (lf 2080595991)) (lf 855787295844221098) (lf 12765570287955625000986) (lf 141303956185273))) (node (node (node (lf 303109) (lf 3277089) (lf 303109) (lf 303109)) (node (lf 10920724719606218145828) (lf 138549740404776) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 125907840344261) (lf 1876069)) (node (node (lf 1812111379) (lf 3293515) (lf 1812111379) (lf 1812111379)) (lf 12819243183) (lf 5436448837) (lf 129207851638955)) (node (node (lf 10268876937) (lf 3506553) (lf 10268876937) (lf 10268876937)) (lf 170428060811286) (lf 1531270608053633044) (lf 131957436268718)) (node (node (lf 10625473221738958618640) (lf 14227767303) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4094074909) (lf 68725718605901) (lf 140754468700348))) (node (node (node (lf 79790579942186610048679940) (lf 3326251) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831894059) (lf 128655343566906) (lf 58827831894059) (lf 58827831894059)) (lf 5839118407) (lf 130307766132901)) (node (node (lf 29138736029715) (lf 3539287) (lf 29138736029715) (lf 29138736029715)) (lf 91882494582086001678942224) (lf 8707854109071898132676) (lf 68726792478765)) (node (node (lf 102815008776339) (lf 3539327) (lf 102815008776339) (lf 102815008776339)) (lf 3825639449) (lf 12617996332616565440534) (lf 132507057856721)) (node (node (lf 11476983971) (lf 10200743953) (lf 11476983971) (lf 11476983971)) (lf 1135011022429913244) (lf 16980353237) (lf 3187075))) (node (node (node (lf 1417349) (lf 3522871) (lf 1417349) (lf 1417349)) (node (lf 1053944578930204834) (lf 131955623329876) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 128106595147973) (lf 1612349146315407398)) (node (node (lf 117110136283283) (lf 3359079) (lf 117110136283283) (lf 117110136283283)) (lf 417811) (lf 16040714443) (lf 130307900350637)) (node (node (lf 6241361941) (lf 13422362629) (lf 6241361941) (lf 6241361941)) (lf 136351858360472) (lf 1745049) (lf 2023603)) (node (node (lf 95119098552483) (lf 15301640209) (lf 95119098552483) (lf 95119098552483)) (lf 5033746499) (lf 14967070927) (lf 3227913)))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 1335429) (lf 1335429)) (node (lf 335911) (lf 136349643374616) (lf 335911) (lf 335911)) (lf 55531042054213) (lf 6778806307)) (node (node (lf 927837191354318982) (lf 3342661) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218149) (lf 138554169589866) (lf 15906218149) (lf 15906218149)) (lf 129207314784459) (lf 59930565173291)) (node (node (lf 963853893275631750) (lf 3359091) (lf 963853893275631750) (lf 963853893275631750)) (lf 103916265447603) (lf 6107619411) (lf 7584210991)) (node (node (lf 10805829787) (lf 1105937) (lf 10805829787) (lf 10805829787)) (lf 855786745484361882) (lf 122610379350171) (lf 2072701))) (node (node (node (lf 1351813) (lf 3227941) (lf 1351813) (lf 1351813)) (node (lf 128104447402149) (lf 117659824472116) (lf 128104447402149) (lf 128104447402149)) (lf 8412634141899923931268) (lf 59930162274341)) (node (node (lf 3422740499) (lf 3211601) (lf 3422740499) (lf 3422740499)) (lf 16040452267) (lf 7315497029) (lf 1071986469458493610)) (node (node (lf 32437673631771) (lf 3375485) (lf 32437673631771) (lf 32437673631771)) (lf 1515577) (lf 14832803989) (lf 62129856946225)) (node (node (lf 2885984291) (lf 14630469639) (lf 2885984291) (lf 2885984291)) (lf 68723570810925) (lf 12839352759550854397980) (lf 25636487262))) (node (node (node (lf 7379382255801213173892) (lf 3309873) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736881380318609451) (lf 116561655005256) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 963880284776317062) (lf 1062977070778040484)) (node (node (lf 29139004497941) (lf 3342685) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833321) (lf 6376005711) (lf 68727060930637)) (node (node (lf 837756402579759250) (lf 139269) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119897) (lf 1761493) (lf 132506789224625)) (node (node (lf 15235113123) (lf 12080021521) (lf 15235113123) (lf 15235113123)) (lf 12819316894) (lf 139103053717709) (lf 3260675))) (node (node (node (lf 1679533) (lf 3522875) (lf 1679533) (lf 1679533)) (node (lf 3020251173) (lf 125358687682646) (lf 3020251173) (lf 3020251173)) (lf 13490495625) (lf 136904835899593)) (node (node (lf 6641530511650192507012) (lf 3506535) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170915) (lf 1712209) (lf 132507057823949)) (node (node (lf 12684861595) (lf 14362001413) (lf 12684861595) (lf 12684861595)) (lf 1414163272302936090) (lf 2040009) (lf 16645021910)) (node (node (lf 125905692565667) (lf 16107044881) (lf 125905692565667) (lf 125905692565667)) (lf 97322144410151951708749891) (lf 1827037) (lf 3260685)))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 1597575) (lf 1597575)) (node (lf 92370185240710) (lf 109962437656616) (lf 92370185240710) (lf 92370185240710)) (lf 97926681115943859833552900) (lf 7181459523)) (node (node (lf 401425) (lf 3342663) (lf 401425) (lf 401425)) (lf 3288719403) (lf 129207314768067) (lf 13355938164705535279146)) (node (node (lf 18143619768341) (lf 3506547) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163571364) (lf 6107586579) (lf 7449960495)) (node (node (lf 14966579355) (lf 11274616839) (lf 14966579355) (lf 14966579355)) (lf 4094124061) (lf 122060556427418) (lf 208915598639164))) (node (node (node (lf 188423) (lf 3408169) (lf 188423) (lf 188423)) (node (lf 128105521225897) (lf 131953475846196) (lf 128105521225897) (lf 128105521225897)) (lf 1630279) (lf 13134568224772871192612)) (node (node (lf 10134659219) (lf 3424597) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 14832738507) (lf 62129722712165)) (node (node (lf 10404224882845128286226) (lf 3473789) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639541) (lf 1761367) (lf 1657386792661942320)) (node (node (lf 3422871587) (lf 15704342535) (lf 3422871587) (lf 3422871587)) (lf 103916399665309) (lf 16980353243) (lf 25636487262))) (node (node (node (lf 368669) (lf 3473717) (lf 368669) (lf 368669)) (node (lf 129204227498147) (lf 128656283091016) (lf 129204227498147) (lf 129204227498147)) (lf 44535120453701) (lf 7449894951)) (node (node (lf 83417800140907063963435012) (lf 3342687) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1080961228892078224) (lf 6375989319) (lf 110016382146554406048989228)) (node (node (lf 2214830107) (lf 10200743941) (lf 2214830107) (lf 2214830107)) (lf 66524279021593) (lf 1761481) (lf 9445818464107209818288)) (node (node (lf 55528088969251) (lf 13422362641) (lf 55528088969251) (lf 55528088969251)) (lf 175925887434800) (lf 6376087639) (lf 3416479))) (node (node (node (lf 385055) (lf 3408193) (lf 385055) (lf 385055)) (node (lf 4094042157) (lf 138552827412566) (lf 4094042157) (lf 4094042157)) (lf 58829979623499) (lf 136905372803241)) (node (node (lf 1237015) (lf 3441003) (lf 1237015) (lf 1237015)) (lf 837768498751226002) (lf 12396576851988690042896) (lf 139104127590605)) (node (node (lf 12684861589) (lf 15301640197) (lf 12684861589) (lf 12684861589)) (lf 105016045559963) (lf 1117010369560772760) (lf 25233924152)) (node (node (lf 125906229469349) (lf 16912449553) (lf 125906229469349) (lf 125906229469349)) (lf 13624729795) (lf 2105567) (lf 3211535)))) (node (node (node (node (lf 873787397950718084) (lf 3277083) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 125355600674856) (lf 26940786663461) (lf 26940786663461)) (lf 117111747289283) (lf 15369789603)) (node (node (lf 1450129) (lf 3490121) (lf 1450129) (lf 1450129)) (lf 7449468971) (lf 5436448843) (lf 131407546245323)) (node (node (lf 10330428900450345598996) (lf 3408249) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 846777897163456660) (lf 46734814781461) (lf 909359)) (node (node (lf 8191210140627843104918) (lf 12482723847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 1810525) (lf 141304224522429))) (node (node (node (lf 1237127) (lf 3195179) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123400) (lf 116560715481146) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5302198343) (lf 128108474425509)) (node (node (lf 12013723795) (lf 3408215) (lf 12013723795) (lf 12013723795)) (lf 3288703017) (lf 15906513101) (lf 68726792478821)) (node (node (lf 120407194837147) (lf 3383707) (lf 120407194837147) (lf 120407194837147)) (lf 3825541145) (lf 1540282755446358086) (lf 141303419363561)) (node (node (lf 87650737709102135901454371) (lf 16643981319) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971885) (lf 121510733455517) (lf 17249050865))) (node (node (node (lf 1286289) (lf 3408183) (lf 1286289) (lf 1286289)) (node (lf 129205167055019) (lf 117661971955796) (lf 129205167055019) (lf 129205167055019)) (lf 12101424440460528091144) (lf 196819964149798)) (node (node (lf 99516071190675) (lf 3424613) (lf 99516071190675) (lf 99516071190675)) (lf 3557187619) (lf 14966989007) (lf 132507057873101)) (node (node (lf 2214830101) (lf 12080021509) (lf 2214830101) (lf 2214830101)) (lf 136901614182553) (lf 14430052505) (lf 811059)) (node (node (lf 55528894308389) (lf 14362001425) (lf 55528894308389) (lf 55528894308389)) (lf 1597507) (lf 6376054863) (lf 3547567))) (node (node (node (lf 1433745) (lf 3359043) (lf 1433745) (lf 1433745)) (node (lf 7315365933) (lf 136354072559706) (lf 7315365933) (lf 7315365933)) (lf 12175256455500821782594) (lf 1117024664621449384)) (node (node (lf 47830836387863) (lf 3309933) (lf 47830836387863) (lf 47830836387863)) (lf 33538661834773) (lf 132505178579145) (lf 9298226494919463764140)) (node (node (lf 1302559) (lf 16107044869) (lf 1302559) (lf 1302559)) (lf 105015911276715) (lf 51133398278171) (lf 141303956299961)) (node (node (lf 8412526037914533249156) (lf 102264782405656) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1613893) (lf 2105565) (lf 3326223))))) (node (node (node (node (node (lf 548899) (lf 3162391) (lf 548899) (lf 548899)) (node (lf 2751782947) (lf 125354526933016) (lf 2751782947) (lf 2751782947)) (lf 55531042021443) (lf 827491)) (node (node (lf 1433759) (lf 3195205) (lf 1433759) (lf 1433759)) (node (lf 12685025453) (lf 138553766936676) (lf 12685025453) (lf 12685025453)) (lf 129206509478091) (lf 61030211084363)) (node (node (lf 84023517438318590189256710) (lf 3441009) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363446580124630417428) (lf 6107603027) (lf 62129856929871)) (node (node (lf 6375596059) (lf 16912523388) (lf 6375596059) (lf 6375596059)) (lf 855787295844221082) (lf 12765561280206010400794) (lf 17249018041))) (node (node (node (lf 565253) (lf 3522851) (lf 565253) (lf 565253)) (node (lf 10920724715757726105608) (lf 102266661453876) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 125908377215173) (lf 59930162520133)) (node (node (lf 3422724115) (lf 3342667) (lf 3422724115) (lf 3422724115)) (lf 16040468655) (lf 6241787981) (lf 1071986469458690250)) (node (node (lf 12416393365) (lf 3539321) (lf 12416393365) (lf 12416393365)) (lf 1396146674166186006) (lf 12544200348022960848916) (lf 131957436039342)) (node (node (lf 725166411895472272) (lf 14228185172) (lf 725166411895472272) (lf 725166411895472272)) (lf 8389107765) (lf 68725718605853) (lf 1153060608667254972))) (node (node (node (lf 79791760533807327459983364) (lf 3178801) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831861283) (lf 131953878499386) (lf 58827831861283) (lf 58827831861283)) (lf 98530627489893313900199942) (lf 128108474179749)) (node (node (lf 46730922074131) (lf 3359067) (lf 46730922074131) (lf 46730922074131)) (lf 97318524526761) (lf 1695823) (lf 68727060930661)) (node (node (lf 120407194820755) (lf 57349) (lf 120407194820755) (lf 120407194820755)) (lf 8120639541) (lf 16577716439) (lf 132507057856689)) (node (node (lf 12013854883) (lf 10201735192) (lf 12013854883) (lf 12013854883)) (lf 1135011022429847708) (lf 14832803997) (lf 3195139))) (node (node (node (lf 1679493) (lf 3359035) (lf 1679493) (lf 1679493)) (node (lf 1053944579064422562) (lf 136353669906516) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14027399365) (lf 136905372803301)) (node (node (lf 99516339658901) (lf 3408231) (lf 99516339658901) (lf 99516339658901)) (lf 3959840803) (lf 16040714439) (lf 139104127639757)) (node (node (lf 6241624093) (lf 13422862408) (lf 6241624093) (lf 6241624093)) (lf 1531963) (lf 16711852233) (lf 1859763)) (node (node (lf 99517145063587) (lf 15302008932) (lf 99517145063587) (lf 99517145063587)) (lf 5570617411) (lf 14967070879) (lf 3178765)))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 138548666662936) (lf 319523) (lf 319523)) (lf 55531042086981) (lf 876643)) (node (node (lf 1187857) (lf 3162439) (lf 1187857) (lf 1187857)) (node (lf 15906349229) (lf 136355548954736) (lf 15906349229) (lf 15906349229)) (lf 120410416439491) (lf 61030076801067)) (node (node (lf 963857191877664902) (lf 3391859) (lf 963857191877664902) (lf 963857191877664902)) (lf 103915996995749) (lf 5839151171) (lf 7584211023)) (node (node (lf 12819112095) (lf 1187975) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 121510733373595) (lf 68726792364093))) (node (node (node (lf 1613957) (lf 3309861) (lf 1613957) (lf 1613957)) (node (lf 128105521160359) (lf 119858847760436) (lf 128105521160359) (lf 128105521160359)) (lf 8412670170696942895236) (lf 1603340847750594628)) (node (node (lf 5570224147) (lf 3342673) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 7315628109) (lf 1062978719843958954)) (node (node (lf 50031738724379) (lf 3391869) (lf 50031738724379) (lf 50031738724379)) (lf 466997) (lf 14295802005) (lf 62129722499121)) (node (node (lf 3422855203) (lf 14630838362) (lf 3422855203) (lf 3422855203)) (lf 68723570810909) (lf 12839492372788972978204) (lf 3129454))) (node (node (node (lf 237585) (lf 3375413) (lf 237585) (lf 237585)) (node (lf 102816082665643) (lf 117661166649416) (lf 102816082665643) (lf 102816082665643)) (lf 963883583378350214) (lf 1044961022799544484)) (node (node (lf 46731190542357) (lf 3162463) (lf 46731190542357) (lf 46731190542357)) (lf 797232803100295312) (lf 7449747535) (lf 68727060930605)) (node (node (lf 981871590655615122) (lf 1187845) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825541145) (lf 14430150857) (lf 9445818464107210014928)) (node (node (lf 8338730055520019054755) (lf 12080783412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12819218590) (lf 139103053717661) (lf 3293443))) (node (node (node (lf 918828892453732484) (lf 3277117) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009387) (lf 128657222615126) (lf 4094009387) (lf 4094009387)) (lf 15638077641) (lf 136904835899561)) (node (node (lf 7822122132367603810436) (lf 3539303) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148170899) (lf 62127843434573) (lf 132507057823917)) (node (node (lf 14832345243) (lf 14362386518) (lf 14832345243) (lf 14832345243)) (lf 11584825526706189451290) (lf 1646745) (lf 2039929)) (node (node (lf 125906229436579) (lf 16107315312) (lf 125906229436579) (lf 125906229436579)) (lf 13356277955) (lf 14967087313) (lf 3293453)))) (node (node (node (node (lf 1335443) (lf 3162395) (lf 1335443) (lf 1335443)) (node (lf 95668787273862) (lf 116559507521576) (lf 95668787273862) (lf 95668787273862)) (lf 112713432342723) (lf 7181459491)) (node (node (lf 663569) (lf 3375433) (lf 663569) (lf 663569)) (lf 3288719399) (lf 981897982156300482) (lf 13355929156955920744490)) (node (node (lf 31337759301653) (lf 3539315) (lf 31337759301653) (lf 31337759301653)) (lf 846777897163571348) (lf 1744981) (lf 7449960527)) (node (node (lf 12819095703) (lf 11275395112) (lf 12819095703) (lf 12819095703)) (lf 8389107771) (lf 999920078253801626) (lf 1711436585126035516))) (node (node (node (lf 319495) (lf 3424553) (lf 319495) (lf 319495)) (node (lf 6789194545579406164104) (lf 136351522422836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47833655337027) (lf 1603340847750348836)) (node (node (lf 10403094675) (lf 3473749) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 15906480331) (lf 68727060930667)) (node (node (lf 10404368998033204142098) (lf 3506557) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 466985) (lf 52232641470487) (lf 132507192107241)) (node (node (lf 6644097059) (lf 15704580202) (lf 6644097059) (lf 6644097059)) (lf 139100906021045) (lf 14832853149) (lf 25636487262))) (node (node (node (lf 630813) (lf 3506485) (lf 630813) (lf 630813)) (node (lf 129205167038635) (lf 131954818023496) (lf 129205167038635) (lf 129205167038635)) (lf 40136939708425) (lf 6644359207)) (node (node (lf 83418980732527781374738436) (lf 3514795) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1466419) (lf 7449731143) (lf 110016824881924623630434348)) (node (node (lf 1946378261) (lf 10201636888) (lf 1946378261) (lf 1946378261)) (lf 101716973658265) (lf 2040023) (lf 9445818464106941382832)) (node (node (lf 55528894275619) (lf 13422960712) (lf 55528894275619) (lf 55528894275619)) (lf 175925887434784) (lf 52232909938719) (lf 3449251))) (node (node (node (lf 647199) (lf 3440961) (lf 647199) (lf 647199)) (node (lf 7315267629) (lf 125358956118106) (lf 7315267629) (lf 7315267629)) (lf 58829174300739) (lf 132506789159081)) (node (node (lf 1677910035) (lf 3457387) (lf 1677910035) (lf 1677910035)) (lf 1482805) (lf 12396716465226540220432) (lf 139104127590573)) (node (node (lf 14832345237) (lf 15301910628) (lf 14832345237) (lf 14832345237)) (lf 103916399648939) (lf 1794139) (lf 25233924152)) (node (node (lf 125906229502117) (lf 16912621692) (lf 125906229502117) (lf 125906229502117)) (lf 15235342531) (lf 1826977) (lf 3244303)))) (node (node (node (node (lf 1089541) (lf 3522847) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 128654135607336) (lf 22542605918217) (lf 22542605918217)) (lf 125907840311491) (lf 15772442819)) (node (node (lf 1712273) (lf 3162443) (lf 1712273) (lf 1712273)) (lf 7449468967) (lf 5167996997) (lf 130307900334283)) (node (node (lf 10330428896601853558792) (lf 3424633) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3825623079) (lf 51132995510293) (lf 132507192090831)) (node (node (lf 1318945) (lf 12483354682) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 51133398294605) (lf 139104127525053))) (node (node (node (lf 1368199) (lf 3244331) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034107016) (lf 117660227125306) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5839069255) (lf 130307497681093)) (node (node (lf 12013756563) (lf 3424599) (lf 12013756563) (lf 12013756563)) (lf 62125695672361) (lf 14832738501) (lf 59930565189709)) (node (node (lf 102814874558611) (lf 3408255) (lf 102814874558611) (lf 102814874558611)) (lf 8120639529) (lf 1540282755446358038) (lf 132507192074449)) (node (node (lf 11476967587) (lf 16644104312) (lf 11476967587) (lf 11476967587)) (lf 139100905971869) (lf 139103053766861) (lf 17249018097))) (node (node (node (lf 1417361) (lf 3424567) (lf 1417361) (lf 1417361)) (node (lf 129205167022243) (lf 119860995244116) (lf 129205167022243) (lf 129205167022243)) (lf 1477220814650114056) (lf 1612349146315407398)) (node (node (lf 117108257235091) (lf 3457381) (lf 117108257235091) (lf 117108257235091)) (lf 3557187603) (lf 16040730831) (lf 132507057873069)) (node (node (lf 4093911069) (lf 12080685108) (lf 4093911069) (lf 4093911069)) (lf 101716906541208) (lf 16711868569) (lf 679987)) (node (node (lf 55528894341157) (lf 14362484822) (lf 55528894341157) (lf 55528894341157)) (lf 4765294659) (lf 6376054815) (lf 3383707))) (node (node (node (lf 1695889) (lf 3391811) (lf 1695889) (lf 1695889)) (node (lf 11879686315) (lf 138553095848026) (lf 11879686315) (lf 11879686315)) (lf 12175328513094859710530) (lf 1080992018976014504)) (node (node (lf 5838675991) (lf 3342701) (lf 5838675991) (lf 5838675991)) (lf 29140480991253) (lf 16174948557) (lf 9298240007367613317292)) (node (node (lf 2214846491) (lf 16107217008) (lf 2214846491) (lf 2214846491)) (lf 105015911276699) (lf 51133398212635) (lf 16712130793)) (node (node (lf 8412526040113556504708) (lf 109961363914776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 46734143692867) (lf 1810593) (lf 3178773))))))
set_option maxRecDepth 524288 in
private def p2466228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f644308326992b027c04e809900fe01f44c786770eae08e4238823f0e02080c21a832d0cbe23943ef891b0eee27cc2ad8c938432006c2284c9184721c04101865c991f0d1c16d8391060532364eb86b518f5322e394875499131f9c02d4c87874e0d1c5be4c85871e320e62f879499032dec3ba4a9f953e247a63fc77113e531f628280d10a4531ee206862e98f30d343ba4c7796ba18ba560c7c5158131d63b8891b0fbe22ec639c43f0a7931c635e879098df1dc40688c6b98d62492636c75913dd24de49b8c6b96be148a634c3a70f29319e068830498cb182435e8c63881a18bc630ca9f11b9317e619892e98bb10343178b5b0a41316e2a585550895316612182470b0a160c097813308f611d455c4ab5956a002244fc929113d0f161f884b308610f0e1e280690785315e3d287a30b9e2eda62ac79518a72dac4964bd789fe2f5a05ec0bd02153146261806f0b961bf2627c4bf085531362ab8a6c989715b42ab8a4e989312fc2184c478aae277a622c04302452b462e08ad0988716743d24c41868e1dd261fc759187b0a9c3a74c35986a25a261dcc3311b530e6109823a986b30d45c54c378a4a30d64598c338faa30c648e8770985f2eb43b84c2d9216226a615c89b0fb2248c3b84c298d66192a613c9790d7a25d2612cb551239308e145806e98431c245fe4c1f86b61e2a60ec79118372d1c4964c198e122daa608cc111301303e0128021181d305e594853c917f248445f4c1595ba14f2609c93d117530464a3857112a9303e1068226981b0b0c1154c0b962e2362604c66717dd301e46f8c058f5e1f644a14c038ec630060fa866b0c99251e07f894696eb0efc1de8b7497ff183c5fec43f0cb52fee30c876897db07d433586190db219325dfc4cd177d2dd6378806e919f24a4467494797da03ec4c0834112da009c0118775123624743ef87d510b624ec459854d12d214945ba875f129a251c3d787b1064613642f0829f17f323543fec0790fa61ff25f6c0ff17d92fde1ce836a97eb239449e889697e71d9c3544bf18296166a5f7cbdb12e92fb62ab896c97d71d7c2924be98dda01ba41bc921106d2f9e5a388d897cb1c6c3d64be392761f7c46c863297c32d7458a4bdf90b61f7c419822697bb1acc3c94bdb804e009459e4bd9884e192a5ebc6ed0eb12ede3788bb697ab2a744294bd3953a22d25e8c709179f181c32d4bcd8c0e19825e5c6070e1219725e4c7af178f2ab449d4bc5855e02325e1cbbd10e92f063ed89250ee92efe26787ac977b24c44284bbb96c61eb25dcc93111b52ede379806e976b235c4094bb3964e1eba5d8c7130cc92ebe42d893d10e52eb63eb891e902f24a440b4bab923e248443b4ba98e121eba5d3c877174b1f5c48f87729747066c1e74ba185d60e1a5cfc079026e1fd440cc92b10312e763638b1297371f7c49d8b998e121eb25cbc775172b2d243d84b938a7a135c3d64b918e1e1eb25c7c3b7070d2e3649d87df12061cca5c5c02700462e1a5c4c1f50ce219325c3c5050a492e161cb879490731f6441c4b838ec2213c49e890c9703178c2ca4b7f8dee01ba5bec7770f2a2dee48e8b79926224ba5bbcb47109d2dd6013802316412dce3ea88e6965f2cbc1134b718ba61ec25b7cb3710b52db658f830296d71f7c49d87ae96d316c42ca4b678fea1c7403c48598fba21625b2c8b30faa24743ba4b6396921dd25b0c52516bf1f6c45c4b5d8a4a2d6e46f890b116d2d6645c8b5791ae215a5aac93111652d4e571885496a31c6c3d74b4f8e122d363bc8b4b8f5e2d2648d8b47927a24ea5a2cb1712352d0e57987769683247c4908906967f10f432d4b3d8c0e18ca59dc89b1216248a433c7df10cd2ce616b8760966f1f7c59ac91b0eed2cce16d8b31804a008c1834b2f90721f644918776913b1f6c44e4b2d8dc21e8a595c4450a7a136432d4b29917e2c9e4908940964b1fdc449c91911252c8e30787609643141c2924b1f8eee2bc65788850963b141c4b44b1b903a2106480884096330b6c1ce8302962f24f44724b15881a18ca589c6070c612c46283876095f312d457c4b0f85b224ec4a087df0fae213c439885f060a0f5c08a8324961b0a541244b0b8c9e193426086ef00dd2c26327864d098210aa583c25f0d612c1630486b50d252c0e45988db0a4a18cc06181d106352c0630486bd0d212bfe30486bd154e1a4457ec92d11e324f44784afb896e0a140374af9896e1e8257bc3790b292bd6127838895e7236c578c93112392bbe082810315492bb6191865d15d72184574c90b11d52b9e061852295cb052c2ca4ae38fb2237a570c0ff06492b7e106832295bb2b5c45d4adb8faa21441824ad98faa22cc2914ad78fbe22c256ac6510c9619bc0fc4ad38012077c55b4ad18b7e01ba567c3bb0dcd2b3617882f300392b2e35486b1051e12dc0374ac9855e073a563c7f5158b016c3e487e895871c0c32e4ac18f86002255fc61f092a1aba55ec61f0c42007255dc0d31573002455bc05b156b1f0c49487e695671ddc191891b156324f442d4aab95561fca557c8bb155b1f7c48d8770955724a445546e78dd21b9c0374aa98d8e2a9e1d38792954b083c1088aa3801201e43e3892b0fe92a863fa8078953f1e4454ec7d712652a6e3b08773121a24f448d4a9987e60fc43534a9786761dd254ac1f50c9d) (ReplayFast.packedGroup 6 0x323406489cb156e0cb43bb89250fb6204c48d87df10b61f9c28b81dd139e075448781d113d618244c5894f19a60c6c16b8b390a1e144407f83270012324c10f87c302421f140ae80cc9977102c3174ab58c121af43178cb108022ad465d4cd38192272c55b8c8d0a5a27cc3f3832d0eee24943ed8813018603fc6494ccf8a1e2b02665c5d30b2532ee30486bd075618bc3c884ab00b5324e196811f00862c0e2b089d6956f1f9c29689f3191a14d406489cb03ba273c0e88cbb138e0d543bb891b124a1f7c3ed885b10262adc18a831d05ae030c07f8327043e047a55bc7e7191a14b44f980c9139624bc48789eb071e2c0c55b89f70d7a1e5a55bc1d103ba273c29a8cbb138e0d543bb89250fb6204c49187d91136246c3ef885b0c120edc4e98c930ac2275c65b8319018610fc021845f08c2129455b4cb785ae2b82581c38f0192272c0ee89cf191a1f9c29689f3125e243c46d89eb0c12167458183b713a60d443bb89250fb6204c6498cb719a532ee04d809900f6263c074831902520bbc0884cb78b3a07744e783fd095614cc06180e9156e271a649c51119952c0e65989ea956f0d540ea81db1316253c047856113ae010c20081230012068c55b47e78a5a27cc64680c9139607744e7890f11b622cc0e889eb0c1201744a989db0a0a330459c87e719760c6418a840d01860e3c4eb85230ade271c077835501421ddc48f89250fae1f6c43b8813196d1f9e4f588b3121e24bc06489cb03b607540ee89cf191a236c4ed8cc10c12141459c81d11316253c047807f00c201744a98ccf13ee32a44e38c930b3a335418d8b0301de101c00c80a1016e002424c87c30f8a1f9c02d85a30b32278a649ccc11926148c2038cac99ab27ac0e888b311b624bc06489cb03b607540ee89cf0a5a27cc6468609121e276c2828b3919820cb466789f7076e274c3b082e9071e32a44e38777124a1f6c409891f0fae21dc2ce8cb719a7214431789ef0d6633463de87a0996f07540ed898b129e023c203851f00121f0c3e287e700b6068c65b4ccf93b6330428286091316253c047805d12a61af43178c7b080e275c2b789c7195a148c2d5805b0fce1f143e18009014203bc18d8ccd871e32c2665c2e90ec132a60938ca9063532364ef85590a5a03244ef8365191933261fe8532998f1acc3d44cc5841a1982646c8db13d6182464689f70d7a15344ed8c7b0aaa275a646cc8d198715644e34cbd8a12142c55c4c8d8192272c46d88b313d615340ee89cf03aa076c0e8860913b633046618cbd13de15546464cc3931e254c0618cad06320f7417682ef0039330630486bf197f103c3174cbd813e026c3de855513ae103429485250b3a141c30185e313c532de1ed8223024532ae02e8953062a0c7417780ee9927182431785290a421afc65e452d8192272c0ee89cf03aa076c48788db116607444f58609192632dc29689df0abe15444e389db0c5e1acc35e86bf0d6a27dc4f78cab0b3a14a42908cbd8a1232b2296c9eb1976276c4f586090c5e1acc35e86b513ee27bc65585bb0a5a278c18c850d167132ee30485051672149465cc0c3063132de4f586090f0e1e243178c6d813e027435986b518d932d621f8540996727dc658c6bd0f25324e6498caf8ada275a3e4c56713b6141404f80990f121f242384cad9316253c04780c7019e2ae2655c7b90f4132a61db89d3194f0b843b04c978f4227da563c55b0aa2275c20689da91170cb419448518c12211635a862e8fa7150422b811e8f8f24ac3e347d1958e01e23e4c4350a81115607f854081b3211423e87d3114d03363ff80d8819327ac30480cd13de1ad4381821b11b607444c5894f013a0264047862f10a227cc3b8891b123e24943ef87d70fb6239448388130cba196c3988733040606ac1ef84a508aa132c139823701920cb44e781e106ae20a4415882f138e1f143e487d1192e1f0c3f1888b0012012420880c7023d21461fe8851194b275c649c40d110f158c4ed4851813e027404c807f00fa263c2ad86790472324c23840c9916621444c5894f013a026404787711236247c3ef87d710b62394483865d0cb61cc4399820307be129422a84cb046e0cb465287c90f8e1fa4443800900b6104416f80c90a160c140b38522994b0a5c4c5808f0fea224403c8447020a326e16c8324819b074406689eb19361e1c4f98ca38ee2328648d87df1276327e38987ae9937182404e8099046e08fc101878313e61dc448d87df11ca197e389865c819b07444f58609013e027404c865f0d661af436086bf0c5a1d543ac89f70e0219d433b89f30f461e8406682370406327a64ac50513bd03361c789f313ae22cc10d890f10a21824196877712361f7c472865d0cb606ac21f843913be32542dd855313c6271c066876105b2273c1db82e113a503364c5894f011e1d7c28a80090f861f143f3882900b607840668304992b16744ed85210a0e16d44f14b8781a22e1a32fc8db03a227ac304862f07fa32544eb840d13b6197c4f9833b1935327e32e8aad955a239264dc9eb0c1207441fe8c9513ae10344ed865f13e61ddc48d87df11ca1c4c64d4c9d87220f5a64dc65b087e32662a689de992f262c4a7808f01ee03ec552465f813e027404c85510ad619d44ef89c70eae08e411f843f0e02080c19683590cbe273c47582d901fe)) (q (ReplayFast.packedGroup 6 0x196a6a1cc81170934de5c28c191259347662f8b8499fb17545ca4cf592821ec262dc771184b247c490894117512f6616187349213242c4844acd959a09825abc771184a148255ac2ef0ed122ee3348bd88f3f1bac04f809d0f72199c3ac45d186a21de4491890b11d61f22187c9e300ba01842ce85fd1176277c623854d0aaa15644f989db0ba2275c4e3850706a635844f3879f061d22e645c8b5706091e7e03e807f0e4e0d4c3758ab50eed0c3e4e3850713e616741a98777123a24c445985230a420ff448f89211282243c67e89cf061e1d8c3b28cf50f3e316a67ac09f013a1d54670c64b1a3a194262dc0c3138e34dc670430f8bda254c4c7807f061e18143b3861b0c3a1d8462d801d0176350c67a430f9ac627ac18786eb13de1fd638287ae8fd301e43fa892b05821fa402d4d638dc20c3e3d18651061e1da26b0c40d16ca14826afc5d515b9357621f8bce9ab71c2421f8d57982e1eb2674c0ff067232dc6788324917722ec4f9806100ba158c2e8856d13ae15c44e389db13c6143403e807b0b3a175467489cf079e03fc19c8cb7117a230c49888d71192218c2c2832502560b5c67ac2e119e933a60688ce89177355c45d4d59871e1e8a6abc5d513c535563ae83229aa70c9457783228fef1fdc03c4ced887e115245dc9e30a1a01740308ced117617446a8c5651a9f0d4c4e348bb865a026c04c859d0b8a276c1a989c70ee2247448d8931127a22cc45d8ca90a7e030c07a812899db278c2868775123624f445d853d1a9e15bc6764d4f923624f445d8cb7138d353621f8d4b8a7a23046a4c90b11d6196a6a3c7010ea935163898d169a8701f403d83ce9a83186469fc2eb0ed134f635b879095af00640a58ad69a771ad43184afd95fa1a4a69cc3171a6f0c6c0fa83649a6b32046344d338d8e18ba698c39d0f2934be33b89ca953f1dcc3638a9e9a5b1ec4695c3a71a5124ee58b892c920724ec49e89029a53306c3ca4d2798361eb2692ca9f0ee5348e2e987091a2d236e46d8b12960f18845834d2185b20c0a66bc43519ad347e1b283189a3b07d43414d1b86c203a41b24d1983ba2c4a68bcbc70f59345604f809d0eae1e643a94d138ba62e623ebc8e90fae25043d64d118e4e1a9a687c6b30c5d2c962238b2500f1343606883069a1708343b0865d16e72dcc4874d098f62341e1918d059282217e490885e9a072504680c92111d133fe0ee830316a62c5267ec0d118d731ac3bb4cfb8e1227ba67cc33b19ef174c5cb4cf5971e274a3efc7df12761ec2679c39106d533c646188d710c5329e6538323121e24c442e490d8fbe24343b04cef917a24c44874add8a0a10fc206853d15ba1482228c09f013201fc4c7806112a61142676c43f13ad33ae1c7879499d310fc60acc151951339e106832899cb0d543bb4ce39826246a670c0c301a20c5c4e74cdf996e27cc45d8353166d33762828cb699b70b641824cd58a7e2f065e088c2999b03fc3ef88bb0a7d329666a830496730b0c39947d9994a033406489eb0c12027c04d85710ada158c4e389d713b60344282840d162a273c46c88dd11be1f7c3eb87d91176243449988b7167214842ce8cb70ba6180c3c387bb062e33344fb4cd98a0a1482652c56d1949335e380865a99ab304c4274cd393de332638287ac994b275c4f580c9194a221a65bc0ff0a7d32963048505081a2f8255bcc3b1629033606180c9156e329406689f299670d643c54ca98a0a148a066c9eb0c1203240664ca593d61824649cc3b0c6132363bc8af30c61322e2828a9a98db16d43d240cd8aae03344ef4c338eea246c3ef893b16231c4c3d64ab793d61af435a89f713de1ef455b4ad78932166a55bc6b313d61ad44f7809f013a01fc03e8c8a956b246c3ef893b013e02743d787010f7a1d5243cc3530eed1f9e00b80190c461da23eec94507ae1f563ee88788f93083432e445188621144238452d8e26196a066c56d0ac6275c4ed8505081a2d7431a40c993d618240e880c90faa203c42e88e7019a27cc3e4852d139607744e787e705d60c64061855713be15c455a89c68fcf18240e8852d139607744e789d30fce030c2ab89df156e271c2b5857313b6275c282840d0a4a22c43ef890d194d2ade4e587e70186155c4ef8ab5869e03fc55b47e783a2026c04c831905ae0cdc19280f50252271c65b8c468f9303344f980c90faa217419687e7139e0d644e587c913a6226e1708ade8f9303344f980c90faa21743f389cf06b6271c1ac89cb0f121e1c19688bd101e0744175889b13be03fc55b80c306362ad41fe87c919492ade08f8043195d2ad64f58c6d0c120e3c1db89f70c5e2a761868cb091370334409c55713e51f9e3c4832d03a2027404c81dd139608e410182d906451f6e2838b110a4a2b5c48647c585c20c9229cc21d0e6514b604e8099046e08fc1018675158627ba186ca9d11b9033661980c993d6243c49780c9139614b44f98ab7019a0d941c7832d0eee247c3eb887712361f7c42d81dd139e1824659830d071e0cb40e88ca90ebe087e191821d07a9033629689f3191a03244e58ab7065a1ddc49187d91136246c3ef885b0fce07744e781d503b624bc48788db03a227ac304898b129e023c06689c701d215a418d89d705ae2ce4288850d156a278c192832313ee14e410f85bb1992117a066c52d13e6) (q (ReplayFast.packedGroup 6 0x242c1f64761922e1d8243ec9150ec1209e4888760903f244c3b044b1915212c21f6c88107d91fee43f83ec8ff3220c1f647f190fa0fb20dec8270379062e40f818a80f31fec03c47ed8ff201e202dc7f100b51fae3f5805a8f9f1fb402d40098f9e00223e6c7cd00111f2e3e58008961f0ccc5874d858c0e3612577c03515dd2a9601b8aa48fcf02fc3f347c3804a1f0a6cec6071b392dd63758b749c0f1c0c5ff4bb18c1e2ec25c7c2eb171d041e01a8106858b025416241a58126069206bc02301ad078601281e083c700940f144478072111a209c02708251046013841089eb025c27a40478042011a022c021008913de04b84f68093008402440d580460352627c02f189d31260178c48817b00f405e444d80821132227c041089d112e020844a885f00bc2174503813e140a076c02b01d903c601580f081df00ac07742cf813a0b3a169c09d05a50b5604e82d4834f026c0d3404d80760132586c26b1619042e01e810a821f00f4087410d807a043210bc03f042d044601e8110885700bc21540f3805603ca168c09d05a108060168200842b00fc10a4219807e0862218c02f086110b6017842c886700bc21941ff805a07fa0fdc02d03f507f601681fc83f300b40fc4d878966361a1e2c02f07891f0e30386110c2600240f187c3125220a2702c75d05c607843184e0380da0f22591c9030f5d243e498890f1645380636d87a289bf1d4426f87589bff0ccc57048f7921623da497c92f0ee937f635085989bf70c0c429c92110a537e62ea8a5e91e724c44794df7849e0ad2497c92f123937d60ca83869be7143452e4df18dba1b7c0374def8dce1e8a6f6c257070937ae0b287948fe71fcc03c4de9850a098a6dcc43f1b711056230846307be10526f3c3af0f29379614f83229bc7059418247ef80b6234c3f74de18baa143429e4ddf8eb618ba6eec6b70f25376e3a884bd0ead376660d8d3c9baf1c245324dd58c0e29823e3c7c700112fce5f98384911324644444dd3852e0c8a6e8c6b514c507160e381c50709373e07f8a009b9b306c3c9492f926224bc3c94dcb85020e126e4c20f0c261972555caab00f1371e12f83849b8b174c68b4dc38836192a6e0c59d1a7936e66dc865a9b7f19bc3c54dbd8c1e298a6ddc50d14bd36e63ad85409b6f1ccc3c98b79120936d6212864a95970e341c2816d15952fa63778be8911f24a444748e9924223a432e4db385c20daa6d8c06b00d21be26d7c5bb0f4a0f362ca8593051e05b457c806e87970f3404383ca9b5b10fc3b88ce30a8536ae2ef87b09b531d7455e87ae9b4f198c5d9cbb311d136962e785cd00dd368e2e485cb00dd3686265853c9b3f01ac03683c09b3b1dcc5a286609b370c6418a817501dd36661cb8a4496132c24017864e98bb181c62e4d97866e365617083229b2719d46594d91921e1d82576c60f15d9363e0f4864c978b00fc5e24d8d8cce194a6c4c1dd1b1234626c5c16d0b312dce21f876116e6196a3f9c9290fe536265a983029b0f0fc424c4d858cb6302c3174d83805605d45db4cef8ec233bc29e4b7592ee2dd45184d75805600bc29948db9262236a6b5c2db06052d6e2908b5b0c6535260e88b128f2f35cc3cb4d3398e227aa475c9d311cb16745c248df8b620c3a459c6071a651e5e18785b113ee1e642ce89db0a0a17f42b8856d138e275c21f879713de237c384865b0c22184c4598931117a1152459c8b3125e1484291879108121b3c65648df8a0a23ac48588c108a91e5e282843f11be279c04f809d0cce1d643ab86b30db21c044f5860f0f2e24c4473865a8f2f22cc49788f3121e148429187970d261d8420483ff037209bc65648df813e0274303840d0a4222c445988b7127a24c448588e51132237c32d845f1af61c0402189ef139619d43ab4d2f8ef61da268ac6c7081a330e3c88bd30a4122d649088b491bb248446e4c05980a23da408c92110212af66a489428f331e6462389f2923f1a942cd479993be1e644fb8c5b13de16742fe8abd0ee6027c04e891d123e24c4490892f12822dbe3c886b30eaa2b3638087ae957b0d04661485b8c1e1c4c3e4479d96de0ca23cccc5b13de0c3c03e807b0b76276c3cc87630eca0cec3ba891d123e246c4988921127a21a4487894110b60f3c64f89eb0db634bc3ce8abd064a1ebc16c82e10e02273c4e986a70b1e2e3a55ec30f1316023c4a787af0e021c6c35386a90b1e09041c389d305c20dc43d88323030e02ac32a8aa50a121d823ccc9df18b627bc18785ed1a2a152c07a807d00f6017c4a9898f1a5e1e743cc83cf06761dd448f891b124224f44a0885b193e1ebc19289eb0e020b8456689d3157a04246ba4d2f9ad62f22432c87b10c9345662d89ef1a2a1c045e44d15886a0c3c68a87711246247c485892111d6250469787990dd635ac5e789e69a5f10d403e805f12a6263c03f8c9f13d62b34302861f0cc2112c1068d2e959b1da435386a9092a072c5664d818d4a0e326bfc07b00ba35f605f814c9af7181c3638c7a9af31c043544d7792821eba6bac07b131e042c05e80bb070d35ce2da830e9ae32ba44604b37966e23926b7cb490f5935b619d8b969ad7027c04e87010eaa1b6c6b4c71313d5359e3038709164f1d843d68b271221358e3d88d631281359619d89f299fb33f43b94d63924223a45e84d618e12) (ReplayFast.packedGroup 6 0x3bdc2c94f098db2192a783c9310d5d3c1641d824a9e072a2c3048a849e0313cc35c87309dff18843b44cc7871e331a77ec5850942162277dc71315193be6021845e9def06542cc4ef58fda2092779c16b016e03b2778c20d0451378e16d8de2973f0b6c182836b06d2032c0c38b9e9ddf1b843d44de38736378a776c4af1589138641e824a87eb0fd4270844a9dd71b843284ee984821aa2773c39f0f2609c41b44ee581c605ea771c36906da0ba409b4ee185c22ace1068ab29dbf0cdc5084edd8812118a76dc9cf0022005400989009db3076c3698b129daf306c3d84ed5830a02ac09b4ed3887e1182768c819026d3b3e429886a9d9b16b43e788ca963f059458f83049d97004c4644ec98026244a763c30d0f253b1630c86509d871c4c5454ec18c1e209a75fc68d04953af60118021128e047a75dc46313a93ae642b8bb5023d3ade0e98ab89d6b207409b468f8d1e092a759c50b0196148a758cae9103d3abe3038cfe972717745c94ead89ae14f260bc5dd182e2f92201c7f308062a82755c60914653aa6519870514693a9e06781229d4b1c2451a4ea38f4a1e8c37b8ad08807322420187c69d43183430587c691ab0d0c1c882db109e215c5de8867168e2d7c43a836b06d21ebc3d883d707aa061c14e84d902aa0af43f98aa10ffa2084644881911aa069409b85e101a2144465484ab0a493a7e284850b0f8d3a7630c864c8fcb034c0658c890fd62b04023c7e5040e011c1134e9b8a0a38aa74cc36b1d2f04ac2ca4e9585320a7c11247a78f4e1654749c38f02560daa748c50b019631aa201c50908061482405c3251bca202c0834e8f81961492746c40d0c6d2c6e09b8b1b04953a2e4bb86e10dd625ec382897e9d132a0c3828a809d0f18245374e85881a14a2741c5090c2a209a740c6211cff09543544e7d8a0a14fa73dc505104d39e616d839b1cef034c1824e75802a004401f4e738d26128c34c4e718086118a669c6e10dd6334c4f54e6f83ba2c7c6b54e6d928239ae70a8ba49b5f1c245484b9f853a2e7a1e6c7a5079a1e826c5c5bb0f4a1e841478d751b5e362c37086f500de05b40ba85990a6639a62718d869b1716ec3d287a1051e35d46d78d8b02ea01bc57c8599016e2eba6c5c28f0b7635d42998567098210b403783f11b15399e2068a289ccb21b44a24e6387fa1492730c34b07330b6c1cc4e5f860e14763ad851d0c653976284850b1581396e28a87ca9cb30d445cb4e578dae016c47f4e558c2a394e28988829ca3082c1038aa29c9f193c325828d03f139365118e41151d392e16183d487330e64724c1d90605391e44f8c889c8b1f544a24e438e0a183c6a64e4185860d0c1ea4e3f8c1e1c4c5934e3d927e1eb271dc71314dd30c64418c30843f0b6c3d88941128a214c42f87d506860e4410f8d6a9c73183c5404e378e262a023e6c0d70f9a201271ac94105c2209a719c133157138c640187ea9c5f12bc6444e2d85b2220a4f1c9e3002a004400988c292570b0c4954e2b8c0e243270fc2db0c0e387a714c2db1105389e36089289017202c3fb4e25927e1ec2711c883127d388630388269c3f1d8442c89729c3b103c2904e1b8f96228a70cc6071105385e3b98e15867e0cd45084973872225ca709c39707a9384612f8aca9c1f0d0419f89f89c1b0d54021822a9c172fa403784290ca1382615682b1039d381612f8df10d5136466f886a68cbf183c32f4bd58e061a425d7c1950299270e30386bd0c5d26fe304862e9347268c54486bd150526ee016802b063126de31089b385da1da24d7c61f0ed126ae176876903860c524d3c337067227e24d1c6b70d8e2a024cfc14d0b31266e07f8a04930f005c1778986932f2f543c9499380d6053249ec02d00560c7237fc6a7127a1bfa4c7c651126306fc498498d83ba2c624c3c0e513070c6418b828b03f525ce16d834303ba0c0a4a4c49507f524f635382850d6124c614081f892570b8419b820d06462ebc1ea492983b62c4a490c2d91c0900764bf801c923325bc490491792d6246248ac987122d244e4c18914922325ec489490b92ce2442480c95f1215235e4ab890091a725dc46b48c992b6234a463c9631191230e4b988c69153254c461487192a222a201dc029007500c64a58030811b007c438404d80520132023c091008d011604880448093024402440478066011a022c033008901260198048802b0054046401380260232008c011011900764dd801c924326ac00e4919934e007248bc9c3003924564df801c922726dc00e491193460072485c99b003924064c9801c91af26cc00e48d3932e0072464c99f0039231e4d7801c9187263c00e48a9931a0072041c08300390206040801c8083010400e403f807e007201dc03b003900c6018801c90e3252400e4085810a007201ec03d0039016e438805a906321c4418407991a601e2004c8d30011229646988a48fdb24043f647cf92021f3a3e6c9010f99212e480884a8f9724643e5482d923220b2405c9191015200e48c88028fcb24643f248a19256228241ec92b107920ae495882a900324ac400483b925220ea403c929100d209e4908826910724c46c847fb92621fea440c931119121a649888688fe324f43f8487b927a231a0dec87b0379062e43d818a90db21ec436481590f620523fcc8d70ff121fe46b88c287db)))) (q (q (ReplayFast.packedGroup 6 0x3fc16b8f949f9f181c21f8fc390fa21fc22a4faf9abe0194031832d1f5e257c1758fc29f5f0d142b889569abf25bc007800d00161eec6af857111ae1e941c782d7001e003400580ff06723f3c4af82eb12c63ebc19285d50ba6217446188690b2a04ac6d94fcf86720e3c6ba896b05ae003c006800b05ee329417a85d315ee17544614ca58a0a03446528cb69abf003c006800b1abe3f362b6890a9abf16744b785c512d6002c007800d0b6a230c7e68d5f12ed3f364b585050ece00bc007800d00ce002c0168f150c9e19b433386e112ce00744bd843f0c1e1c0c2ea8d4a8e5f1cbc1154e1998e6386445e4fcb841a23227e4c66101fa39427e3c53900392d665ac85209f8b019403182eb06b63f0e1e3893c9f833acc0ef81d71f7f034c7dec40f1f77101c55c4fb98d661b1c7dbc65112ed3ed6486892c9f67138c2cc4fb192be0bac4634faf92a6003c006800b01fe0c94431887f196e39f428689171b16230a7d6c44b0a953eae07f8ced864a218c43f8cec9f531b94371806e9f4f0834308832702061f2a7d2c06b00d21bf27d1c38f06353e862a08d710cc12fd65fa84609f3f083407f843f08aa3e76462886506513e6e221844515453e661de83bf00dd308e3d187a10c9a05e46114f9791623e5655883249f230ee41dd8f909f273e241924f919b4a01bc26087a09f1f362c2dd87a50f420ee41dd84c100dd3e3649987929173141406888b90a493e2e49988dd0c5d3e26441885c9f0f1c043a84f8591ce19727c1c32515b72b6c42e4f818eca0e1c1c6828307913dfe1c382830719362616c83a71b113df61cb892a96831cc45a087729ef70a6c0d982489ef32e841c582ab1bd13dde0fa864c9eeb0eac0d183da9ee723744298f718c623dbe3ae830292071ecc4818b389e8b3d143174f6d8c1a0b744134ad383ae2b4a7b5c3ad1ed31b4c3c94f678c1a0b7444145398e121ebc38486070d8e250449f894311ba34045bc8909162618bc5ed8bcb0a721e443c98f0f04f206ac25581670fde20bc55381e09ecb2ac448683250646184407b8f6381f62a927b0c30516b2148a085c19102152b0e3078ac29ebf191432384c49ebb17645f24f5b8a1a3d6a737c34b1cdd3d6e2ea8c729ea317745f24ebb812e024475d4f1b8dd61e82736c5d90f5939ae2ea8a6c98f3141c2c243e98e022eea1ccc399043e28841f48c7914462ea428b895913920e7416d8941127e214c5bc88691a621e4c798836906d616842d485ab0d661b1c35b824114361f3c3f78a1d1e36287a63cc3e91cda31e4735893298f326544ac89c9073a0b6c6988f310b5216ac5628c2f10d625041b58f4316a2061c5504af181a231e457883049cdb39b43d843e9932a25644e48f5b14463d441f444db835a09b412543e9942e26544ac89c9073a0b6c3d88941127e214c45f8b7910d234c43c98f3106d20dac0ad86cd0d8e3b343e787ef0fd615f40998805105e209c0dd81e30f962c6418483e909b6154408b854314313d6e4ac89c917520e7416d8941127e214c5bc88691a621e4c798836906d61b34363815b0f9e1fbc7668805105e15f441381bb03c60c0c184834d09b5355e387843b1aad3d660d881e299ab141466a4f519ea23d5e49f8ba89ea30e7416d8b7910d234c43c98f311ea20dac3668f5582b63b327a9c187053a2a8275cc023004230445988eb912a9205640a88c49ea3176c2ec839d05b634c4798857b0b4a169c1b58ac510da2a844a28f429e9f092c14987269e7321b449c44db826604bc06b439986ce0e6410f8a250f763ce42e985570ada28642ea84db14353d365af887c9e730b6c1c887b11282214c2b8856313f2285c633c34518cd23562828a16843f0e6446a821e89b716d43d087a51b3e0a3c1e0816d02e6165c30184db0a05235646a83431e7138ae2838e2a9e733ce460c887291ab0b6c4dc897d13da0e442b885630aae282c5328a711e26175446a4bf997f217827a5cb590a490e661cc8a2314423d2670a8b4e9e8f22ac27a485190a22f9c664439986860b6c1cc4f4595c6207a787c0971e1d3d0e38887ae96ff1bd45bf4f41881a214279fc40908b53cf601c80350a813cee283890e9c9b13d402d88ae984b16242c18133025e167c55c44e186962e6a1cccc2509c20e62468c7ed154223442f08507158a1024722c59f0a410e661a182db151e26e44be89ed07221dcc48e891b177a21a45a38399191e0c141b5836916a21ebc0e98187014a055c14e80790fda2a843e38843103a092c72a8136984b0d0c6128f391c8a1ec2612ce59151d13866128773137a27c4726839110ee21d4439885310d22d1c1cc8d6b06d613841b44f398722392a79bc97314ed3cd606885249c9b0e447264f338cb61d6c29e4f31873e3cbe36787928a732f2c363853916253cb6174836a9e57184c103865c97371dd45cd891a9e530fc4259842c9cff1d8c73f4f279de614ca792c24b06d13c8e21f845a9e4314146394f118a0e148221bc4371e213c7e05181069e3b3bd40d24f1b903a210c30c8abf0d5e123478a81d10612032c28d8137104e01d475fc1bb1d7d3c66429830489c32d443d781d3030e0a74550870509c13c5e25985989e2b1934328866d08553c4e1a48c66957b1c6c21e8abd17c93c46287853c9e1f025439a4f0d887e29d2720c3911c813c2e5d785989def) (q (ReplayFast.packedGroup 6 0x149431588829fdf1754431887f196d3fb63038cee9fc3003c006800b0ac6245a7efc6d11fab16a43c84fb785361fca7d8c3e108f93e5643283268a9f152c2a7844a9e970cb411b4d0b8e06183c6854e018e12007265fc34d15e10e4e007800d001616742da88c30a0e148a032c70f0bba1ed2031c00f001a002c7ea8065124e1f5448e8b551fc225ac0318393197e0f5c0d18fe91fbd32fe007800d00163d2a033c3d902be0f52031c2d7001e00340058063003a3f5403289231212246c5588e011fda0c947d88fe112d624745dc80670ece25444a5802f005a3edc3988fef154232fc4bb86510dc21c0c4bd4cbf9f6e3e544a5801f1d4232fa7dbc00f001a002c031801d0ece00bc01686b30d923eda1c9c2d7001e00340058063003a3f5403289231212246c5588e011fda0c947d8839312a2252c00f8c890fe63fbc7ea8b4b00c93fbe007800d0016018c387801c9fdb0aec6f287349c033f54032891b15620b5c191821105ae003c006800b1faa019448d8ab1064a3ec47f0896b0726249c3ea8925176a24745aa8063003a25444a5801f1c0224642ac855511ae259c27984f115422b140d180cf07ae048c0b384590a51380616b8fd500ca246c55883251f623f844b58393124e1f54609891d16aa019c4a8894b003e38047f48feb19121fcc2668da09fd712942538cd89fd33f9c1eb816102ba32a27f3c16702c632a27d8c00f001a002c08280fb1fbd3d2e1ca83a51f61331e66383d48727003c006800b1faa019449387d500c6007416083d5001e0034005839307463ec249ec2bb1bca1cca033c00b001e003448a893d118e0bac480806712260cd4032891d16f23d2c5534d578bba355a49ec93d1fce24cc5d680649fcf3d2c7e8c3970f2524f67a5832d1fa224745bc8793071e0e7449e4f95801e0034005806712260cec7ca4fe598be1e4a7cacf9501ee255c005800f001a040c7f1c55912313e5603282d71f2a246a7f0c00f001a002c0338913005e00ac299859d0b8a24547a58d249fbf24642ac89569f732b140c48aa09e97003c006800b00c600743b3802f005a3ee249ec93d12bd018e007800d0016018c7a587bd12293d4e0ef83a306053d2e031802f0056003c006800b1e96245c2fe85329e973d2c7e889270faa246c5588b47123a21a45de8b791faa003c006800b05ae25444a5801f1ea6231c1758901074e31a4553832506460c0c1eb81610b521ebc5a88181053e3f6e13d87d09ea725444a5801f072e1ebc5c28ee716a20dac1b483d702c216a45628f529fab003c006800b00ce0cec4894faf9bca1eba7b2c25d0d513806017802b001e0034005850d0a0a230c48b85bb0a65018e3b3802f005a3f8448d8b4700c625dc32886d9193e25ea031c063065a003c006800b1fc2246c5588b47124630b448e8b7917720b5c4a8894b005e00ac700832506463f5417589630f621ebc5a881891bca2a847b289170a663ebc2ce8b8512293d961968ab10646003c006800b1f960cb44a8894b001e003400f800b06ae235c1078e9f1ec93f567ef8063065a003c006800b00ce24041b08fd5046a19dc4b58967081a181c31786b30eaa13b422d86591fb53806007800b001a018c7f0891b15623f8c49387d5168e24745aa832d05ae00a40168325193e0c8c488820d0422256c11c82b707b20f541c78fe506ae24041d38e0112293f960c0815f001e0034005806712a2252c00f88d706c603fc175891912c615342aa87b1072625ac4b38b5111a13f8e19682d704060c8a7f0c063065a01927efc063065a003c006800b00ce244c7eec7730e022d2a7edc43515622d1c007800d00161d9416b83250f6a03d42e9853b0a9624627eccb790f222d5444186270a410196007800d0016019c3ba891280c7003c006800b00c624040328fd5122d3f5e1048aa09fab003c006800b00ce244c017802b0a6616747e9c3470eea24745bc8c691f5e24527e8c00f001a002c033877112250196007800d0016019c489806312020d1c032838f074e24543d186db12f63f3e6508772991b07746464fc5833606541c44065801a002c00780631202003c006800b00ce244c1a382d715e2255c007800d0016019c48982d7005600a43ba891b124e2ac43ea832507ae03d40cf812880c7019403182eb127a258c1c783c71e963ebc4b5800f001a002c033891306760b5c4a8894b003e1dd448e891b124e2d544348b4715621f546d983690f5e2d446ca832507ae0f540c3829d036602ac0aa826b15422b1420188190b3e3b527d7c02f005617142994f4b801e003400580671abf35b44894d47975a21e2414ce5d10520782114c607041a365442e8861177220e46168ae90c5e08a4231865d0d660adc2768d46902b182c3068ac0823f07742068b15060e1d6c7a540678aae0b5c007800d001625bc6af89151f5e158c4b58067120215c446b811f12ee15b44b3840d074e22e208fc00d0016003c03389010ac625ac2b888d701a225bc2828faf0ece00bc016864f0cda19bc4b388c9008610fc07f8455102a047a5eec7830c05265e4cb830480cf357c0338fc512ad019e2b1896b12de019c1ac8505001e003400588c91f5e25bc2b68f9f12cd019e005800d001e357c48a8faf12de0b5c3b38067005a24f41c785630ada25ac4b38fd1125a3f3c4bb8bdd1e293f3e2828fce9fa3) (ReplayFast.packedGroup 6 0x8fc10183571fc11f4e4dd800f001a002c4b389130eea249c3ea8fa307ae0464485855512de246c558901707aa347c13b8c13123a2d5446487d3057225ac8098e2f0ade255a80cc2050f9538be28289bb12a2252c00f80ff034232dc194854109aa08143f98e2f0805405e007800d001626ec172832501ee040c4ab855d1231404e007800d0016259c48989bb0eea249c3ea891d16aa3fa42aa89189f970b9428588829a3f003c005800d0232242c4dd896712261dd449387d51f460f5415b900d12fe3fc4101851d1f951f4e4b3836112be018c015802d0ad2347a28ec029005a19dc11c41199376003c006800b12ce244c3ba891d177204643e9851d08163a36303862e8fa7003c006800b12ce244c7d1811913761dd449387d507aa24745dc8273162514764dd800f001a002c4b389130eea249c3ea8fa307aa04647f8829707ae24745dc900d12a2007c28e8161158a21243e982c512d608747464ff1801e00340058967122626ec3ba891b15620d844af8d95118e24bc8094119801e00340058967122626ec3ba89270faa3e8c1eb83d512362ac44918c2d123a2ee41b089511296007c13b811902c212bc3f58c89105a3fc4194832303021d7417282e30f96100431981e104460ae4231845f09961fca7f8c951023212bc00f89bb001e0034005896712261dd449387d51f460f5413b83d702c22b144568849124630b480682970fa60b144b58221081a258e231845f099613da08cc9bb001e0034005896712261dd449387d51f460f5413b83d712362ac44918c2d06c2257c031802b005a405428e840b09521b44231891504423fc44ad831912c60d5c17088d702320c9228ec00f001a002c4b389131f4640544dd8775124e1f541eb83d50a3a1f4c48b5015801e00340058967122626ec3ba891b156224745bc836112be3654463879520273fc448a47d392a2007c3e98ac51092018c015802d06c2257c18c900d12ce0a5c162821b202315941b247d383461f4a28ec00f001a002c4b3891313761dd449387d51f460f5c48d8ab1123a2d545dc89511296007c20685290a4205743af850b0a1214743f5832303561f2a7d1c36112be018c015802d1f45403e0518ab8a01b26ec007800d0016259c5a78912a0170ffc55c5009881a31ec3ad852492cf003c005800d12ce155c48c4967801e002c006836112be018c015802d06320d6c46b8359119226ec2b1856d12d6259c2828f9ea00f05242ca4ff180c600ac0168fe3876e0c6a7f0c8d71fb703fc1944fd3880e14824ddc36112be018c19689ba9f9b16843ca4e319c6203527cbc5070b42148a77ac86310fe31ca724c3a31c913b761d183031d6f09cc1ea439389aa196a1b0c39312ae002c007800d06c23f8a4bdc7d512f539de15983ce9ba70e9c16c832f12822514429885f0faa0c0c191821d193934b62d085d51a590d861c989570ae20d826bac71d0f6d32761d383d49887076475b4bab874a39da45cc77517560f5a1b0c39312ae15bc4b388b912d6003c006800b1226141416c832f12a2252c3ba891d1236249c5aa8ab118261f541928fe9020a0d8476e8c4307ae0f540d28dd31de9310e282832f0eea246c6098edd00160034007891d16f22ef45a38ab116aa249c3ea8fe905b20c940828c9d122a25444a5801f071e0e8c6ba8aa1158a10246218cd89dbb177421d853c9aeb0cbc3ba891b168e2ac4663c2d91f5d0d86005800d001e22e44b58913065e1dd448e8b79177a246c5a38ab116aa249c3ea8fe905b20c940828c9d06c2245264ec2d9065e25444a5801f074e1ebc5538c6906062d446f285a91fb50d8617b82d9065e22e44b5800f001a002c489877512362ac419280f500560e4c4ab80290c0204a41b0821b0bfa041449387d5168e248c6168909123a2d542b789670f7a00740328c9d0576331c49e4c9d9fd225444a5801f15421fcc3f08821008a06941eb83a3158a3fac76e497b865e327245cc3930fa715944ab43938fa6002c007800d065e0b641c9891312f6245445c89170b3a35d2745c4070f9525ee005800f001a0cbc1c989130fa6167416c897b071e1e943d487bd0d6600743b9891d1246246c5de8909168e2ac449e83251fee03fc48c854d12d603441838e8b12a2252c748c7b116a22fe2745cff11d161eba4bdc2d9001e00340058af11aea245a3e9c00f001a002c1c98913065e1f4c4b580d112f6230c2838c6a92f7002c006800f065e0b641c989130fa625ac45c89150b6a034443c8af11d2231ac48e838f07460e943ad85050a122d545de88f3123214a418385e30b2611cc4bd8555121525ee4a8894b003e3a1420489770fd63bbc3e587a912f606b4359869691730e9c57847d38016003c00683931fa6244a1c9c2d9065e003c006800b0aae25bc07f8fe107261f4c7e643938aae25bc45c8fe101a203fc16c832f200e3e5c1c948b98aae25bc07f82d9065e003c006800b122a0e9c2b1856d12d6259c3e9c0d10a0a22e4182884f10ae304c5da87d2a00f003c006800b071e0e9c48a87bb0f4940161d382d9065e0344801c30510a624cc63450018ce63f1a7c2c20d1f091c5e38b87f29fff0c947fec1890f613fee25587909ff3029409a4f2f875a3cba7fbc0fb06493fd620584a708b53fce3ba8ce399c61502017c02f005a19ac329486f8f9e21ba7f8cb550a0e))) (q (ReplayFast.packedGroup 6 0x324c3178d1903be075c1fe84ab139608dc101866107be2b0464485ab0b4e276c4f18533016e165264bc9e708a227cc30289eb01921af46494c478ba62e546234c95813e027403090750c7618fc3a94c4788a231fa343c5070b42247448d8b7911022d1c3c885830d0e1eb2563cb8513a5221e2288c2f13e51e1e0a589d288a31144657469b8d6e330a228c45113ce18644f5869b13de1c0c030807f0c3612643cb860500fa01ec2b1855713b6277c2828887087e352c2fa859320dd1a6e22889e70c32027c04e807d00fe199c3df87290ead156e2d0879088a3158c3c389ef0c4a027c04c806113b641ec34d89d70ab619cc228469b8f0e27bc34d867513961e0c2068605013e027456387550d6618bc470889d0aae15c44ef896f138d2b1e34d87830c0a1c04443c797013e026c2ab860313be174c3ecc5051a991a6e3c389ef013e02742ab89df0fb2221c34d87bf0eb1221e04f809d0f7e1d5a3c3c78720f9114622883f708e11e1e3c389cf0f2e41fc3d086b30aae277c04e80990e121ebc4a089431a0224245e88bcb167210fc10189cb13ae19e41ac823c8f0f18943cb8605013a026402f82f7188e3254310888703fe156c2a88ac713ae276c31786331af61acc0ee89f713961e843c38783047d32564f580c91a75221e623861f192a275c64b8f8f13ee35ec4434f8f8f2e41fc3d04c978c42017c17b862503fe01f43598d191f1e272a64ac6250f2e159c22886790f06272c68c86b30d8e325a623ccaf188e15c44e34c4780c21e5c3128c952102276c20688e116be03442928505188d3e3e10c8f8ea103159c83a8532992b23845af856300ba0bdc84089d70186276c079840d0abe325429250818ae6159c079402980520f5a83fc7bb20fb14e44fb507b87e610c283cc14b0b3141de68087c8a0eb0fcc2165073977222f2838c3f3205141be2ea89e2a0db0b84758506b9106217457050698a1a388c28e50678b2a278a5c8cb47172141965cc89eea0c72b14830caa120bf1c743d7505d8dc6107c35384e707f5416e35a8690a0b3216c522505782ee313c00c80eea0ab097c357504d86320c540ba904ca0a70bac18a905187660ed4037504f85da187418c83150c9a193c0ba84c1209b0a3c0374ac98c421a741468ac91595412e12e838505661aa27e4c7910f2a1b341d08c889e671d941c3838d02f20a0c037453d962e304c799853d0a861c6c3ad850f0a223f22799cb1718263cca0d8c27b05fe016c644888311fe18a40d886d50c2a2b02824c3ff0a3e0c2c182827b035e0b7c55c50478c3a1942822c4c302f201ba72dc5131cb5410e1738882a08340fc2e58da3176e0ee43d1503f8f4a1e841dd8bb6a07b1b9c1df87a49edf23744298f6f0c6532ee3688cbaa0771ebc5a8802d05322a8281cc027004a18da81bcfcb05c61f2a81ac05b11fe1b527d9cfb30b2940ce4e38013002a004446b4fed85b23fb2818c2d9065e0c8a076c17501d940be44d8a3ea05b11ac6274f8f813a026411c8789046d002e0058f8e9f23002c7c84f9980163e625bfc00b16fd3ea60058fa89bdf002c6f74c238016308a1e6c00b07993a8e0058ea29ceb002c73a4e0b8016382a702c00b1c0938460058e108107002c0414d9180163642040c00b010100f6005803c810b002c042403f801600fa020c00b008136960058da497d3002c5f44da38016368a565c00b159537c60058df09b37002c6cd4c578016315a628c00b18a12ede0058bb695a3002c5684afb80162bea585c00b16152b560058ad480df002c03746e780161b9a567c00b159d3a6e620891b05b23a6a815c17902de0e226c4c3311b113f067e08ca8955b2ab47035029898210b2813c5d50f59409648e8bb91d19408e2598496a0432ddc3da501f868e0c1280ec16d0299406e2e28cd0a02f0a041305015881a2d5a6b7c5d51add404e37987a2a01b05bc0a74b6d866a0b645b64ff18e0a2f227d1cfa312260cec5a686db1c013f8618b831b06b207ea7d1c00b0dd222a437383bf0f76368c3d24eeb8a0a33a274ac5df0f692b4e207840715a538be0d386028ff32cac22184810ff108963038bbf125236dc1124b758a82135429f4929962624a45ba42259ca22a841128277158936de1058e950cb9347e0c1811c977f076c5bac1d515712d760eb82dd060d26ee06889ba8e771cec30149bb881a2d7408f497f8746077c18549778b3a31a22ebc0fd0bae39f24b7c43f081a3be24a5c043129525ae1d585a70f29259e2ed87b092a714344a9411f83ba047c3ae8b1492bf0adc3a9495b8802182c3194957856e0f524a9c5d50a7d25465df84f6929710e422f47d38c0e197228ec5d50f610d8628285408233184430987ca80c7164c017c4e90d4d00b60c187b080571c0c16183a71b6d00a65bc8874803f06d40d58302801f0a5c1ea400d8c323baa005c06312a600ac007800d001600b41b0895f1376259c489900d12fe00a44bb831b071e007c4ad802f0d662dd44978914803f003c005800d06c2257c031802b005a0c6c1c78967122626ec4a8894b003e1de4491891b124e2ba455887d507aa0f5c15e82b9041a0c8c3ae83290cc219740c090151fe2135c0b084af0fa100a6007800d0016259c489900d12fe26ec1b0895f005200b43ba891b124e2ac43ea8fa307aa0adc08c890b0aaa25bc3e986770a3a) (q (ReplayFast.packedGroup 6 0xfde1fb844a8e5b06c44fb8d730f421ef467d45ed8aaa147e18789e708a227cc06689db0c0a262c047894f13be14143b8891d1246246c5dc8b55185a2ba46098b2b0a3e275c58a8c7b081a10fc639827b19b2149432d86610a823fd40b2829f1f71147e28f84511ac9147e18789e708a227cc06689db13be1dc449387d512462ba448e8b55036227dc6b98605011e253c396851f0d661ea41c787e5139e3fa41ea82771116336406f84af01921fac02d8685105a23fc36b85ed058619740d581e09117147c0d889f71ae61acc3d4838f08a227cc06689db13be1dc449387d5076e274c1ea8277123a2d547f486050a0a222c1748882911703344ed830f13ce101c20781b113ee35cc35987a9076e274c22889f313be1dc448e85050c0a262c047894f0fd6410c3e547e5836227dc6b986b30f520e3c22889f30fca2db2443c27707a91f9618789e708a227cc06689db0ee224745aa85050c5a1494068856f138d147e18789e708a227cc06689db13be1dc448e8bbd16aa2ee4302898b011e01f403d894f00fe18bc589840f080e0324310861f115202843f28edb1f822b4c16c851f02ce0c123f2c30f13ce0324310861f115202840e8845113e603344ed89df0ee2249c3ea891d16aa262c047894f0fca272c7f48bbe8fcb181422889f3019a276c4ef877112462ba4282891b18262cac558809d0132023c4a7823706ae271c65b80ff0bbe2a94445472d80fa072410c45ed8d661cb43d4838f07a9037e3b88af30c650336030830f198601ec03e807f0bda278c18789e708a227cc0d889f71ae614cc06687711236304c310861f1152037c4e385610a9a275c4ef843f0a1a115234fc6db19a117b60d889f7061e35cc29989e7019a188430f88a9016e16542cc869f08e317d43d0430f910e250430c8c9f13d506f6050808f129e04244e38aa503420f5a0d8c45113e6317c0de861d0c3622a40d885ed061e018403f861915ae23aa0dec45113e606c43cc87e513b6167428289e700c22d5c20689d720f61dc448e8b790ade271c63789cf16aa148c06181bd0ece017c3ca8791071e18b418d847103f51f9646f81b08abb052c1c5454f8d7a18c20dec61d0c4234cc4f341b1988e11444f9807d00f601fc03081b10c32186c30e84991152164c4f1854f13be06f44e387e513b6037c299833b166e15723f2c50d0c36187445480a10c3227ac22889f3011e253c2d0833b0eea31ac48e8b5516f2243c66c8fcd0f2212b47f382fd0d8a38c20dec54f0362186c30e88a908a227cc3b3809d0132044c0de832d069a0d544e789cb03ea08fc18c867101ca15d20dec07b00fa01fc62380610362186430d84990b26278c2a789df0a1a11444f9861d1152017c13189eb0f1a1d9c02e8775037a247449189db121e2ba42ae8533016e039476d82db13a60f241c5455d8c3227ac302842713ae10fc703865b13de1c0464a454f80f601f403f8c4700c206c430c861b0932164c4f1861d115215744e3854f037a15344ed454f88a20d044f941bd8a0e168430c89eb08a227cc3b38605013e02743ba8c6b123a248c06180d116aa2de457489cf0a423f343c88d3d095a0e3c13e86b313de0c6c31e81f50ea6272c3808f2b0cb60f7c65641b1988e11444f9807d00f6017c03f89e7192e188430f88a90ee2028448e8b5516f22ef40de832d130e3b6c0ff8c910a9e276c7ef81b113be15744e380d11f2e278c57289d305b60e74182455d8ec615740848fac836311444f98771123a2de47b58bbd16aa32bc068845113e61dc448e8b55177a2de47b58caf01a6141449188391316023c4a781b1081a101c56984710fca272a0d8c0d3177218144c5808f129e18bc31986c7036132be282898b011e253c5ae8ca90a4a16ac2d48fba8a9f01fc03e807b130e3b6c02f8c970c4207fc648845113e61dc448e861f1152311c29980b7016a16544f1854f195e277a2a7c61f0ec6153a657c6050a1a38b2648c9e708a227cc3b8892315d224745dc8605013e027404c806107fa41d4317863308d61acc36381dd13de272c6488752930f11444f98c970ee224745aa861f0c4222a40308caf130e14cc661c56120e9261e30f86211152279c22889f30ee224745aa8caf16f2311c3c6876700fa01ec02f805d00fe01844ed907b198607ec4c34cc388a227cc3b8891d16aa32bc5bc8c470f1a1d9c03e807b00be017403f847103a2261e18d838f078e2b947e689e288e311444f9877112462ba448e8bb90c0a027c04e8099173a324c58a89ef0d6611c20dec9e708a227cc3b8892315d224745aa8bb90c3e188445487670c0a027c04e8099037a261c657831903a22e74649863313de1acc1fe853313b62c54238c9d70cee11c466b8752995f311c03e807b00fe030c05b80e50b2a276c7cb89e2930f311c3b3807d00f601fc4c3898313b6030c05b8f9720cd06f64f3845113e61dc44918ae9107224745de8bb9124e187c31088a901421a14302807d00f6017c03f8edb03fe32bc36886d31986272c1a5898d03ba18cc6db824d037a0f7c66241bd929e023c3f5898b203206f2126cbbd16f20ebc6f5830a837b262c047894f0fd632243e5883b05ba09340de4cc3813a026403e8219046d32be22889f30ee2248c574891d16f22ee430f86211152028462386051316027404c808f00fa01ec4a7807f0f22) (ReplayFast.packedGroup 6 0x118436789508fd30ea43ba892f124e09dc3ea83da8f3f16a420485208efb1e5c4f9877d1ad91e5e2b8805c8f07374c3d8477d80ba177c2ac89de88270cec19443f785761fa21f1c50516ad04e61a8877680bf3f64209405d80ba017c28289c7013e027404d813913de0f8c30185d307ee1eb4380875719be017c4e3898b011e253c2b686670cea275c4f389cb12de1cbe21f853d112d0fde02f809f013601741f186030ba614144a088bf175a31fc2b683f687c7271c3cb89f307c6351c4a043e380ba1e5c09c89ef013227dc63f859d013e027448e8b7916dd04e604c89f700be017428289c7013e026c047894f027227cc3b8891d12362de45a38c130c6e0d4c3968b990ba6180c2ce87910f2a1b341d58ac507c504e602f805d0a0a027c04d87970ada180c4eb85d31ab5017602f8505138e02644fb8517019201f403d805d00fe04e42d585a10b52278c39789f30f7e27bc1e78799139e1e0c1c7839713a60bac1c3814b01de0c5c3be87688f070ce407f80c91316023c4a78f5716f21e4c35986c70d9e279c56287831eee272c16183d510ee21cc42f88bf069e0ca431b8fd68f330ce406883a705b21e1e56d8ae08e5f271c1a9809913ee04e42d485ab00be14144e3898b011e253c3ba891d12362ac460980ff0a821cbc1d487eb064a1d7422190368e5f02644fb892f0eea249c3ea891b168e023c4a783d504ee2b144c5808f20760f5a396c3a90d9e24ba343c0d1061518de07e85df0a7d182e26c8eac869f304c5a38b92831707bc18d41398c16017c28289c7013227dc047894f069e27bc3df89f306a621e4635891d1236249c06380cf16aa2de45a385210f2a1e445c284ad04fa1f3c562881d0272062c1f1c98b011e3d44830418b81fa177c016818a869f0f8c1a789d70ee215b44f9434f87c601ec03e807f0c16278c02f8505138e02644fb85170192114c3b88d1513e6279c3cb87830bda18dc3c88933116a20dc2908c7d07fa273c32781f503a2272c021834f181918de06480610d661adc4f5864b08561254689859287c7017c28289c7013227dc064808f129e2474491891b16aa2de441c8c2d15d2304c291852118fa1e543c880cf07fa12b44e7827d0d661b1c02d89e7111a19440e881f513960f8c21f80430a82118408b872e87c7104c1f183df1ac1182e02f85d5013227dc28289c70c16279c31b89f30ada1efc4eb8d1513dd18de5ca88788c1702644fb89c700be14d42ea85050a2e032430589f30aea1f0443c8669123a1a1c5aa89eb0a421b641fe864a8c17017c282856d0f7e275c6ad89ee80bf277c02f88128bdb250449f88b516f214843c883fd185111465e98f9680bf271c02f89e706a633dc4ef809913ee01f403d807f0aaa275c2068779123a248c48d8bb916aa2de46168b4708a21b44369888b0bda2adc30589e30b423c42305c09913ee277c3cc855513ae10345aa86d10da617b435e89eb0d8e21a44c5808f129e16542c9812b092a182c74285250b561e3c3af85090a161fac3e581a9035a22a41b787868c172de404c89f7011e253c067805b0fde22bc41789511ce207840d481af1152220c0a5851b158d17b63ad860b0c1a32b42924451881a31ec80487930f2218dc305860d0b5209e4656405f93be15544eb89c70a2e017c228807b00fa01fc39685ed19ee1e7c4f1876f0f3202644fb805d0f82222c4e7859511d61d946018365062e02dc07748eb819216543b482eb1afd222e3ba891d177a2de45aa898b011e253c1d381bd18d22a9c20485ab20911e7e04c89f70a0e1684064877518d62474491891b01a22d545bc8839139e14847e6879107fa10241ff827d0ca232b40e881f51396010c11381b7036a24322f6c799013e026c2f6405f871e1cb44e3876f0f32277c04c89f70a2e032403e807b00be017403f8d4f0f3e1dd448e892316aa2de45de88391f9a1e544f185ab0b52178c2aa89d71116273c47589ef078e0bac3b485951806052c4e583651b36010c10681d1044d23ae3cc80c900c21cac35b89eb0b2612542158ce09117262c047894f209206f23cfc38f0f3d1cb6396838f1a9e1f96359879f813224bc4fb472d8a2e1144359876f13be02644fb807d00f6017403f806118b627bc36c892f0eea0e5c1d3891d13a6273c5bc82eb0f2216844f185e315ae03bc69c4451938e0cb41a68355139e272c0fa8caa88970ea41ea41b1899a1364398409981321eec4f987bd036104a624a8592813335cc04f809b0c06174c225845113e61cb41968353138e15642b7856513be275c4ed87710d66026c04c891d12362ee45aa8b47182639f407a81290186402466989e68e5b11444f9809f013635cc2f6ccf70c05147e3038c7a88a3158c4ed855713be14142b889c70ada275c22586b3013e026c6b986030ba611444f3840d1d1a141466688d888a3275c4ef879f0dc227bc72189ea889735cc3d043f798e6275a187c7270d5106c662d89ee819b183c34940c9861e279c22889f3019a276c3b8891b168e24745dc80c90a3e06c44fb8d730c0a15544eb8c7b0d661e843de9064837b0d3457880d117d503262e9851f061e279c22889f3019a276c0d889f71ae61d8c302807f0ee22474491892717722ba43ea85ed13ae2c5463d86b30f520e3c1fb854b0192188430f85590e5a22a44e3865b0cba0d4c21c843d0379))))) (q (q (q (ReplayFast.packedGroup 6 0x403a55cc37106da0b9c17483a1073e2ae2817c7130fae197a812cee906d140663848a70a02f079c18a500d8f4a1e84378c6f11d9540268178a189ff30e5c5c28fd107ae0f542d285a7110e2b1481d425b84b6004a7facc9f14dd3f7e1c789d29faf0eec1dc806e9f8311d43e84fbb83a22db268dc3151a360c6a7c8c7bd1f212bf63048cb10d7a2bf27dcc43f0baa2942443c27d110d3ade13c8eb6840b0cdc171820506453eb649f88691b653ea612983849f3f1c7c390801095932b2430f862111912b2635386af055a1c7c6ef405d80ba2b227cdc05d20893cce02e8f329f3301748264f9580ba414a7c8c05d20813e3e02e903e9ed30174827400b80ba002a782c05d1f213b2e02e8f9896ff01745bf4ec980ba3ea26f7c05d1bdd308e02e8c22879b01741e64ea380ba3a8a6c5c05d1b15382e02e8e0a9c0b01747024e1180ba38426c8c05d1b21004e02e801280230174008401580ba00526d2c05d1b492fa602e8be89b4701746d14acb80ba2b2a6f8c05d1be1360e02e8d8298af017462b4c5180ba31425dbc05d176d2b4602e8ad095f7017457d4b0b80ba2c2a026c05d009901be02e806e8dcf01743734acf80ba2b3a75fc38b070a064c80646ab936a26e44d886d90d553ab602e85bd0b7201ba096c7eb025a1fda2a7c6090a9d39f630d861d122539d602e8f990f463946146831a9c93017400a8ec89c8701740fa8f770c9e13048264e31962e2ac46628dff8eba0c9a67dc33b19f61dca6fac05d20a1200640088229bd7017437386a88e7712242c947398e721cea6efc05d002a3b2a6dbc19b1be93616198820d0c0e077431988d915620c8a2e3c5330ac210b22e1c05d0b86171c0374d7f9a061f4a6bdc05d002200547d14d738d5e1a9c15682609ad301740098011002a231a6b2c05d207a1e826b0c43f1c0e35c42a14491803612441314d5180ba123403785b71a9f04f42ca4d4d85e60bc44804d478c0615542814c0d8322303269dc171034d34e635b8a329a67066c6894d27881a116a691c1430715348612b86a89a3328d451885391471344e0c98594927b0e5c7e6492199121fac3f9882d124224f267dc9270faa246c558891d10d22de41cb82e1170a3f447988d9506d60da4257815b0d6e322400781b31e0933de2c38583030e3fe2670c2030fa5337e45a8cd899af065c0604cd38d6613b43a74ccd927e1eba195c2e10655330e76b8790995f1d4413f82ce995b02c409a4cab8f5e306c7e84ca59a4e31c264cc0a11581325e0dc824a992b10fc3898d849923017424a848d0286052c0378ac9010532363898a3298ff3b5c7e84c7596f23f42637c71300fd318e2068c47887e3612614c2e1144d30961978324981b02ec0a64beb98d228d25efca35145635ec5144bd38a12075c55d4bc58a0e2e0a5dfc05d00260054008891497270ac44ebc05d13ad087e10d821e8907187c2414b6f86722b824f9c2d913e51c9602e816b00dd1c8e391808b0e492cae2838c2496471d7481b4b078c0e318a581c025177d2b4e0128ad295e30cdc7cf4adb80723e6a1ccc2f707312b1e01b8e508907120c82e49f7869632324f9c333194927be304905a93d70d0c724452d8c1e14b24f3c62120a909c61388ebe8c7f18fc83849df837e405a085c0bb0215276e02e8bc493af004c73a49d3865e34824e7c2f10ed1272e4988384938f0d5c18c498b873a1e4a477cf9511dd261e2828c5c92df071c10c41fb837e07ea437c3b70f510ec643783b092a3030c18e494f84be1aa2475c38f1fc9237e5aa8bb91bbe148246dc3a90f2522a630681ab0c61225e1cf8f6891171dc446d891c906f40943b847e597be0c9a3cbc2d91bfd1df6282890c84eb103c5ab40c984ee09f41ed409f84ea0b1204ec38f03a20c5204dc6cb191102664a088bf1cf9023e5918b3880ff1ebc4a0860720ed018636d87a080bb01744ed8061160501f60b083d680c301744ed807d00ba276c64c807f013227dc03089d3072e01744ed808f129e159445c892f0eea271c0d1891d1236249c5bc8b470faa2e1428e83d5095e09dc766407f80ba35444ed406180ba276c030807d8ac627ca03dc3a719b50186030805d13b615944e38353169901866b4805d13b6326467d870101361efc4f9805d13b615944e383530eea246c60985f50efa01f403d807f1eb6278c2c98ae5092a22a421f809b0f7e27cc04c89f700ba276c2b289c706a61dd44918c2d123a2de4064808f129e01fc030825f160e1aa424b86b30fca1b642bb879107560ea44f38ff51d99026e41b89ef013227dc04f809b0efa180c3cb805d13b615dc2a689df0ac627cc2b089d70aca271c2e9809d011e253c1a98775123a248c48d8b79185a2d1c3d687010eaa1acc3c8879307560ea476684a709563c8a41bc09f01361df4301805d13b6158c69189f28f2f01744ed854d13be01ec03e807f13c6143404f809b0efa180c2b189f30ac2275c2e98c748efb017446f89da80bb02644fb805d0ab215bc4ef89d70a0a1e5c48e8b7910262d543cf877c90270eac3f4c5ab0f291df63cb805d0ab2277c282877d10261fa23cbc79718fd204e4c5808f12362d1c1a7905f0fe51fa602e856f13ae15644ef879713e61df404c89f70226023c4a787e1104222ac64481a507521fa41a88045087e1dc448e892312362de46168b470f26) (ReplayFast.packedGroup 6 0x42fc5098d0b148d43a651a8a27146628ac8748a10a2330c748658598a22f12cc1f8842aa22b29245458a8f146e0b6c35b9064a227292451b82db06d54446148806ea21f292c1cc8a38a21b28fc1cc8a2ca2171adc5375109887e3be2883ca8b14b229cc882cc9f087e340c29651039d7a2552880ca450d6e291a87fd0bf147e28ec5098af113f935865318a5d149a28046b08a64a17702246c390ce9f673c4c3b9891d12362eb44348b470f5e32346798961133a274413b8a4a99e70b6c6794f1394ce29245458a73146e0b6c2828b778c1e388c64f46ab8d56299c5248a8b141a28dc51182db073a327c5bb8f128d571dc470a891d1246246c5d68bbd185a2ba45a38ebb0f5e3234355827716672ccc4b046ab807214b435540bf8ed216542c980bf21f919fe33f83cb08463ecc0a590fd0b260dd40a183811a660ff41e782a50106106420e806f0522178c0e885d3217543f66c383f1010943ee4a090f991ba340431790b2992b2a145458a9314b229cc35e8c94a1ef2a3451c8a75141e1c4c3cb8d050f6d43d62f985f50ea943ce5298a8114da3584503467f878a19fc86783cea1e3179400a50ef80220072876cfc7122942e61a88ddea15f0834561467f87960f1421182b305560a942cc859302960dd40a1837f01061ea433f477b90be326a33fc3f308d20ff433f841700de0a440e8877b108a429633c90dc908b174c422477b8ce6403a33fc5d3215e178c422867f0ef61ec4852894103a242e2422c8450f6225045d687711e0542be2e987551a5e42ba875d01d0f5121163d8894111ba2eb43b88a851516211454750cb816e432a874c2e121cf141468550bd8c5e3d1457190bf126a3f4284bca87151a2114548501793461e4a4d5c539151d264e21784330032264a234c469097210ca4cfc4b90ea90f1e035806d078d119623283ef085d108e84c8d3300260f2c4cf90bd0845267e30e864721bd108e1e59099133e34cc0098fb306ea1ea46c385930ba6050c17882a505560acc1fe90e708461dee71c877b0cea26ac5438a8d15221ec435a90969357268c3d88941127e23745bc862f0f261e161d38a308ef7428c3d890d51282237485a442380361dec3c290170cfe108c03781eb05211e163398755097210b23bdc7850ef626aa873c3cb1f660dd43d490991b0e164c872c5d307fa42ba871ca5b151a29d45488d61141d438650f8d991255358607f8d60a1b7268c86d8a86a17b188486b499fa132006c4cf90bd0c3a191c86f80130292066c2cb8d87091a097c21586a90cd21c9a86fc2f1055e436612c81cea17b267c00d83fd078a10bc4f38593217a19e433990d921bb174c71c90d50f62250446e862f1346436e54686b5152142f685e90d98f520dd42cc50bd93ce42f286aca1d1502434664f8d0310b53c2e382807e933f006c00b899f0c7610c41e2806b1e16164a4cfd09921a2267c32386710cda19a486a8d8721ae004c0cd90d71a26004a86bc2b305561aa286ac5930ba6066c00989db0556073c17687b112822eb470b90d39446292410f8a36933f006c21883c500d6267a868c01b085601ac259899f933e433e0cd81930b2d267e00b899ea19b290c29c8a46a19705ac0a650c985b62fda863ca2d1466381c51450c58c1e1972861ca650a0a29c2860c7030c1e174285fca3f0a0a28f285ec5d3215d42ee67a90b99c7223746808633216542de46e8d01216642d671c90b0a1672a045368a53087e14b2858c633138628cc0ee8a1ea15f35b45f3ca8b150a2a4c64f8be7138542b671b87aea01f38e48078e3701be3b0a807c7af128223745d68633201d42ae0ee80dea15319bc84d50a7841a40ba80bc359202d42961ac8314a1472a1c5128a391b0b0b646c250a19282340432f866314aa10fc537509fa05e2a2284ec43f14ad38e63038e38a137085c0e75099811602241e7509797ce18ba84ac76d0ed1424e18a831b06ae03ba848c347211f0b64559508d877601ba233c467097210aa253c4a71d99422e0a181750715422655283229f8f3f1c4694d9180de12346c84d2385d61aa436e8df1032337d46914111855e0f3a05dc19101760442843c43f0a0a116c44e887ca10b07741a18226966f2cdc3e9508385e60e3238ac20b0e2a19725e9cb151d6614a45e98520a0270ef48094fe385d63f8a7d9cfb31b0e1662840c5bb1d461e843708b7f02da05d483fcfb30b32361c299507d8eaa1d3c150827f0cd60b3a83dccd90a42141c53550758cd6390a838c76905da0bbc020506f8ece0c62833c1e9161138ce0978e329c970d447255065873a262c79ccf3906d541861ce8ddc932f03444cb4b2b87fe2caa82ec3a707ad416e15287549d4f068c75350558eae1d3c14482cea0a720b43f55051892a35ca827c0150022004c48c504d8b3a3a5a69dcd3b0c0615340bb80ee965f0d540218b2ea09307dc7cc86509aa3179c6a850458e420b2c3a947178e321c5a79fcfeb1e7d338e2828ce30ee1410e2d08586a0831d2c3a18290a07f16542c98143091a01ba807ca9715093bb632a8611201d09de1d388771266250464e83d7154e31a413b903b02c23bb25e1c3d517860c0a6f6c3b91bd940f61a98a088de3315c37890378f461e842e68ecaa01f0e9c19782d90f5e250449f894510a6217c5bc87d506460c946348aa71dba0c1400f8165095e)) (q (ReplayFast.packedGroup 6 0x1aa48c491830b2a33ee2fa85f319f5460e8d58e0b04a24482891c1410b2941f638087211f3e377c72487af06a22d8a67dd07d0d510bd62f385952306063439e873f0c05071e21680b90cd218ec88b91230d4e1abc38f8ef704b502e68dc842d0c8e18ec235868322de10a48cb91b70a0647042f1876d0ed246ec0e380b9002217dc8e141c785ea33ec0e39189054e15948da51c18aca4702031c49300c5471e1709150a38b096c89d402f892600ba8e1d19f0b2205ec0378251058e0a428e0c7c10b2a180c0b49194a37f378c766516fa22e10ac89186a70d5e467c035801722de022439351bd82da35f28ddc76505da0bbc89b91baa3730f1c216863b08d610ac1e183c7236e465c8dc82ed05de46ee0418cfaa3731da42a6876ca32f46dc2f391970b2946de24985e50b2544ee3548b9322761c9a8dac04d06c608da67dce49002635a45df801d011a21c467d51b3966225728d8cae9198946be21f8cc4a35b29746398a4ca35701a40a0808304c146a65248a231efa2a3a8d3d05303c1469661b816516ad468e1708882a26311ac21751299ada29245398a67141a1414238c2e119d102d605a803c885b10b48988471225145be0a6825b09d2165a216c42d22de33e44d551a194c246468c88a68a33f1a9c15686ae9f8f00445df80131f8d30ee61d88b2a33b084c0e748b380222efc00988d3116600728cdca7514d228e45c38a0ea33307940e75197810e1c9c8c151958f82180c0c681a6a327178c3b651918a7229928c7c5e500250dbe1ce836ea313188412d86a8885b45e4216918922d219dc035806d0966456c2cc8ef7175e005c7cf86ad04c20b2c87a518d9dee12348c1918b8bce16528c1c13d028e460c037518988d61a028c3ce1517752bce5798b3ca30b164c0ca8598a3073a040405181a1960c6a614ca7518e6296a3f3c2d9185110b6235842c832b0654865442da30244c48948f29085a16640358baf0fce151c3b65181a1ca45ba8bfc771186e24742828bb914da29d44e18a6ea2df45e4894515b9e5210b425f8592a273077451c51318b763122890c011029910665498a25067e44c21bed12d0f2a31c46cc4373883212fc1e5837322b60fcc89c912122de191c8a5837d079d45263848713151124ee863893b22910df6152837d0efe1da28beced70f2945ee2f284eaa2f312fc2d88430a2ef38e4499893511ba23dc3178a8117aa2a0a8b2c2eb22c90e06333867308590dce8ad916f0c8e0f2c89c912107e60fc420c84bf0b6e01bc1c0876d0ed20dfc1b9859b21e245d615582a505211a6e5338a8b151e29cc34d8a928703178c2cd838106ea0a4415283cea2730fcc1f886af21ae2a641c0859b033644e28b7c4190b6245ba8b9c2570d5d45c65428a8b18de288a8b7c419097e45b62358432a2d713ac00a51698cd619dc216512183364482743ce8714d9459e70a8e1712362d1c3d78c8d193e423e8478a1ea2cb0bc40fe51338ece18848995163959a1aa28b0ca8b14b22a3c5398a931a7a24ec703515fa27e31a4863515d94ea28e43cb8a0e9e2f0bac78b515b8a5610628acd0d704ae1aa435784930e4d00ae0158a92a2232a2c5119111151d455e6349148a2ab2b441dc8ea280572a2c5118a8f146e1adc015437d86fa0dcc148502d8b161a9c27487268a5714ac8165153949234c451b5151867e2aca8a5c5b700dd44068a591010f21453e534850514e91a6e282869aa29b327c531514b9a62452651a8d3d1465451e3b9891d12362de45a38ceb228b327c546514382ee05e418d5141947e03fc4fe50c7a18e28d289fca8d14b629d47038a90a27b28f485f8b56a277073c0414b6596ca336289cc4e9002944de55a89b7010144ce0608080a263292c5498ee1144944b65c28a429137217c5d687731492226c511505b8566416a211d0db0845448604481931b0e166a800ca6107c62a1233fca6914ea0f8c549442397722de43c890968833108c33f83cb083218ec32390d720021084699912109c6021489786670e4e1aa41be912b8efe2fea890d0d715ca40fc2ca808504ae0dd435482910e821c9a800c67f083218ec86b83cb084640040cd84e3225619b420d9120a25740040cd83cb0cfe106431d90d70846445c89984e9002a44b489750018cfe106431d90d70c8e0f2c211812915ca164c6898085091a445c78a86691c92316c00e4f179bea0c6a20cc3cb08321ea41dc83bb06ea3c5c0374419a26234cc1e59129226e138c33f8423227210644698915200202142e9912aa27334cc27185d31e5244cc2cc870109d20e0400a86af121644bc30287b7128234045fe8551209d44de1e5867f0566449c89951359442374c51a5131879619fc21183c5219e41e42c99131226613a400a85d3085e02146af86730e4d44ce35683810b3144c61598a99010544be0089120a25b199c3935123a22e448c215512b9ada3922894c593224f11ac79449ab950a26ac54951258682281a891c06d1ae544862e98d5ea23f244400e88c9222342bc85dcd03193d19fe211867f0c8e0f2c88890bb079d444604582ab054a361c83c859901060dd40a1841f2221138e00884e320f1447657290fd0b2541865248a8b15262a3c8308a36a213295450f8a6f2212282288dc68906d1442e8618505221543a6546885b1449342e68590e91459342e16c8399148a) (q (ReplayFast.packedGroup 6 0x16624ebc7011a2d07364eb81c90172447c7348ef723e20bc41b991ff070a071449881cd23f547fe2e983fd108b0e3c42291ff15162a74549511fa3fa02e48f882f113ae07241b983fd22b647e433b8253070a0e3c1dc911ea3ff385c48e8bb91c7221148588dcb0c65447e86a90a3153a447a8fec9d708d619ea8c7c38504b2463a8c3d1490f5945de5458a93153a2a1284dd177202d275e31d864723e2275c33580b905e21da484d8e6922321db28b7c1430791426e178859323f2361c129808b2135275e05c863b23e20bc43b481c906e6275c3d483b9232647e24ebc63b05e21da4323918722de47e47348ef713ae47ee2f290d893af084c3b685e913ad47e62c985950966050c037516f85e2094c879838504060e3c0e3916ea3ef470c3b951f5968e47ce8a487aea30f18ec3238683084a47cc2e99149230e00aa8f9c2f10b2616546c38143011601bc10b90f2a2df2a2c547916f152547c605c81c9223a174c7349079122624044888335186513863b482f309c144e689c806ea3c302e481f913987721ea2270c9131202007427088c88f07174c2718edb177e1e0c6ef511f95162a045198a1f221307745b64b8d99921c145c650f384a6073a860c22d0569372e89c8a249b5b38b448e4c49874e37720edc25f0719072605c837305d6076c0e484bf0a623ab46fa8dcb1e2d1cbe4f489b514aa25e45048a1f0e5e442261dd0f3150507260ed856306e6076c05c846b0a5e30ec175854d0aca3ca483c915b0bca174c77b867b0d021db43b488d703ce279c00981c9039a0c64165832d220e0fa415a48d78ba6235a61dc647168b10a478b48d79226242c46b891901fe36b20edc0b906e6076c25f8c49189e37d433686691742052c86043c59226242c48c83c51221119618d812706290f163b8860f1689076e05c8373078a447c218842f08d2119403681db0ce619e483c886f05d6479c87689e71c721c8c8bd8fc704b20e141c782d522920ad4101865d2262239c5bc9016953b2a744e14845950a287471b91e08ff3244c0418085010230ea0edd11f0862126c05c886f085e0dcc1e2907907fa44648f388450cee076c3fc917f23de141471c8be722fe47bc3b8891d1246246c06f91a517722ba45a38c13069e43a401289c30c5e3cf44f486d31b56418a8f7ca1918de29ba8bfca1718de298a3fcce3912ea27945428a61143a234c5368a8122fe38dc0d4877106a2248c5dd8c8b15d2177c053871515b614b20edc5770d0a279c5648913122e234c018808d10e2245448c860707c61dc428280df0b562474491891b124a076c3f5805b11062ba460988a70ff22c8a422c0b906e60f1488f886f20f20ff487689e7108a164a8f3c1490bce165a8bfca8522fe298288fc0b906e60f1483c82eb0c76191c8f386670cde19b478a806b23aa41e4175911923be16641bd91ef0406073c88f51efa29247ac8f6c7af1282340432f51eb94aa29bc8f4c43f1b4d436686c8012a3cf02e41758373078a479631d91192129478e574885aa3c30d445dd51df93ce02148eec6a7233e1c9a8b7cddd1266340456150c18c8e0bac33884251bea3c5c1c28ba10e4a095c129891311922444860801c878b0bac25983c51bea191c1c28ba11e2e052c392825704a643f2898ca8715222894840c70900fd02e605c85632262342e05c8d0b22de1eec84051db90be30928b7cd0b017219b462790e78f761e82685cd0b0ac602e2688d19f00c63442685c0b90cda199c323863b1e2a313c8b78d0a9afb2a445128a8d14ea439c5344d0b8cda445c62786470c7601ac6be866f0cce0f1c8ed87690ed6342a8edcd7d230a0c6a7becf7d143942be52a90af142947664278ab11b2d475e5328f7d142d475618d831506b603ba6bec5991dee35f28e9c7d51c81474632f8a8aa39f2e1449991cd90be365a8e5ced71709472652491bd98a62e1205cc52b017146061a58bba9a3b347489e4d97841a365a869c79520fb0e5c1d38a269e9344fc216c7950f22366435b8b85148d02e683e842d01721ea47a490d3220e44642a69116a1a741f405c87a10f7a071a725ce1523721dcc49387d521a6392c50950d38732392c508507d885a02e43d087a91e920e3c31d907d0cd645bc2148ecb21a62a3c38487af127e21a4889812b0bea1652869c7a9232e434a5b8c33b0eda1dcc3b4891b237a2d1c5b88594a1a71dc4031891b168e1ec42e9859502da44840378251159a37aa83ec7a10f523d243de86829e9319c421286691d96434c7a491b8817f38545a640b9885a02e483e86690cd602fc2a69180a30743a46819144a303441c7d9cca31f6502fe216907d0cd2460405f50d1951643445114fb3948a471c50f40bf817210b483e866b0cd2460c88b80bf2306385467c859702563eca8c1ca491516288c5338a7305c2216c30785051d6102fe05c842d20fa19a48c1842b222e191c31d83c7017d2d163898b4517f947060b083daa0fb02e483e854d23812cee59d8e70a38745245a551c1a0fa11ac8c0d1172233178c2c940bfa2320cb43b9891b168e1ec42e9859723021d9417680bea377030c18d507d88d641f28dcca47073228d28d5ca45073228ca69ccd391469460e05c80891b0e3bda83ed107038f45245e440b9a30610b431d81c7017219ac323907ca30710b40e3842905ea02e283ec06320fa) (ReplayFast.packedGroup 6 0x7f40e683f107e6018c2e982c71356137661783e99282461a163c1cd07e20fcc03181fd0e4616640a18ef706e6106c20f86830bca01bc00a82c709ba0de48f241fd839a0fc41f980631dee16641f4814306e607f41bd86a507fa0e3c2e9899e8d4b1d2c39e801b0cd6179400a841d842a0ad20fec37303fa0bac1c282410d4a38e41fe841d15262a2c54289c30d7a1c4c46c88f10d25107617583850ba61e0c20b841d0bc621123c1c78300dd07f6352874b0e7a0dcc1fe81fd0cee179400a84dd00de10742e985e3192a21166a28a55155e298c7908a6e89bb093c860829083fb1a9400d868103fa105c26e4783849e43c2352c647083e13762f2806f002a093c82043e9839a0fc42cc8ef707e6018c1f4814306e61a941758783082e01bc6fa8385049e09fc26e80148f070bac2e9837307fa1a042f2801505961e0c1c2838f1bea45dc25c89d70ea9137626e84e90ea91a960e683f10b323bdc1f9806307d2050c2e9801b07fa17942f180150d4a105c33b806f03fa093c164884505211a960e683f107e6018c2cc814306e60ff434082cb0d4a1e0c1c2838f133f35b48bb4783849e0ab44cf806e8d4b1a0416583fd06f20e0c352829100de12e43aa87011a2e3252352c22d056a1c0468b8be687d3050c323841f00de179400a824f05920a441bc919309c10e0653989410c1e0b4e6808bfc80c73bdc031919f002907360e680b903920ff416986a5071e0fa42c98595223a47e457b84730966361c1bd83b905160e04045878322b6436c33c909b21451e0e31d90a887d3073487383e889c318ec3b443e98172073435282d31cd216641bc838f07d20dec2e983fd09c21e0c71c91490f5a250449f88dd16f2405c84b47838ba618ec323866d0ed2073c3b582030f051fe653789f314111e0e84f914921422e62270c2d3017207240e686a51cd216640a18e0307010fa673485d309c20fa2352c2d3039a02e41b987a90d4a44748fc82f11f511a967348ef70f061a941f4ce6920f2174c48890ed20f219bc1f447839cd23bdc2e984e10d4b0bc48c744e18cea41e448883e9a14e2322169c1cd01720fa41698ae50b26165481f91e115ee05241bd828b09660e0424984e10c424712270c4b30702124c04187270d5218ec87642d3839a439c1b980b9172e0b4c1f4837301722e5c2708783224e13861b980b9172e073431d806306ee44aa169c3e9039a02e433386731e5210bc2cc837b0d5a1cf400582d287d302e41b98ac907d21ea42708ae5207e020c04282570e4e2fca270c3e906e602e456484e10d4a1e0e83c90ec8d4b16441c382f321d913861f4837301722b240e681c90c7619bc0318d110b220e1c1c482f304ba02043c143e986e602e456487a905a7073433380b90ce63ca483c867503920214041915b1dee1e0a0e6c1cd017207241b982d3172e0fa42708d4d168641e42cc8083010a0dec39386ac89c313841f48373017207341698b9707fa1a945a187a920f21fe2352c3e9039a018c8ee81cd09c20fa41b980b905a62e5c1fe85910f520e1c17987f887d30dcc05c81cd05a62e5c2e981c90d4a2bcc8b484b320f21664489890106f60cd41f486ac95e71a941b980b9039a0b4c5cb84e103922bca5cbc9e70b22076a579c38f15e62d0c83c89131202232488488d296871d9c2c88d8095e70ff45a185910ba638241c6825d0d462bcc8c684e28d4b0b4c2e981cd017207241b98ac90d4a45a425990791226240419a8b9695930bc46e346a589c20b4c0e680b903920dcc1fe8b9b0c0a1d9c1c283871b6e1a940a58ac91226240485588d29737138416981cd017207241b985d307fa33ec2c8838705e62bca270c2d3039a072405c83730c76191c03184e10cd62e6c6a6cb43096606665a1859103b6018c2e98377071a095c12e806f02ea22cc0cc84e29167244c459890086ef0bcc1bb830f81060c3a5cdd0f311af174c8ee8591070e0bcc6a689131167007419a8b9a89c3191c31d82d3039a02e40e483731166138433488d721e70bc412f81c5039d235e2e98cfb0b22445c1c382f30bc6159446b4cfba0f23bdc3538ac912262404380918089c30734459863b00c60b4c2e980b903920dcc8ee8591070e076c3b284e0916718ec16981cd017207241b988b3168616440ed85d319f638261798377122638541f486a899f72d0c2c8838d0d4633ea5a1c59906f61aba459c46b0d05076e17881da8333066406042d3839a02e40e4837307fa2b942c98595207e478425984930292095c1698e0922d22d0c1c282f11a9a244c04188b29687095c0a48ae515ee0a2c89d862121d922ce1a38b431165382616981c9039a02e481f82570b2a05242c9849306e60ff433e8e09070a2fcc8b28741052138265728af705162bcc3108e111c12004a579c9131202234c4648e1703ba2bca169c1c9039a478405c903f04ae2b941b9863b0c8e0b4c33590f3070a0a441788d4d056e244c48a833b0ee60e9c49387d507a943ce2c984930b2a052481f825715ca2bdc89d42d38172073481f82570c761aa432390f305221d0415382d2a1e7073405c8593092616540a4903f04ae18ec3548b930c8e07245728af721e6244c70b891b168e18ec8b141cda3fa02e47c881cca23f1c4c50f41cd8172447c7348ef723e20bc41b9918f23fa07348b4806d039202e488f8e6922de)))) (q (q (ReplayFast.packedGroup 6 0xc6c30d861d016a152c1fa8bf1008113ae010866b0cd216cc2db806f04ca167427584350c7624cc4a08c9f0d3518ee6808bad1c2e0732275c5b30b6e01bc33580210a9617f42fd855909d6065c82d83ce89d713ac3b38651021624c42a4c28b071113ae0858f7e882f186c30e803c84cb16743b187650ca207b40fb893105160e2c1c2814b0b1e064c1328a8d1526328470b426584ca0fbe8838c5f1c2e328434d42658ec60f3c041854907f507362968a8a829b00540a4859a8043073425f8265004245b2093c3a7146d00860e685b5004102e63b5854a8043073425f80b904ca008468583f1024e137433780190c7616742cd816f029a02248ee918306ee10b2093c1cd0b6a049a1b9ca1914de083486242678f2a19fa093c0211a160fc405c859b003207340b7814d0112099420d83ef0c8e18ec2ce83fd024e1a0c8ee826722c219fc8a491bd2279099e0b78c0d025616742a585590eca415c8a4841721260c641968c53085a451c54941278042342c1f880b90b3600640e6816f04ca12fc037841b07de006c323863b0c4a16741fe866b024e2a6455f87010506099c33f8d1d2391099e0b78c0d0b3a152c2ac876520ae106418d8c5321a5049e2cd816f029a021c044859d07fa099c39481270cfe347488341278e5612fc0b7806f181a0ff42a585fd0bf615643b2875520ae1064143831b0d55008601086470c76099405c81cd097e0dcc093866f0cda3c5488b801907de166c0b7814900de45cc29585b502de01bc2ab84ea8a5737d417591d489d71c8c00d82150b3a17ec2758015049e0ad415b8287070a0b5c6be893b22ae24e43ea832f19390dde8fa892c824f07342da80b9039a12fc1b9812700de050c0bc838705e20bcc2cd90fd092a14aa093c46b039a099425f8069222e10ac010863b22e60064093859d0be245241bb45f19526138662d8a9086ef314c8ab40218cce191c13280b9039a12fc3349117085600641f7859b02de0524037812700420ee475187490e7a138482041278c8e3c5c7ca812701dd008613281cd097e19a488b80b90856166c0b7863b00de45cc0a483ef003619ac39586470b3a0dcc1fe85770be214d410a83770e021d048c18c530f2a0e3c148877d04d20f74120824f0042131c00a477d91ce2ba45bc89231c2e31a451b40218042288c42d8a8a8043385c48e892316aa2de44798c2d0f2a1a6c30790c51ce6196c34c847d1146227c449874b088e22ac75d89630a5200840b18c888e97083450b469b98d228ca1bbc59b02920ddc2f78df7002917c6132863b0cd2445c0e684bf017210ac2cd816f00de45cc33586470b3a0ff433f85f10e021a6c5398e150e951a6e34d88e715d22d544918e1719b2299a3a5ca731a6a28b234dc69b17fe29641f18a4c8d372a2c1f18a628be3073425f80b90b3605bc037814907de16741b983770bde005412782b50522080c1c78795126634045d68e1723a117be27c917a86ef1d34164916a858f3c5c1758281058d07f68b982570b1e124c0fe8f7f06ee0e22270c24f22d5137633386730865108e14186ae8173178c05c43f39442083484f40b9839a16d405c84dd039a162c2e9859d07fa45e41f98b97233e38e48c38423127d02e605c866d0c7613740e6858b0ba612fc2ce83730b6216dc2f285e70856477400a9187128224fc6808b791e9219bc4cf44dd8172073425f86670ce616c421941c99476365c50a40b9839a16d41fe81cd0b3a02e40e485e304ca1a6c218c5d309b902e60e684bf0b6e01bc2f785f101722e5c13281c90b3a0ff416487550e0210c427085e30ba619fc3d6893f06fb2de41be44e184ca073425f8431086619dc05c8b970be217bc2db806f05921d5415681c90bc616341b983fd1efe0e241d9877c886302e45cb81cd0be217bc25f85b700de0b243aa82ad0bc609942e9859d07fa191c148867f0fbe24b467542658b6207320e4c0b907e607342c5919f172d02e60e683730172072425f858d1e66174c2d884310856138433482f305e222ca0fec2f104a60e320e6c1cd00320fc41f981fd0e9609942c9474b8f521e842cc8ef71a5e0de480e426593ae1d2c0e683f107e6018c0fe837304c91076077898284cb174c1fe85e304ca429486d83fd15e50b5671c90f884cb2e5c1f8801b003219bc3918599175e01a413282d508392e5e2f285e700292d0e5328a7113e6282a4ebc1cd07e20fcc031837303fa178c3a585d307fa275c33c866f21b62bce71c90fb230d275e1f88ef70bca00542f185990286174c1fe90dd133f006c20d841f0e46085403787b12292093c4a08943056a340448482b7050e44fc1c282eb226a1ccc35b8a1f041a47aa4c9ca55143e29bc5198a63141214144dd474b83fa1efc3d081cd03fa1d2c1f885e70ce6199c2b189930b3123c642d8a188e9707342f385e5002a07f41f883f3233e1d2a3bece3905ae428c86a90b122fe47bc3be88d88f071d941c2474b8bc619d433986670ba60fcc1fe877f0ed20bac85190b719e907f60e683f103fa164a20bc1c7222a2a4a0fec1cd07e200640fe84170b323bdc87546a5895e1e4a20bc1cd07e20fcc03190e50836174c2f18d6d220d07f60e683f10b32050c0fe86a50e96105c3c1867a908b28ac0ee8a168f073e440fe474b839a0fc42cc8143227207f2352c41f22710b1e6fa838483fb) (q (ReplayFast.packedGroup 6 0x1f04175806d20920ecc1428f1706ae06641c2838b02920f3c3b4808b0eda140c2a38d3a8c8f0a141c245f991e61a422aec941127e34045bc913f0a932a9c86344eb8056105c35983770be21e4c093833b0d55138e2b79194882f00ac32286d90cd61bb45f484eb1e2e3e54073836487033ab42ca41fd87f6020a05fc50515e102d67868a5a8057008401580bf0c32194405a8381082e12740fe8ad11dde0eec037848d20f2477a0fec619051645640fe8eee882f1864335873d12621aa21c0d1550f4102fe4bb802b229202fc20b8a8f151639f4271867114b216d457285d30bc60e0466444e3951616d4437855c882f138c05f8977005616d43d0886f0ce22db430e861b12020cd446b85d3082d138e05f8977005645242da886f0c8e2b942a440bf8056008432880bf09c607a40f98ad10f421ea41dd806f0bf2244c5b6c5f515c9138e05f8a8b005600843288a23016a138a05fc02b0042194405a81d112ee452405f81e903e62b443d087a9071e0eec03785f916da37145724b6d96da24022fcc9d7091217e47af40bf8056008432880b512ee452405f498f8b6a1ea24bbcf910055191e2e98e151866191a46bcc331221157651184e3946e12d61a1820d10b60b64575832283330bcc2ae40b590de07dc568402b804202d4015861911ae12d4271802f23ba12342c8849512260bcc0cd81991bea0e1a0cdd0d70336267a46bc61905e2279c12f8431091a124c35481ed00de1c9c0a190d703b5138e24e8977122512d60158619016a008425a82eb0ca207dc0f7849d0fae174c01791dd091a162c6fa904b1b6e138c6af44b58056186405a84b5005e477424a819921ae066c009912e833300bc8ee84950b22162c24681db0332235a25ac771016a246c5a384b513072ea454844b5804202d40158ec5123a2de430c849d12ee477c25a848d0926097c0f686a9207e01bc39390d7205525de179814b0e462b942cd915921ae1234249806f1306004225ac021093a240404280830e4e1aa412b8977207d127624a83fb0d4e139c8ee443193ce097c0e784930d520ac439340d98ee601b41968f94805702d42bb91490056036430284b50ba6461c4a0893f128634044798909086226044de8a8f15262a2c73e81cd205e1adc05086910d261cc4264849d07ca11f40d98e1a896b452425a898e8c7b30743d744b58c7a187430d91f7065a3e540368b97082e021404080830ce242e206cc02b016a45241b380210aee19440fa84b50ba6461c4a0893f128634045d688f312121dc45118a8f15262a2c0e68f2b0d6e183c5c686910d261cc458684c9093a0f9406c44b58056008432881ef03ee02d40e38a8f15262a2c35b8a93172e244c4eb8b9712260bac2ce84b50b1e1e441fd8933086a34040e64b9b9d5a14ca5cbc2eb029612d4572444988920fea4c7ca8f15262a2c73e8ae50b3a37643d744178c3a186c3b18417010a244402080810106242c00e854b131d00ae0158671016a45245cb87af128224fc5d68b7911e61dc45478a931516183c35b8d3d12761a425cbc5d3230e25046808bad0ee229645478a8b1c0e2bce2f18a72955b1df44ebc5950b26050c244806e931f2ab4827493b8b3a11cc2c945498a9239f2391c14b15ca3dfc3be45498c3a186c30285d1119111be0a183ee805702d4391802a83f311bc30140b5816a18643ef87490cd6008449d898f133e05240cd85eb03b607e4175909483f3066c32889310a9207e24c7c93b016a18643358021131e0bac32881ef13ae17ac84a49d78c321f7c3a48015225d263e30c87df0e92263c4eb4ab3a29e30a24ebc5d3157e1aa435787010b22275c0cd8fc503b638241c649d78ba6004c0088edb2302232249dc0b50c321f7c3a4866b004224ec4cf814913ae19440fb8d510b35260e0cb898293af18643a487df133e19440a4861912622afc35789d7091a40fc49889d703f201bc17881790715275e14581ed07160bcc489499f8022392249dc0b50c32008449d865103ee1f5a4c1c177018124ee3a080b491671c0474047df8e423d923ebd03f0efb16cc8a547418cd600843b8891b168e1d023a4c4930e3e1a9a3a0c6190ca224c48b140b58e8202d42e9866919f229645458a730e261f5c5ff47418bc602d2323d08f146502d605a80210b622da457285930a6615942a68ef30c8e39f432881f703de1c9424489128c8f0bac335876d1c1e1da43bc861b0c3a248c48891e3119112d62cd84b51bea0f165d0838b0556098a05ac0b515ca19a433580210c8e0f143a082eb0e9239f43b447498cd619a46518a5514de287c21f83510eee2acc491875d23610f1657287630ca2164c2ca81430e8207dc0f7806f09120f123a0d1070e473854355c77312362eb45a387af191a327c33fc9e9136a25e413b8a8c8c8f02d457286690cd6008488c859507ea050c0a4864705d619fc2a584170ed119fe3b1865103a207dc0f7806f090a12240418913121623242ac820d165e40ca323c66b09d713ac31dca251526424451c44eba2ce288c5458a371ba6327a1f7c28b079102d633580b5151a289454983511f9d02d633586690b6616dc037859d016a0fbc6fa82eb03ee3e5418d832d0186441c3b9891d12362d545a3914d19523fd21f7c59d07dd09964a08c9e816b008433586690b6616dc037826509d637d417581f70ed2) (ReplayFast.packedGroup 6 0x35168e78a489a7b37d41758d3d15ca04a42c989130926188412f87df071605247244d3d8efa095c55f81990716244c2c789e69a6b3ab481f44498c3e1254224446b88d62e6a4cacd35132934ee5cd806e9a6b00ac2b086809a5f024c04a83d8932b26546b64d1d8022377a68bcb8f1bda4232687cecb0f5133ee05b831a99a30a843564c1d9bea0bac5c7c387070a050c6684995971e1a7c4ca4b718f5e1c7455087f3158a211c162806693931b740108c94932b30745b88a25142e0cec4e4899512b21cac0c1c77312362d1c82f89270faa24746298b791026236c3f78ac516a2213455082c503060f6246dc6d311b5252630f894896e31dc460e8923107233ec5b8420b84161c743e94d0b895e18ba67dc351012a02447784b7192362d1c82f8b5106a2181c4918ae91866246c558857716e1334612b806e992b1b7424685b3098931d649387d5123a2de41d5807d0f29314e5bc8bb90da23fec7464c33807200dc3304c2f97ce2fe260ec02b171e1a0450e869f18393096568903e8d3f16d434f4c1d8ee2246c5a38a8706a21ebc38e8b51124e1f5448e8c2508963072614c48d0989112e15e844a984b15545364c1d96f22d5453089b113ca25d45f385a92002303625687908fd30ebc3f44b8f971e35b25ffc3fd1a1e00820fdc28103f52e3e651802b1c721dc448d8b47143e0cfc5c74be78bbe2a845628bc78b563f9c3ca4b8f92462ba482f891b156226d44f4857716a22dc25c0c40f0da218ba5b8c20d0cc20ca429d818917f12d2e2da87bd20192c062698fb093871eb449f88f316f2250446e8ca50a9e270c6588b01095609e40b384d11c8e3ec24c7c18d12ef05a40d3464591e62de4638893b160118e632f8a8888fb1c4c522432781ca14ca015c32709d625dc015847d0c321b843288645151e1c2431c867103d207cc52c8d7315a21234777806f02ea05b43d785330b2a250453385d30bc622fc7908a728c73288c5248a8f0dc2263c3d78639128a474c51b464589d60c9c23e86e10c321944015864503d207cc6b98ad11dde1234037816d15a235442ca85e316e11916275832708fa1b8430c865112ee00ac370898f071e392c31cc28b0dc218640f78ecb091a35ca23ec977229200ac19384eb0c722a3c524911115160b84338860f0f5e29648838941127e250c42f8d0110d223cc48481cd0cba37247808439087a0844322847d0d662dfc34885c108e6446223ec1f5151e27c44de89810aee194473e80a10f96228c23e86910d7604b41b5838f131d191652489f1130228dc1708cf3184a06140558aa48c7325dc0e3402b92ee0c9c01586b30dc218e45bf86452292050c2e083bb17020bac5c78f790716437c120918b002617942cb847316962a2c64f8bf10d292e06193802b16fe17040a189770dc22f9c3388b4b1702441a5a5cbc71696461a5f3c32700562dfc2e0814312ee1b845f3911097e323dc4a14be79c2a45245dd8b4b8ba61652592d1cd128125de19388d78dd616d466847e58b5616a464447418c32125424e8129082f166c0b78ec8864f0c9c3a08a8f0e12105c5248a9309d61ebc4a0893f1a022de44348dc911ae19c44bb81f5164a18643f28650964b1c243d7893f11e62de45498a8b220e183c35b869108e6370488c497794922a4c54789f11302418451b91531e621a1430c898b21922db425786b302b6090435486af0fde124c4218f4e91af0c9c3a0841723522a4a3f2c6b31fa10c9e20b87410fca114c33883270ee22d2c170870922a22882464c6110cb50c9e5238a1311ae1c242e887730eba248c48d8ae9168e2ac4193489b836213544838d010a591f963f284170e8213ac34181c7113613840fa86190ca21dc43598c751239226e62d8a46864f26744e88a130e1217441068f431ffe1eb430883270cc614ec26a8b248fcb1d0444d84170fca1f9c30c877112362d1c3d78ea51b5e24745bc8bad073a262c3598bae8fcb105c3a08a470e121f9244dc741038d1f96513833516991d064bb86d90c3219a4335841709d61d0432881d103ee07bc6b9848d092a01bc44d8a2314b2292448982ef028203843b480c101ea1db4170820d02122834021833d0fc9226e275874112ee1b6430c865103ee105c0f786690cd635cc246806f092a074444d8be70eda471c55a88c897cf07446b98495091a01bc44d8be711920b84177814101c21dc4060891b01ea04245588e0f06492f9e1a88d73091a01bc24a81d11dc2226a5cdc0eb1735226e51d8a13118e235c177814101c208343b987690182248c3b688390212089c02189fc8e83105c4bb86d90cd61d0444d8a9288bf1ff4457845e913728dc52482db073a18645d78a230662226a5d7c86b12822e5e1b487af048235e23a0c9770db21d02090c18902412db61ce82db06d111863098fa68243060c090445f88be118425284f692ef105c3358fb321a1235e19f8a1289d7190c01044178056191427586e31d92105c0a182eb1bea450c2a3cdfd0715105e01584eb0dca105c3598547151e2a4c51b86ab8e12314c553454786761df43b9891b168e1ec42e9903e89d713ac20b802b0c8618e42a3867122221aac37d806b096e130c25e91491b8a138e27185968d570bac0369049065a47da2a3c4eb082e00ac32286430c721a0c2a386fb096e130c3559119220d1aae67c85928a8f))) (q (ReplayFast.packedGroup 6 0x30c18e832d030506e63a187450dbe06e46f8403f807e37c436f87450e8608ca17acf290a6508ce2e981b98efa180c0b48594807f06e4119803f0ba600ac1168021046a1df4037836d2246234a0dcc03f004208cc34285d3033619dc10d872b05ea06e44c289c114b629a45258607156e1dc448e891b1772147c13d83e305ee0b6c0eb88df121a397425788f90dad0f8e3b8891d17720f8c28f41598ebe142c41481ab035a1f4c38e837106d21fb40ac8eb487c729a452d8607156e09ec4fa89850d0a1cac2bb823507c601bc25781531cad0bd675683810b261234392853283731dc4119803f0336086c0dc82f487973dac64442f5845a00842e982350efa01bc89185d305ea0db66a7825485eb1cac2a341b9807e08cc0dc819a84ab18843a482550025092e0e88950845b006c30f905083730bdc01085d30cee086c11a877d00de04a411691230ba61df40948021046a01bc33b81b904960bb40f386770aea039c4e3424b92362d1c48e8b7916aa2ee448b8031121621c40468919081a181c629905f0bba037c746827b17cd06e60a9877d0252246c5a3891d10d22de43429119236e16546a8812b1fa20e5c46d87af0da20db41b58701053a06e41259189108621c404687ee84ab1c848c4422d82a624745dc85d3147628f44b089d1081a181c62980df1d1a09ec3f7882f03c206a489188c6807f08cc2e9802b033600fc5438a4313ca25d413486850e56051c5308771123a246c5bc8b47045a28c4698898b0fd216a481a422d845a04a447d87af1166234a116c59d225900fe11985d3005600fc0a3c06d0b622da409482f52196171a01fc2330ba6066c340803f04d21a1433b821b0e5626144e08a5b14d2292c3038ab70ee2247448d8bb9168e147c0a388df147212bc16d81d70dae243472e88f8828f04a447d87af1166245201fc6810466066c01f82cd00d2174c12a8595236e051c8908f9f04a20f0c148822d079509562e98129059a1cac10d83c30a8e07960f28255052100fe3b8892315d207c42e98129059a1cac47d803f0c4209541768b3691f707c41668595236e02dc0a380111f3e0944354906f045e0f2e1e582b4807f086c01d8917006221c4046803f1e96060a340c26904661a140cd867704361cac2ce868111be317c61748df930a270452d8a691472181c2068ab70ee22d5c0eb891d1246142c28487cb1cba2d5446f8c2d11f61f8429486d701a22652617c59d21a51a0662f85770336086c33b823304d20bdc1f181f1059a33ac34082910c3e09443a48c2f00290f8e4c289c113ea296c5348a4b0c0e103455b877107c62d5c48e89230ebe21a45748829035606b43e984d90e3a0dc40c38bf88d0307c416682690ba615dc675829104aa09443408cd70b36124c0088c2f82fa1dc46178b85147930be670892315d2181c619891b168e417c48e8bb917b630b45aa87910da2103475d8b51185d33865c28a3a99af0bbc67d4681970a231a119c5d30056066c33b82330d661b7c69a8771123a2ee45bc86810a3e2a1a340c6b30f22167481f451f94b6147c534430d82e6180a119c02b061a066c2e9877104661a045184c97891a279a340c91d16f22a1c6378c690b3a2b942ca91b711a6052434042338ba608ca186c19b061a145c2e98c6f0aee16c45b491b715ca40fc0a4826904ce1a04046890110e224541a38c81192b2a9c1a38c690da21dcc63a8ecc8e470bcc3918cd7002132160c8848d0d5d31be30f84950e921f7c0a6419185d606440374b379d0246643808ce0861b174c0cd867704661f5c30385d304361cac12b82cd157e0c3457285470c4207941788e81039e1c04101833b166d1a0631087df00250c3612b8abf0b3a1a04134821b130a27044fa8a5b14d228e455b840d061a0d1c3b881d716ae0e3c48e89230ebe39745de88df185a2eac65f87e11912265602284a908c51a063408c8714551a06642830d852206640e881e5156e242a119c021046608d627f8c9484670c3411982351f29099e1d982cd04cd151e4808031011a21c448a8917068e060a186c2eb183a37d4133806f0efa050c1c582ab1a260f3a133c25703e20a420cdc26703361b6c4ca830c84cf2654186899504ce2924549802b03361acc54286811be231fc0a98a230ac22a4c5338a491fa2351449685a9168e325a133c995061a2654549819b0d66288c0158a850d021b7c6f886dd04ce11ac6c48a3684cf00ac5428a2302861df43eb85e30a8e28dc0ee8a931a9a049c1a182668a8f0bac6fa8546833700ac4ca91710d3e26540cd830c93872a2c38989f11302270c3d68d0303990c36511802b150a31bc545419b83360c3255dc62105e23842186c02b132a0c32133ca671526181c4f889bd130229cc28282670c0e09dc4298f6f1eda209c185840705be2aea4e4c2f30e450c365118a85146e0774549812706862722133c40f0b522e041868266939327c44de898113a6214c13b419b80561a042b0819a89fb1c6c222865a833726540158a850d02288c27e819b14922c943d8419b8a0227246fa8c1d1a7a179c2f2899f03360974310861f0332244a27ecd7909fa27226bcca9314ce174c69e8a491a8a16ac2d48b25192f0e5c34289f1137a26045a887af0e3a325c6afc85d1b2d353676c830d11b5325e5dc88691db21fbc56288431542061c1b68c9706d5) (q (ReplayFast.packedGroup 6 0x327c4a0893f11ba21a44df86b30f4d099e5338a8b14b22a144f889bd1302086c2ce8ad104d2103471c8c9f201e250449f88dd116a340466085210cbe0db40d5882884ab33e465181bd046e00fc2da8a450b2a0f3409587710e8624743d48869071e36ca11bc03f0b6a1ef47c741e585fe30da0dec69f007d04f61c8834707a9025e51f82db145900fe0158577007e025c09e8a8513862a4a0dcc2790f25025e0cd8677027a296401581b90a9a29cc21f803f150a181c55e89f113021ec44a088bf1a022f3421b8aef0a85024604b80911da627720dcc685007e00ac0cd86770aee04f44c089bd13e22a1452c8a9314ce181c55e81b9146e3894206860717722de458a8b811ed61fa40eb8c890fd6227c72e848111060b7c3e584390ff506e65498a670372389453386070cee29642068bb916f218bc35987b1128222fc7908a730bc6099c0de41b9846619dc52c87b1128222fc7908a730bc61f5a0acc4d7099e349a0a3c2ff0a4904f601f8d6c81b31b740108234807f00ac01f8a8501b22a2c3898a930a9e333206cc03f152600ac54286070ba6066c06c8159146e06e452482db028e3ab41c081290b2604ac246806f027a050448982550d6641920a3c02b0ba6051a0dcca37152627c44de89810ba619dc69a86df059a31bc0f2828b05b20cbc13b877b10be209c29b903114e6080c2a991b482b303642e9819b0cee00ac0ac8ead0252164c8ad848d1a7505660cd85d301b2056401581478dbe051a0acc2331a69036601f8a9300562a14303819b0cee2964533840d046e056451b80d91ed61b4c7c540d9930226f44f88a4905b6181c06c893311ba22d44138cbb162a142c28481d70f961fac2d580d31d09036652482db073a103430387950b52036431988d911c6243442c851b061103664f887e91302322440b82db073a10343428607137a15dc06c81d711623974413886b06d6061c747813682b3174c0dc803f046e174c0ac81bd845a00843be81bc82b300fc11b8a9304d20bdc524819b0cee29640158a8514ce103430389f1137a26042e9821b0aee099c499892d11ba22d4680886719762c540ac8521104e16ac17391a682b320a428481ab035a1f4c26c8ab9030e0562133c26905ee292433b8a5914ce10344f889810436239409488fb1fa2204c48986d10fde06a4740882f0e0207845f187ae846f00fc5338a930ba608dc0dc82670fad0db62068bb916aa2f4a133cc6f146e066c33b8a5900562a14206860713e226f44c08269059a07941338c691266237445a8cbb17a50c9e294852101a632f2133cc6f0b3a2b9457b89131d02095439e873f0292180c0c78f7e846f066c2e987d704671b7c13341e584ae06640f28912837b08d4037836d2246244a06cc40d0c0e1fa40eb8c891cba227c48682df158210e43f884d3090100fe015803f037a00fc2a380d9007e00ac0cd87711c72174c33b891d17722de45ff82330d661d1c3c8859d046e1bf425b8592846f247439582370a9e147a119c91d17722ffc33b857706fa19141198ca1123a2de452288970ae908ce756891d173601bc2a7853301d2249c3ea891d16f2291444b8233056e40f46cc83d484670c9c2e986770e5608cc0f3873b1221191633b891d17722ffc48d8b470e5615dc13482cd046e327c2bac645146508de134891d03e2153c119ca5512462ba410d85650b62013429980c30a9a29bc21f8bcd040608dc196823286fb24745bc85d30e5615dc2a7837d1d5a0e04572859313ae050c0a4891100de121400982cb042615d45198f6b0c8b25e44f4891d16f2145c64a4575923a2de410d81e70a66030c074804d046e0cb446d823286fb24742a7872b059a0df428f454f8ba61c4c322451f923a2de4519897913d209a428b857719290df60368269123a23cc5bc85d304360ecc0f88f171f2a0a4406180e9065a090411986bd18e224ec34b4233924e1f544928bb512362d1c48e89e9136a25e45048c5316a22dc40c48d1e81b300fc01580d9037b328c54040d9805600fc0cd867701b208cc3b8891b060238e410d872b123a248c3408bb916aa2de461681bd05ee24745bc8bb90d0238e410d837d0a9e32c463882790ae90df648e8bb90d0238e452a8ab718f609ec1be4233807e00ac71c819b0cee086c3958771123608cc180cb47228908ce48e892317722d545bc8c2d0d0208cc0dec301194229545198c7b1ed606f2119c68105ee247411985ab194224745dc8b810ba61df457289e912f2295455b8c7b04f61fac41681e10352275c488423396f231c43ca8a55071e2adc0e8823281b31cac06c854704d238e410d872b0aee147c134877106fb0bdc71c821b123a0df42ba86819942298a2bac91d177215d463d8ca114a915d62d5891d17722e0448d8b4710d21af43c789e912f229545228c890fd6417c58a883b105a136c0f082e706d1036606c854799462a3206cc2691c72086c2bb80d90a3f1dc448e892317722d545bc8301185a147c0de87930c6240e4317816705f612ac441851913b23b320dec6bd0da21e3c4f4897914aa298c20685ab037a2b143f188ad008a258a28fc91b168e0f8e64f8a3286032ee45aa8b7918e21e5452a8a6314662c5420683010a51036603485d304360bac1d981f101b22474119859d15ca424a119cb5516f231c44f489b512f22954531840d0a52) (ReplayFast.packedGroup 6 0xb6c5bc8869220241345fb43fb89ce13941fd8084882f1df46a88592845b1254094841704591e6e23087ea8d3f186434f477b8c1e2f523a4cc5f1fa11d1e86191a28e87130c2c9473d94d229d463e8a388e7710fc392cd9715d63312373c6190e911a7e35489df0ca11a5e2ce85948d030e5c5bc88691fa20da43598ee88cfb0d2c4c6467b81222752322c013002a234a2dfc5bf14a517063308321121916fe5308f2114d9151e5268a4f145214141b6451f9b2e2872090c12100860b12031c61f092a018a14bc14b123e06620e6c6a90ece0e32084c109007906ce0658ad282e316ec3d287a1076e3b2c26084b700a34614299403f90be2dba015c02b007e19ec0288a85150615bc5038353169d0146015803f0cf615843228051141a073451b8a6702e216d401f81b3151e2a2c35a870913e226f44c0878d0aee0d1428f8a73052e0e940d185378fba327a28fd11908e6132e60289ee894b050c2ca43bf8c0e0efa224c6e70b822b3c3d243bf96262b4c31741b380a200fc54781cd146e19140b8802b0cf606cc37483bf0ac229cc37381530d6628344f889bd13021e342bb8a67052f0344303850518ee103c3848449117a239c482863717961ccc14b82c1191213f43f94449868a03445aa8bbd18fa25fc27143bf8d0a28dc2f18c2514920e4400441b382e216d4028803f151e0734015867b0042151c34287a9071e3f5c0044051807e00ac33d8171039a191422983bf0b6a11248a481b30d66147c3b88607123a248c48d84a5177224245748ab1009e014402b8b131d1a1cc46198bd103ae132c27a83df1156223c560844705be0cec6a94449807e00ac33d8171039a19141df86b30dce054c2df845308921dc4252c709123a248c5dc890915d22f6c5898e8d1e1e1cc45e881df094a14da224c78d0aee27b44be89b914160d343b9891d17722d545898e8d0ac2077c532840f15a6016c2248eb28b7f28d4752895d139a114c2df8561145516fe3038771192624744918bb912122ba474687330e622f4420782730a6f132c72643bf839a00fc1df8537229206cc8e18c40836728d451981b30ee115d67e78a62877f00ac01f867b02e2073401085370ee2247448d8869168e1ea45d483bf1469153e12b819887cf16fc7eb87a2853738a471e41b3923a246c4798b4713de33242398cca80131c243038a37137a260452482db0f5e250449f88531a02209c4348bcb17a20f9c8898369016606cc14d80091086136c4e9446b8b7e1e821dfc38f0a8e3f5c52382db0f620dac2e98e96845f1b9c3d441cd877e1914506803f151e0bdc015867d043615dc1178a8b0d6a1c243038339193e250449f8943128a237468088f312121f543178631039a37243488731094a3adc26581e11f622294417422f877e191401f8a8f0e12181c0b8802b0cf619f42da854f00d601a42ba8d0f08d61acc3d7894111ba18c42aa81d1045d1916015803f0ade19ea29bc5b502e10efe015803f0cf6158401f81c7005614dc01f867d0cf605c42b78771123a2ee42da854f00d6343c35985751a9208be0358d0f2252174c094822f05de0bb47d1422f825201ac68783bf062a0c6c11780e102d63e8c2cb86210d42073a2bac5b500d6343c03482eb1a2e064481f82ab04be17942f38d7a8a9f16d437380210f5216d46b28ecb0f36151e27d8c288a3f282c54483531f9d138e02d8449919a16ba0cfc3351935063612f81ce83072d3c5484171807e00ac33d8561007e00ac4d58cf902e200fc01589ab030625d44f289b1150e28c43b88347175a09da0c1c171007e1f0401589ab0cf6060c0fc819f0ee2249c3ea891b168e260c29c8a35068e41720c1c59d13561dc448e891b16f22d1c4c1853917d505c601f802b1356147c01f91910c0e11243e0802b135619ec33e8537099e14143b8891d03062d5444182d70a8e07e40b8818d078e13ec18a84e303a2123486d8c92831b05c48c885470ade0634037417182e205cc18b418d80d207c40d38f991b3602240c680190b2e465c24c45478b3a1df465481f1197114de01f802b0aaa19ea0c1c91b168e086c19687b11306181c4918ae9186624745dc8bdb0a7227b40c14449807e00ac4d584490a3f316c54144498c0e00ac01f89ab0cfa19ec3e08771123a2ee45ff891b168e23cc5bc8b5523221124267851f0a6e0e3c6fa83b509f6138c239848d21b6452480b8691151914de3b8891b168e47cc57282eb025243b40f3825f2126422c18d451f85d616742d9877d195237d40f891ba889311248f944cf94e214e453a44498892133c57281f90b2a40fc8db90ed031a0ecc0f88fc70c42437c56444cf85d616dc2d9877d1bea07c412b8199212510de36e8c96879b0bc41c5430d8e8a0c345db438185b2181c0ee833110b606f4473437d85560e1a1b6c2db1219099e239859684ab093c1c242378b76315c03087a1176e360c0b6907e837b2ee45de8e5f1105066e00b80ee807f00ac0cd8677037a38e412a8a5915161c4c133803f046e16ec0de82551516066c33b802b0b2a164c1e6812b1e521d0c3d4838f06da29247d68c9e86db16ec2ca853310de3bcc2a99106846f06f412a8a8b0e26066c33b8a59005638e411b82678ba62c444a08d0117fa2bca11bc02b033619dc01f81bd04aa099c542823714922964533840d15161ef45a58a3705b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28fc4fe8b87185315b451d4b87881a10fc5788455142622f41ac8b55170e289a581c3c713762c0c1708c28985f217c13b4c29865a29b42828c258ada15c45298fab140d2f563ac87570dbe1ca2581c3c713761efc05c856d0ae22c0c612896d13ba26a41cb82e117aa2f8c1ac8a2c984b1efc2b6857116060cb41708bf78a0a181c83549bb947a15b42ab85710aee30921e3c0b90aae0f1c51e8a43217e15b451d8557147e15c44fe804d087e181c07f845515e23e8445e8a1304062ee45fb823a86930d244dd4bd5989608a450c4b0385c224e630389ff140614142a3ceb116050f1e2b885570ada15dc61283c7189a281c52983390a0a03fc1708cec878f15dc05c856d0aae15c461287bf0ae2155c2a3878b0eca0f1c2ca859d0bf62f5419c8b85237a24e438087d50eae0adc7094bd592aa26444e28bd51405151e30387bf0ae2155c2b6876f0fce151c4fd8a2d10ab14145ef4547865e0e5c3038eb9185203441828855109e214c5748547160627744d48276985326444e289ff140609dc6808b02984b25a44ec8a611402293452e8607072e0b8419c8ae110ba2ee45bc886919762e145ffcee71eaa0daa5fbc1d116292fd61708f891b2d2fae413827697cf476c13b4be3868a03445f0cf1904ed2f7e170888310ba2dba5eac5050c0e2e148de91cb12661c6c38e85df116a209c3fb852105ce0ba474548b38a0a1ec4714893e878f05ac18b8319078e22ca5e9c505175338d43d84b038a0a181c40f8ae3081a3574843862f0e02334a0b5c0b702d603ba4c3c2d70ebe2b9c18b47438c0e1d0a447ca3d14c2297430389948e871034555430d945628c45168987145105ce51886b5146502e601580b902e61eec2da8c6d0f42223c5bf41f99d4611ac7654173805602e43a187bb0b6a31b43d0830d051e367c1e086f902da05cc2cb8603092607e42814aab9e9a14823a1c0b900561d063dd85b518da1e8476584b70e851cee3dc901315a2403233cc66f073102e6555802b0ac600ac33c866f01722c0c88780b9005619e4337866d16061cec8dc910d0e121d041cc8a13147608348f447418a0a289c7528a11145225744cc89cd072e2ea465591bd087e250449f8da90d9e1b342d588bf1a02209c43487eb0a823cac308836b01561f2a33cc7410cf12bae4c289f515222a1c52d8a751b5e21b23a3c6070a721d1a4e1c709150526ce5ef8a308e7b1cf450749139a02270c1b949078c3a26ca05cc0b90e83158c015473ba3ae28f2275c01321dd02e655580b8893b2fd432d40b9817200ac33c866f0cda127453a8a8d0c1e1cea24ec0b9005619e4337866d160612745278a550c1e2baa24ed14909d612745228a1320b21adc6808907122512768a484eb093a2ecc1b9449d893a4382275ca471512183c5ea449d9766381a05cc02b0cf219bc33684eb160602e424e8a6914ea296c5128505087e08345b880bd8ae2283a05cc6190ed61d0489b87690abe41c405e80b8893b2c0c33c802b0cda19bc5e984eb093a15c45f087090d662f8c6558a3a97c71c242b8866f0d3e28fc85f8a1313fa10fc10684551ae2198a5f0ca712186288484e8a0b041a2dc25e9c77f00551a7e3848caa893b1864328849d03ee07bc6b984930d3e2ad4041469f8e4e1a7a555c557005519e60158557155629a453a8a8716062a444fa8985005615dc384886d14b619e45e9486d8a0a10346ae8c4711ce1b2c364886c97a72c0c8984aab95562984536850516062a0c0158bd30cf2294c21f8d5b1aae177c3848a4313ca26c44ba839719561ebc8de8da90d9e1b344a0893f0b5634044348c890cc63edc1b44bd396062a0c7be8a428e8f291c53890c3213a282c22a874711792aae0158bd30cf2181c58190cd0a7229c44dc89ed14ca430c52b909d081a305c3a382e111ce24fc7a290871aba36ac36884f70e3a2aaa5edc48d0b66164a5e9cb03219a181c29c8bd297ab28843a38f848c8b00443224bd394421d1c6af4b03960600ac3338a870c0e19cc33a855717371cec53a4b038056158c01585571606199c5308a6d0a0a19cc529843f0cea28741068b710ae2281a5b8c45501fe0cf47ce4b37943228b41a182db19fd2c0e01586730aae19d45818a3f142642fc51d8af10ae227f2581c02b0cea19cc2ab86071606293452781c90a0a468c42e4b038c0e2cdc50c89dd1352297420682e10e4a365c85e843910ba1b445dc8b791f962c544098b02966f181c21f8b370ae22dc44fc82e11f852dc621f86070e4908a62068228849710345a582d7121a23644588b15049614925a5c40d062e0c5406181d117c12cde282899491ab235450c422980860cf4114486d96aa21b466c4b1b94d228f45318a6115721af46554af3881a42d2436c86d0a492bae50a8a55149a28ec282906d10b52b2671c8bb317f92af63898a5495731c4c53149c390be34044e1473b9496296c39d8a2493872ff40e44995949a1cec50b446b8dea11aa436c16509c5099e16d8761103e21b447b8cf30ef604ac13341b381a606ca4c6c10301963e0a4a8c86b06d524ee17083971e723f4248fce7b14e507b637b81ed0ca1244e5238b39142523ee6cb8a2091cb365c50f48e394de2b8450448df9dde1654459c28b115b05b403748a58782223e0b685948fc70f541eb829502fe2c6a3eec4ab1a151e9e3038a3089cf) (ReplayFast.packedGroup 6 0x1ee433a89ba84cf3acc1df40b98cea1d42004c22d01720bdc49b85b50012181c3078a851516300c7778d9f11bd002649b822d149229cc533850500122a1446b8a8f1c523d5a004c937045a29245398a670a0a02e45d78267151e29241c882f70011099e54785b514921ad41334baf87220b6c28287bd0a8e243452c884f18ce15bc5064937845a2ebc549822d0c1e2a2c3038a4914e6299c28289bd13e226042bb8cfb151e306406985ab126e204a60cc6130c22181c60c86cf0d3d30661c882db19fe16a467c8c19109d33fe1c882db0a0a31a4499892d116a22fc4338eb30f96206c1b58ed5026e061c29f4cfb845a2a141168a490172299c4f88981137a2e1c50682f70ade139a67ccc890fd62b0441680cb060a0c241a181e2975f08b4549822d14920e445338a730a0a0b6c486892d0f262e1425786b31026209c4a082f719f22a147898619175d33e64de89f113021b4c56287af0f621c742ef844515410a6e384829a99db1b2c0ef8b1297c70e9c5f14ceb9e623f221e3c2d9078d0176178805c99c3187c8994cd78a0e410a669c7bd2026368c8064ccf864a04140819088924340e44904b9f89b22e7a494d03912511c8e0a58722999700dc7764095812a40ea60bc0690fad2e462ee8b90888b111460b4829804a20a21e2c2eb0789332600a8fc699231a846484cbd80da39d265cc20d1c61017612f805c99470bac7bc421f85ee087a163c06d058d326628b910a992f0bc486c47158c1e1c521b7c2db06dd2c063108e0483db18740f6449f893e2c02248c08b092131f624f8fb0989b0fc48114c4b851e3e6a601c6e11d392dc6386800f0cb91c2e3858aa08dcf1b643734ad1814a0daa4efc93313231f9c41347418c321b8432589df0c9908b611687bb0e81188e3d78e6519e50fe61fc8622914b29745818a008df312dc37c4741845a16d43a08c6d0f420a3c452498d8f723a8c375898d0f42186c568828b050e3634233875886db0c141b6884e931b11ac3758c22930f373c52e422d8aae08b2495cd9714491e1e51e8a5d1402293450b874b01fe10fc1958b7110c21d6c8d8474799d6261a33fc511199d10b60f78f68878f03441998786845b0f1c05c822d149629a453a8505085a19fc6d787af1282217c05ecb03017919fe53a856d0ae2296c0268a0f12262bc4512442d845a29d42168a4b14720e4416d8a690a0a2704197898d1306087c4a0894510a6209c3ea8d6b1dba1f0a216c22d147229d453483c7017215b421684e7989a2642216c32f14960e44282867f017908b61e384e7125602e43a38a3d147e42fc52387090f5e250442f8d01085a08b45098bb1841a0cdc6aa87c8885b291c38487af127e2de440988f3128234044ce89d112c210b452285a90d6e3774487860f0d260ea417282e30fde32244218ac11ef6110c5d8474781720f1c273892b0e8e08b430c82e118061c04384868110ba23ea601c397197108b62b6822c8e8f325c3a38995a2921ebc65589410d660b844138c4b0c0a3dda495c0b90f7e15b46388571009a244c87f88e5809a244c4d3899510be4024495850511c9244e0fa83591ed208fc11d82cb043123964d3899510be312c472875d0e26244a4cac39710ee24cc4a083d51fa21ebc15b86b31f0d24ae4ca8ab91b2632ac3598c028e8f442c8a48caa89cf1d1c1e387e709ce24ac4b089d1133a42fc63e8a2692570e5c30c80b9125625b453889dd135228b4384832f195609dc35988530c9a2afe0e889d292570e5c30c87e7017215dc55f8505194628d44ae8999139a1c2449587af195646f450889410d661b34367859d0b56209c32681291912184430981e919322402651c577157e14141cb87e719461c2465cc7af237a24fc2ce88691d31328e4be89b913da31f6197827710be209c7769030957f0e5c4b489d9134a28ac532870918aa0cbc13b8cab095e214c36791be89cf1f9c273896113a2267485f8a27148a0cbc63e44e78e8e139c51a8ea9157e28ca273d1490f5e139c49f4c9794ca298c55c8abf8d6e32aa4bbc60312ee165a3a3c747078d264630c86d90c96193488b8f068cff0b6c633884f10a62434307867e8e8f02e42b687470fce297451f896d13ba26a4516839717c615c4501474793222afc2b8874697b71d8c2ca859b0efa445c377864a932b36f44ca4747992a1d1a55fc7630db231345ed864b0c9a10ac4988abe992b0cbc19c89fa93231efc3c5832d0ae20d7c62687478fce1d1c51e8a270f3227f23a3c3970e8e14144aa8b0310ba2ef44878c67146525564fd8955132227145048c7d9d8209da3a3c96913b226945158a0101fe1d1a116c619045931de71d91bc98e3186436c864b0c9a445c0fb81ef1ae5313630c86d90c96193488b81f303d235ca625c85f104e183c4724be783de2c22116c1f51eee2c24372822c93bf445c8cf89df0d5d26ee1ae878a878f155c1e38a6914ea14145438607149602e44dd8e35130526ee53a8a870f7e15b452d82e10a8f14143038546878f155c1e3474785c20cbc5f343c793761d1c536850514860e5c1e38a8313ca25d42bb89c30f5e32ac8de8941127e1b3436785ab10d2311e3e787ef103a210c42f82e11b66209c1b48ed504e2084419547478ada0f1c2b88746970f0e5c16d8be296070b845b749bba3420f1e2ab83c713762c0c52190bf0ae2)) (q (ReplayFast.packedGroup 6 0x69a69dc979136a27a43e8404192ea26c44f287d0807b010401e854a9a6b1c2460c492b9256292a695c2eb23aa050c1be431186220df24e7c61d139d0df61be838a854f1d643a782a7059d2af65298abd00fe2852693ca69150e296c20690a29a470bc477f4d1f83fe0862605ca8714b62a3458a8c0b0cbd345e3c88c690d361af45184d13940229a45158d11874e2c3a5f1c2d917c5342e3d78c9f0d363bea47dc8fb148d341e3378359047533fe5468a39096a289267dd0bb0a5933be1978ede82e705cc51a4c71865e326a1e4c28f0791112622483e6988f1c241068c18987f34ac3d74bff8c3234445ff85989833341c3d74c1583f60e12601c6071695026607f809916212ffe0a18ec897d722d4413852105ca0b8c7454bd385ca1f2a21bc2eb0c42097c5cc8d230e3e004c0a4838b086e37d258dc14b052e2c6c2cd4b9b8a0a30525ccc72104ba348a58dc48d1be92b263768db4831b186417581ef03190d6e1ad80e689071864371848d233e4774688902d0906166c0a591de93bf19bc1ac8e4281cf0bac6fa8f95062e07dc073806e932b1b8c0c849039efe098a464c4431191239633387fe91af0b641978c1909cd20a616c8c668657183c195446b88d63f5a39dd07316291a0616c832f199d19b601c8035006e3e821f3c3e70f41053624a814c8caf110c20844e785b20cbc5f541b383660c0a267cc6912660cae16c88268547297455c8ac9149908b624a825f010102f62678a6c80c7018c05e41f9866e0c8a05ec22d147a174c51f856d13bd018e15184e700c61eec0fc40638e76183c46b822d0ba61ec449f886916f2250442f875d0bca179c414806313ba25b453a904f170a3f441cb88131dce0a4c2d48c3f06d1018e2e987b1128222fc42f860f0eb6179479088e5065602f42e987b1127e250445f885f00c50cae336866f0391018e4348b790eba1d6c30285d3170a3f441cb86810b3a1acc1b5872700c64774326812b091a07dc0f7806f0106038417780c101ea151432b832a91cb2954546866d1329235e3df86670ae215b463888e515191cee39d822d0ba61ec449f8b791282217c4148bd314ea29c41cb8c7f1bba365c3598a6f14321864447c66f1eed20a62b888a48e771efc33385710ada31c4472804d12262e6a273c2a3045a174c273888f0e7616d43dd87a11aca1acc71c914911ae1edc4d48a6d14e229bc4a0890305c223746808e3f171a2c4c6e482c11051235e2828e350f6d223e11685e50bce174c4478a7514da413c63f87b1099e1acc35e89410f7e29bc42f87210172365c50c488f845a139c2e985770a0a223c3ae8607150e27944ba8397239631fc3d885a90b56250449f8b7910d23b9c623488f89ce08b42e98bd289cf08b42e98a5d14c2139c39d8a651732358c4a0843f10be300c52644e7845a179c2f2898d0ba629a458d91a118fe1efc39086b301722ffc44742a3845a17942f385d312ba27345158edb05260a8c3ae86070c1e184c3d38a3319de139c51c8a351d4a0e5c8e58c7f0f661b3c2d485ab127e3224434883b1e490a8e1168a2d0ba62f4c515423b83ea10b410cc23f04760a8c10c47ff8c323c223e6c471140d1d1e5aa8b790e8e220a14dc7ff01a9002600485d30bce179414d875d11ae35a4303860f0c22184c5218a4519de292c51e89d112c2267417b84e7148e1c243d68941127e214c5bc87cc99df16d43dd86e10f411f361d38aa7102631a479784af19f1139e3e684e6966f181c3ad8d0b14d9235e2e98b370b6a1eec63687a1071e235c3ad86070c1e33fc2b6857119de344c3708cfb1511344e303875b1a172a0c6ad8a5291af235c0308e3899ff36f43708a60987f1fbc4218270966f15dc2e98b370eb618142f282f70c0e183c2b684e70f620e6461f89410cde22fc67f8a751e42296a67fc7b1127e2de47e886b30c96445c8ee8a8914de33ee6ad8a5489cf30fc33384e714de264452a4c3f94da26445294c2196523c8260ccccb06451f3636c8bfe853700242f285e70ba60a6c51f90bf1ad228f43e685b50f761e842b68a3b1e4223045748c191842291a60cc6b3147a235c36d8a4308fa318a3e6c7cd13bf28ec4c8cf21116722fc67a47cd85ee1f3452387090f5a26444a047cd94960bdc5ff86b313be2a9a14dc0090ba622cc3dd85b50f4a0e3c3e68c19187e15c414d8cef85b629c450187092042319a61fcc1905b630fc28290c30e121ecc4a0857310a6319c5014c3f85b6220c49f857317322d0a60cca5d14ca1c243db894110be34046018bfd1499300e2b988a48f9b1eec2da87a505ee1e8414783c102a60e3c35982db11ae1b6c3e6856d1806293c5368e3b081a1edc16a89409807141443e888310fe24fc7908abd0f651f3616d8a5d12d226945308ab90f6e2504429885f104e0cbc570850f0a221f32459c0090ba622ca14dc2db0a0a33bc14d909c91670b6c2bb8b37116627744b689a914ea472c1c885a90b561ec44a0893f10a6209c5bc88690a16142428d8ee706d20c243f581ad0f952ffe3df86730a0230fa5d7cc67140d02e616580b8966f0b6c4ec896914d20e448e58c7f0f6212bc49f8b7910d22ffa4c6c011002a26324b9d1d912e526ee00880150026242a1aec35d1b7d263600989168f9b0cbc4e9830503ae1f3249bc70314c5237e5278391166d235e333898c877f) (q (ReplayFast.packedGroup 6 0x1acc04c42a980c63e441bf85d30f7e199c2b8804d1a0e179c2f283e7070643dc1658bd707d2050c1fc86b308921d941c682a9047a026619683fb0eba1d7c04c896913b226942738a2a81330b644fd8a2d013228ca224c5d30f7e15c47c883e705961e2c2f9832d0eae0ab41c682d707f743dc1fd8d130f610fee1fd8a2d132e280a1fdc5051dd625521fcc2cb0f7e199c2f9875887071b6430c87de86ff018c33387bf06fe0e0c04584f9079e27241fc857107e616cc2db877d17d20fec26f835f04fe0a1c3c1878a87f313e433387bf0ae20fcc2db877d17d20b3426f43f38c06263c2ca438380c60dfc1c18f9107e615c41fc80bf089216cc2db877d15ae0fea224c7bf15ca10c469581ef03ee1122235cae504b2093c224c9d7010510c66fa83b509fe38ba05fd04f1376263481980bf1a390fe62b886671f221efc1af83e70f161d8c3b28bdb02862fa4585864b07de24c488b83850b2617ec82d43f38cce1efc2b8804d1a0e0f9c1658bd707d216dc25243e98596199c5f4806f017207cc5c9823887cf2efc827898d20661e6476d43838f7e239436c911718de313c21584ff0ae225da1bfc6670f7e0224043837f200e1ca42db85fb17d21d3a1bfc8e5029a31b488b8c4f219d04a653a8a6913ea270452d8a8d1df62efc5128a0f0a0a10fc3078293008614b424e8d4b11da13342ef889d08bd018e3b781290013002403143779486291c29c8a4a838722fc1f341298252179c2f285d30aee070c2ce858d0b6a0ddc66491a115d645f41c1838f05d60df21bbc1c30b6a1df409485b70b66162c2c685e70bca174c312829706fe140c1758df506fa004214bc61904ae3b2435741c38252174c0e1837707d2468414b80bd230e14141f943e98252174c1bb81c30f761e941c783b70ae230ec1f48d6111ba340486387f916863d0452789f313fd0dde09485d303860ddc2bb91a115d602f428287b107e7250445f8cb70ae2069a1c1d1a10f6202f44a0850511ba26cc16c8b37104d0dde3dd8448838704a42e9862506ee070c3b1876507060a5c8a487b106fe25044a189df117e340448483f306e60f9c35b8b39142e3c8450a43e794c63c8452a437f852e1ec41fc837f128225142578d390f1e214c42f87d505b2374c818832f13a606ac1eb8d2f1662221c0f1816120a50e0e0e187650ec60ddc09485e70ba6120c5ff91170b220e0c1e790d706fa1acc1c787b1128224fc45f8b790f262aca0e1c3770252174c2b8804d038635848a49187128234041f38d0707e60dcc2828d5b215d0f9e8c3893f16f2438c6b083f906fe34e43c78b431bba1fe21bfd187128224fc6808b790a91070e6a081c286ef1eec23587a483872fec6918bff05e612540e1430f8d2e192c25b806e834f282c29c8a0682530f9c2bb84bd034e04a48d08aeb061e436c71c914923e60ddc49f879111e616742c984730d222a2429c8a80861f1d943b1830f0b661df412b837f1cee0f3c8ac8d4919221bfa1bfc7650ec62e3c7998c4b0b1e1aba187cae50b2646dc81f830f00260174825828b086104a60d387650ec612f41f3812906fe00640a589c915ca166c1e785b3011612621bfc3e7097a069c3b187650252140c2c9837f091e006c3b181ef0efe2c22247d117052e0fe424791f30d661e3c4a0865110a634040e889d3218d0dfe1f381a7097a1d8c3b281290a060dfc39345038b3a16cc2db877d07f20fee0fb852a87f333fc8f9437f8ec644744eb877f0d2d0a5e53a8a5b220a2a32094c129079e435c0edc6e50fad04a624189c9171e307409481c303b6050c76483ef1e29070e4808917122a242c00e808d006224644388709087e14142738ccb1b4d04a624a81290efa312c8b941a787ce15dc0d391a115d60a5c86d8377202e1e441c7859d091e0bac57285950b26050c8ea876903860fe214bc57723422bac691830f05e6052c57287690b3a0a5c58d838f1a8a030c06080f50f2a24cc46e885f18e226ca187d0ed0c3e125409485b308661bfc4a483fb089d069e0d385b3061e12f42ae83cf01162b5c3be859d07ce273c393861b0ed20bac1bf85030b3619bc88b869699ff250449f8d0116f2457a2aec1a70efa167418783e71392273c393861b0ed20bac281866f03e61934359848e8a0733fc8a4848f0f5e44d41bb86b70d35123e8a4855d0f5d069e18789cf223a16540a1859315ca12f4393861b091e12244eb85030d2e069c5ee47279222242c8828918861f186418785b70efa3b248b9825722b2273c249858f092a07344e480830e4d2b5601683d6870718640ed8c1d1efe0e343508ad4861f04a45728619236e165481f89cf17f60e0c372830e897b0f9c2bb8149097a1d8c3b285950b3616742d9877d1e66445c3bf869723422bac6a490db06ee1e426a4d15904ae312c1c546978c9e0a3432544bd87ce05242bb84bd23422bac6a489a306ee1a5c3c84d4f8292462a6a4c4bd0112021c1f3814d0ae2401c2d985b70efa348c12b90ed03321c8c6fa80f29a8b1e5449988dd136634f616c832f200512f61f38149011215c425e814d1a4602041798bfa98db05340a489c903b602020a6c0870112053225ed1490f5e250449f8d0116f244fc8c5859d0b6616dc3be8c690f2a2b5c07790c7071e0bac0fb831a87cf1eec2da8c6d07ce0eec7eb84bd15f2180c8f381a78ae2) (ReplayFast.packedGroup 6 0x2bcc85940f18f7e08d43be824f05921d5415a8c4b01e103ce01080b900c63e4404c87bf1a4e03cc1528751021b1acc0868abd0546063e71c81f1081a42dc4a08933154e0f8a088c0870116252436f80830402188464b40f3817e13fc7c887bf0bf611ac2ca814300de0b243a882b5079203c60e2821481df2aec4a48082817f1efc3ab82c90efa08d2010c0b90132018c3df80ef017e03c417580f30e7e00841e789c9046a16cc2db8df5182a14aa010c73700421cfc04481ff089e1ca40c7843701b225245ee8df50102153c3be40f380c6026405c80f101de02fc07984ff09f204441e78011002a004c82789bb183a441448841119bea0bac0a48d4f071616dc3be81fb04ae2b5c8ea40f385d61efc0798111079e272412c82350eaa16cc2db877d029b0a34295411185d61efc0448111031e2f742d985b70efa15c43c48ad70a5607ac20e411182920bac12c8ba11efe0e343aa83b50efa2bec8f340f3886e03640868df5183a1d5463783cf059e153c04040f180c603bc05f80f102221cfc1e78089031e1ca45ee814d0b6e15c43bf80f31a461c8c040411181e2018c7c88099017203bc05f8d27079e05240c7821317ba04442ce877d0ae20a24143827f0716269c3b386a9157a0a8c86a8c651325084e05c809900c63e4407780bf1a4e03c41e7819702921d146a7859d0efa084c55e82a321aa103485b89331282342a109cd2704ae1aa4302876719c20e2c061838f042634f45154213842607c420687951a7a24cc66f8a2c83e329b44ba89b113ca07c45184213949e26844ea8965145207c628284e682231efc5ee87550b3a1acc0868abd05462c1c86a40f180c63e4404c80b901de02fc3df80f10e021cfc0ff82350b3a349c109871f157a0a8c86a840d15e623644708b1716be33641b940f180c63e4404c80b901de272405f87bf1a4e03c40f882cf05121d34143825904fe0b5c1788bf307122af415182350b3a044486a840d0d7a42dc499869a83e307c427684f90c8a413c4dd898d1db6181c20682d9210d07c669380ef13921efc3aa86b3021a2af41518fa5079207c41c2838905ae0bc408882358ae20fca088ce390b3a163c18681110bde10d461f8e3715e6103446c8f45162e331446a41119a3a005408841f19bd22bec00d8013089a17ba086cc171be103c607880ef8ba617942f3810c817f02e404c80631f221efc0f880bf079e02240a480ef0e52053421b842f1a66020411a877d1bea153a077c2eb20aa13fc6fa838b195e0a1412a40bf80c61efc0f8857105d602e404c8f911392096411e81ff017e13e426f871f07e63e943be80ef058d08f61758ddb0ea237d460e86fd1f4a0a348ea41f18172026403187bf0ae20d7c3c5876503e20f3c04481490b2a166c3be85fb20aa2f5439486a3050e0e2a0f8c765139209640f8870103fe084c27c84df047a0fca12cc2cf04fe0a1c1c2423d8efa312c32342139a3a01fc32241ff811231b439441f1a0aa376c3a884f9055205240a18d1d002a004c76d8df1022312d448840b980c61efc33a8571009a02e42e985e50bce0434165811106b208f42f982b10ead044603187bf0cea15c405c85d30bca179c08682cb009a02640888e77033b17cc3ab41118596179c2f286751f221efc2f987570eb22e4c12c823905e20a340ff410da09e26ec4c8898c8173018c33a8571009a067404382cb01720d6411e823f0222084c0f889c9155a020a05cc063033a0b2c04387bf0cea15c402680991f22043473b81110172376c11c828d04ab1df481f86fc821b018c0ce82cb010e022c3df86750ae2013404c8f9104aa1e2c196837f0286263c0868df107920f9c5c9873904720a343be43e78eae17ec2358385056a0b5c101859308e60f9c5318ab907d10f9e71c83ef1c760f9a1f7c50511062174191410d85961efc33a8571009a02e43ac87010e4209642fd82d70b2611cc1f3810d14c60fa65348a6115fe28aa1f3ca6f145a29b457f8a74821b1414086437f86fe16543be8c4b15e90dfe16586750f7e02e43ac82ad04b217ec57b838884ab0b2c33a876504b202e46ed82a9028601bc1e4825485533ccc2ca4259810e022c1568b93071a0e142378238833b018c3df86750ae202640ce82eb06b209641e789c91b3607c40f3877d13ae234c48c8917121610c430385051695096604481490b2a09643be419d80c61efc33a8571009a3e440ce83cf07ce13e41f985b70efa0b3426f8285051a0f2411c896f0709067603186750f7e02240a480f1031e067439482a90c061d3c3ab82890ef90aa62fd918a833b018c0ce86df082d096616685fb17a906760318675033a0b3420b419d82921efc3ac85fb0b2904363df8c2517ee24e2078c1490ae22724086819d0bfe462a04cc0630f7e199c1bf85e50bce02642b880bf01e2096473b82a505562f5c3a886ef0321096612c814302d62fa4163806f09fe30f45eb425985d62e841c68df505422f5a078c5e70cce1efc1af878b0be603c473b82a50ead03c63b287631f2203c40a18b0b07de272a078c7650ec63e041c685b704b2166488b8e4e81330dfc2f385e500c6199c7c887bf0ae2013468383e705962f5c1f485b7028602641c7837d05e603c42fb817a8133018c7c8837f0bce17943df86670ae2013468383e707060b2c2e990f7055239dc08880b9047a)))) (q (q (ReplayFast.packedGroup 6 0x3b425cc557209d10ae00980150022133c76d86670076244c21584b9098201b43df82a6899f004c00a801101de278c48b84cf0b3a168448a87b91e35133e00980150022245c07789e30a0e199c26789150f721bac34b82d90ec22aac42c83fd0ca607447ef87a28d2f1bac00a86050c1e192c20b8c4f00c1133e00980150022245c07789e30a0e199c1d384cf0c0a183c584841703a223944e983fd16b11a2e2e28060893b0cbc16c849c8cf71754684464787223aba322c06904ae37aa289c6e51a4112d67c888c688471d7c1a6830487e30b64558890d033e0c8c28a85131ec50bf662581790c3e194425f83f1084601ba02fc4210a66312c328400596f22d542838fcd0f22148413e8163095a32243e7805b100a223447f8645000a035417e84b5097a220a002c005014e017a322cb550a0e14842568881081a0ffc36a84b501aa029c05288830d16335a25acb550a4212b475984b51581185600280a519ae31e4269c4d308fd180e2ea850d1ab517fe7b98f8c85730ae41ec45f387160e140c98e768abb15742358a5c8bdf29dc53f86bd14f116464cd8a6a8b1f3e5c292858d94b61034543458b89fe0a9a2aec46b1b75153e3d881fd83fa25022a4cc71146904a617881288a572374746409b8d92026a281c7a50dd2368a11ec8bf10be08f2275c1f700dd137621c843d154509ce5898733115209cc10e91a6899b1eec265c7a30f420ee46d144bd902a185436a44b59ece0b7436a84a58c2e220a24ec3a717c1123e625903689072a3c5618a8a88df46844d58ce3017911ae283850514d511a63dd87a30f421724765444f8a2e03ba226c345185e2dba025c04b0ce208ea0c0c18106491126161806707f5078627a81e1106222ba21bc3e314cd10d619c8a0c886707dc3264431802a13aa190c33b0e5a0c820aac17f02aa3c72217c9fd1052289a190ca9712362ac44918ae9123a2de419d8320883b1b0c36287ea882f0054008801312210c8619083ef8d9a3f52190cb79102614143f583ef16461d74221832087f706941ec42098586082478e83d887df322c308861307dd0fe68a191d483672d545de81b30a410fce79887e519d50fbe3f587cb02060c92131c28104c50fa60fa835706290b0616086bb0e650f9e7878b8b0e661cc47f583f686c300e401a836113510f8e52c840d15090f265748bcc83e72c2c0f9806e86433fcc19086608713237c516437f88e227e21bac2c314490c363af833b199d0b5652b8c7b15050b2e52e8a651c0e2932150c2a10d510b1e0a08ee4856b312c72842ad865e0cec51b42a983de411a152cd0f1d963942151c67f110509563af836a849f29c45818a0a847b10fc22a875f15c108d6026823884272a1c51c89f7144908065458a850d7a2a4a0b8cf290d5a3ca431f86b081db07fc3af8af0801716ec0b887a5001603b429941ff887e083419e80ff11de33120c8c191146107f642f8c7083e32fc434c41eb879e069a0e2caf920f1070e69487ac834f240c1c6419d946229b43cb8a06833324dc532419194c203cc5d7418f84ae1b7c354414d8c121c14086412984a60e2a088c70509950436602869081e70b6451840f1887e3fb2077c557001103660d38a0e801315b400440bf86fa06641788082817347cc04cc2d91c45008616c8c4680131dbc010800880c729b452991af143900860318f910f7e026405c802101e60bac05f8721055a0acc71c8385071e37d427f85b3046a174c08840bf80c61efc04c80b901e600841498f91017e0a9415580ef01b203c427f87451bea0644134917503a2043471c90d5157a0a8c58a88d911c22b8c5a38c1316be227449a87b123de2d4428285df10263cf45c5867b0f3e1f42086ce3914d228941068c0a81e3018c7c8802101e6026405c87bf017e0aac15280ef01b2416c3598fa501e2174c86a8abd0546103416a8cf481e30aac17580f103320df48ea828d0efa180c2b8898e81e337d41ba8c4b096e165a06ccb99086e036430f8df50332020a077cddb0ea237d40c8819900d2053205fc08b089e04341c78df509fe03c42e980bf01de38e4088c11121aa2af4151840d23de1ec454e81c31281044653a8a6914b63bec3ec40bf821a37d427f82eb0ae202fa086c2eb17420e140a1814b03f6475205fc08b089e021c3df872b017e1d5c3a785d3054204341c2838f02522af415190d5081a47bc54e872e81e7008405c80631f22026407987010e42349c55e82a3038a35da079c0210172018c7c8809901e6174c0c782a5055e0aac693819d0f62250449f88dd16f243d4045844f0d661e4c1c787850332044455e8af30545044606c8433022106763df819c839b0e3c6e687b0831f03cc2f980f30ba60084045844f0172018c7c880990f7e063c0778d27157a0a8c3d881c5128103be12e80d9021a13740e6814b01dd063e3ab874f05420b240868fa50dfa0f2425b84c1070a06643b382f103f9043636e8df10866050c84180ee81e7008405c80631f2202643df80f303d6349c08684690e8a07c455e82a321aa07140c788770d7a33bc6978979136a09dc51941f18116113c04391891292020c2fd8ae4821b043482d41eb81e60084045844f0172018c7c88099139203c43a684ff08d203bc6938abd0546071449981eb0b3a345a0f5c08b08d60ad410a801b0932164a0e2c8dd1a02) (q (ReplayFast.packedGroup 6 0x219443f8ae306d222941b085fb03a206b4136882710d60dac3b0886510ee1acc3738325040602ac11a82b707a6024c7de8f44854f1f9c558890d054e067225dc4bb032218245048c6714c517ee31a8d6b1ccd10be2178a3c898305e437986db046231421c0ca2d14ba2864536838114dd12ee7558a30854f182447142879cd629da11ac571046905e63dc87a10f4605e42e4806f050e17ec3ac42318f72199c375875709821d8c3c587a10f4605e4143806f097e12ec6c68231054d130637586670f7213023bfc9fb145e289c51684718baa11c23abc6eb0cce1ee43ac85fb0f411d565148f4114551d4e3348ac88e9b287c35e8a1c8e8b184c44181b50cc105be0b78a0088d3359425a8c4b08d11cfe00d861d17cd1cee42f90088e7319bc6594737859e1d4a177c2ed05de020237bc70919a62992236c7a30f4a1bdc6d140e181c202020fcca170e9607e211dc76b1a7d072e337823b0c9e11b402640bf817e0df40e582f385e6020238fc71f0e420042397cd511ded1c9e4bf830716ba0c2c16f83a51f79011e3f580471f791c8e5058a710dff03fc26746fd945e28b451585d50b42330a202c7c7080a2b12377c2eb07151b9e1708ca689cb1aa427286ae813302643d84687874e1a1a2e6cfd70f7217347c746b18c0e101c20780271a02141c5e5870917a2209c61987ad036a24fc4a1888111e6242463c85831e1e02c426887cb107e228c23f86b5171a2c1462c8b0c84cf06d4303859f0b4609cc7de82670c6509ce67686cb04e5099e0da82d9234d064e1c5838503260f3a0d9cb5504ce32a43598d590365099e5dc8b5504cd11465148f211459038e0718080879b11442ad43838a0e3e5c290879f019e031c805422d84be0f320bbc6190dce1b641c1818f0d4e1aa40088d91045a2b940bb87228d471844729469ba3922a4a042c64d0c9607dc214806e810740e44ba4081810202140418010823f03440ee833105b234345a9811e8d2f299c2d08a7c8b973a5455045bb9542314c562453b8272284a1a4ca031432293c52e834914d914561708a3e8a0703ac03744cf8a3a2ca44a943df8f8e3a7c1ef852480970d5c02540519d5a0142261c4cb16fe172c1dd87a489831e8432584bf184512e62b687bb096a0e3c16c8c6710ae2d7c427851705b203bc25c840d01a23a142ce87a10d6620a45a98e8c897338ac52844b58f4a172c6f743f99e6e286a142ca6d0f9a290a046c7bb011905be20689fe811b0edc3d2808d02de02de2dd80ee811b0edc3d187a5098602341758017050a37bc0378ca3016e32f2142c06902ee3f820b7c3b70f461e94261808d05d63afc1428da500de0fe40bb81bf1fc1023617583b70f461e945968b7f0dee05bc8a181ef078900f651d8a4f08e227fa018c3bd0f4500766e88a60802b16a43618790802703e43e34011803a267c01e8d1d06a21de448d8ab1168e248c5748013002a0044438808d00620834102832906461d7417287b1089a1ebc330853b03121c748278aa10f8e10e42aa89ba889b2f9438d84d50cc510c63af915085a3246c558820d067e248c5748d550cb90a2614482d0882f1134265403d8026005400884b5007a38021f8c34704ed00f600e899f07e22efc25a871d0972246c5a38b510f62249c3ea8ab1123a21a45bc801500260044438808d00620cec01e88c705c20e5c7fc8fff07ae0dac5fc84cf02a900f600e899f09722eb400a8013002221c4046803107e22efc19d82771db6246c5a387b10ba610c420b8233098200f428e87d71185133e6098ab115c203fc3af82e505c62b6c2a0403d8972246c5a387b10ba6004c00a8011007a413a260c4b907e22efc00e899f067631d425a871d12362d1c3d885d316a210c420b891d16f22d540098015002221c404680310eda1f5c29a855513c626ec2a685db122e156c7e6827d11a110c665084b887e312e449387d512362ac45a3892315d200744cf801500260044438808d00620cec64f8417098210c436d8cd31db60b64818819f0f5e1c0438d86550cb2133c4f183f10a3a3ffc2e085151015133e3de85b500561eac3a8838f12ad130600e8c5b133d12e600e8771133d12d600e8bc9133d11365678502885708343d78c19044b25043ae9076807719bc37084cd0e8100762ab904f002600540088563122e14142b689bb0076007407789e30baa356a01dc03b0ada26ea076c0ed0eb62bc201dc563007501fe16c844c8077004c00a8011122e00ec07789e30a0e10ac46986070cea347403f89150f7208942ce8f8f17ea231a112c507002a004c008874305c212d203fc507066e181c206801500260044438808d0062168403f8c5d0a421d0c38d86d1116222dc45a82e5168e2c5c571883912661ec466288130bb610e4112403b8f7e005400980110856234c48b84c101de278c303803b09723b6c6c983590ed6086482781d10e763d6a25cc0150026004421588d3122e0b642a384b8898300540098011098203bc46144c1802600540088d1d098224547c888c7099e334c76d44cf85c20cdc00a8013002210ac4698647122d130600980150022245c283842b11a610342d08521116e30b44588b17002a004c008842b11a6347448b840d0ae240cc10687d31ce21c0427690548857004c00a801108a600ec33384cf1db6244c68e842b11ca105c30785712066) (ReplayFast.packedGroup 6 0x3fc4ff411f83de073a047cab5135e0202028c61900a20bac4ef86e306b6004c37086d90d6608ec2b1802f0e121ebc49f894316f2242459c8a25142e156c50d40518ac61b8400986d90d66186408f85570ada01442b8808e823f0d640fa85710395023e3c3811f0b4229ec50d8709011d047e3c8863d1266217c38488fa817f15c40174051925634144c1402f8e4629ea009c6e1005e1b9436c86b30efa08c408f81cd0ac215948db837506fe0e04008829300a228dc54989bd130227c45248a7314b228344c58709087e24cc49688bf1a022d1c5c888c90cc62ff46dc85cb036e004a028c6e50efa0734370837f1d9200bc02880bf010205045b485f707860b1a05fc6e50efa07348db838100220dfc36c86e1005e08c42b0856506ea00ac0b481c1017d05a630c81690ed102fe02680bf06c630e205fc2d70ee21c2405f82d114250e063be872e86ff1b9401781cd00a2047c118861906fe02043b6890686ff1db455a43758d662a445478749148d073611886d9039a0dd419d8a8e86eb08c4370802f0d66316c549869f1491073608f82310dc21b640178ec902a61acc0e6897d137227b45488a65151e291c64087930f220e7c2d48c890ee6246c5a3905f14e20bcc6d587f283d3050404041cd846200bc0e68b4f1491073635986d90dc208c434f81cc83b710b40708316839b060c5494169823e08c43b6411f84621b943be8ec90dc61b8436c85e3236e16540b487c11a8d03060f4919c817f0e648a88a1080a312542108050805f08c40ed85e70bca3b240a186e50efa00442cc849505e2097430c869d1596276c05f838f2116178c01786e10db2174c0e68a9114722a4c197837f0182020464b81d103d20dd408f437f94ea03d40878cd50aca29a20e6c6b3092a1a8417881cd071500be76481430dca0dfc350859b1d92050c3718df505d60df46db802f00210dfe30c8995190900be30c802f0dc6426460e42f38a0a0d3a178c2f105e50d7e2c48efd08fd0d263ad87910a3218ba19fc33f1246246c1688ae91562304c65c8cc5020a1d6c3ae84610c1637943fb43318baa22ca15bc5d518421472157cc2f20610a9e0438192850b1e942e78dee846f09dc1d38dfa8463158c07741c5838a03ba114c06b1b62343a0e2c1c50f76362a0ffc17505160c4c1e041c58f76002a05bc5d30a9d002e05b80ef0f4a15ac7eb81c5001507e63dd84c280430cbc01041c9855e085a0c8ca111d4a33bc215411f85b22f0a049c66f012503ce75385a315b2203a078ca350eaa28c2049c61d20cd018e23c8fc0808f0b6c43e403d812619cc01e80630cea08c47c88cd3050900f666980630322024c33a8231007a011c2ab8f910baa0d22023ca77143628bc16c820d008d018e0c880630aba157c0784047866e011c19140f181e2141c04986730322018c33a82310f72047c046822881e3024c0c880630ce606cc11880f30cea03c43af875b03f221840238ae9054e1bdc3e441b394a2141c52640f394ee141c53040f19436141c50b40638ad61ee40498673046219d415b819100c615445368a4f143228fc6cb80470de228b2031c75f0eb614345288a1b03fe281201ec5570079011e4308ae9107221745dc8607041a33140ee908508ae2cf201ec191012619cc33a8231007a0adc3f3804714a6293c52881c90a1a181c7c44047807a0adc049867504621ee40238a1d148629b421f87250d1638e2023c03d056e024c33a8047147e28b44b98a18808f08c40498675032200f415b8047087e181c6628a1b14221434078404791ce2ef4023850d145e0fe4520404795d2181c3f3881e807b024c0c886730cea08c42ae803d14ba29845268a17235a083421f83c9118100f63dc82371f1e167404986730322157401e81130cea08c403189a112ca294c5148a4f142a275416c83311b0a181c5c1840f03ba27ac5d583070366032c41a804680c71ee411b8f8f0b3a024c339867504620d7c4ba89b113ca28c40798a1d14da16fc198843f117a23044628b9b16aa2ef46168ae910ca034c79f89eb0f36018a1afc7b9046e3e3c2ce80930ce606442ae8675081a41ec4588c1318e611446c28a18846f06442ae80930ce619d411887e706be08dc51f8e19147508de2ae8237050a15741af87e70c0e38641c4435f948629b45298ef50a3d0d265368a3f145a387c50c428594a628a451d8e1f142908de5308a3d142e387c51541918f7208dc077403d812619cc33a82310ac615747c8803d050a1f9c0c8834913f628044fe89f9065e191a1a4c7e7050a181c0ff837f14250ade3dc85cd18ad08a653b8a5114362814520822914bd047e53b8a51143628bc502811f14bd0a9e5178507145506461a48a2c82f302240438728812715c43dc81790f161304806809306bd05e604981790f7213048068f8f0db61acc11885630fce38e43b58009070215743b08883103e21944738ae30ada072403186310a8e2112049c56d0ae205e436d87b909823e3c0c8900d0fce08c437987a51b060a9c71c876b001215743b08859176e0e3c0a9855d192a024a153c5670a661e042b5804d2052006c68f4235818202020c8c1910aae158c077855c832305e45db87b909821e947c786db0f160cb41df900d071e054c11885570ada158c04982a7109d024e3f386b32366064421784bb104e1d8443e881f10d6))) (q (ReplayFast.packedGroup 6 0x111c358c4d109aa160a306c60d05ce2432355c82f03c51a863e787eb103a1f2c1f08cf682bf057c0b181228d3f0a1c5038cdd14d902fe07780be8d3b082c38e8bb28d171b446308b808d0f214435889408cdb306c2ad45ef9bf229720e1c2f10ed103f62d085d5038503e607e80f91545173e5278a7514ba345453645cd81ba08d22e5c081062d16fe6d58b290c6d16ee0d0905c8a6329ec3828a78889b1eec20b442f8e0a27ba18cc9670fe61c5c736405f8632017c18e43bd95a2035a02fc76700be0bba0f6cda5077a07b2201c61d085d07b62e78da516fe07dc0f6831b0ece0bbc15cc4210ca107b66d281f70b9e2dfc298865103da10ba0bbca110b7e28dc0bb8a3917923a948a88f910fcd05de50885bf146e08344fd8cef139a25744cc8a97123a248c48d892715d22d1c55887d51b2e289c15c8a2f17920644226905f191a31d422583290e021ec407d85d30b7605dc51842b992362ac410682b91fb628b215cc92315d2246c5588ce701f603dc49387d5123a2d5410689cd12ba266463a83230eba0b8c33087c909ae0ae42a68a2a8573112c2d08f970806045415c45bf942227ec2b68a2901da155c516458985d61dac5fd457fa29247cc31e89410d6e217c6808bb1143d159e386870a8a7f14fc53745478c0e10345b080468a7f26a44b689dd145a025c068839118ce213c42b886710f62d7c67983690a4614942bd857f0486091c59542cb8596298a1c1c5a10705147e50280d114bd14661c78192815b1e341988201015a15b429f43318ede02b429f8e3913461e343b8891d1246246c5bc8ae9168e0cc40158677072617bc3a6896712d61622198c0ad0a7e268c2808771124e1f5448d8b4712462ba448e8e390d661e34198874d0a3e14641c98589005a1ebc1ec870112bd1466056853f0ee224745bc88130ac2151a198c33b04361dc448d8b4712462ba471c83930ee2246c5a3905f124e1f5461385cb13461cac6978c75110e2b142df8849024300b42e640ad8f1a1a1c19882010ee2247448d892716aa2d1c3ea80ad005a1ebc71b81210a32159419d854707ae1034296c78f0a4104863c683310402246c5a387af1c6e1b4c64f835318ea0482056c91b168e417c71c892315d2123c619891d16f202b429a85cb0b7e013c1d587950b4e2fe43d840ad8f1a1a1c2298331040238e461385cb0ace1dc421f866d123a248c48d8c31088a30b45748b47182602443a2868b216614b46d58cb51bc22a8405688a10f8e120420087f08d17198414f865a8d0f1e341988201152e249c3ea891b15622d1c4918ae906761d7c71c85cb091e327c7ff8faf18ea221c69d41218f1a0cc41008e3906a61de44918ae9091e30cc49387d5124a2ed448d8b47123a309c2e589a30e5627a45408ac5077e417c42481a10f6204841ec46738756068c014c0290f29191e555852105c60b9445b8ac1185a252a198c3310aae159a198c78d066208c42f743318a1a10fc2b88519066211522c4ce391866309c2e585bf0b121c5454045fb8b4e379a2f8c2d9170620a22e6c2c507b1172e36886c3150100162d08004894b0b8c25245bf8b7e2a043698d3a8b7f1b1435e80408b131af436989e9077d159e53786bd14d9151e53186bd14c114fe52a86bd14a5147e28f83371449147e19b874c8a33282435e8a0687272f9438d839289831ef43454463881a1d6c06f8c7b03ba077c0eb8e5d0fc2322425784a90a52118c0688044897b1dc45bd87e889770cd416c8ffe891f1c6c59f42fb8c0e2ee45bc8883173a0bec3c94461995214847598fbe88af26dc040445195be1d743e443898ada15c42ab89fd1476158c51e804d01de29042838389147e450421f80ed0a82284c4628d0710ca1e5c513442f8c360202202c285091e35921c4c56301de29041c48a43147a141c303896113a22674217803d1496168420287911026236c36887eb158a2fac4a08f5d0f621ebc2ed8b66885f27f451e85071486181c4b089d1133a291c38487af2102250449f894311ba22d468088271f9624245e58dc904ce148c29080cf04e63ef21c4c55f147e290c51e80ef14820e242b98a3a871317543038add0fb21684384838914950e660eb83991ecd09d63ee8274885b136414c87f2885713cc231441385de0c6a03bc5070b0a160c30a813500ee11fa202ca3d0b42141c49988b50a42103461443f98b56033c63543d3818608d21e4c775123a2de42d48c0d16c90efe6299062873f1b2c1d181df1ee100165aa80051f2d0e663ad875f03790e2601e8a4687033a84318862f03ae10121bfcec90109082619b8208861b39e45cf427380b209ca157c32f055d08f6287830c81e7033c0794001800212f20a7c3390479024e00d8092823f0d1434340e585da047a040c0e5010104fe09f8080828b051404040db81b6020206ec0dd0101052e0a580808143028404040198032053a0a8c01902a1005e00b814e86eb28945978a5a86b728045028fcd141d0b5e37086d9002617c2168c659082505a6283859f08122d5a009c0130dc21b6435980510ac6155c0b48a7f14d229d46d785d5204e250445f8f2114b615cc0e0416982d21aac37e42c793fe08ee15b8a04839f15c450541cd81863e5a0e5cc47143507062ae8a7f22ba283c7f78a7482d325f44dc89ed152215c451a8a0b17c629920a0c53f18e6) (q (ReplayFast.packedGroup 6 0x2682118c231137a0d8601a803906c226842b08ce313490d8601b803500721dc4491891b15d2304c330875b196900ae01b8039005626f420989b106c22f32209c02b137a199c4dc803700721c24331836191da21fc1b0856313490d8629a836080571dbc01589ad0a1a2abc79e43f385c62f4a1f2c71319f60f9408643cb84be095c0a2813b091601ba1deca7b007a29f21a5c5a91c390be617c89f1069608c44f0434b877a0d2c37f89dc877b0be44f8857113890d2e17c855713e10d0e0f6853308521084765841286671ad45a042f986760be2184c13f00dd0be65d38d2e840f0a0c6d141d38f7612d208bc619086502ce7958207179a135c22340a985f21dd2048c7bb0f1501ce068854680e32cec6724001804a1fbc47e8c8903a6397406588830002310a027c04f00e22de41ce8795177a0bdc70a80a90611013e0388b79073a1e545de821b009e0d1c6f1404f96f2262c1ce8795095e01cc012804f05b604644418b79073a1e54039886916da43240d6857d016501c65bc807113160e743ca84af00e609ec0128117009e21a416d89bd16da43240d6815b0fde1f3c64488fd11960ccc4418e5d01210cce13d86290d1a1b52059c07316f2262c13d839d0f2a12bc02780250fde210c3f5882d0f9e207443482db03c632c41b580b3026e01d438543099bc60b6c0278073004a2de41ce8795131612bc08c888304f621a45de83050a363b342be836a815301cc5bc898b04f60e743ca84af004a045c0278869177a0b6c33e834b21920c146f190350686146c2be8ecc80e70b6c054804f022e2de41ce8795131612bc5de8309004601cc31281650666154a1a1cb79131621a416d88830d1a2db2199c2db018b21a45bc8ee681532ef416d839d06122de43ca898b1ad6013c4348ee70152146c0b284af00461f3c402833280e72ef416d839d06122de43ca8165004635ac039851b01520314199c34501ad09c638f86a8818b2de41ce8795131612bc027886905b6201477387ce80e72ef416d839d06122de43ca8165131612bc0118d6b00e2013c4418073069a03144de8a85102a0f2a039c2db16f2262c0568685177a0e74184879502ca12bc0118117009e21a40398ee7206901ce5bc839d0f2a05944c584af0046013c43482db1ed61f3c3f7881d100a210c1de85a100e5045e038804f10d22ef45bc839d05b6262c3ca8f2f095e0d0c28b82710aee169c1998d6b0612008c3e78805077a0d3408b85ad099e29ca199c27110d22de41ce872b1e5e1e544c584af009e169c01287ef219215f441782db1106087c37e42718686145c5bc839d0f2a262c2578f2f009e2ef41998271004a0fcc1a591be87e70ccc1388b79073a1e5443486aa86670d9c17b878d16f201c4395898b0d661b1c1ce87950686145c2578f2f009e21a45de82db130229f48308a850c3200ac32681d11ad60c240b287cf100a0ccc1de434396f2013c038870d13021cac53383f31076205c3f48343073a2ef416d821f0d2e01cc184470d86862de4395839d0f2a21a4138821f0d571a5c0ad90c88d2f00945bc898b0d8e0e743ca84af1e5e013c43482db0fde20bc0f181ad06d101ce5bc87e9073a1e544c5886905b601ca138cb79073a1e544c584af1e5e013c4348bbd05b635ac184834d004605943e787ef103a201442183bd00e7146c065888316da4324039827086872de41ce80710e561e544c584af1e5e013c4348bbd05b615dc7e685a70d2e25a44d287cf0fd6201410f83431ad60c241a683bc86872de41ce87950b4e262c257804f10d20b6c1a186aa8e17136c5b646ab8232220a2d6c54d0d2d15a653286c714c1154e487903486df181c536435b937a260455143438afa396c0d6836e823309ec82986fc80e701d409b407190d22de416d8c69219201c408c856301de181c0398a5e82332ef41ce82db0a2e319c0778b79073a1e342b8835a80e301c43958b7918d221a4864815b154e12bc16d8ee7009e2ef41ce832f16620c143f788fd0daa046428d8b7682332de455380710e560b6c4348ee718d212bc02790c902b62ef41978b310fde23f436a8b6d0d1a016c466809196f231a443490c902b62a9c25782db110615f42d6407196f231a443490c902b62a9c2578b6d05b63b9c0278bbd073a01c401180a50fde1fac644882f1086200c40b809105462aa408c8d6b068a035c49e851b026e01d41388882823306b408c81e28547299463381ce823331a40ad82f706ce086c8dc8c491c82136c43980750e222d1c09b857b0f6502465bc8aa718d212bc43490c902b60b6c773804f073a2ef45b6807100461fac40187ef105e322405285170aa2035c1a28b19035a087c0f186fd0d8e26e41518a7080e30c141848343068a00940d681cf0fde2aa4355404f809e2764038856313e101c65de839d05b601c4061901e80e715f44414071809e27645bc839d0f2a167429983fd00e21dd44918c2d0ac23aea038c34d138a15a42a989d518560242027cb791a62145c2d089e1009e03bc4f8404f977a0e7416d804f0a36407a027c2db073a16845bc898b0d661dbc4f08bbd16aa220c02780cb0612074431489e50056398c329404f85b6220c5bc898b00e601c402788690232206c41f813704e20dba08cc2db110626244a681188dfb18a47ac46f78b4e2df2378ccf70a4d1b8e0758b7e8d7b) (ReplayFast.packedGroup 6 0x146337809306b207d410c804d024a271c837831d05de223c327828f083e014437d4021804201fc3df8a7a80ff01fc50d833700fe1c2450d820d039607f617c87ae80ff15b403f809303fa28bc2b8804d043307d43378359043107f62b8807f032229fc4b8851f093901fe2b6856b009a064453f807f1a0e28ba03fca0512e201fc2a88a6a83231eec010c0090ede064416383bd00421c242ab87390f5e16440fe8a2e858f0644502800914fe0b1c53d86670f160d745178359143611462ab8a6b01da15b4528435d940a25c403f849d14d6154428f42c794fe0644502833900121c243d7894110be34042288a1b0e7234445174191801215cc1ae8a1b12e208340108a7f055e28bc60f855f0ad6199c1128a7a8043286c19b876f077a00f41638021071202340c842c785c2072a121c75f162e304c1634063848a090c031476b8ed611fa1bfc61906fd1dae45085ac81d303a41ab81f500bd1bb621486ec8ecb154c7a344d18c1e1c2444d87ad128224fc68088f30cb613443bd474d8c36187406e46ed8dda194a3a1cdf506f91bfe255864782ce1a5a2f7cb49188114c6056879089cf038448644558d8a1b0c22e42ab8022276c15580e4858f17042a0423b8cfa15f20e0cb17156211420a0c32f04ee217c3a640098ada002201dc62908b900d653887f514dd00262b8876b0012158c2ae803b047608340e08a4f14a227fc2ea803519e2050211dc76b00121eca0e0c76b0ac600242ae8571007607044d3823b12da29ac501804301e60894538803d14ea16841638a6d0c0e10346a686470d161172163c76b001229ac01e8a750b42158c2ae87630cce17b43d78701002638ea11dcaf10475070650b8a0114ba2bc4526403b8ae21dac004856309ce00ec0e08a5f03a7261c26741c180120b1c3b580090ac6157422a82f705b21e641e381c119d20e3c01e85d503a629ec298872f14a1115607f821b0ed600242ae87650dfe25c453b8a51145e181c21f835918062f7c22a8fa1071222f4107808d1bea2ee45aa8b7914fe126c5e3846d881a2c54317827b0ef900ee3b1876513be139c2b8856300121dac01d81c108da14fc4fd8d2d140914fe07f8799099e28ba236c969140201fc515403b8ec61d944ef84e70ae21dac00485630aba00f43dd81f908da00ec1c7853f0bde358229fc77f078e0b1a273c21b0ae21dac00485630aba1d943b18a6b14ba280c52784e714da277c51680d10f3607e401d853f0711139e5358a5d12da157420686070f6a00f453a85a109ce2c1c290868b0e862d6c36988b505c624cc409877c8f6b181c5358a5d12da157453887090f5e250449f894311ba22d468088271f96242483d826717951cbe4b8872f14ed1eae2a9845c844b1c243d58a19041a0cdc69a82250f5d1eae3d58709041a0cdc6d38fb90f6a250442f8d0108a11ece50c87ab9436285415b8a168f4729d453f8a5b056e29a23cdc96d14ea12745164787a096064a1f9c60720d10be64a0875d11d100d607f8034805700ac1f9400180560be4000435b85f20d6a08cc2f902311e1617c90348d4300ac17c86a088c700ac17c8462894f0be4253400580560be400240f980560be407c478380560be4748431980560be418c446185f200ac23046478056191a2b3c02b05f2159a031c2f90056018a1c0c2f900560e02216c2f9005610b21dfc2f900560efa157c02b05f20aba11bc2f9005608da19fc02b05f20cfa139c2f904e50f7e01583de84cf00ac17c826681370be404d44dd80560be426e472785f200ac393438380560be41c143f185f200ac1f8478180560be47de449d80560be424e407f85f200ac03f415580560be40aa477d85f2469a11ec2f90479082617c802b04110f9e01583e6883b0be420e432185f200ac190475b85f2333a33fc02b0cfd1d6601582f919f11d5e17c8e568d030be4340475580562faa273c2f90056139a3a6c02b05f2235a1fbc02b05f20fda3a4c02b05f22e1a397c2f910d9138e17c84e28e530be40158bf888bf0be4015845e864f0be401583268e4b00ac17c8e3284ef0be401582768e2f00ac17c8716825b0be4015812c8e470be4015892087630be41d847158056396a29ec2f9005614f204ac02b01291c3601582f915a51c2e17c802b12511bf617c8ada8dab00ac74f46ab80563972186c2f900560c3234bc2f91d991a3e01582f910151a3601587c68cfb00ac3e5462980562b022d6c02b05f22a822bec02b05f21fda2a9c2f900561fca2a3c02b05f21ff2281c02b05f21fb203cc02b05f201e227cc2f90f9d13b617c87ee80b70be402d44d985f21faa26bc2f91589117617c8c8888670be4563441380561f0a1b8c2f915dd0d8617c8aa480131dac2b18008867b1c045d98d5c8463143423841db8b86140c2e340e185c22922057ca49150a181c5d4403985f200ac43482e10f5e1ec43e28faf1ffe13644058079015e02ac42188831b660dc4137868e806f0bbc0ed4035867a0ca2019c64f0ca61d9c30e861b17d2038418d402b805626f419d802b137a00dc01a87731246246c5748ab11bfe30ca015c02b0aae26a2009c7bf0c32004c472874f09f23134353402b846226b4286802b006e00cc01a803906c226f42ea8545118230b45748bcd0cc2198c4d886050c1e1c044da80130c960ff438489b90f7e1d3c276850108ba))))) (q (q (q (ReplayFast.packedGroup 6 0x24c53e85a9170a290424d8015065a0d4c50280e7037629da00ac09314fa16a43ba891d16aa06ec3c8801507de29dc35984ad14f229ec290861918021d7c8a88a1a83771b4420785a90f2214ac49941b3880e18ac015890c8363246c60989231212182c0d88da11681069e3ba891b069e0f243d5419794d2321c5334191868614bc201865082f33cec533416f963a1c520aac1550b4a16844b484d682ab25c452f85a909ad053649387d512362ac40c083d6828b297c2d585a916f225c444181190f2504fe49387d512362d1c22e84d70f5e10b441183fa824b0d44106879c821f0eac8e040f38e9a41ba05fc4750b3e160a05dc8871d6e222a028cb291bc100ce4b38f5d0aa500be2ea8607162e304c43d853d041613f431b858308861daa004c5570ae20022010c0a30649004e49f851c80130024009856d0f1a145c22780930aba16842e785d50f62133c4a080ff116a281c0b7907a8013002428b80be802715c43c6856d0012053428b805101de024c00989a70b42141c312802f1442282c52b897d041a010c079802110ba239c47d85890c7100be28b80ef012616843c6814d0ada0024028857f0b1234dc1c440138a2e089401740098a2e03bc04985070b4204943338557001217b43d7870100261ec42ea8e3a801305343df81250cce00243c585170ada1cfc2b88d930c0a1d9c30c861b0176043c0198145027e0c4411a413f82d604fc5f481c509d63c5a0a2c011079e07ac12c813f17d2137a019c08702f2415427f84671bea064c0a2803305020f12087c5570a2e03bc04985a10a0e0e245c291cb1266175428a88268177049430c8767029a155c33385170ada1cfc07780930b4215c407a80bb021e021c0cb81a70712133c63b41258aae15b40a687bf0012364c2b8851701de024c0c886b30366141c2d081550c3e06ec092808b0e4207143a8849719a106ce0d981bb829a155c28b80ef0126168428380090f7e15c46c9856d0f1a269c0aa81910d6604940e281bb07122e148e589330baa1cea0e2c06d0b1506ee17585070012364c6fa819303f6095c78b82cf01861d442c7870116d622c20d9c14d0f7e00246c9851701de024c2d0808703661c0438f8531126624b46808b47204e155c1b941b38aae06cc2b68009029a1efc2b8851701de024c6c98191024b05342b6851701de024c2b88789037624cc4a08fcd071e049414387b0824b141c092851d149d06ee04985a10a0e15b428b88dd116a22fc60485230a421a7c0b786270da6031c067882705c61e020d9c517029a03bc04985a10a0e00243df85711b2615b40aa81910d660a843a841918b42141c28b855b079a24cc46e88b5117e148434f816f080e103c20680c7019e1c2c50a4155815a2af462e90d4829b155c22780930ae215dc0a68a2d0a7e27ea0a6c14d1a5a280a0a6c5a1200903c610a821703920ac455d4091804e008c293408d800e11fc67b4073814a055c09a403f826e20642d6403d81a20012010c50716aa2de4440879f1f2e14843c88795170a031c13e86a10f0a0b8c5bb400b85da15b4005802100e6158c1c487bb007a28a423481c514aa06cc3078e35193d00f601e8557029a28b201ec7bb08d2071401e9149071215c42ab855d0f5e250446e82e1104e0244046803f1d0d02460048739044902365048a011e82281a039c00b07120bb401e856314ca155c01e81cf038a024c283847114e10086005838905da15b401e8021038a06440398a570ac6073c1a2897d07220b6c53282a3011a141c068884f10ae3d845a3886716be33cc1b48525026204cc2bd81bb07fe1edc346829d0e3616b2039c1c507120e4416d8571007a00242b185570aba19e43a0809122920cb43d78623128224fc4a2885310be21a43ea88a518ce0da41eb89ff1412280c1228d5702a9008600582ed0ada03c42b1838907220b6c2b88073140e29845d7834501a2213c5de8b4710ce21d46798e41143a0fcc0e2802087e7141c7b0857b0f6107e616d87af0c46250449f882711e6141c2c0842f14c501ce1c4855703f20b6c2b881c5012611ac1f98a4f00e6280a0fcc557149a29740a6c1c50c06024a078c00b07120b6c176803d1506073c078856309722992078c03d150645240e28a89012618242ab8a710a1a1754593408d94ca2f14151400b85da15b42b887bb007a023422684cd001607e42b191490d66024c64a80f105b205345418a89039e295c532840d0c1203443ed414d85b21ebc4a088b510a646cc0a68a8114aa2824531840d01a22c820a6c94110be31c416c89450faa214c76e8943121223745a3893f081229845008f0b029a2c3c7fb847908ea0e94391440985b239542838bab1106182430b8a0714a603dc1de803a81e328cc60380f0877b167c20484f308ea12c21aec1a50a0620921acc4f500b622ba176c5570ada158c07787a283170bb40c5431d8196034c01d42f9923a246c3518ab10eb50b1e276884c8497092c0498a7d06a21dd448d8ab1168e1ec40c48ce68497024c53e83510eea246c5a3824b20be1ca2125c0931cb229f210cc42d07b1072e1d480c9125d0496303824a8127008450d857108a22812010c76f01260ef43c6856314be00842b6855714a229ac384872e8127158c53f8a5f004229dc00489710a7229ec33a87bf0ae232cc5028a2f01a2127203fcd7f0f5d) (q (ReplayFast.packedGroup 6 0x120e2f2800088eb178c00044718b6e0002237c5b5000111ae2d9800088d316c4000446789260002228c5e90001113e2428000889b12540004273891a0002011c0230d4101de2d0807680a7014c13940b3800e02ca21bc4e1054510d658b85c0866b0cd46634381a0720e021dec5a10c29092e12581ea868b0d142dd437586ea0a8a1cfc347073d084e10982a283e719ac0f9414583da051205fc507017d0d5635c83bc86730d546224075867201d218ec023063903e64a380f8885f009c3c04419804a1df2155c61d05550466012811881831874060441586760ac208bc6e5022d039630e80e4881330d417643f38b2600021f7c59700010fae2cd8000821328e41a382a281b7042406d43e3841e1aaa004c0091d850a1e004828682f300240bc41978012065a156c00905590f4600484e681c30024070435b80120d6a057c009015d0f360048f028797002434d43c58012120a1d2c00908dd0e26004843686df00241f14201801208021b2c009123d0d8e004863a824f00240934343801226aa199c00922250cc60048418865300248d443118012346a184c00906c90be60048a2285db00244c042cf80122a2a15cc00906c50ac60048a8e8547002454942a18012296214fc00914e50a560048a668503002451b426b80122832131c0090ed90966004868284ab0024542424b9b3a290a112c1e72339061e2c18587030e32b210bc2d918610856004833b0869074e48e82d905f20dbc44141bf80122a4c5458afd150905fe354817f0d4d036e06d8234836f148429180cf0f0104be004898114922a2c099812f0375056e1708f92829b002465b8a7280c71a4c031869081df1b443698941127e1a5c45f886902b6095463940098ac60022005c1bf04c500260778001001600242ab857103a62972055c2d9065e1ec42a780991a12250449f8c11036e214c44085850b0602ac0c283eb0cfa206c039814d02690146028851c82630b6c098882712a1082e0118025061507ae1c48a488393100c0a241bb88f611d401d4155868e3d4a0a6c3a506090516299834308521924687413f8c42253a09bc6fd05be0722090c4ad0ead00860538020812b201c2a98f1f053e0ca201cc09507a2206426b826b1dc5000e5a882e10072000c347411d880619045a240c58c360ae2049c2df0cf901ee12b8da2800308540004075834203ec08e4015a34a034c3168726801f32a44bf85250956101c22e867d05be2eaa000ca7b000228bc0078cd314fd003e0498a7d067603143ba89270faa246c5588b47123a2de428b897110261ebc3d8800f0752005429a8dab0792082c09f829f1fb500560498a7d018a145c19d8775123a2de448d8b47124e1f54409800f07522d443d889710496005422e84d7119e21242f080750241003e1eb879307aa1e5444381550129000653d800f148200047c88a7e80030e9c16c809314fa0cec06285170eea321c497891d0b5616a45de807b13a6146c13d80010289045608d84148147246c5588c7105b2249c3ea891d177a2ee41eb8305029a045405181a50702208a062c09314fa316c53d80c514fe3e44520800f03d503160498a7d14be085c528833b14f6089406281bb123a2de463a8bb9124630b448d8ab1168e25c45d683f1145e1ebc38082eb04b20a043c886b307520e3c5a88ae9052a29dc09b86d108ba1364150854d063629ac0e88dab12b6154c0158de48543170c075806f160213fc040848b1532131214ac6b314f6024c4b88625050e03ac201806f1802126c50d885b0f090a1e18d831703ea4042140c3a914be085c52889710c8e129c255854d1e4629aa12cc09314fa0cec4b88281123a249c14a8b790faa221c3c940c5812629f419d89711482096417083970ee624740628294844b08941cb8287148108961128269012629f419d89710ee60a5648e8c7516f21a9434b4287844a09a40498a7d0676085c5288a5f12e20e3c1d38647145e0bac1438a770ee604dc48e86df04ae2ee42f986a90c0a32ea112c09314fa0cec52f825905020e3c1d38a2f05d60a1c09b822504ae17ca143c2eb00d201b45f481f71a363c5c2018c008503024c6418a7c84b3024c53e833b1a862902112c6df00da095c0c786ad0ece187c24b808b0a322df210bc56114bd08560498c5b14f904de09b809314fa29dc3b9891d17722de446d809314fa29dc4b88a79066214c465886ff137d082e09b809314fa29ac4b8846b1026069a0f5ccd3145d07262888882838b1f147fb80f706c105fe12e82570796004424384910611055e36884d6826f024c19d8a7c814b181c1c983be801f0e440498a7d068e082c49387d507ae0b6c48e8bbd060a05740078e4107aa3b74647886912e20da467981ad02fe029414a87e3026e206c40e882d09f2140c0f184ef0e0e0cca01fc39105b621dc43a885310d20c141b48cf3053a061c0528157007d003e1c882db06ce024c53e834703d6082c48e891b124e07240a68bbd15621f5464783051b2a1f1476e83d5001e087405181150389082e0498c4114f907ae0498a7d068e1dcc4bd8926839307245ca41cf908e0b120e4c09314fa0d1c52082db072224745de8305124e1f5448d8b4710d2177c1ea83d719e6057404a80a51da1071608382c5109620320ddc0930ee629f200ac09314fa317c0498a7d0b5200546438a2e802b) (ReplayFast.packedGroup 6 0xa3e15082550e261a14005860f16e63d1414f854d0711025e04b836b147d09163d087a5051e0fcc2488af9115904be23383f280c707ac167800b0d26091434882ed00c611e409783951e5a0d6a183c7670c42187c2e542cd84e61aba164c143055e2c040a542af889a187c353407f8e3a084403f42ab8ece187c0a5838a8553381c14f42979b92197432d821109b90a468cf8011090a0fca10ec467052e087213fc70905610926353818f04e601ba0aec15d1b6508e621d8542846f01bc11ac14309210876050820188ce120c1f941f184e60fca0f7c46f07e506ee0a5849083530a7c8138d0317f9062e0b284e28203141c3db893f110202fc26640ed8baa3c82072cd7506310286235847100dd002e076800b04023e4425c400b80160a0416c82ad02020b3c07680a1052a0bb4359862501ca0a8c2378f910a2a0ac48a487f50d761ae460c894110a63a0c5d5823481cb0a0416c82ed0d8a1b0c0938277055e12744298e83003e034c3ac400b82020b3c07680a1052a0bb435982eb02320804151800b0b3a11ac2388df500de07dc18d83150012030c1968c5503760eac3af845507c63062005c6b301da040408c82a3059e028414a82ed0016002464f8941127e34045bc881308aa3724355400b8d6603b40808119054612a410082eb01ca06a4061831b031607dc10e800a81cb0b3c35980ed0202046415186c509520804175836701420a54176838f1bea13fc0f880e5055213140f7800909122ddc62a814b05c616ac1c6849108aa2e8c101c83b05260922072c2cf0966107c000814b01ca080c00491ec83e337d427f824106f607bc259800083df0b3c262800908e6183c0f88c9e83531acc076810102320a8c10082cf01420a5417681a90b56107411b82410012183c5bb8c9f005624fc1ee88f303de1a64239800083df0bac0a1814b03de062c232819a846f0bac1768385054e0e2c84c82ab02960f740158b7683531acc076810102320a8c254820105d606ec0d48385054e0e2c84c82ab043b050c0a5806f091213fc20f84c483531acc07681010232090408082a3059e028414a82ed035106ee35980ed0202046415184a904020bac16780a1052a0bb40dd81f7052209040d4c0090c1e2ddc64f8c5505c60b944a0893f075622d447984550a4e1a6444f862908ee31f208cc46f10dd040607680a1052a0b3c17686b30a0e06a4151823709720ac43fa8941116a0404140886f0b3a368c2e481f715ce3c5a080c7f5128a1f54283893f094a250442f88530d721aec16c832f206231c44418e5517560c7427384d7060e18a44118119043a040407b83fa846f03b40d48f91054506ee13f82c9032506a600480a1052a168428380ed06ce0b3c36282ed18aa1ebc1d5893f08aa205c0dd40ed81c207ac0508295059e0bb40768281055a0e440d484b90562189435d86b922921fd460c894110a63a0c73c8235803e1d620d4c0ed050207ac16781a90546013c49f8c9e83531acc3de81a908de1e820d4c1eb01da0a041c882ad01c2028414a82cf05da1acc28381a90c1e05e41e8813106da209c0ad86e711ce213c06180d310d603d4108820f13a60ccc1b481d104f604ac34482350d7e0c7422e865b0882154a11ac2550cd6147c32687670c3608d20d4c0a1052a141c0f582cf05f2183c5fa40ed83d60384050829501da334c1518397059e183c0048c9f18aa129c4a0893f0b3a0d94434847506d60576095849081db07ac07080a1052a0b3c35984a905620a8c3fa8941127e21a4307817906ca11bc23a87a91d261242050c15d0a7e14f42b082a10d660284070811d05f2159413580ed025b153414f40a1859e183c0ae86b30a7a14fc80d82a30d861b142b082a105da08dc0f583970a6e19ac07481f50a321bb428f826b009a08540d480a1025a080c11c82cd00de15340a9829f08aa19fc835412d8c1e365442e886110d22ba41b583690d120914332843d087204b229bc2f9066e365c106885d15da21a488d4237823a0be419b820d059e002457641a98352083c123808106d2017c435832d10be36520aec2cf0d6614f429f901b05460a0409382ad05b21b1431282ed055e127411b82770356217c29b8adf02ba078c416841c8a7f0b3c35984a905620a8c3fa894110be17142a68565053e09ac581879703d621bc140453d8d66080480d84b88a5f0c5c18d81f5061114ae335851f8c3a363a28cc61b0842192a08ec66b023914561c783a70f520a8a277c59d0a4104760fa8c01023a194a276c04b066d13ae16c828089cf1aec35c845c818b0314040448788e60fca005c6ef06fa002a228c48708a20042096c67d025906561f981950001138614082ad19b5137e38a84d8899b2204266847b0b051336440888318f20b9c39244b9859e0ac435a8254896329bc35a8a6c803b0074532437586ea283a254c2cf0d6e0ac20ddc881094a243c17281bb030d129e2838fb51f990cde19d833705f10db616d836c892f1ccc254873480a7015402941878ebe061a121c75d04850cfe21f833e892b141c2c742a580da0a920bfc13f02fd0a5e0348296802f15dc00b40198aee00620a8c57702a1124e2bb84968003166400044918b2a00020a5c14b000107a60f48000891b16e4000448b8b7a00020a1c143000105260a480008913122400044878bd60002242c5e70001))) (q (ReplayFast.packedGroup 6 0x5d40c4853500f1056601a801f082a1dd448d8b4702b21ebc3808190832b1864370821d08de022414882731fad064630c86e10c8a1a9c6d191171dde21bc006838f1f7628d20acca650eea246c5a386850f1a05e43d785351506295c3ba89270faa246c5588b47124630b448e8bb90d0a1e340ba819102b201e20c8c96708ea11bc0a6849104e6050c7eb822e82eb2a0c52b82991bca019c3ae875f02ea405203cc40d0eea249c3ea891b168e24745dc807911fa3a3405d86d702d21e0a0bcca5714ca2a0c2068775124e1f5448e8b55177229c47f48b650c0e05d65418a5712fa2adc16a87dd1d6e1d5a0b8c75d05b20b8c3ee846c806b00d40e382ce811311bc3d44035806a02240608705003e3fc43d7893f0016038447981790ef60406239814c806b030408080348253174c0f741019fe203060e382b08113007c08081c700160b3c15891490252030404482cf05620a043fa82d902f224fa044c2eb076e007c14a850705420bb43fa894112862d1c45a881112120d543988733167213c417c83e9042a09ac29780890186048c22c8524829b11d40f74129838e0b3c15882550016007c14a836f137e053446c40c188ea11bc09487a907e612447eb83bb06f20dec88b8149089e122400881bb0c3a030412c830e82d728ac0a8c3470ee6246c0a6cb470fe904a611a8b7e8203071c14f82a1220a0b3a035c06b023103e60cd816b1945033642e870110d24092049c2dd012502de0eb80de814709cc00080978592052438f408b8eea246c5a387b10baa3fd2043c51d145901ae0a18b7e809b2d3c041401f8aca007a01ac7f51282340415482a0803f15842e2806b006a13043de8f910a9a007c1358281053e053407f80b70489007e03587e7055a1dd448e891b177a2d1c55891b30f622d442e982450a3a04a42ed8a2d14de28fc19a819f206239541c8857d01ee007c33e4035806a1534035828105b20ac413582a10b8a0a7c3cb80ff10ba2184431885f099e2ef44348c2d10fe21dc4a082390fea0b3c0268eef0c321b841c780f9172e07aa026c06b05020b6415882a105da0ab412a804d071e0f5c18281450236102c215404d80d60a042e2822f050a01340e481eb01860e4427040358a9a071c01a85c5010e3bbc1c786e10c3201ac156877512362d1c48e886901161f9c3d7851d0e02409451f408b855a1dd44928bb52206249c3ea891b168e025a043c06b006a021c1c782ad0eea24945da9103124e1f5448d8ab1168e025c0ce81ff0a3a022c516805900ae1b240514097871e3f5c24d808b8252020c5a88144810f01ac156877512362ac45a3891d177a2ee40e380350b8a08bc3d486b302a60674094851d010635b43d78a2d0bb6159c1cf819f01ee0e0201ac06b055a17143ba891b168e00d40438eef0c321b8407c87b10f5e174c38084910d5205b414183c0810f01ac156877512362d1c2e287b10ba612441f98ef305e901360a18100806b01ac156854d0eea2474434891b0b8a00d4026838f01f2021c5bf87a1020204ac04b8b47156207fc3fa8170810f05d40b680870a65013601a806b0a9a013415c82ad0b8a1e943d480cd16fe040477981430a6617d421086430c920fcc24c808b051208fc3bc891b168e2ac40ff87f5235500d6035854d152e246c5a38ab1006a03e40ff87f502e229ba07cc5c51fae033457c8f051e4e000201ac06b0a9a17143d48a9712362d1c01a8a9712362ac407c8a2902a227fa07cc6b3152e246c55880f902e328cc504815181fe067a07cca9712362ac45a3891d177206744df86090f5e2d443fa840119261c6475485491416075c07c414d84d607ac118829e80d71594035414587aa02241eb41298a3a280a044c1a10345020e28e8a7080d701ac04184c1076e0534134854d0ef2246c5588b4f03fd020e6698082810f00047348490802f094c09482a7002d01ae2b0806a810709a48fb814c80d717140418eef0f5210142b2822f01d61534034806b029a09a40c885330b8e18042fa863f1e5205ec1f9808704c634fa043c77912362d1c0a8808704c22b340b840198036328c00c80871bd20a9a041c54d029a09a43d48cd3028a08a42b286b30ef2247448d8bb9168e2ac40418035230e17742ef85d3032a0fcc2488f2915f612dc29981e72196022424c83dd03fe1fd47a181ed0af907fe1278a4683cf00d48c385dd0bbe0bac0c9808b052612642be83dd03ce1fd40f6c02b11c5079e505802b16dd06562ea9186828b1b8c0a2414d8aca15840a6419180360bbc11780eb06360c5c0f38308829b09ac0a684050b8a06440e480eb045e0edc765854d053e03fc2678273032907262e2854d053e03fc26785330bea3ca41f9414d859e064412a8cd305621fd4088894110be22fc2b285c508e609ac2a6829f16de1d7c0a685d30baa0fca0c8c1ed03923bbc3708145076e07fc0c841c9859e072415887f5128234042b082a10a9a0aa20e4c6eb03da343c0a281c90f5201ac03683131c1509a62b282148473177411c40a991ba2eb441380a90c61091e6d687728347068c1fb40cd819a3bcc080c5f50921033629985f509660fca031c555051d00c6389860f08de171414a85071b4609a42ce868500160bb4018882710d623d434880cd08f63e440f58101048e176c03140319b461bcc3de84cb1b4607ac16d80310501) (q (ReplayFast.packedGroup 6 0xa044a089450a9e02ac04c86130c220b6442987d50206168c2cf8edd0075006e1b3801f052a0ac4176800f001a1e3400582cf22921fd44a0893f128a217c45f888111e61f5402982810036175405f8cdd04d6012c17c82c300ce0f541ec83b104de1a4c34a875d08f219ec0c0820880a71fd4282832b128101065b1800f23ee1ebc3d887010ba6013430c86e10d521a9c237808904e60a0c037816d0921006e23782eb076e01ac08c838706fa328c37a8ba32132006c24c83ee803b0694064400f801a1554007401787b2027c1eb400f803e005c0078295053e141400e87af128209540708e20803b09fc007cbc91386005c00790190ee2246c5a3801f1bae1dc448e891b08121a146d587b10baa17743848505148e183438e86070b5a220c45082e90dfa1a3420387fb00a620da00bc01705da095414f8041003a0a04032894110be340430388c909fa1a02032c281003e0a5412a82b1001e0cbc176868500c901e624b819080cb181c74a90270a0a3d0c03285530afa01e447389051192024c48688b1109e2eac04d40798b5a22842be86070a0a2ee47b38883026e024c20387fb0c5e014e2518480803b010400f8017052a0a7c282825505620d9c007800d003a1ebc2ea8941127e250c4a288dd117e340444089090faa2f2c6b38053063e2f2c14f85d50a0a359c0da860709fa23245e782f705da1a143c6808300f2175c054c56f04d5020e15d8b7100ce125c1d840798dfa16b405888a106bd010600b827e806b09cc262401797921c2400f8a65002e28d45418e9b14e1005e007801701f2007200bc01f21862a0c00b8a64803b0edc175846f023208bc374814302b20df46db84830021005e53887711236304c3058b47123a2ee46d5871d0c0e15f400e86b3002d00760418118802f25f464981b30c5d003e00f800f002e071c16782b1229209541e681eb003a0a0408881f90201007600f800d038e0f3412a9149052a0ac4167800b08a60bdc3d781111e16250449f894311ba23cc4848cc10c622c1439882c1099206b40f04017801e007c71c9149038e0a540f587af12820b841b24015880e08ea007d149001e2f24005400f801a003c8a48e39018214d41b3845317920b3c26887f519f60f944a0893f1286111c68088f3121222441e28693058220f47bd400f801a007c00b800f002a12c45384015802e1e3400f800d001e002c0b98347003a114c2828775123a248c48d8b55177a24245748b47171600d402086c9002a38e48a484fd1d2a066a020c00b0eea246c5a38923121224745de8b5515023a2435d86b91d2a0bcc7a180410b5a154c7f38bab01a620ac455830b05ba13d45ec81e2806b002c3ba891d16aa2e2c48d8b47177a14145448a830d821afc7b38461002a006622e84e30baa0392007c4531c72003c14a829f0502141405c400f801e29bc53881511459003e00c877112362d1c00787f51501006671c8a891506430c51a80a904c9003e00780350a0a1dc448e892312362d544848b470e661cc474a82bb1fd61fd45198347003100d60b58a62801f10240cc8ea9068e1dc448e8bb9177a0e7c48d8b4716aa1414388870f073236ac2b3857d0aa6003c06980cb0701005e00f81c700160b3c15882952292095414f8f0b05f2005c43781190b3a17543439026802f36c400b8db1006a1be403c81d1162623645a39187204e04a203cc3b705d601e201ac3b705d60a3401a82a481f329c46b7877080f33f8c01ac31506ae03e200cc1b10ec9005e1db82eb1b4611bc15a80170032037407c400d803e00d403c82b1029a1b8430c8709034607ac3d78941127e214c434800d05020b6c1c8836904821abc88b81e6801b01e4158870903461ebc49f8869128222d40a6801f006a1d0412c818b053e1b8414a81c903ea141c00683fd222e07b42778eee83db1b8430c86af048207ac1c780e106d1068e03c801f006a05340c5829f05621c2430c86e100f60a040f681a31aed07b62fe84c28347214c45a8295032a141c370851503ce0ff42ac8f3504d501ee17583b710de01ec3c3418b85621c24150829505da141421f8d570f5e36a44a08b73117e3404308854106e2198a0a6c18b00f2095400f829506de0ac415082ed006a1c240f78281034611bc23a84910256188c0f581ed0299068e30387090a0e1ebc4a0894311ba22d4680882712122c543e982df05fe07741338526829b11bc0a681a308ea1244097844d0772095c0a4801102960bc41c282b3231107be03c82550c0e0ac4384818b003e0a541b7803503de1ebc4a088dd1d1a1acc0e4850701c2209a0f7c41703da17f443741ed8e121acc6038e8c828f2ee45aa8883028e2c520c5c01f00f20a54150829f0a0a09541b782b105da1e3438482b71aba318c47386cb0d922d5466c818b0a49079e55f800c839311bc0a682731a1d068e6d18475029a1244139814300dd026e04d83e6833f1214008419d83d2124203cc0791791066e1f383f70d9606461ac873480f31c2403c41798a0e103c72241758bbe041466a415988de07bc139844d1fae01bc0dd8143045901e601a801f02b2291c03c86e10e8218643b8891d12362ef45a387af0e021a9c88b800d03a2323c51a81f504b101e60ac8a47003e00d4342878d14ae29943b8891b168e2d443d789270faa2ac448e8bb91ada2a0c20a87c502f2) (ReplayFast.packedGroup 6 0x2d740aa8303162618cc0b1812081571dcc48d8ab1123a181c16c823d1105015600687730602246a022c05501a61dcc48e8b791ed62ee45f7891b168e2ef402b8517008a14e482f8c531442077463480df019d01163b9891d17722fbc49387d512362d1c4918ae900ae153462986070726417c3958b791ed6145c07281dd0aca09340528045068a280a022c607008a02ac10b40e596f23dac50c8dab18d20efc2a981cf021d034e02a80570f4e034c2a68a2c81bf1dcc48d8b47006611741d586f681a71dcc4918ae912362d1c1c98a11123a2ee476c895d1b5631d41df40c98ebe0ba46d586fd0a8e16b46f088a70d1a12041f64097991a2d3202ac00d0c0e289402b877304262474491891b124e2ee45de883915d22d1c3ea805900aa36bc2e84055801a1a145128dcb167a12b4303839320be1acc51c85170e56015452580c91b56259c53a846908ea025c24840c98a8e23fc36b83a3057a03244bf80d3023608aa02ac00d130a0154730875680b300348a24055873639ba01fc00d130a292c16d83910bde1ebc3d88b51007e04f456a83d7053210b442382c500aa016476e8ecf0071035e0bd85f70921033e067869681a701540ec82bd13d60c2c1ed82df034a200406b40d192ce1c5c3d740cf82ca059c18540bf82ce18c43ee82790d2d015e0068057017e0d0a065c0610ee502fe02b800d1a320d1c3b9891d175a2ee45f78277001a34641a38182816700341518ec70c69015e1568057052a0954275800d05020a8c059800d0546181c060828101720bb409380bf0a16142426c867d03ae0c0c4298276818316a434540bf8c0e209c13b40b9875e16ac069900281671b4c1d681df0bfd01163b8892315d2246c5a3905f072624745bc8f6b185a10fc10b850f0a222f343af80b7077e154c22f843301661f841a68044816f177c6b6405780ae29846ea8a2b016e003453489690ee22474491891b16f22ba45a38ab11ed60e4c10b875f016612ec1df40ab8a1e144405540b7868e28aa059c3af163e2df2055c05b08ba22343148411016d02a62d08c86813f124404dc1431be2025a02bc0570136003454389750ee201865d683f080af026c03080570ee2181c48e8bb917de027c156839880af0034395898514b616343038771156e247449181dd03ae077c5dc8b55028e30b43af84630d56015c3f088ab064e258c0b38cbf0089018604d80ab015201841a38773123a2eb45dc8bef04ed01860068607130a14d41a381130ee6247448d8399168e2ac416c88830a161b5425d80608153026c1a380a9001a04240068607229e091c04d40ab81360ab422980a9001a261450780d10c0e310416c891d124a2a6c0de8bb916aa2ef41cc8fcb176a142421186ab03ba077c33e87e10092057c26c870d0fba14a2054c773123a2ee45f78771123a0e64303809f8ee224745bc8f6b177212f45c0845d0d5630c416f842f03ca037a04dca310136027c2ac800d14521e9c51c877112462ba4247891b15622d1c48e8b551462103441b8ab704f625744fd82ad02ee086c054875f1fee0efc2d580cf1d0902a63b8891d1772405444183f902e1027e51885550135022e04587708137003451c895d145a01943b88445123a246c5aa8b79168e2f1c6d583bf0da606e444540998eea246c5a380939b56069a045c005123902261f9844d0375021e07f895281071084793407b8afa1c54394407388a201ae097849102920042032ca2b0a0a28b2031c5071be5018640481071935011e20c87571115010605981d5156d00d63af8fd3005500c67ff8782803f141c5aa88810a4601cc63c401b971625b2006c00d0f7a00d400d86db003e1e84030846e803f334c14082d9055a1b6c342801f052a1ef412a86071f2207ac1c8897305f201042838047104e1d84373815b0be204c443f886b12822164108833306d200c46b58133020e136c420880c80a7121413840318baa03b43db82a10e02140433b874e803700d400687bd059e00c478d8035059e007c14a800d079a006c0708065053e014c283806280cb03840f5850517be02a4147406199a61b6c3de8f910c322cb43d080611b3e01946d14035801a00d40298cd3055a007c7c887e700ce0ab459a4067968e2ac43d78b5112ce417c19283230afa083c32c865502de10d2030c7bd00c2081c25a40538f7a11bc23a8244806b00343de80350db6334c0298f910c322cb43d08d9f1b4611bc14180658516139435782fd0925014e006803519a60ab43b9801b001a334c48e8bbd003e0ab43f391b312362d1c5a88041010e147452e850703a501063de846f00c100d6006803519a60ab201ac00d1f22007c3ba891d12362ef44348b47229a1ec43d7847d19a6022c01a8c8c807705242428490806b0e44186401b9f220032007c2ad169d003600785550019003e007800d00360ab427682148037003c006801f00820ac414a829f003607ac070803b059e00d428e85d520d225044a28eeb10a6217c3ea826b0f8a040c02982810722087c76e84131ad5014e0f5804b1b2e0be201ac00f0dc2007c14a800d08de02241c780351d960a041e380a8806b13ec21280348077141417687f500a6250449f89450502217c74184a50faa1f145818105020609ac314804b1042112417c401b803e0a5428282ed001e0d9c00d86e10c32065403d851d0baa)))) (q (q (ReplayFast.packedGroup 6 0x71203cc17b12c2290c3958016803b0bdc007c01d001e04a41768281024e0ac43848141093a1ebc62a851b161e0a542b2826a801f003c15680a900f200744be80ca815300740274079803a2d3c51a40718e5a0b0c0388f7500f1027e1be803a810711d405081f1046d01562e9805480e31de44928bb5124620e448e8b790106010c038815f0f2a05840b2833880e301c405b84d712362d1c2b387ae81071b3c15f879304f23832038c6cd09e63494255807080d7134c03b406184ae028201dc03b04020042027cb4f02210076156801c807f25e45378a55143e0cfc3bb40398a3a041a00ec039003a0a0401f82ed02520a0414f850d028100fe17681290a9a0a542838140805b19b43d6401d807200b401f806b003a28a40278a2c803b1dd4492801d176a3af4030401d874e247448d892716f22ef45a387d50bf631a4553820b12ce417c01985a51042007422e403f805a00e401f8cfd145900fe01f80a90ac2020a01ec4ad07521e12016c0390aaa00b44ae812114521dcc48e891b16f22d1c82f854d14563f340b483a901bd00b62aa8039005a1dcc48e891b168e2ac42ac811b12ce3d740988c7105b203dc351809e805b00b4312872b0ab215343ba891d1246246c492892716f22ef46168b47176a1f547ae9103007a28045268173068a0e9c553905f0b4a154c06f88851156072c13d84f7022a0c2a041cba50105025e5be8d25123a246c1d483ab16aa22045a3905f1eba259c06f85ad095a128c40c86f0810725a41f8403d96aa00f47cb406b820e0424027cbc11eb501265bc8b470faa020c7e8403f99fa041a01cc039009204a41768281052a00fc14f8505028100fe0248129007e00b423a804f059e002c004860f00cb333402acb7911e61e44348859d090d012601c804912ba28ac0908055145a01943ba891d1236249c5aa8b79168e1f545e38dab20be069c1d48887125d0156024803f005a013c04b4049807200b4024806b00aa189439585750ee60e9c48e891b124e2d545bc8bbd168e1f5400d87e9154e31a482f8ad5095e327c5378785016a0bcc0e5811306b901ae02480550eea14d403540b594121e1413d811e80d7249c3ea891b168e0e9c82f805395aa1e0a024c02d0db200fc10e86190fbe00440be804f00721cac02981310232041c0ad8775088a2474491891b124a2d546168b4715622ed482f85030a8e154c46588af0fc2012408480b51e7e13dc22d83ff0d0101260a884530232086c2b780490236055c0998ea7095616ba029c6d90c321f7c3b9821d0022121448e8b7918d21674035404f8db2026c30c847509220fac2ce846b08e20284226824904ae0bc43808787071e31540f98150807f00e401f8281052a07ac094804f127e21d41ce82db05da02e43a487af15aa0f5c5a8871d06b900fe01c802d0c4a1cac01f907d00a625745158a270eea31d46a1891b124e24bc2d48b470faa020e4438c9f0f09014e3958053007f048401f821b02a1014e0718772807300b42b0803902520a8409380530a9a04f414f82cf00160024307879305a624ca029c129024e00b42b082a1050207ac082804f10ea226449f8c9d15aa1ebc14c87830012159421f80d700a500e601680390a9a1dcc48d8b4708d2098c3d889cf0ba6159424880830375060632f8a6e827b1534234803b0c321b6438f8263055e070a01cc5610e5615343b9891d1236249c5bc8869168e1f5409e895d0242289c516907d21a61e4c6d588b9095e31d401c83d4827b249c3ea891b168e248c616891d177a038c084810701f200fc05a905f1b5604f47a88c8f0446117a071c91d177a2ccc03040d78cd611a430c86d90ffe14ac28c842903e6038c0f480d680a71b6430c82f90ac20a84234826b1df20ff429986511de624c4029849080af002c004863c805b00b4140825502520bb43038057053e0b640a082770a1e217c68084fd0eb5015e2a68056801b00341ba417b801a0dda0bbc00d037d05ce0068196816b003405a40d9801a03620b7c00d086d05b600683ca82d7003424a4163801a16320adc00d229d056600683a4817b003405e4157801a1cf20aac00d234105460068362829b003477d4149801a0d0a0a3c00d21d1050e00690da826f00341984133801a466a098c00d130904be0068a8c825300341514121801a28e208dc00d141d04660068a68822300345484109801a296a083c00d14e9041600683c2820700345434101801a289207cc00d149503b6369815681cb11a41f9402d801a00b45438a3112ea032a051c7731776349448e85790bf1027e1b08322808b123436e80a2805b003402b8517008a086c04f802d1a321dcc48e8bb917de005c3038773123a2de47b58bb90d8e2a7c17d8b9d0f261f740eb816709be191a016c09f008a1dcc48e8bb917de1cac10d80178ee6246c5a3892315d2417c48e8c530c0e2ee45bc80d3124e1f5403e802d18ea0b1c00b407d814a0eac03e8b7c81a71b4c3c982790c61033e3b9891b168e248c574891d019e0e8437b40cf96f2225c055c6070726259c1df409f801a011410d805700aa060c00686850ee6246c5a3892315d224745de8bb91472261439580cf015629d4069846908ea027c01f40d3801a181c1c9905f147226144b3857d0e2a38b2055c6070ee6246c5a3892315d20e4c05540cf801a181c4c282dd03ae) (q (ReplayFast.packedGroup 6 0x10b441283fa828723ac0914141818a1acc0a1808304ae025408e87868277123424580e5011601ba04cc3bd0131047631082aa808f110c015401d803a011a007c11d001d04e6183800e826f14bc0074133844a003a093cbed001d048e1f4800e81e703cc007404b8096003a090c287001d047e54a800e81d303a400740e781ce003a01bc037001d045e08b800e822b100c007405f80be003a088c37f001d037606e800e810b0214007410f8dde003a084c01d0831041669f800e81f31d1c00740f7831a003a075c9c7001d039678b800e81c70c4400740db9bea003a06bcf95001d03565d0800e819f03ac00740c585d6003a04cc01d01a902561d9800e81270ed4007408b83ee003a034c1f5001d014e1ab800e807f098c0454019801e01a42b7800305d60064029833b0ee6248c48d8ae9168e1564131808f007e1ec42ea88f0811f003c175861901e206340474069801e15bc00182eb0032014c034877112362d1c19d82630116327c01f408b9a82003a034c00f00060bac00c80530a6a0cec3b9891b168e1ebc3808069223e1ec43d78b510e3a1ca40c4812480d318640c7808280a7003c1ab81f501e6014a030c00f0cd2012c1758619022e03c401087530102063438f806f0276036a010c00f0db218643ef81170e6d006600e81130126018408180990ee6247448d8b55168e2ac42b281190ade058c5a887af0032259c283816b19fa469401080950535006608c8109013204043b9891b168e24745dc801901321dcc48d8b470f5e1c044918ae90006051c0458069010500660ad8107202a469409880030b3a00040978cc11c4e0062045c00f0202000c1758147024a03146f8809b055e03d42e640618aca024c19d8773124e1f5448d8b4712462ba448e8b790e5601840678b7d1a4a09f4089808b17722fbc065408b81162982067c1130b42169c2d2896914c2236c4b384f908ba1ec441287af034a0862065c967019502a62d085a512d2285c53080a91a9a1a7406f4061801e0cec3ba891d16f2000c0678c830a620e3c04d80610001033e19d8775123a2ee45f7891b16f2000c2ce800121aa02b471c917f06921f74649862f01a616ac0d984d88003003c175809b0001018603086ee81970eac05240938226086c04980cb0262040c2b281190a0e15bc0848163202a469461b8771123a246c5dc8b471562259c19d8cfd0f5e2d4401081710d1d032e04985650e56044c3b8891d1246246c4938bb916f22ba45a387d517de0014530896711b60cec03e408b8a0e022a049c003012600ec01c40938ade000c01d856504361564049403b801e0bac119809b01420006000803b04e61d0a064c47507e5024e00e80ad1fca1dc448e8b790a62059c4918ae9177238e485980930182324c0698c7b0692106452a81af121d0316007809b04be08b43108df50dba0b3205cc0c5001d022e5ab8027011502760078fe5013a324a05bc34101b102d61a0811a80070cec00140a986a2285a04cc3510201025e241819e81272fbc6ea80be810319a46e140798a0a0262033cb89001d014e83a800e8037022c50040038036013c007801b000604dc5f68039829a2f2200dc0390036000c03c80810126003c1cb872b0c4a1a145f680530272285c1708fcd00ce24b2040c00f000601e40408bed015101e600d8003012e024c007862517da1dcc03c892312b220e46074097812e02a623e8bc8812f003c4b0801b0006186436c8bed117614ec5098a3b1236454409281c1168e1d743af82e305ca10d438e896709b9024e3b9891d1236249c63a8b79168e1f547e88b851eba327c4b3905f110e12bc69d4053872e24744938c7516f21f547e68fd1170a25a402940818036258451e853b0b42141c04b401b803600e60018625169e291c4be80788037006c01c826300063f74024c00f0db2186415782ef0ed100e600d80030c321b645b1801188ea14d43d787b116a21c0438e82af0d521a9c394827308ce05f4008825b04a202840ce806e8037000c312877312362d1c64f8a4512f201e200ac01b12d1000e0018049026203e408181070c0e2d3c3b98111123a248c48d8bb9168e304c3d887af0072174c380814d00f604640ad8015191501ee007846901ca113413981db0b8e1b7c22b8e7f010101260248a4312ea01e65a787731a86247448d892718ea2de45a387d51fa2327c029c887095e1e12024c0030c0e1dcc48e89231236249c5dc8b7915d22d1c3ea8bef01a6417c0248053147e42fc51e8813012501263b9891b168e181c4918ae920be24745dc8b7901a62fbc49387d50092014e06780531b5631d40524053872e014a024c5170ee6246c5a3860712462ba41c9905f123a2ee45bc80d317de249c3ea8925176a314c0018a3f00f236ac2be80a511120eac5be8165021e05842b289fd02460ce411182210c66195c12540158c1a181c57484fd05d236ac13a905f193e005406440318c8e1e4a001c54d00f6000c52189750091000e03d80a90a6a1dcc48e891b17722d1c5588bef20be000c01840a992c201e43b98d4d024a2474491891b18ea2ba45a38ffd014900c61708030809329845a787731a86247448d892718ea16a4024407b8206181c07c81310a6a1dcc48e892312362ba45a38ab120be0e4c17087b11b2a3ffc441820f00f5000e4b38f5d0f5e0b846ca80030d46) (ReplayFast.packedGroup 6 0x1c002803f0005001e0038773000a008c00c4027802a000c06281a100ea009c1eb40198a6a1cac3b989270faa24945da891b168e001400c8015004a000c062905f0f062b5403a8027871e030c09b4025802a327c50440198ee6246c5a3891d16f22d5400286250b42141c7e6855b012209f44098f11095a00643c24023923a2de45aa8015000603140008fcd071e073409b40078ee6246c5a38007229a0094003877312462ba400280150006003c1848023005e098c3b9891b168e001400187b10ba617542e18026805f38ec1b94027820a273c30d81ba804b001c3b9891b168e15348a6402380da022c06b400f80d219ac00786ed17d2033c0724007800a000c0938007000a049c3b98925176a246c5588b47002a440c2a68a01142e417c3a5820506460494218875d05ca03ec21a84dd0aaa293200ec13b0a65001e131808e800b001400a811b10f2246c5a38059000a05bc00280070232005408d8879123a2d540818003000205e4283891b168e259c3958685124e1f544918ae917720d4c098860720be0e4c01985470afa30c447c889519fa041c00e81010082008c33e840701761b5c7464023814e15540b5401d8006000439586850436005408d8879123a2d540bc89270faa0d4c09882e3006a02ec2d1801c800f001405280050072001c002801502360d4c3b9891b1826153404381068033034422e401798fa1a42003c0030032005a002c023000e38e40568005002a383c05187771a4a24bc649891d1246246c2d383a9004a2ba45a380aa8047000c0038e39015a001400a80c51c1e1ddc48e891b168e008c184809c804738e40568a811c6e006e02a8b10800f1a1400d8023004e001c0aa40278046005400d80051c1e1dcc48d854d168e0132011c01b000a005406c8023017a1dc448d8b471b5624745dc8bef1c1e009c3b8891b168e3d4449387d51246242450e8a83138601c2013c9270faa246c5a3892315d224745bc88db00f9008e00a801b000600140628e0f010611d40a0809504ae349408e859d0f0e01cc064805d0111006e3428005002a006c013802300c61dc4003891d123625a45008a61142e297462980a9005d008e00180018136000401180a0804f006c3428005002a383c3b9891d1246246c5dc8ae9168e2fbc01380a91a4a2df413e800701962982013c0030136020c011c09504ae043a00dc003002a00147078773123a246c5dc8b79168e304c5f7854d002e006c2d2856120be037c46d8a6d1eb6294a00bc0c5008a026c06d8017021d006e00280150612383c00180c51a4a2df4359838f0272412c0c9801783f6038a003c5070b42000c1b3877119062d5c48e83ab0752009c5aa8b7911023e5c3c884ad00b613e4453881d19ee0f84035400598b6001471c80ad0096086c00a8215152e349448e891b17722d545bc8b4717de1e4c856801702ce0d241a580d3192603746184005809600540028771123a246c4938bb916aa2de45a38ab118261f545f7800701b202f405b81550a0a2f1c00d85a901fe05645ba80231fca0ea426c80470649008e00a80d90f1e36ac0a2814c803705543b8891d16f22d545e3850517722fbc48d8b470f22320c13e8dab069e01e47a1814c800f012c0028771123a2ee45f786850436000c3958017007600543b8891d17722fbc4918ae911022de45aa800306ce018c2d08f971f9a006c40983a90a421e4406384ad00461e1402d84f9000e1d147ec88a7103a01dc26a809e800b1a14025801500060d9c00280d9016e05543b9891d12362ee45aa8b7911022d1c5f780bf0b42141c7cb8fcd0f223c441fc80c7075212b402d84f90046229c40e8b51011902fe00a8005016e1dcc48e8b790006031405f8fe50f220e3c2ce807304ba11d408e8133011102fe0a08002800b14d4342804b04361cac00c8a97123a248c5dc8b5516f222045748bef002e16842838fcd0f2209f40028f971e22204c06384ad0f0a06dc26c90151fb2189c20381b511261af43304017802a280400b8a60813f11fc0c3404b8a9a039c10d804b1c72145c00a8215152e349448e892312362ee45bc8ae9168e2fbc3c98167215a1f740698631021206ac0d7890d017e14340c0404b8a9a039c00a804b01b202f405b8d250ee63f942ce891b071e304c0438003018a098c4d78d230296027a025c54d043600543958019042a2a5c48e891b17722d1c5f7804a814738e400a8a811c6e449405140e781ce1cac00a80b7169d005e1a9801681cf005410a80e681d7005410a40e781ce086c3b9891d12362ee45a38bef0a9a012e00b804a81cf02b410d801500322a0c05b897d002d006601d8002802b006400a80a58676013a025c51d14d900562b28015009615942ac8019014a02f40aa84090641012e00180c50096050a06ec1af0211029600180c50096156400c897d14e21dc47f2891d1246246c1c783a907562ba45a381231b560294541404b8aca012c00ac33b169e156400c8a97123a2d5400a89270faa246c5a38b79067629945108a712186204c6d5905f0896069a025c1130d66156400c8003018a014c07480690096039c07980eb0ca2030c1fe841f222e1dc406e891d1246279c5aa8ae905963264292414d95061b4c1df4113803215942b48559022602f420487711236249c19d8c751ada2d1c3ea83c902ea1ebc443845d09f2))) (q (ReplayFast.packedGroup 6 0x19c08f86b3083600140068003000e186400482950e1218f465585a103d6008c13181c28013000c00482cf0ac20a8467d843f0259002600680010006001c0048329018a158412c8111019e024c0904009800a000c00380e904d6186400580090541002e3388427023d002638487af1282053c09640078002000c0a440058002000c15840018006003400880010026001414a8007053e1754004800300160adc150400b801a003c09386190d0a17542d085070c4a1cac33485010ea6045c010806f0e02054c07e9027005a0ea449f87851102128c2c14007800600340008005052a168402b800d0006003c0008005052a168428380110c321b6409382f9066e083400382a100161a9c380871f18321ebc0be875d05ca250468082968017000c00682f90542083419b8619052a445c32881d10ab209ac1848043044e20d441980f915623552003c01100261b6409386190cd214043a98007022e018406d806f061200da004c00b001200b2002c0030002001416780090c1e1584150854d0351001600180110002186436c88bb0542153414f843f0006014414f40018006005414f8017000a0a542828001059e002c004801b80060034007860f052a03141b387af0c7a2ddc49f85a90b560b8c5bc88f30f261a4c1c783a9048211741018192800b000c0068017002a0a7c008801f004a0b3c005860f000a0a845fe88e715d2250c00d40058cd2109c002801c804b004400b8015007d007e0018011002e04f40044017800600440f58019024e0be400b8701164a1eba00bc00303d60064008801504c6012200ac00300260004167860f0049004e00181eb0032003400181eb072e004430c86d9024e0be419b80e11b2e08340668c188023000c006800f04aa181c013829f002e14342ea802b052a168400a868500220be46a6869d018200a40098941127e22fc5bc88810ab6204c63c858301da016c2d688a7030a11fc22185448027000c28e829e80230034007800300560954013829f002e175414a85a1002a2b74150850100220d9c3038677002603f4813802d071e0ea41d58941127e1acc36884f906ca2204822881d18f204ac05880d5026a05f41e7401380060034013829f002e175401582950b42143400883670e361c74017826b0b7e140c40e801f002500be0068003004e0a7c00b85d504aa00ac14a85a115ba00ba015c027002e000c12a8003053e15940159027128234046ae8561054100ae001800d0066236c14f850d0e361c7401587910f2a0eac018402b801a003c2d385a509ae00aa019c003053e175476b402b800609ac14f850d005500c6001800d001e09ac14f80ed005716fc2d6401780060954013802b00220004167800b00120a7c14a85050c0e00c413585bf088a005c01985ac802f000c00682950a0a111400582cf04aa181c4508035007214c44998935116a23dc00b8cd88073003400785a90b56135a01ac00d0006002c16782550c0e236c1d48935125a05dc47b8b4704da1a44588849f016500ce0068293012e0192018c003002200ac000800b004e0a7c12a82950012318c017c56f054100ae001800d001e145c00882550c0e0004167800b00121ebc31e810d127e12845bc88db006100a67ae871b128224fc68088810d62196a013c0270ab21534001826b04aa181c14a82150056176c2ec807f001a003c2d0802f0a0e15f42d680ed0052156a017c673001900ae00685a10a0e1ec46618941127e1b4c45a882716f23f2c1718813085e3c42014c7551265009e001801104aa181c012c003001a11d400082cf001600240324011800607ac12a8607004a0a54015826b0022215414f401180060034015821503d60954012826b005e0e5c29a8475004e155403f80110b3a05b4014871b03421ca2008c003001a11d40f58019072e032424883f50256042c49d8db30a961acc4348763127e0042017c00d00060a540f583970c0e129c2d085071f9a0ba4173816d239624cc38d871d0bb622d47e9835a8057000c006800f004a0a540f5839704aa181c2ac829f0a0a03841e880af06ca24b42ef85dd10d625047e8881306d21ebc076829d0b59009e001800d03d60e5c3d891cb127e1674434815c804b000c012854d053e14342ea80ae804b000c0f580190ac2000c2a6829f0a2e095415080250ba60cf403d4025801a003c1cb87b118fe03bc8e5401980060034005800919550056001800d059e0024652400f80060bb2006c0030251001e30d8080800b033c08a8be90109000e003816f002a001c08d800d023202d43bb89270faa24945da891b15622d1c48e8b550262001400180c520be327c01387af16a215f42d6812f0e02186416b812702fe04fc080820522a20494218875d05ca00ac07a843507be0f741e9400d800e005408d8353009e001c00280150006003c18480190006003c080820d002a186416b80f1117603dc00681d10172017a00cc12f2176051a003c0eb0ee6246c5a38007003247ca011c619018a020c04a82570be6144a00cc0050006031400c826317f5006634280070ee624740028625003215345a78b7916aa25f453288130b423f342ad803d1e21006629a80070ee6249c3ea8925176a246c5a38005169e0054505905f004e1e0a003c00700321dcc48d8b47004a1dcc48d8ab1168e3f3c5378b6f01fe1ebc16882428033) (q (ReplayFast.packedGroup 3 0x1864034865107fa1b3436786b700160a8400482950e121ebc4a0893f116a34045bc88811b92204c22e84d9113e1aac40180150b420e0c04c8526802b00040018005001e003400482950e12002c3d789411a02372436786cd127e2de4409845d0d5625143ea88b5000e1acc254861900d2194488b83fd0d4e477426384e9002a09ac10a852d028900560058009222e001c034805307e6001400187090b3a12fc06b816c8017002c009c001000a003400182cf0e06183c2548009052a00643d7863d021a07ac4a0859d0b4211cc064801b0ebe0d92005c00b0023000c00282f9041a0cdc38481fd1a69002e00386190ce2) (ReplayFast.packedGroup 1 0x26001400680030002002414a80070e1218f465585a103d6008c01f4001802200040018005001e003400386b30952)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  intro h27 h32 h44 h48 h51 h52 h58 h59 h61 h63 h64 h91 h105 h108 h112 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u31 := (R u63 (R u32 (R u27 Z1541 27) 32) 63)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466228 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3413,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,Z4021,Z897,Z897⟩,Z1696,(R u112 (R u108 Z2480 108) 112)⟩,⟨⟨(R u71 Z308 71),Z3627,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1089 70),Z4148,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1876 u5 5),(R Z2697 u115 115)⟩,⟨⟨(R u27 Z486 27),Z3823,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1286,(R u112 Z2054 112),Z2806⟩,⟨⟨(R u7 Z691 7),Z3933,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,Z2294,(R u108 Z3088 108)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3469,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z957,Z4044,Z957,Z957⟩,Z1727,(R u121 Z2532 121)⟩,⟨⟨Z368,Z3663,Z368,Z368⟩,(R u71 Z1139 71),(R u6 Z1914 6),Z2736⟩,⟨⟨(R Z552 u44 44),Z3861,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u27 Z1336 27),(R (R Z2138 u44 44) u58 58),Z2836⟩,⟨⟨(R u32 Z745 32),Z3955,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1491,Z2335,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3522,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1004,Z4081,Z1004,Z1004⟩,(R u51 Z1758 51),Z2577⟩,⟨⟨(R Z417 u105 105),Z3721,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u32 Z1178 32),(R u70 Z1950 70),Z2760⟩,⟨⟨Z613,Z3883,Z613,Z613⟩,(R u27 Z1385 27),(R (R Z2194 u44 44) u59 59),Z2892⟩,⟨⟨(R u65 Z826 65),Z3975,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1528 u96 96),Z2365,(R (R Z3312 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3577,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1051 u69 69),Z4116,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1824 u44 44) u52 52),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z453,Z3782,Z453,Z453⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1997 71),Z2784⟩,⟨⟨(R u6 Z648 6),Z3911,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1423 u91 91) u96 96),(R u112 (R u108 Z2260 108) 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z866,Z3997,Z866,Z866⟩,(R u1 Z1647 1),(R Z2404 u48 48),Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3424,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z903 27),Z4027,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1704,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z312 71),Z3635,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1099 70),Z4158,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1883,Z2704⟩,⟨⟨Z504,Z3829,Z504,Z504⟩,(R Z1294 u58 58),(R u57 Z2072 57),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨(R u7 Z704 7),Z3939,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),(R Z2302 u61 61),(R u108 Z3098 108)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3488,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z976 u52 52),Z4051,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1736,Z2548⟩,⟨⟨(R u1 Z377 1),Z3671,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1148 71),(R u6 Z1921 6),(R Z2748 u125 125)⟩,⟨⟨Z574,Z3866,Z574,Z574⟩,(R (R (R u27 Z1347 27) u31 31) u59 59),(R (R Z2143 u44 44) u58 58),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z792,Z3959,Z792,Z792⟩,(R u32 Z1496 32),Z2346,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z164,Z3546,Z164,Z164⟩,⟨(R Z1025 u5 5),Z4087,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1774,Z2586⟩,⟨⟨Z428,Z3735,Z428,Z428⟩,Z1193,(R u7 Z1962 7),Z2765⟩,⟨⟨Z622,Z3896,Z622,Z622⟩,Z1389,(R u108 Z2204 108),Z2902⟩,⟨⟨(R u65 Z834 65),Z3981,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1533 u96 96),(R u112 Z2369 112),Z3320⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3591,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1057,Z4121,Z1057,Z1057⟩,Z1837,Z2685⟩,⟨⟨Z463,Z3787,Z463,Z463⟩,(R u57 Z1235 57),(R u71 Z2004 71),Z2788⟩,⟨⟨(R u70 Z661 70),Z3917,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1450 u31 31) u61 61),(R u108 Z2264 108),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z875,Z4005,Z875,Z875⟩,(R u1 Z1656 1),Z2419,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4032,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1715,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3644,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1105,Z4163,Z1105,Z1105⟩,Z1890,(R Z2721 u61 61)⟩,⟨⟨(R Z526 u91 91),Z3837,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1307,(R u57 Z2080 57),(R u63 Z2815 63)⟩,⟨⟨(R u71 Z723 71),Z3943,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1482 32),Z2317,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z88,Z3496,Z88,Z88⟩,⟨Z988,Z4056,Z988,Z988⟩,Z1744,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u1 Z385 1),Z3707,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1155 71),Z1926,(R Z2752 u125 125)⟩,⟨⟨Z596,Z3875,Z596,Z596⟩,(R u27 Z1377 27),Z2161,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z802 1),Z3965,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1506,(R u112 Z2356 112),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3564,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1034,Z4104,Z1034,Z1034⟩,(R Z1798 u115 115),(R Z2592 u122 122)⟩,⟨⟨Z437,Z3754,Z437,Z437⟩,(R Z1213 u96 96),(R u7 Z1971 7),Z2770⟩,⟨⟨(R Z632 u69 69),Z3901,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u32 Z1393 32),(R u108 Z2252 108),Z2907⟩,⟨⟨Z845,Z3987,Z845,Z845⟩,(R u32 Z1601 32),Z2380,Z3326⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3613,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1067 6),Z4128,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1848,Z2689⟩,⟨⟨Z471,Z3801,Z471,Z471⟩,(R u121 Z1260 121),Z2017,Z2793⟩,⟨⟨(R u70 Z670 70),Z3921,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1454 u31 31) u61 61),(R u112 (R u108 Z2268 108) 112),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z882,Z4009,Z882,Z882⟩,(R u65 Z1673 65),(R u112 Z2464 112),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3443,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z950 u91 91) u115 115),Z4038,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1721,(R u121 Z2519 121)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3653,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1120 7),(R Z1901 u69 69),(R Z2726 u61 61)⟩,⟨⟨Z532,Z3854,Z532,Z532⟩,(R Z1319 u122 122),Z2122,(R u63 Z2821 63)⟩,⟨⟨(R u71 Z730 71),Z3947,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,(R (R Z2327 u105 105) u125 125),Z3198⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3512,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1000,Z4061,Z1000,Z1000⟩,(R u51 Z1749 51),Z2568⟩,⟨⟨(R u65 Z402 65),Z3713,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u32 Z1168 32),(R u70 Z1944 70),Z2756⟩,⟨⟨(R Z605 u5 5),Z3879,(R Z605 u5 5),(R Z605 u5 5)⟩,(R u32 (R u27 Z1381 27) 32),Z2185,Z2887⟩,⟨⟨(R u1 Z809 1),Z3971,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1516,Z2360,Z3301⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3570,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1041,Z4110,Z1041,Z1041⟩,Z1812,(R u51 Z2613 51)⟩,⟨⟨Z446,Z3775,Z446,Z446⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1978 7),Z2780⟩,⟨⟨(R u6 Z641 6),Z3905,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1416,(R u112 (R u108 Z2256 108) 112),Z2911⟩,⟨⟨Z856,Z3993,Z856,Z856⟩,(R (R u32 (R Z1612 u31 31) 32) u64 64),(R u63 Z2396 63),Z3335⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3619,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1074 6),Z4135,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1866,Z2693⟩,⟨⟨Z478,Z3810,Z478,Z478⟩,Z1271,(R u112 Z2045 112),Z2802⟩,⟨⟨(R u70 Z679 70),Z3929,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1460,Z2278,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z892,Z4015,Z892,Z892⟩,(R u65 Z1685 65),(R u112 Z2469 112),Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3415,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z4022,Z898,Z898⟩,Z1698,(R u112 Z2485 112)⟩,⟨⟨(R u71 Z309 71),Z3629,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1091 70),Z4149,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1879,(R Z2698 u115 115)⟩,⟨⟨(R u27 Z490 27),Z3826,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1291 u58 58),Z2060,(R u51 Z2807 51)⟩,⟨⟨(R u7 Z695 7),Z3934,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1471,(R Z2297 u61 61),(R u108 Z3095 108)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3470,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z963,Z4045,Z963,Z963⟩,Z1730,(R Z2537 u115 115)⟩,⟨⟨(R u1 Z370 1),Z3665,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1142 71),(R u6 Z1915 6),Z2742⟩,⟨⟨(R Z553 u44 44),Z3862,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R (R u27 Z1344 27) u31 31) u59 59),(R (R Z2140 u44 44) u58 58),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨(R u32 Z751 32),Z3956,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1492 32),Z2336,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z161,Z3524,Z161,Z161⟩,⟨Z1013,Z4083,Z1013,Z1013⟩,(R u51 Z1760 51),Z2579⟩,⟨⟨Z421,Z3722,Z421,Z421⟩,(R u32 Z1181 32),(R u70 Z1951 70),Z2761⟩,⟨⟨Z616,Z3884,Z616,Z616⟩,(R u32 Z1386 32),(R (R Z2195 u44 44) u59 59),Z2896⟩,⟨⟨(R u65 Z828 65),Z3976,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1529 u96 96),(R u112 Z2366 112),Z3317⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3578,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1053 u69 69),Z4118,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1825 u44 44) u52 52),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z454,Z3783,Z454,Z454⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1999 71),Z2785⟩,⟨⟨(R u6 Z650 6),Z3912,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1424 u91 91) u96 96),(R u112 (R u108 Z2261 108) 112),(R u121 Z2936 121)⟩,⟨⟨Z868,Z3998,Z868,Z868⟩,(R u1 Z1650 1),(R u112 Z2409 112),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3425,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u51 Z905 51),Z4028,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1705,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z313 71),Z3639,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1100 70),Z4159,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1884,Z2706⟩,⟨⟨(R Z521 u91 91),Z3830,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1295 u58 58),(R u57 Z2074 57),(R u51 Z2812 51)⟩,⟨⟨(R Z709 u31 31),Z3940,(R Z709 u31 31),(R Z709 u31 31)⟩,(R Z1479 u125 125),Z2304,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3489,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z977 u52 52),Z4052,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1741,Z2551⟩,⟨⟨(R u1 Z379 1),Z3689,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1150 71),(R u6 Z1923 6),Z2749⟩,⟨⟨Z580,Z3868,Z580,Z580⟩,(R (R (R u27 Z1348 27) u31 31) u59 59),(R u108 Z2154 108),Z2859⟩,⟨⟨(R u1 Z795 1),Z3960,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1497 32),Z2348,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z187,Z3548,Z187,Z187⟩,⟨(R Z1027 u5 5),Z4088,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1795 u115 115),(R Z2588 u122 122)⟩,⟨⟨Z431,Z3746,Z431,Z431⟩,Z1196,(R u7 Z1965 7),Z2766⟩,⟨⟨Z625,Z3897,Z625,Z625⟩,Z1390,(R Z2222 u105 105),Z2903⟩,⟨⟨(R u65 Z835 65),Z3982,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R (R Z1582 u91 91) u96 96) u127 127),(R u112 Z2371 112),Z3321⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3593,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1060 6),Z4123,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u108 Z1839 108),Z2686⟩,⟨⟨Z466,Z3789,Z466,Z466⟩,(R u121 Z1249 121),Z2005,Z2790⟩,⟨⟨(R u70 Z664 70),Z3918,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1451 u31 31) u61 61),(R u108 Z2265 108),(R u121 Z3028 121)⟩,⟨⟨Z876,Z4006,Z876,Z876⟩,(R u1 Z1659 1),Z2421,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,Z4034,Z925,Z925⟩,Z1716,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3645,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1110,Z4165,Z1110,Z1110⟩,Z1892,(R Z2722 u61 61)⟩,⟨⟨Z527,Z3839,Z527,Z527⟩,Z1312,(R u57 Z2081 57),(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨(R u71 Z726 71),Z3944,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1483 32),(R (R Z2323 u105 105) u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3508,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z990,Z4058,Z990,Z990⟩,Z1745,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u1 Z386 1),Z3708,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1156 71),(R u70 Z1938 70),Z2753⟩,⟨⟨Z599,Z3876,Z599,Z599⟩,(R u27 Z1378 27),(R (R Z2168 u105 105) u122 122),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3966,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1512,(R u112 Z2357 112),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3566,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1035,Z4106,Z1035,Z1035⟩,Z1799,(R Z2593 u122 122)⟩,⟨⟨Z440,Z3756,Z440,Z440⟩,(R Z1214 u96 96),(R u7 Z1973 7),Z2771⟩,⟨⟨Z633,Z3902,Z633,Z633⟩,(R u32 Z1394 32),(R u108 Z2253 108),Z2908⟩,⟨⟨Z847,Z3988,Z847,Z847⟩,(R u32 (R Z1608 u31 31) 32),Z2382,Z3328⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3614,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1069 6),Z4129,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1852,Z2690⟩,⟨⟨Z473,Z3803,Z473,Z473⟩,(R u121 Z1261 121),Z2023,Z2794⟩,⟨⟨(R u70 Z673 70),Z3922,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1455,(R u108 Z2269 108),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z884,Z4010,Z884,Z884⟩,(R u65 Z1676 65),(R u112 (R u108 Z2466 108) 112),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3445,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z4039,Z951,Z951⟩,Z1722,(R u121 Z2522 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3656,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1122 7),Z1905,Z2727⟩,⟨⟨Z538,Z3858,Z538,Z538⟩,(R Z1320 u122 122),Z2124,(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨(R u71 Z732 71),Z3948,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,(R (R Z2328 u105 105) u125 125),Z3199⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3517,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1001,Z4078,Z1001,Z1001⟩,Z1751,Z2570⟩,⟨⟨(R u65 Z405 65),Z3716,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1172 32),(R u70 Z1946 70),Z2757⟩,⟨⟨Z609,Z3880,Z609,Z609⟩,(R u32 (R u27 Z1382 27) 32),Z2188,Z2888⟩,⟨⟨(R u1 Z811 1),Z3972,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,Z2361,(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3572,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1043,Z4111,Z1043,Z1043⟩,(R (R Z1820 u44 44) u52 52),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z448,Z3776,Z448,Z448⟩,(R u57 Z1223 57),(R u71 Z1988 71),Z2781⟩,⟨⟨(R u6 Z642 6),Z3906,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1417,(R u108 Z2257 108),(R u57 Z2926 57)⟩,⟨⟨Z858,Z3994,Z858,Z858⟩,(R (R u32 Z1613 32) u64 64),(R u63 Z2398 63),Z3337⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3620,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1076 6),Z4136,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1869,(R Z2694 u115 115)⟩,⟨⟨(R u27 Z480 27),Z3813,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1274,(R u112 Z2048 112),Z2803⟩,⟨⟨Z682,Z3930,Z682,Z682⟩,Z1462,Z2280,Z3083⟩,⟨⟨Z894,Z4016,Z894,Z894⟩,(R Z1687 u105 105),(R u112 (R u108 Z2472 108) 112),Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3417,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z900 27),Z4023,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1699,Z2488⟩,⟨⟨(R u71 Z310 71),Z3632,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1093 70),Z4150,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1880,Z2700⟩,⟨⟨(R u27 Z493 27),Z3827,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1292 u58 58),(R u57 Z2067 57),(R u63 Z2808 63)⟩,⟨⟨(R u7 Z697 7),Z3935,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1476 u125 125),(R Z2299 u61 61),Z3096⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3472,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z973 u52 52),Z4046,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1731,Z2541⟩,⟨⟨(R u1 Z373 1),Z3668,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1144 71),(R u6 Z1918 6),Z2745⟩,⟨⟨(R u108 Z568 108),Z3863,(R u108 Z568 108),(R u108 Z568 108)⟩,(R (R (R u27 Z1345 27) u31 31) u59 59),(R (R Z2141 u44 44) u58 58),(R (R Z2854 u115 115) u127 127)⟩,⟨⟨(R Z761 u48 48),Z3957,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1493 32),Z2337,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z162,Z3525,Z162,Z162⟩,⟨Z1019,Z4085,Z1019,Z1019⟩,(R u51 Z1763 51),Z2580⟩,⟨⟨Z424,Z3724,Z424,Z424⟩,Z1186,Z1952,Z2762⟩,⟨⟨Z618,Z3886,Z618,Z618⟩,(R u32 Z1387 32),(R Z2196 u59 59),Z2897⟩,⟨⟨(R u65 Z830 65),Z3979,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1530 u96 96),(R u112 Z2367 112),Z3318⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3579,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1055 u69 69),Z4119,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1828,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z457,Z3784,Z457,Z457⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z2000 71),Z2786⟩,⟨⟨(R u6 Z651 6),Z3915,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1426 u91 91) u96 96),(R u112 (R u108 Z2262 108) 112),(R u121 Z2938 121)⟩,⟨⟨Z872,Z4001,Z872,Z872⟩,(R u1 Z1653 1),(R u112 Z2410 112),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4029,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1707,(R u57 Z2497 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3641,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1102 70),Z4160,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1886,Z2707⟩,⟨⟨(R Z524 u91 91),Z3833,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1296,(R u57 Z2076 57),(R u51 Z2813 51)⟩,⟨⟨(R u71 Z714 71),Z3941,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1480 u125 125),Z2306,Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3491,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z981,Z4053,Z981,Z981⟩,Z1742,Z2560⟩,⟨⟨(R u1 Z382 1),Z3690,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1152 71),(R u6 Z1924 6),(R Z2750 u125 125)⟩,⟨⟨Z583,Z3873,Z583,Z583⟩,Z1375,(R u108 Z2156 108),Z2863⟩,⟨⟨(R u1 Z798 1),Z3961,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1499,(R Z2351 u48 48),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨Z189,Z3550,Z189,Z189⟩,⟨(R Z1028 u5 5),Z4102,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1796 u115 115),(R Z2589 u122 122)⟩,⟨⟨Z433,Z3749,Z433,Z433⟩,Z1202,(R u7 Z1967 7),Z2767⟩,⟨⟨(R Z627 u69 69),Z3899,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1391,(R u112 (R u108 Z2250 108) 112),Z2904⟩,⟨⟨(R u65 Z837 65),Z3983,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R (R Z1583 u91 91) u96 96) u127 127),Z2372,Z3323⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3596,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1063 6),Z4125,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u108 Z1840 108),Z2687⟩,⟨⟨Z468,Z3791,Z468,Z468⟩,(R u121 Z1251 121),Z2011,Z2791⟩,⟨⟨(R u70 Z667 70),Z3919,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1452 u31 31) u61 61),(R u112 (R u108 Z2266 108) 112),(R (R (R Z3050 u91 91) u115 115) u127 127)⟩,⟨⟨Z878,Z4007,Z878,Z878⟩,Z1661,(R u112 (R u108 Z2462 108) 112),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z948 u91 91) u115 115),Z4036,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1718,(R u57 Z2505 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3651,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1113 7),Z1895,(R Z2724 u61 61)⟩,⟨⟨Z528,Z3840,Z528,Z528⟩,(R Z1317 u122 122),(R u57 Z2083 57),(R u51 Z2819 51)⟩,⟨⟨(R u71 Z727 71),Z3945,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1484 32),(R (R Z2325 u105 105) u125 125),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3509,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z995,Z4059,Z995,Z995⟩,Z1746,(R Z2566 u58 58)⟩,⟨⟨(R u65 Z396 65),Z3710,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,(R u70 Z1940 70),Z2754⟩,⟨⟨(R Z601 u5 5),Z3877,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1379 27),Z2170,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z806 1),Z3969,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1513,(R u112 Z2358 112),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3568,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1037,Z4108,Z1037,Z1037⟩,Z1800,(R u51 Z2607 51)⟩,⟨⟨Z442,Z3757,Z442,Z442⟩,(R Z1215 u96 96),(R u7 Z1976 7),Z2776⟩,⟨⟨(R u6 Z635 6),Z3903,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1395,(R u112 (R u108 Z2254 108) 112),Z2909⟩,⟨⟨Z849,Z3991,Z849,Z849⟩,(R (R u32 (R Z1609 u31 31) 32) u64 64),(R u63 Z2394 63),Z3331⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3615,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1071 6),Z4130,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1860,Z2691⟩,⟨⟨Z474,Z3805,Z474,Z474⟩,(R Z1263 u91 91),(R Z2033 u48 48),Z2796⟩,⟨⟨(R u70 Z676 70),Z3925,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1457,(R u108 Z2273 108),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z886,Z4011,Z886,Z886⟩,(R u65 Z1679 65),(R u112 (R u108 Z2467 108) 112),Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3446,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z4041,Z952,Z952⟩,Z1724,(R u121 Z2523 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3658,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1126 7),(R u6 Z1909 6),Z2729⟩,⟨⟨(R Z550 u44 44),Z3859,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1321 u122 122),Z2126,(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨Z735,Z3951,Z735,Z735⟩,Z1488,Z2329,Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3519,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1002,Z4079,Z1002,Z1002⟩,(R u51 Z1752 51),Z2571⟩,⟨⟨(R u65 Z408 65),Z3718,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u32 Z1174 32),(R u70 Z1947 70),Z2758⟩,⟨⟨Z610,Z3881,Z610,Z610⟩,(R u27 Z1383 27),(R (R Z2191 u44 44) u59 59),Z2890⟩,⟨⟨Z814,Z3973,Z814,Z814⟩,Z1525,Z2362,(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3574,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1045,Z4113,Z1045,Z1045⟩,(R Z1822 u52 52),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z450,Z3778,Z450,Z450⟩,(R u57 Z1225 57),(R u71 Z1993 71),Z2782⟩,⟨⟨(R u6 Z644 6),Z3907,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1421,(R u108 Z2258 108),(R u57 Z2927 57)⟩,⟨⟨Z860,Z3995,Z860,Z860⟩,Z1640,(R u63 Z2399 63),Z3339⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3621,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1077 6),Z4137,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1874 u5 5),(R Z2695 u115 115)⟩,⟨⟨Z481,Z3816,Z481,Z481⟩,Z1275,Z2049,Z2804⟩,⟨⟨Z686,Z3931,Z686,Z686⟩,Z1465,Z2283,Z3085⟩,⟨⟨Z895,Z4018,Z895,Z895⟩,Z1693,(R u112 (R u108 Z2473 108) 112),Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3422,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u51 Z902 51),Z4025,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1701,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u71 Z311 71),Z3633,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1097 70),Z4151,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1881,Z2703⟩,⟨⟨Z496,Z3828,Z496,Z496⟩,(R Z1293 u58 58),(R u57 Z2070 57),Z2809⟩,⟨⟨(R u7 Z701 7),Z3936,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1477 u125 125),(R Z2301 u61 61),(R u108 Z3097 108)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3486,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z975 u52 52),Z4049,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1733,Z2547⟩,⟨⟨(R u1 Z376 1),Z3670,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1146 71),(R u6 Z1920 6),(R Z2747 u125 125)⟩,⟨⟨(R u108 Z569 108),Z3864,(R u108 Z569 108),(R u108 Z569 108)⟩,(R (R u27 Z1346 27) u59 59),(R Z2142 u58 58),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R Z786 u96 96),Z3958,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1494 32),Z2339,(R Z3208 u125 125)⟩⟩,⟨⟨⟨Z163,Z3545,Z163,Z163⟩,⟨Z1022,Z4086,Z1022,Z1022⟩,Z1768,Z2583⟩,⟨⟨Z425,Z3733,Z425,Z425⟩,Z1190,Z1958,Z2764⟩,⟨⟨Z619,Z3895,Z619,Z619⟩,(R u32 Z1388 32),(R u108 Z2202 108),Z2898⟩,⟨⟨(R u65 Z832 65),Z3980,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1531 u96 96),(R u112 Z2368 112),Z3319⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3589,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1056 u69 69),Z4120,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u108 Z1836 108),Z2684⟩,⟨⟨Z459,Z3786,Z459,Z459⟩,(R u57 Z1234 57),(R u71 Z2003 71),Z2787⟩,⟨⟨(R u6 Z653 6),Z3916,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1428,(R u108 Z2263 108),(R u121 Z2943 121)⟩,⟨⟨Z873,Z4002,Z873,Z873⟩,(R u1 Z1655 1),(R u112 Z2412 112),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4030,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1710,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z315,Z3642,Z315,Z315⟩,⟨(R u70 Z1103 70),Z4162,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1889,Z2713⟩,⟨⟨(R Z525 u91 91),Z3835,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1300,(R u57 Z2078 57),(R u63 Z2814 63)⟩,⟨⟨(R u71 Z720 71),Z3942,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,Z2311,Z3178⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3495,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z986,Z4054,Z986,Z986⟩,Z1743,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u1 Z383 1),Z3696,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1153 71),(R u6 Z1925 6),(R Z2751 u125 125)⟩,⟨⟨Z590,Z3874,Z590,Z590⟩,(R u32 (R u27 Z1376 27) 32),(R u108 Z2158 108),Z2875⟩,⟨⟨(R u1 Z800 1),Z3962,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1500,(R Z2353 u48 48),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3563,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1032,Z4103,Z1032,Z1032⟩,(R Z1797 u115 115),(R Z2591 u122 122)⟩,⟨⟨Z434,Z3750,Z434,Z434⟩,(R Z1210 u96 96),(R u7 Z1968 7),Z2768⟩,⟨⟨(R Z628 u69 69),Z3900,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1392 32),(R u108 Z2251 108),Z2906⟩,⟨⟨Z840,Z3984,Z840,Z840⟩,(R (R (R Z1585 u91 91) u96 96) u127 127),Z2374,Z3325⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3602,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1065 6),Z4127,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u108 Z1842 108),Z2688⟩,⟨⟨Z469,Z3792,Z469,Z469⟩,(R u121 Z1252 121),Z2014,Z2792⟩,⟨⟨(R u70 Z668 70),Z3920,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1453 u61 61),(R u112 (R u108 Z2267 108) 112),Z3052⟩,⟨⟨Z880,Z4008,Z880,Z880⟩,(R u65 Z1670 65),(R u112 Z2463 112),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3441,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z949 u91 91) u115 115),Z4037,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1720,(R u57 Z2506 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3652,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1116 7),(R Z1900 u69 69),(R Z2725 u61 61)⟩,⟨⟨Z530,Z3841,Z530,Z530⟩,(R Z1318 u122 122),Z2117,(R u63 Z2820 63)⟩,⟨⟨(R u71 Z729 71),Z3946,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1485 32),(R Z2326 u125 125),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3510,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z998,Z4060,Z998,Z998⟩,Z1748,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u65 Z399 65),Z3712,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,(R u70 Z1941 70),Z2755⟩,⟨⟨(R Z602 u5 5),Z3878,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 (R u27 Z1380 27) 32),Z2183,Z2886⟩,⟨⟨(R u1 Z808 1),Z3970,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1514,(R u112 Z2359 112),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3569,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1039,Z4109,Z1039,Z1039⟩,Z1803,(R u51 Z2610 51)⟩,⟨⟨Z443,Z3763,Z443,Z443⟩,Z1216,(R u7 Z1977 7),Z2777⟩,⟨⟨(R u6 Z638 6),Z3904,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1415,(R u112 (R u108 Z2255 108) 112),Z2910⟩,⟨⟨Z854,Z3992,Z854,Z854⟩,(R (R u32 (R Z1610 u31 31) 32) u64 64),Z2395,Z3333⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3616,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1073 6),Z4133,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1864,Z2692⟩,⟨⟨(R u27 Z477 27),Z3806,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1269,(R Z2035 u48 48),Z2797⟩,⟨⟨(R u70 Z677 70),Z3926,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1459,Z2276,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z889,Z4012,Z889,Z889⟩,(R u65 Z1682 65),(R u112 (R u108 Z2468 108) 112),Z3385⟩⟩⟩,⟨⟨⟨⟨Z35,Z3467,Z35,Z35⟩,⟨Z954,Z4043,Z954,Z954⟩,Z1725,(R u121 Z2531 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3661,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1129 7),(R u6 Z1912 6),Z2732⟩,⟨⟨(R Z551 u44 44),Z3860,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u27 Z1324 27),Z2135,Z2835⟩,⟨⟨Z739,Z3952,Z739,Z739⟩,Z1490,Z2334,Z3204⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3521,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1003,Z4080,Z1003,Z1003⟩,(R u51 Z1754 51),Z2573⟩,⟨⟨(R u65 Z411 65),Z3719,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1176,(R u70 Z1949 70),Z2759⟩,⟨⟨Z612,Z3882,Z612,Z612⟩,(R u27 Z1384 27),(R (R Z2193 u44 44) u59 59),Z2891⟩,⟨⟨(R u65 Z824 65),Z3974,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1526,Z2363,(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3575,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1048,Z4114,Z1048,Z1048⟩,(R (R Z1823 u44 44) u52 52),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨Z451,Z3780,Z451,Z451⟩,(R u57 Z1226 57),(R u71 Z1994 71),Z2783⟩,⟨⟨(R u6 Z647 6),Z3908,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1422 u91 91) u96 96),(R u108 Z2259 108),(R u57 Z2928 57)⟩,⟨⟨Z863,Z3996,Z863,Z863⟩,(R u1 Z1644 1),(R u63 Z2401 63),Z3341⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3623,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1086 70),Z4138,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1875 u5 5),(R Z2696 u115 115)⟩,⟨⟨(R u27 Z484 27),Z3817,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1277,(R u112 Z2051 112),Z2805⟩,⟨⟨(R u7 Z688 7),Z3932,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1466,Z2285,(R u108 Z3086 108)⟩,⟨⟨Z896,Z4020,Z896,Z896⟩,Z1695,(R u112 (R u108 Z2474 108) 112),Z3412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466228 ok2466228)
