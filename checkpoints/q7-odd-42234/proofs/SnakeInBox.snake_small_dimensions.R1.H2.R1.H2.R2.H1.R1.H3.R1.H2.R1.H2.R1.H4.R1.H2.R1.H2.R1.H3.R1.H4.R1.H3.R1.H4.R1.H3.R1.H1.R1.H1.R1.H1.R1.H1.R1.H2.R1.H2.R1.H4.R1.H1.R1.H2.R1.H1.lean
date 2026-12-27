import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2305314 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3326247) (lf 286725) (lf 286725)) (node (lf 125905692598437) (lf 11274879016) (lf 125905692598437) (lf 125905692598437)) (lf 1597507) (lf 132506789388457)) (node (node (lf 647199) (lf 3178833) (lf 647199) (lf 647199)) (lf 1417261) (lf 129206375243971) (lf 139104396091621)) (node (node (lf 10671562903) (lf 3506547) (lf 10671562903) (lf 10671562903)) (lf 3557187603) (lf 6107586579) (lf 9445818464107209818288)) (node (node (lf 8117414157133615939732) (lf 11274616839) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648923) (lf 8523603999) (lf 3195139))) (node (node (node (lf 873787397950718084) (lf 3440943) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 16643981364) (lf 26940786663461) (lf 26940786663461)) (lf 1613893) (lf 13355938164705535475754)) (node (node (lf 401425) (lf 3490139) (lf 401425) (lf 401425)) (lf 12685025453) (lf 14027432139) (lf 8523751535)) (node (node (lf 119309428007061) (lf 3473789) (lf 119309428007061) (lf 119309428007061)) (lf 11363464596172608782356) (lf 120960574849172) (lf 141303956185273)) (node (node (lf 14966579355) (lf 16107044871) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 193520355377184) (lf 3227913))) (node (node (node (lf 1237127) (lf 3522875) (lf 1237127) (lf 1237127)) (node (lf 101716705222821) (lf 16107044936) (lf 101716705222821) (lf 101716705222821)) (lf 954875284410613892) (lf 1071985919098699946)) (node (node (lf 12013707411) (lf 3539301) (lf 12013707411) (lf 12013707411)) (lf 7449600047) (lf 5302214727) (lf 140203907735759)) (node (node (lf 87421711769747) (lf 10200743941) (lf 87421711769747) (lf 87421711769747)) (lf 104465551376534) (lf 52232909840411) (lf 139104127525053)) (node (node (lf 2617548835) (lf 589841) (lf 2617548835) (lf 2617548835)) (lf 138551150198956) (lf 15772442787) (lf 3195157))) (node (node (node (lf 630829) (lf 3342661) (lf 630829) (lf 630829)) (node (lf 10994520702001000833058) (lf 139652607492186) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1477220814650114056) (lf 68726792429645)) (node (node (lf 83418980732527781374738436) (lf 3309933) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7583703087) (lf 1712209) (lf 13577312605488510795824)) (node (node (lf 2214830107) (lf 15704342533) (lf 2214830107) (lf 2214830107)) (lf 136351858360472) (lf 139103053766869) (lf 140203773386943)) (node (node (lf 15235113123) (lf 17046683665) (lf 15235113123) (lf 15235113123)) (lf 140200551866527) (lf 130307766132933) (lf 3244315)))) (node (node (node (node (lf 548883) (lf 3457321) (lf 548883) (lf 548883)) (node (lf 1026915284316102788) (lf 128654135607336) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 6644342851) (lf 1117024664621449384)) (node (node (lf 1433745) (lf 3227987) (lf 1433745) (lf 1433745)) (lf 3288703013) (lf 129207314800843) (lf 139104396091565)) (node (node (lf 1237139) (lf 3408249) (lf 1237139) (lf 1237139)) (lf 1466531) (lf 186922681647172) (lf 811059)) (node (node (lf 6375612447) (lf 12482723847) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 14967070927) (lf 3260675))) (node (node (node (lf 303109) (lf 3260721) (lf 303109) (lf 303109)) (node (lf 10920724719606218145828) (lf 116560715481146) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55530505150531) (lf 131407546245347)) (node (node (lf 1450129) (lf 3375457) (lf 1450129) (lf 1450129)) (lf 15906349229) (lf 14027432133) (lf 69826572574767)) (node (node (lf 7969822186296669536392) (lf 3383707) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819308723) (lf 14899937430) (lf 140754200363192)) (node (node (lf 8191210140627843104918) (lf 16912449543) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 7181475939) (lf 3244301))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123428) (lf 119860995244116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1026937276964839556) (lf 62129722712141)) (node (node (lf 801725406134829203) (lf 3457383) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819243183) (lf 7449862223) (lf 1144046262788374734)) (node (node (lf 120407060603027) (lf 425989) (lf 120407060603027) (lf 120407060603027)) (lf 8120639541) (lf 1558297154224209946) (lf 139104060407996)) (node (node (lf 2886000675) (lf 14630469649) (lf 2886000675) (lf 2886000675)) (lf 4228341807) (lf 59930162520101) (lf 3211543))) (node (node (node (lf 1679505) (lf 3408201) (lf 1679505) (lf 1679505)) (node (lf 129204361732267) (lf 138553766936676) (lf 129204361732267) (lf 129204361732267)) (lf 43435877294147) (lf 110016824881924623630434348)) (node (node (lf 117108525670547) (lf 3342703) (lf 117108525670547) (lf 117108525670547)) (lf 7583703081) (lf 7583965263) (lf 141303419363565)) (node (node (lf 4093911069) (lf 16643981317) (lf 4093911069) (lf 4093911069)) (lf 34638576115739) (lf 139103053717709) (lf 1153061708313116862)) (node (node (lf 55528088969251) (lf 102264782405656) (lf 55528088969251) (lf 55528088969251)) (lf 4228358193) (lf 1062977070778040484) (lf 3490077)))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 1335429) (lf 1335429)) (node (lf 3154436131) (lf 139649252048936) (lf 3154436131) (lf 3154436131)) (lf 97322144410151951708749891) (lf 1925227)) (node (node (lf 1695879) (lf 3391829) (lf 1695879) (lf 1695879)) (lf 7315234853) (lf 1679437) (lf 9298240007368015970476)) (node (node (lf 10330428900450345598996) (lf 3506553) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 31339638579237) (lf 186922681532436) (lf 1851570)) (node (node (lf 4228112407) (lf 14227767303) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 140202699612319) (lf 3416479))) (node (node (node (lf 1351813) (lf 3424565) (lf 1351813) (lf 1351813)) (node (lf 97318121824421) (lf 131953878499386) (lf 97318121824421) (lf 97318121824421)) (lf 55531042054213) (lf 130307900334251)) (node (node (lf 1812111379) (lf 3490145) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 15906480325) (lf 69826438324303)) (node (node (lf 32437673631771) (lf 3506559) (lf 32437673631771) (lf 32437673631771)) (lf 12819259559) (lf 16711885013) (lf 25502392428)) (node (node (lf 270367) (lf 10200743953) (lf 270367) (lf 270367)) (lf 8389107757) (lf 811075) (lf 3162383))) (node (node (node (lf 684626317392527492) (lf 3473729) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8560118009301034107016) (lf 136353669906516) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12027628456416746422278) (lf 59930565189677)) (node (node (lf 29139004465171) (lf 3391851) (lf 29139004465171) (lf 29139004465171)) (lf 16040452267) (lf 16040730831) (lf 1144045712696787118)) (node (node (lf 120409073901723) (lf 589829) (lf 120409073901723) (lf 120409073901723)) (lf 3825541145) (lf 121510733373595) (lf 210015244632158)) (node (node (lf 87650737709102135901454371) (lf 15704342545) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8523341855) (lf 1603340847750594596) (lf 3375385))) (node (node (node (lf 1417373) (lf 3539273) (lf 1417373) (lf 1417373)) (node (lf 102816082649251) (lf 138554169589866) (lf 102816082649251) (lf 102816082649251)) (lf 58829979607107) (lf 139104396091627)) (node (node (lf 954846693886673028) (lf 3457393) (lf 954846693886673028) (lf 954846693886673028)) (lf 132503030849705) (lf 7583965257) (lf 132507192074417)) (node (node (lf 10537361557) (lf 17046683653) (lf 10537361557) (lf 10537361557)) (lf 11584834534455804051482) (lf 1135028616763703452) (lf 141304358969585)) (node (node (lf 55528357437477) (lf 125354526933016) (lf 55528357437477) (lf 55528357437477)) (lf 4094042145) (lf 7449665575) (lf 3457315)))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 1597575) (lf 1597575)) (node (lf 11745435815) (lf 14630469684) (lf 11745435815) (lf 11745435815)) (lf 13624729795) (lf 59930564976683)) (node (node (lf 927837191354318982) (lf 3539285) (lf 927837191354318982) (lf 927837191354318982)) (lf 11611234469) (lf 5436448837) (lf 7584211051)) (node (node (lf 101715094462613) (lf 3375485) (lf 101715094462613) (lf 101715094462613)) (lf 29140480991253) (lf 121510330671253) (lf 25233924152)) (node (node (lf 12819112095) (lf 15301640199) (lf 12819112095) (lf 12819112095)) (lf 4094124085) (lf 6376005665) (lf 3547567))) (node (node (node (lf 188423) (lf 3359035) (lf 188423) (lf 188423)) (node (lf 101716705222823) (lf 14227767368) (lf 101716705222823) (lf 101716705222823)) (lf 117111747289283) (lf 1071986469458690250)) (node (node (lf 3422773267) (lf 3391845) (lf 3422773267) (lf 3422773267)) (lf 4228243499) (lf 5436465227) (lf 110621361578709332567638062)) (node (node (lf 10404224882845128286226) (lf 1106053) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954128038) (lf 136354006204568) (lf 208915598770236)) (node (node (lf 270361) (lf 426001) (lf 270361) (lf 270361)) (lf 95509714816837451367415836) (lf 15772459235) (lf 3293455))) (node (node (node (lf 630801) (lf 3391811) (lf 630801) (lf 630801)) (node (lf 58827831877675) (lf 128657491050586) (lf 58827831877675) (lf 58827831877675)) (lf 40136939708425) (lf 62129722662989)) (node (node (lf 46731190542357) (lf 3539307) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715651750) (lf 14966972615) (lf 62129722499121)) (node (node (lf 981886983952629915) (lf 14630469637) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416524441) (lf 999920078253801626) (lf 1720444884026638398)) (node (node (lf 11476983971) (lf 16643981329) (lf 11476983971) (lf 11476983971)) (lf 12819325103) (lf 130307766132963) (lf 3490073))) (node (node (node (lf 253969) (lf 3293515) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 139654083887216) (lf 837765199746654370) (lf 837765199746654370)) (lf 113813212455107) (lf 130307900350669)) (node (node (lf 1252017190694215686) (lf 3359091) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 1080961228892078224) (lf 6107603027) (lf 141303419314353)) (node (node (lf 14832378013) (lf 1105937) (lf 14832378013) (lf 14832378013)) (lf 105016045559987) (lf 6376087631) (lf 141304291852528)) (node (node (lf 88255274378863047984037892) (lf 138548666662936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441185969646010400) (lf 196819158614054) (lf 3162407))))) (node (node (node (node (node (lf 286727) (lf 3375401) (lf 286727) (lf 286727)) (node (lf 774711505958748292) (lf 116559507521576) (lf 774711505958748292) (lf 774711505958748292)) (lf 4765294659) (lf 136904835899561)) (node (node (lf 647215) (lf 3211601) (lf 647215) (lf 647215)) (lf 3288703019) (lf 129207314784459) (lf 132507057823949)) (node (node (lf 1253527) (lf 3539315) (lf 1253527) (lf 1253527)) (lf 3959840803) (lf 12470404363979179180050) (lf 9445818464106941382832)) (node (node (lf 1302559) (lf 11275395112) (lf 1302559) (lf 1302559)) (lf 103916399583387) (lf 69825364451407) (lf 3219847))) (node (node (node (lf 1089541) (lf 3178801) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 16912449588) (lf 22542605918217) (lf 22542605918217)) (lf 46734143692867) (lf 13355938164705535279146)) (node (node (lf 663569) (lf 3211615) (lf 663569) (lf 663569)) (lf 15906250925) (lf 13758980293) (lf 7584211023)) (node (node (lf 6789122479188201341064) (lf 3506557) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363446580124630417428) (lf 14967054487) (lf 141303956054201)) (node (node (lf 12819095703) (lf 16107233392) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 23622975520) (lf 3326217))) (node (node (node (lf 1368199) (lf 3277117) (lf 1368199) (lf 1368199)) (node (lf 128105521160357) (lf 16643981384) (lf 128105521160357) (lf 128105521160357)) (lf 1026932878448541828) (lf 1941613)) (node (node (lf 10403111059) (lf 3359079) (lf 10403111059) (lf 10403111059)) (lf 91277957943850287122169894) (lf 6375989323) (lf 140203907735727)) (node (node (lf 102815008792731) (lf 10201636888) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 50033349713947) (lf 140754468831452)) (node (node (lf 2885984291) (lf 1187912) (lf 2885984291) (lf 2885984291)) (lf 138551150198940) (lf 1053967672365564066) (lf 3227925))) (node (node (node (lf 9887797121271134814212) (lf 3211591) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736874783114616866) (lf 128658162139236) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1477224663142154248) (lf 68726792429613)) (node (node (lf 83418980840616371454885892) (lf 3342701) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3288703017) (lf 5436465229) (lf 1657386792661942320)) (node (node (lf 1946378261) (lf 15704563818) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 121510733455517) (lf 140754603065566)) (node (node (lf 8338730055520019054755) (lf 17046839422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 17114325167) (lf 130307766132901) (lf 3277083)))) (node (node (node (node (lf 548899) (lf 3506473) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 131952670539816) (lf 1368103) (lf 1368103)) (lf 5033746499) (lf 131957033566376)) (node (node (lf 1695889) (lf 3277139) (lf 1695889) (lf 1695889)) (lf 4094042157) (lf 129207314768067) (lf 139104127590605)) (node (node (lf 1302679) (lf 3424633) (lf 1302679) (lf 1302679)) (lf 1466515) (lf 186922681647124) (lf 679987)) (node (node (lf 2080595991) (lf 12483354682) (lf 2080595991) (lf 2080595991)) (lf 102816351084699) (lf 17114587355) (lf 3293443))) (node (node (node (lf 565253) (lf 3309873) (lf 565253) (lf 565253)) (node (lf 10920724715757726105608) (lf 119859250413626) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55531042021443) (lf 131407546245323)) (node (node (lf 1712273) (lf 3408225) (lf 1712273) (lf 1712273)) (lf 8707709976289488486564) (lf 14832771277) (lf 8523735147)) (node (node (lf 7969822190145161576584) (lf 3408255) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416606359) (lf 14497136790) (lf 140754200232120)) (node (node (lf 1318945) (lf 16912539772) (lf 1318945) (lf 1318945)) (lf 4094074925) (lf 6778806339) (lf 3260685))) (node (node (node (lf 79790579942186610048679940) (lf 3375425) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560081976655523119240) (lf 125358553464916) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1630279) (lf 62129722712109)) (node (node (lf 1220629) (lf 3506535) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 14027448523) (lf 1144046262788374702)) (node (node (lf 120409073885339) (lf 1089588) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 1558295504352788506) (lf 1153060608667254972)) (node (node (lf 3422871587) (lf 14630920282) (lf 3422871587) (lf 3422871587)) (lf 4228341791) (lf 55531981545509) (lf 3227927))) (node (node (node (lf 1286277) (lf 3424585) (lf 1286277) (lf 1286277)) (node (lf 102815948431523) (lf 139653278580836) (lf 102815948431523) (lf 102815948431523)) (lf 58829979623499) (lf 110016824868412175078228012)) (node (node (lf 117108525703317) (lf 3375473) (lf 117108525703317) (lf 117108525703317)) (lf 91882494582086001678942224) (lf 5436448841) (lf 132507192107217)) (node (node (lf 4093878293) (lf 16644087928) (lf 4093878293) (lf 4093878293)) (lf 32439015923739) (lf 139103053717661) (lf 140203706269886)) (node (node (lf 29140078338083) (lf 10201137176) (lf 29140078338083) (lf 29140078338083)) (lf 4228358177) (lf 1044961022799544484) (lf 3522845)))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1597573) (lf 1597573)) (node (lf 10846892702916925472774) (lf 12482723892) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 13356277955) (lf 61030211084363)) (node (node (lf 1433759) (lf 3424597) (lf 1433759) (lf 1433759)) (lf 7315365933) (lf 5436448843) (lf 9298226494919463764140)) (node (node (lf 10330428896601853558792) (lf 3539321) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339638579221) (lf 121510599237829) (lf 2039929)) (node (node (lf 6375596055) (lf 14228185172) (lf 6375596055) (lf 6375596055)) (lf 846779546229620890) (lf 17114587343) (lf 3449251))) (node (node (node (lf 1613957) (lf 3473717) (lf 1613957) (lf 1613957)) (node (lf 101716168335525) (lf 136351925076026) (lf 101716168335525) (lf 101716168335525)) (lf 55531042086981) (lf 131407411962059)) (node (node (lf 3422724115) (lf 3514795) (lf 3422724115) (lf 3422724115)) (lf 4228259887) (lf 15906611405) (lf 69826438324271)) (node (node (lf 50031738724379) (lf 3539327) (lf 50031738724379) (lf 50031738724379)) (lf 12819259543) (lf 14564368537) (lf 208915598770236)) (node (node (lf 2214830105) (lf 10201735192) (lf 2214830105) (lf 2214830105)) (lf 8389107741) (lf 811043) (lf 3211535))) (node (node (node (lf 756683911430455428) (lf 3506497) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1400875) (lf 138552693194836) (lf 1400875) (lf 1400875)) (lf 13893165251) (lf 68726792478797)) (node (node (lf 46731190509587) (lf 3441003) (lf 46731190509587) (lf 46731190509587)) (lf 12819226791) (lf 13893198023) (lf 1974385)) (node (node (lf 120409073868947) (lf 1089608) (lf 120409073868947) (lf 120409073868947)) (lf 8120639529) (lf 122610245001371) (lf 210015244632126)) (node (node (lf 11208532131) (lf 15704662122) (lf 11208532131) (lf 11208532131)) (lf 69823216705583) (lf 1603336999258325028) (lf 3408153))) (node (node (node (lf 1679517) (lf 3162443) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 139653681234026) (lf 129204361715875) (lf 129204361715875)) (lf 12175256455500821782594) (lf 132507057873101)) (node (node (lf 954848892909928580) (lf 3482023) (lf 954848892909928580) (lf 954848892909928580)) (lf 132503030833321) (lf 101553901283135817486237712) (lf 141303419347177)) (node (node (lf 12684861595) (lf 17046741118) (lf 12684861595) (lf 12684861595)) (lf 11584834534455803985946) (lf 1135028616763637916) (lf 141304224751857)) (node (node (lf 55528894308389) (lf 128653061865496) (lf 55528894308389) (lf 55528894308389)) (lf 3825606689) (lf 196819964149830) (lf 3178789)))) (node (node (node (node (lf 1335443) (lf 3440941) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 15301640244) (lf 11745419427) (lf 11745419427)) (lf 15235342531) (lf 61030076801099)) (node (node (lf 1187857) (lf 3359067) (lf 1187857) (lf 1187857)) (lf 12684992683) (lf 7315529805) (lf 69826572574827)) (node (node (lf 119307280507029) (lf 3391869) (lf 119307280507029) (lf 119307280507029)) (lf 31339638464533) (lf 120960776315076) (lf 25233924152)) (node (node (lf 14966595743) (lf 15301927012) (lf 14966595743) (lf 14966595743)) (lf 4094124077) (lf 23623090256) (lf 3383707))) (node (node (node (lf 319495) (lf 3391803) (lf 319495) (lf 319495)) (node (lf 128104984289447) (lf 14630469704) (lf 128104984289447) (lf 128104984289447)) (lf 125907840311491) (lf 1071986469458690218)) (node (node (lf 82814444134824463330082835) (lf 3424613) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468971) (lf 5436465223) (lf 140203907735787)) (node (node (lf 10404368998033204142098) (lf 1187845) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954128022) (lf 1794139) (lf 141304224653533)) (node (node (lf 88521290514576) (lf 1187892) (lf 88521290514576) (lf 88521290514576)) (lf 139100906021037) (lf 15369789635) (lf 3326223))) (node (node (node (lf 368645) (lf 3490115) (lf 368645) (lf 368645)) (node (lf 58827026554915) (lf 131956025983066) (lf 58827026554915) (lf 58827026554915)) (lf 44535120453641) (lf 62129722662957)) (node (node (lf 46732801155093) (lf 3178861) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 16040714439) (lf 1657386792662171728)) (node (node (lf 981886983818403986) (lf 14630821978) (lf 981886983818403986) (lf 981886983818403986)) (lf 16711622825) (lf 120960977551514) (lf 141304358887647)) (node (node (lf 12013854883) (lf 16644186232) (lf 12013854883) (lf 12013854883)) (lf 12819325087) (lf 128108474425541) (lf 3522841))) (node (node (node (lf 385041) (lf 3342667) (lf 385041) (lf 385041)) (node (lf 1053937981860438178) (lf 138555109113976) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 120410416455883) (lf 130307900350637)) (node (node (lf 1252017190627065862) (lf 3391859) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 1466419) (lf 5704933443) (lf 9445818464107210014928)) (node (node (lf 12684861589) (lf 1187975) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 8523604059) (lf 141304157634800)) (node (node (lf 95119098552483) (lf 139648178307096) (lf 95119098552483) (lf 95119098552483)) (lf 1441185969645944864) (lf 196819963920422) (lf 3211559))))) (node (node (node (node (node (lf 548871) (lf 3408169) (lf 548871) (lf 548871)) (node (lf 1026913085091496068) (lf 119858042454056) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 5033730115) (lf 136905372803241)) (node (node (lf 9961593105864873607174) (lf 3342673) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3020251173) (lf 120410416439491) (lf 132507057823917)) (node (node (lf 10671546515) (lf 3252619) (lf 10671546515) (lf 10671546515)) (lf 3959840787) (lf 1744981) (lf 9445818463007429755056)) (node (node (lf 2214846491) (lf 425991) (lf 2214846491) (lf 2214846491)) (lf 105015911276715) (lf 69825364451359) (lf 3227907))) (node (node (node (lf 73733) (lf 3211569) (lf 73733) (lf 73733)) (node (lf 26940786663433) (lf 17046683700) (lf 26940786663433) (lf 26940786663433)) (lf 55530236715075) (lf 13355929156955920744490)) (node (node (lf 1187977) (lf 3318163) (lf 1187977) (lf 1187977)) (lf 12684992677) (lf 14832738507) (lf 7584210991)) (node (node (lf 7969714099905612644488) (lf 3539325) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363464594523139899412) (lf 14564253847) (lf 136904835801273)) (node (node (lf 14966579351) (lf 16643981319) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 1859683) (lf 3178765))) (node (node (node (lf 1630343) (lf 3277119) (lf 1630343) (lf 1630343)) (node (lf 128105521225897) (lf 16912449608) (lf 128105521225897) (lf 128105521225897)) (lf 1026937276495052932) (lf 62129722712165)) (node (node (lf 12013723795) (lf 3408231) (lf 12013723795) (lf 12013723795)) (lf 11879702699) (lf 7449731147) (lf 140203773485263)) (node (node (lf 120407194837147) (lf 11274616837) (lf 120407194837147) (lf 120407194837147)) (lf 3825639465) (lf 1558297154224275530) (lf 140754468831420)) (node (node (lf 3422855203) (lf 14227767313) (lf 3422855203) (lf 3422855203)) (lf 138551150084252) (lf 1876069) (lf 3277077))) (node (node (node (lf 1286289) (lf 3342663) (lf 1286289) (lf 1286289)) (node (lf 10994736881380318609451) (lf 131956697071716) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1477224663142137864) (lf 110016824881924623630630956)) (node (node (lf 86321931657363) (lf 3244399) (lf 86321931657363) (lf 86321931657363)) (lf 62125695672361) (lf 62127843434573) (lf 1657386792527724592)) (node (node (lf 4093878299) (lf 16107044869) (lf 4093878299) (lf 4093878299)) (lf 34638710399019) (lf 139103053766861) (lf 140754603065534)) (node (node (lf 1351717) (lf 92369177608216) (lf 1351717) (lf 1351717)) (lf 17114325151) (lf 128108474179749) (lf 3391773)))) (node (node (node (node (lf 9518817198302440767492) (lf 3522857) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2751782947) (lf 136350717116456) (lf 2751782947) (lf 2751782947)) (lf 5570617411) (lf 136355080077480)) (node (node (lf 1302663) (lf 3342675) (lf 1302663) (lf 1302663)) (lf 7315267629) (lf 981897982156300482) (lf 139104127590573)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (lf 12550824099) (lf 1531270608053633044) (lf 203416228479026)) (node (node (lf 4228112411) (lf 589831) (lf 4228112411) (lf 4228112411)) (lf 855787295844221098) (lf 14967070879) (lf 3326211))) (node (node (node (lf 1122437) (lf 3375413) (lf 1122437) (lf 1122437)) (node (lf 10920724719606218145800) (lf 125356808634426) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 46734412161093) (lf 131407546245291)) (node (node (lf 1204243) (lf 3440993) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 15906513101) (lf 7449960527)) (node (node (lf 7969822190145161560200) (lf 3441023) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819308695) (lf 122060287819926) (lf 136904768684216)) (node (node (lf 2214846489) (lf 17046683655) (lf 2214846489) (lf 2214846489)) (lf 4094074909) (lf 6778806307) (lf 3293453))) (node (node (node (lf 79791760533807327459983364) (lf 3408193) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118005452542083208) (lf 128657088397396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4899528771) (lf 68726792478821)) (node (node (lf 29138736029715) (lf 3539303) (lf 29138736029715) (lf 29138736029715)) (lf 11745452199) (lf 14027448519) (lf 1080995317913600174)) (node (node (lf 102815008776339) (lf 12482723845) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 122610379350219) (lf 2089087)) (node (node (lf 3422904355) (lf 15301640209) (lf 3422904355) (lf 3422904355)) (lf 8523341883) (lf 59930162274341) (lf 3277079))) (node (node (node (lf 1417349) (lf 3457353) (lf 1417349) (lf 1417349)) (node (lf 129204227498147) (lf 131957099724906) (lf 129204227498147) (lf 129204227498147)) (lf 58829174300739) (lf 110016824881924623227781164)) (node (node (lf 702645114753925252) (lf 3408241) (lf 702645114753925252) (lf 702645114753925252)) (lf 97318524526761) (lf 62127843418185) (lf 141303419363561)) (node (node (lf 10478020867438799962132) (lf 16912449541) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 94902964506261946789871642) (lf 1135028616763703500) (lf 141304359002361)) (node (node (lf 55528894275619) (lf 116558433779736) (lf 55528894275619) (lf 55528894275619)) (lf 4228325409) (lf 1062975421309026468) (lf 3359011)))) (node (node (node (node (lf 1204359) (lf 3260715) (lf 1204359) (lf 1204359)) (node (lf 96218610196643) (lf 589876) (lf 96218610196643) (lf 96218610196643)) (lf 13624713411) (lf 61030211084331)) (node (node (lf 1695903) (lf 3473749) (lf 1695903) (lf 1695903)) (lf 90673421238059478307651620) (lf 5167996997) (lf 9298240007367613317292)) (node (node (lf 10330428900450345598984) (lf 3187075) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 33538661834789) (lf 121510599237781) (lf 3080313)) (node (node (lf 6375858207) (lf 14630469639) (lf 6375858207) (lf 6375858207)) (lf 855786745484361882) (lf 17114587295) (lf 3482023))) (node (node (node (lf 1105927) (lf 3506485) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 138550948364346) (lf 92919941079177) (lf 92919941079177)) (lf 97926090784102505085681668) (lf 131407411962027)) (node (node (lf 5570207763) (lf 3539297) (lf 5570207763) (lf 5570207763)) (lf 7449485359) (lf 8707854109071898132676) (lf 8523735119)) (node (node (lf 50031738740763) (lf 1105925) (lf 50031738740763) (lf 50031738740763)) (lf 12013854871) (lf 16711884953) (lf 25502392380)) (node (node (lf 2214830105) (lf 11274616849) (lf 2214830105) (lf 2214830105)) (lf 68723570810925) (lf 7181459523) (lf 3244303))) (node (node (node (lf 237585) (lf 3522881) (lf 237585) (lf 237585)) (node (lf 58827026571307) (lf 139652204838996) (lf 58827026571307) (lf 58827026571307)) (lf 113263053914246) (lf 68726792478765)) (node (node (lf 46732801122323) (lf 3457387) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 14966972619) (lf 62129856946257)) (node (node (lf 837756402579759250) (lf 14227767301) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639513) (lf 122060556427466) (lf 210015244501054)) (node (node (lf 11476967587) (lf 16107044881) (lf 11476967587) (lf 11476967587)) (lf 69823216705567) (lf 13134568224772871192612) (lf 3424537))) (node (node (node (lf 1679533) (lf 3195211) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 136355548954736) (lf 129205167055019) (lf 129205167055019)) (lf 12175328513094859710530) (lf 132507057873069)) (node (node (lf 954848893111279748) (lf 3506545) (lf 954848893111279748) (lf 954848893111279748)) (lf 797232803100295312) (lf 114912791199888) (lf 141303419347121)) (node (node (lf 14832345243) (lf 139271) (lf 14832345243) (lf 14832345243)) (lf 11584825526706189451290) (lf 1135028616360984732) (lf 141304291885304)) (node (node (lf 55528894341157) (lf 131951596797976) (lf 55528894341157) (lf 55528894341157)) (lf 11806195463340117327904) (lf 196819964149798) (lf 3195173)))) (node (node (node (node (lf 1597587) (lf 3457325) (lf 1597587) (lf 1597587)) (node (lf 783718705347707014) (lf 15704342580) (lf 783718705347707014) (lf 783718705347707014)) (lf 15235375299) (lf 61030076801067)) (node (node (lf 139273) (lf 3391835) (lf 139273) (lf 139273)) (lf 15906218155) (lf 7315497029) (lf 62129856929871)) (node (node (lf 119307280507017) (lf 3416479) (lf 119307280507017) (lf 119307280507017)) (lf 33538661720085) (lf 120960776315028) (lf 25233924152)) (node (node (lf 10671579287) (lf 15704342535) (lf 10671579287) (lf 10671579287)) (lf 4094124061) (lf 23623090208) (lf 3178761))) (node (node (node (lf 581639) (lf 3440955) (lf 581639) (lf 581639)) (node (lf 128105521160359) (lf 15301640264) (lf 128105521160359) (lf 128105521160359)) (lf 125908377182403) (lf 1071986469458493610)) (node (node (lf 10134659219) (lf 3457381) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 6376005711) (lf 132507192090831)) (node (node (lf 10404369013426501156891) (lf 1089553) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 101167016493206) (lf 52232909905995) (lf 141304224653501)) (node (node (lf 88521290481808) (lf 12482723857) (lf 88521290481808) (lf 88521290481808)) (lf 139100906021021) (lf 15369789603) (lf 3522835))) (node (node (node (lf 368669) (lf 3178821) (lf 368669) (lf 368669)) (node (lf 58827831894059) (lf 136354072559706) (lf 58827831894059) (lf 58827831894059)) (lf 44535120437257) (lf 68727060930637)) (node (node (lf 46732801187861) (lf 3195245) (lf 46732801187861) (lf 46732801187861)) (lf 26941189365801) (lf 16040845519) (lf 1657386792662171696)) (node (node (lf 981886983952621714) (lf 15301640197) (lf 981886983952621714) (lf 981886983952621714)) (lf 16711622809) (lf 122060489179290) (lf 141304358887615)) (node (node (lf 15235080355) (lf 16912449553) (lf 15235080355) (lf 15235080355)) (lf 17114325179) (lf 128108474425509) (lf 3162395))) (node (node (node (lf 647185) (lf 3391821) (lf 647185) (lf 647185)) (node (lf 1053944578930204834) (lf 139654620758136) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 129206509478091) (lf 139104127639757)) (node (node (lf 10268893331) (lf 3424627) (lf 10268893331) (lf 10268893331)) (lf 3959857203) (lf 5704933395) (lf 9445818464107210014896)) (node (node (lf 14832345237) (lf 10200743943) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 6376087583) (lf 3162371)) (node (node (lf 125905424130211) (lf 11274715176) (lf 125905424130211) (lf 125905424130211)) (lf 1441185969377509408) (lf 1612349146315407398) (lf 3227943))))) (node (node (node (node (node (lf 286739) (lf 3424553) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 125355600674856) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 5570601027) (lf 136355549880548)) (node (node (lf 1302673) (lf 3195219) (lf 1302673) (lf 1302673)) (lf 7315234859) (lf 129206509461699) (lf 139104396091597)) (node (node (lf 10671546515) (lf 3375481) (lf 10671546515) (lf 10671546515)) (lf 1532083) (lf 46734814781461) (lf 811091)) (node (node (lf 4228128799) (lf 1105972) (lf 4228128799) (lf 4228128799)) (lf 105015911276699) (lf 12913288357382577569822) (lf 3252619))) (node (node (node (lf 172037) (lf 3244337) (lf 172037) (lf 172037)) (node (lf 26940786647049) (lf 12482838586) (lf 26940786647049) (lf 26940786647049)) (lf 46734412128323) (lf 13355938164155175485482)) (node (node (lf 1319057) (lf 3342687) (lf 1319057) (lf 1319057)) (lf 15906218149) (lf 15906480331) (lf 69826572574799)) (node (node (lf 7969822190145161576596) (lf 3359103) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464596172608667668) (lf 14899937478) (lf 140754200363224)) (node (node (lf 14966841503) (lf 16644104312) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 827491) (lf 3195149))) (node (node (node (lf 1122313) (lf 3309887) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 17046683720) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412670172895966150788) (lf 68727060930667)) (node (node (lf 12013756563) (lf 3424615) (lf 12013756563) (lf 12013756563)) (lf 11879702695) (lf 6375989319) (lf 140203773485231)) (node (node (lf 102814874558611) (lf 11275378728) (lf 102814874558611) (lf 102814874558611)) (lf 3825639449) (lf 1558297154224275482) (lf 140754468700348)) (node (node (lf 6644080675) (lf 14228267092) (lf 6644080675) (lf 6644080675)) (lf 1564735) (lf 59930162520133) (lf 3293461))) (node (node (node (lf 1417361) (lf 3375433) (lf 1417361) (lf 1417361)) (node (lf 102816082665643) (lf 136354743648356) (lf 102816082665643) (lf 102816082665643)) (lf 1663051) (lf 110016382146554406048989228)) (node (node (lf 117108257235091) (lf 3285391) (lf 117108257235091) (lf 117108257235091)) (lf 7583703085) (lf 5436465225) (lf 132507192107241)) (node (node (lf 2214830101) (lf 16107217008) (lf 2214830101) (lf 2214830101)) (lf 33539064487963) (lf 139103053766813) (lf 140754602934462)) (node (node (lf 29139809902627) (lf 10200973336) (lf 29139809902627) (lf 29139809902627)) (lf 1144019321196232862) (lf 1062977070778040516) (lf 3440925)))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 1204357) (lf 1204357)) (node (lf 3154452519) (lf 138549740404776) (lf 3154452519) (lf 3154452519)) (lf 6644392003) (lf 136355549880488)) (node (node (lf 1433735) (lf 3375445) (lf 1433735) (lf 1433735)) (lf 4094009381) (lf 1053955576194228418) (lf 8855504637150434525356)) (node (node (lf 18143619751945) (lf 3473785) (lf 18143619751945) (lf 18143619751945)) (lf 12550824083) (lf 1531270608053633044) (lf 1859763)) (node (node (lf 6375596059) (lf 1105992) (lf 6375596059) (lf 6375596059)) (lf 855787295844221082) (lf 140202699612367) (lf 3350935))) (node (node (node (lf 1220741) (lf 3391797) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218129416) (lf 128655343566906) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 55530505183301) (lf 130307900334283)) (node (node (lf 1543675923) (lf 3473761) (lf 1543675923) (lf 1543675923)) (lf 3288719403) (lf 14832738501) (lf 7449960495)) (node (node (lf 1269787) (lf 3473791) (lf 1269787) (lf 1269787)) (lf 12416508055) (lf 14899789974) (lf 2072701)) (node (node (lf 2214846489) (lf 17046757502) (lf 2214846489) (lf 2214846489)) (lf 8389107765) (lf 876643) (lf 3326221))) (node (node (node (lf 79791760605864921497911300) (lf 3440961) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123400) (lf 131955623329876) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5302198343) (lf 59930565189709)) (node (node (lf 46730922074131) (lf 3359083) (lf 46730922074131) (lf 46730922074131)) (lf 12819226795) (lf 14966989007) (lf 1144046262788145326)) (node (node (lf 120407194820755) (lf 12483338298) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 122610379350171) (lf 69826438225983)) (node (node (lf 6644129827) (lf 15302008932) (lf 6644129827) (lf 6644129827)) (lf 8523341871) (lf 1603340847750594628) (lf 3326231))) (node (node (node (lf 1679493) (lf 3490121) (lf 1679493) (lf 1679493)) (node (lf 129205167038635) (lf 136355146301546) (lf 129205167038635) (lf 129205167038635)) (lf 58829979639883) (lf 132507057873125)) (node (node (lf 7822122132367603810436) (lf 3441009) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132503030849709) (lf 7583965261) (lf 132507192074449)) (node (node (lf 10805813403) (lf 16912523388) (lf 10805813403) (lf 10805813403)) (lf 11584834534455804051498) (lf 995415378645057692) (lf 141304359002353)) (node (node (lf 29140078370853) (lf 119856968712216) (lf 29140078370853) (lf 29140078370853)) (lf 4228259873) (lf 1062977070777794724) (lf 3391779)))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1335431) (lf 1335431)) (node (lf 11342766243) (lf 14227767348) (lf 11342766243) (lf 11342766243)) (lf 15235326147) (lf 59930565173323)) (node (node (lf 1695919) (lf 3490133) (lf 1695919) (lf 1695919)) (lf 11879686315) (lf 7315497035) (lf 1957999)) (node (node (lf 10330428900450345582600) (lf 3219847) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33538661834773) (lf 119311307415701) (lf 25233924152)) (node (node (lf 10805829783) (lf 14630838362) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 1144036915530023070) (lf 3514795))) (node (node (node (lf 73735) (lf 3522869) (lf 73735) (lf 73735)) (node (lf 128104447402149) (lf 139650460008506) (lf 128104447402149) (lf 128104447402149)) (lf 97926681079912863791333380) (lf 129207851638955)) (node (node (lf 5570224147) (lf 3375461) (lf 5570224147) (lf 5570224147)) (lf 3154468903) (lf 1695823) (lf 8523735087)) (node (node (lf 50031738707987) (lf 1089543) (lf 50031738707987) (lf 50031738707987)) (lf 12819161239) (lf 136903762026649) (lf 208915598770236)) (node (node (lf 270365) (lf 11275477032) (lf 270365) (lf 270365)) (lf 68723570810909) (lf 7181459491) (lf 3260687))) (node (node (node (lf 368657) (lf 3547567) (lf 368657) (lf 368657)) (node (lf 32438613270563) (lf 125358956118106) (lf 32438613270563) (lf 32438613270563)) (lf 44535120453701) (lf 68727060930661)) (node (node (lf 29139004497941) (lf 3506539) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 16040714443) (lf 62129856946225)) (node (node (lf 981871590655615122) (lf 14228168788) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279021593) (lf 122060556427418) (lf 1720444884026638398)) (node (node (lf 12013838499) (lf 16107315312) (lf 12013838499) (lf 12013838499)) (lf 11732696719070832476190) (lf 1603340847750348836) (lf 3473689))) (node (node (node (lf 918828892453732484) (lf 3244363) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167022243) (lf 138554572243056) (lf 129205167022243) (lf 129205167022243)) (lf 12175328519692063703115) (lf 139104127639781)) (node (node (lf 1237015) (lf 3539313) (lf 1237015) (lf 1237015)) (lf 1080961229026328720) (lf 131955422757008) (lf 141303419314385)) (node (node (lf 10805813397) (lf 1187847) (lf 10805813397) (lf 10805813397)) (lf 11584834533905444192282) (lf 1826911) (lf 141304291885296)) (node (node (lf 88253503491431971867082756) (lf 136349643374616) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441185969646010416) (lf 1612349146315407398) (lf 3227941)))) (node (node (node (node (lf 1597603) (lf 3522861) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 16107044916) (lf 1384489) (lf 1384489)) (lf 1017924579749298371) (lf 13355938164705535475786)) (node (node (lf 270353) (lf 3440987) (lf 270353) (lf 270353)) (lf 11879686309) (lf 12249124497688531386436) (lf 62129856929839)) (node (node (lf 119309428007063) (lf 3441021) (lf 119309428007063) (lf 119309428007063)) (lf 11363464596172608782372) (lf 118761551593620) (lf 141303956185305)) (node (node (lf 12819095707) (lf 15704580202) (lf 12819095707) (lf 12819095707)) (lf 8389107771) (lf 193520355377184) (lf 3211529))) (node (node (node (lf 1122439) (lf 3506491) (lf 1122439) (lf 1122439)) (node (lf 128104447402121) (lf 15704342600) (lf 128104447402121) (lf 128104447402121)) (lf 125908377247941) (lf 1062978719843958954)) (node (node (lf 10403094675) (lf 3506533) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 7449747535) (lf 132507192090799)) (node (node (lf 10404369013426501148690) (lf 1187973) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 104465954029718) (lf 52232909905947) (lf 141304224522429)) (node (node (lf 1335331) (lf 12483436602) (lf 1335331) (lf 1335331)) (lf 103916332482716) (lf 15772442819) (lf 3178773))) (node (node (node (lf 630813) (lf 3195205) (lf 630813) (lf 630813)) (node (lf 58827831861283) (lf 138553095848026) (lf 58827831861283) (lf 58827831861283)) (lf 1477224663142154308) (lf 68727060930605)) (node (node (lf 83417800140907063963435012) (lf 3244397) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288719401) (lf 8781650092566125297862) (lf 13577312605488510795824)) (node (node (lf 1286173) (lf 15301910628) (lf 1286173) (lf 1286173)) (lf 136901614182553) (lf 121510733455565) (lf 141304358756543)) (node (node (lf 12013887651) (lf 16912621692) (lf 12013887651) (lf 12013887651)) (lf 140200551866543) (lf 130307497681093) (lf 3195163))) (node (node (node (lf 385055) (lf 3440973) (lf 385055) (lf 385055)) (node (lf 1053944579064422562) (lf 139654889193596) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 120410282221763) (lf 139104127639725)) (node (node (lf 10268893331) (lf 3473779) (lf 10268893331) (lf 10268893331)) (lf 3557187619) (lf 6107586627) (lf 8892402629997261095088)) (node (node (lf 14832607389) (lf 10201653272) (lf 14832607389) (lf 14832607389)) (lf 103916399648939) (lf 8523604047) (lf 3187075)) (node (node (lf 125905692565667) (lf 102265856147496) (lf 125905692565667) (lf 125905692565667)) (lf 1441184869865881632) (lf 136905372803301) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p2305314 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4542bb80f70a5d32460dc8114991f02a4052860506b60942646c34919170bf41cc831e991310c42c589cb190f13e42844c858da21c02641c7a500c531c62bb857b18e132061d78349170131fe62a873498fb2dfc38c4a8d951a242a63dc71513b531e663a89c298ef036c2854c758862173a639c34f0e3131c62aa89ca98df0f1c1c64aaf8efe2aba636c64d0e6131a6634891098d71c144eb4c6996b6142a633cc5713b5319606d832098c716a4630c64d18bf10c462ec5cf18b72a3445d4c598c8e315e3988c559866246a629c4310b9e2d5c2844c5184b2097c2a38545026604dc238846b154d313e5a485d090e7245443943c3882a128c22343c1878601c41e04c4d8e8e1d142b58bb0895b12b425485e698972ba42464c49895e1102623c041008a14ba622c34b0092045a621c53114a92af62ae85550a5e030c2b38154919f159c55e47378e6e24643cd88cf11f2187c29e870c988314cc2954c3f86921c6261ecad90e2930ee1e3833a98731e44455859c986f085c19e4c358a1a2244619c7911863242438a4c2f974e1c52436c8f310d930b648787149857190c2f34c29969e2422613c2a500ed30963988c23967e2462610c5350e59307e3508b6a983b1aec5774c1b875e1cd25decbbd0ea13066174822e982f2c3c45b4c158bfe3002609c7530f2a24ba608c6050eed303e3db88e710892ffe2dc871097732ffc4b48355004e00945dc8bf0897f12f425f4bf9805600945fc47bb8056009c288478f810a1e3c3dd4c0d874a0dc2605c4f10b413026461892910cd301e387863a980b054c2ae4c0197ca25725ffcc0117fd2f0e5e185109807224448e88aa969b00ac0128b4c98030d1c4a44bff81ee00ac01380250372045c3e987d50f221e4c44888ad17fa2c14288895497fb15dc2ce4bfb889614ba5fcc4f108c92fde3c888910a212fd62bb875497e7104c22a4bf18372045a5f7c15307292fb63418076901b1e644064807921a201a5f5cb3f116d2fa635a875097cf2f8c39a4be5805600a45974bb18d0e2ec25f1ca8b10612f86183838e97bf2a2c4494bdd8d422f6e2d385f297b3169c2fc4bd78b4e1a842fa4bd5860e0f741c74bd38ea62f4654f8926979f16745e6c75117972cfc4544bc9976e1f4a5b2c76516ca1d9a5e3c2d301312f1628884f11787224c5e0c5a3177f1e4c4564bbd9582249a5ddcbb710992ee63ec879712221c6225fc4bf0ea12ede48e882e976b2d7c3a84bb3923a22e25d8c68900ed2ebe4888bad91661f625d5cb1f0ea52ea658788a88bfb1aac2fe4ba78f26242a3eec9150fb92e96485890d109d2e8e35087529743213c5cfc79312161c5a5cec08502761ecc3efc9170fbd2e6e32b8b0a97272e4c4164b998f36249c5cbc6a10ea12e5638c8b410ea92e4e3cd8b91924e1d525c7c9270f3623ac36e4b8d8e3216bc5c5c90f15aa17d25c4c39f0e6920263ca8808970f20b449488f8970b1624244855c97071a3403b4b818e361cd45bfc90916fb247448d4b7b8f22246c39a4b798a621cb25bbc5310e552c66015802716312dd6298852a96e7162c2ab4b718af61d525b7c5770a512db62c6852e96d71e6c493875296d3122c2ae4b678f3220da5b2c5950d8602625b1c6810e092d86484871896bf2d0438c4b5d8e36242448e882f06452d6e3cb889696b314345abc8bd11e622525aac32316a7225c5a8c8b310692d3e48e8890969b13c435084650ea62cfc4334b4b8ba62d265638832968f1ad43a94b458d422d0e38e87531683241c59fc929124d2ce62d38b38967b17cc59dcb0f120d2ce601580290ba62cde56c871a966b242c48688ee9667162c2974b31889e17ca597c5a70ba52cb6185830900412cae48287fc90731e6c41c4b298f362c9e483871a964b0bf4591c029004e0c8a437c79710dd2c8633b8744963f24344964b1d8b5e1c3258dc44b0be52c6627c850c962f1c6c56bcad7105d2c5627c895496271f8c40ac8e710292c4617e83a5063d2c3e49488c2961b10c42e94b0b8b4e1742584c17f0ae61294259863e960f13e43864ae9894a2ba2582c5310a512c0e1578260960321cc48a885c95ff17ac2f484b10d0a01da57ec5eb0bd212c42204afb84ee190257cc5a90c8a188257bc5a90c9a187a57ac5a90c9a2a4c30f8af392322bc649488ce95df1dc43b14aed8b52189a572c5bb15c92bae461892910052ba6253874295cf0e042ab4ae58b7a0082571c26707212b861f083df01312b7e2de871095bb1b0456dc76f0ec52b6645c8ad7923a242256ac8f311912b4e18f81e50bd92b461f085950ed52b3e0658322959b05fc1c74acb82a6155a564c5cf158f1e5445e4ac58c621c42561c5910b1e0262560c79b111d2afe2f685e70c06080a552c00d03ea2a9255ec56500ed2aee1de8a9a95730c341878020956f18ec32082a9094e01da55ac7b31567018c3c187a695631a642fa4aaf8efa0032556c5bf091618fa555c5bf0b820082554c0dd154f0034552c0630efa2a8e48a87a4953b2a743d84aa18eda1d9254fc79b120e1c5254ec91511012a6e33f867d00ed2a662448a978b1e155254ac65715270ebc3994a91801a02143c089170f652a3e3d98084951b1cc4545c793123d2a26386871711f224a44834a87882e105431c4a85820614aa541c155001e01da540c02f017e05c40aa808700ed) (q (ReplayFast.packedGroup 6 0x347469447978efe33c208cc34300ca01a42c585730d02273c6ac89db0ede34144e985a90c862d8c6a38d4b0d2e1c5c483890912221e6c3c88797118622e43ec85f30b9e112c210852b0a3e270c07b81190196116408989b29a8f1b9c6a34d5980ca01a42c585730ede2d8c29887270dce356265cc9bb077e07cc65c879b118617cc225852b060e04243888157072a078413d4cb9905a22dc2e98cb91ab7108428f4d598e56351e6a387649aaf30e43884d5383e62c2a6a3c08b12f60cb4194852b0e222e4620d845496c701a40328b630b1615ba5b1cd25138e15dc034806513c615bc2a6854f1a8e275c5c88b629aa314d44d94b91972202a405586710e021a5c6a88d530f36249c3ab83c7079a26fc18387111aab18d41ca4d53916e241c38a89db0c0a17fc4e189b7139e10c42d38cb7996e174a5c8cd510ce20224033873f0dda1dcc31e863913b60784387871504f2241c1c7879b078e2e426a8c671015602a46a586970e0a1dcc4ed8d4f97a21d426a6cbe1137d2d8e4e989e316c632126a5c0ab01521c0c39d86fe96c702ac05489270f3622dc483871513b61dcc6a589cf0bfe2d8a6a5c611015602a404580890b52270c36884311a761c026a4cbd119f5351e4f185771a82270a6a2c6970ea1350e4638793125a1d426a0cd331a7f2e644544d3d8d9e18e269dc6430b9d34e65df87149a6f34444d94d3581b60c8a699c4f10b3534c64968d2f921a231a696c1f3063e2d245864c6998d21c6a695c0a7014a0d0c1a78d299366349e081812a9a4b01a403285749a470e641b84d2180ce24fc0eb82029a1f0c841838d0e91f31e6c47c870c9873006c00e85c2912330e44484d1f814e02941a18355025626ca68ec3551a3706e438c8d198b3a2efe5df890a9a2f0ba41164d1591221e44689c8ab1a2306e42ce4d0f873226fa686c0db1375342e1ee83be9a0f022403387650ec61d143a18d0706f609e4684c1df03c21c42683c08b00d218f431d854d083a1232682c0ab01521aec338870098d7191463589d69a070ba436e4d018862142267fc6970dfd33f634b85f299f71a6c3a84cf98ac2155267bc38102a933d61ad833c98d71934635877313bd03be07789b30a6a276c4e9877f01de26cc29989c70b52270c66bcc3d161903be0778cd699e713c434c86da99e3274c2d48cef987a1742676c71d15b21742675cb570a2133a60dc8c0a99cf1c64669c9070f36249c642c6ab0ea114562d485d081df334c08689d3011601a4032893f0c86193432289df13ae32143b989db06aa06e438c890b0f2622b43a485150ade16740778577003a02fc672c48f0ab9338e1e68b70990b334c32189d30c9a277c32289d719c202ac054808b01123212670c76f0e89337e1e68cdd83720fe266dc76f0e85334e66989db072e032c3bf89bb069e336658b832699af334c4ed877f13a616a42e888b90f22242466ac3550e35334e0868065127e14c407a4cd18b861c42667c93307f21e663cc885499971b443814cc78d5617ca65cc39701960d0c19389ba8eff274c3bf8791118a30cc4ed8ccb0b5207946638cb8999730cc4ed8ccb137533365458ca6999707cc664c35b136d2b0627c8b070a1a2b0447c4cc78152029412382510416181455889d695172a2c45d4cc589e21b6a661c4f10dc930ce619877e99831aac2fa4cbf84420fda65ec42f0b9d32ee0dc81108eff1dfc65cc9b7196f07cc4dd4cb58c861d22659c9c318ea271a658c4fb09fa2a9a657c103024532b62d4864f0866173a655c227022d32a649487d098d702ac05486430c8a31aa653c64d0e6532964bb893b0136033c06c8aa69947123c20e871099431dcc3a14c9f8eda1d0a64ec5a9193719142e74c998366035c0884c97878e0d02644c00d0ff61e0648b8780956b06e41ff4aa3836e2a7e55a808490bf018c55187f88f070a3c14483fe8eff274c2d4877f13ae191434c87828ffb302422f47839172173c3c389db0e2a241c485879b0f26230c47785f50dba070414487828f0f270c2188531138d1e0e10f889112ee24ec04d8715120e242c3cd8793118623bc2fa85f30db61b74201849908ae1e1c3c187810f4e217c0068063086a034c27e850a8f0f0ac44bb87fb04251dfe48d81e513a616a43bf8a9f0e46276c38a89070f36230c49389bb03da32244f186ab043e25dc04d85f50be6270c22787510ea60af40ca80850f6a1e1c3fe8212991f189c310849708e532263b789df0c9a2a4a54fc91b0b5202a4052824704a2082c38f89db0e2a241c3cd88c30bea1aac4f1876f18da277a3bfc1e513a616a405580a9014a022c0448c8f0c861934328864f0e021c144ef86970da218144ed87450e861dfc123820b153d1dfe1cb89db1386224410f88fb105e16a41a1823d0e36241c3cd88c30bea17cc0e0844d1912158429989cb13661dfc38689bb192b0bec17e89bf07ba0d043d2c5230ecd1dfe4bb893b01361c2c280800d0efa1dfc3d287f300c607dc649c0d7064132264e1844b138e3224297811f0a71323e45c81e513a616a42e78c8f13b632546494a9f8bea2a7c4614c95869226ea649c9d30b5207944e18431138e323c4ed871b12221e5c3ec890b0f2622b442789070f36230c64986970d56278c29989b30eca0f1c1ee89bb137e06e41cc83f8992717cc225845708b214cc4d981b90b42) (ReplayFast.packedGroup 6 0x23cc46485f30d2e1a643b589d30666042455587109a9b15ec5b14b299652230a69bcd4d1a6d36265a087509a9b249c4ed8d891b46272c08c873f0ede278c2bd8dcf19722e5269bc92713b636244e581191a6e278c3b18697124e276c56789cf0b4e368c08c8dc50e2934de2bd8de31a9d249e6c48acf1b46046403380651a9a249c4f187670e4e1d8c69b86e71bc934de3b187670d2e019c0328d370c86379668587449a6f1c9c39589d71386182c278835f0db626cc562c8f1037223cc45785a290a3374442849279b12272c2bd8d4d159e368c56289d71bc61d44493892911521cac1ae8d369bc702ac05486970e0219c46f0c6ab13a536362d386a1163f1c343a88b1f11f92b164e5857b158a0e5c395834306ba0d6c4d989b703720ba41ff885590aa215c45a859c958b1b4c4e5857b00ce01a43a286430d1e36341e383cd137e0c1c562838c9b1b1a843aa892f11e623c46c686da9bbf15ec5cb4d4d9b121db44f1877313ae1cfc56789cf1b4604646a64da79a862f726a6cdcf0a4e112c4e5857b0eaa35344964da58cae315a6a6c90d118e2f72567c06500d22b3c2b94c7d98fa2e226a5c3c7079a3532567cda3139604645678dbb13b6369c39f8da513ae352c300876f136e278c2bd83530e3a242c486892d1b9e1d526d2cda51385376619987109b4b36ec4ed8da71b46046403280691bb215bc65c85291b4a376e08189b29bb336ec36987791b4d373e1e3808700ca0f344df8307071e055c06185289b4f2b3c4e581191b4e373c4eb4da7815602a46d34dcf8ec6278c350857b0ea2249c49488a91b1d36ee56789cb023237344eb8dbb13a6373c30189c3136e1a642788ddb0ec6275c4e184f10c0637644db4ddd85d21b8a6edc76d1bb3278c2bd87511baf0ba46eac92f1ba71b8c6e8c8f311e1373e6d181190e4e1cec6e8897b0116373a6e8c97b0116179c2dd84550a4d371e278845e9b77019c49f808b00d219dc2dc8639091a007c20a8abe959f0464044808b1b8e370c56789db1b761b3c03380650eda1d143b383bf06f21c426ddc089011636ea567cdc71b8602240458dbb159d370e044808b1b8530a638a8c290a112b3e03280690ade022c6d1811912f62b3c6e7cbf30a4d2b3e2f681e513761c54484891d105e32e4388851f05f62b3a6e3c6971396371c35d89e31b9a37244ed4dcd8d0202ac05487731b9717fc3824dc98af6353a6e3c9d30d021a5c6d18119015602a4044808b0da216bc3b787050bfe18044ed89b713760d3438d8dc5921e23cc46485f30896149a5a8c89716a20c826e1c5b90d9937061e687529b7f02143d9891705ce1e9c0314dbd8c8a14526ddc6770d9930ce4e98645186614523dac7b5010936a659e87149b47272c03280690ade15cc2998da31b5214c44ed4db991e623242f94db38d0233826d4c9b31b52275c6d9890b121a22b44e18db789e236d60dc85a29b5336a44f181190ede1c5448788f3119214bc3b1844b0d2e360c2f94db399721c726d4c9b31b5224344568db18af634426d1c5331b4536be1f6871c9b47368c4f1857b0a62276c68e89b29b5b2f2c2ce4dab8d56353a6d4c90b0e29369e34087009b4704642998531138626cc4ed8cb91b4a1d9c19987110b4a368a6d2c76f0e3a275c48584f1178306e45e04da3936603dc3b1869703721c74487890b122223cc48688b3119222b43ec85f30b46116c08a4d99977e1c726cbc5a3116322cc4584d0987ba34226c8c6470e612b9600e815319c92ae657289ce8c5b25ec49f86350c5a1c446cc8ab89a13365c08c8d911a12368635d876a9a13356404480671a1209ea6cfc1df0e21364e32285d095e72bcc3104d919b2e0464044808700ce01943b58307071a0e3c6c98157003636443884d9382a6364c3884d9d96fe1ce26cdcc7d183536662458aad071615726cbc73f00ce01941e24d958cae173a6c9c08b011225ec49f8aab0d99364631a827a9b1f166c6c6c4f11385362e1d287349b1301a403285729b0f24243c8c7911236306a6c2c9d30d761c026c1c6bb0b5e274a6c0c643151935fe3c8891b0e6135f61d78d749af72c3c48c4d79924e35de49488ea9aeb308c39a4d738e6235c661187509adf1dd43804a8d951a1c5a5b1c6a11a9d1e6e3c8891b0e6a0ebc4dd41198232278c5b189df0aee022c043806700ca0f144dd83af0e6a24643cd89270eaa0f1c1e689bf060e165c2a7838e9adb16746b5c7351ad32df44554d678eee1c9a6b2c0a7014a040c6b1c35d02552d8e5b1808b010e15842cb4d0791722c2a08cc11913ae0194034858b0ae62d8c2bb8d0713b635866ae89c29abf1a642d785f29abb34e46994afb8b822bea683c76d0a621cac66489d70aee270c27882e91a0e1e564788795115e166a6adc5c50c153566183838c9a8f190c3a24cfd889633f23c9c8ab115a1e443c9882f10d60c8c2328d298196356a683c76d0dca1b8c32186970d32341c4e94cb9814e02941a183551366040c299812a82330194034858b0ae62d8c2bb80ab01521dbc682811919c21c1438086970ec232e2678c103188132e64e985af0112021c033806519e2276c29885ff0c0a1cac4e78cb9136d33c668e89b30a6634744d985af0e2a241c3cd88c30be61e5e2258a8482330194034858b0ae61dbc68286430d02273c6ac89db0f2e15dc05380a50232))) (q (q (ReplayFast.packedGroup 6 0x17fc2f748378ee232546dc86c10d862e1c66d82a90d021a1c37387290e4e0d0c29a88370b161d9c2ab819f02e62a0a375c771192a36e436086c3170e1814394834306be1bac70282a90e821a041df817316e620da5c3c2fb05fa37d241bc7130e5e360c35d8397106e295c4f88a6301b616bc5838b87064138163a1870502fe37de15083be8dd71bac6fb4db9872e32543b887630eca164c2ca8e050e521c9c298853506b60d0c1f18db901320bf44c78983132625fc02481b901b6045c5e483209c0b1dc464a87650ec6164c2ca83970bfe18141f18db901320bf40208045131e266c4c185a716eb0d146968b751325380e70083451bfd38062d38a01140a2b245014dfb8a621472564c43115922c1a6fbc4f509561d0a64ac77100ca019c1b28747077e1dc41b28747072e336c3218dcd139e34144e985a9137637dc37387290e4e0d0c29885350f0e1dfc4e389b31386175406d8c9511822d9c1904df78ee237a61ee8764992b0bf438482fb0d2e1b043618df506ca32846e68c950c86273c10584311bd217d26facdb9158601040218d0c958702645708ac29b73262c6fa4ac38b2a1d9a41bc76f19b61b9c39483430c86169c1cb8837086234b42e788bd11e620cc19080db06b6279241bccdb072e1b0c4a9898f13d62ec406d817306422b0c41b8a3b10ae13e444c850a9b071b043618d831bee336c6f28db91bf537fe0f98def1aa537ee4d380991bf614826fec9a7013137ee046859517e61d9c6fcc1a30a5d37de36186c1132637d604c8df38b2a0f943b34ac39586155a6f8c1730ab51ec648a87b095932b2447f4def96920c7a6f6c415091d37ae2f98de9982e173a6f2c02f02f62ec26dcc6e71b2b14c43934d838ede1dc453d4d4b805e00cc2904d2b8ef61d8a683c91d1a0d349617e831e96af14245ab85d29a1b0f741a04d0983ca2c2a65cc65b0ba132a63b6876299471dc43934c138c861cc25d1c20b0bf12cb617486e49217169c6ca48bb8be6230c49488eb1bb922e64618929115236d2449c307068121ae5ef8508905f2434449462d921a22ea1b2c92710d615844e3836513b618b429a89b311721c444bd8119105e021c4dd80db127e37944e985af165a273c3bf890a965b25ec49f80870232249c435836513b622e4388882f0a5e37944e985af165a0c1c55e841508ce26fc18483330112019c0458dcd157e275c36686430d321dac30f89e311aa0f34609490b8f0e33ac2e948b982320d944ed8927105e18b429a89b310d615844e385a51746242c2dd88b897470464417852f155724fc4bd81091555242e29785a50a6a26cc4e3808b00d230cc68488b9939e1e1c3bf85d3117a23cc44a8d0d0a2118b61b289db10d60464294862d0eda1d9c196872a8c5b249c08c836513b6149c225852901ee21ac2b089c7127e25ec4f18d65021226cc45c87110b4a2aac4e9862d0e561aac1a189bb0be6036c46181b919520442316c11906ca276c4938529021221ac29388b90e2215844e38d651366278c07b873f0ee6275c0dc862d078e34344dd83471746044449687d5921a1f5245ccde912162cb2316c08700ca24fc4bd808b00d21c3c31688b9071a055248dcdb9125d242e20c855c917322e438848c98c6e1572435c36513b6046403280690aea14c45828527021221aa45ccaab08363392435c5311aca019449f897b01162fcc076851e8fb3243443543658fb20d940328069197215d21b2c8c906ca1c4c3ba462d8112019c49f897b11710d9646489e313be0d944eb8927023202ac054808901161c64484890b123a243448d892d0e621cd432183970e021b4434b8753078e2e246a589bf1bd218b41c64b3d82d21672567cb3d0e291f6608c87d90a5e20be493811912f6022c22a841b105d1f664938561138e03dc08189b319aa0d540dc891111661f645674b3d8b4e2cf25e0c5390a4d23261b289d7124e0464043808b00d22f043b78d050ece1d8c34b8d830e2a243c47988c90be6112c29783dd0666328c55e4bc193be249c1b289d70232019404580690aea1c54484890f123a23cc48d88c917821a5c6c186bb13a617cc22587310a4e14bc321864d0a26273c6198d090b761c442f685e70c023482684c93f12f600845968ade986700740618ce4978304644ef87151212247448d8763171234221b2c3651a56270c278853313661c545e0890a957318dc1ca48b983c22aac13d4365924e34ac08c87151212247445c8ab906ca2e44417c4190aba37a438843658232249c69589c71a4a1c54484891d11722ae4468882f0da60224043808b0a5e040c4d98c3313a61b342d786990e220bec1838333137e2af43b589bb08ce278c1a780db0c4e2d141b283209867021c49f897b1bca1c425c8cb2d0e212ae649f897b172214bc0848aab18662ae25c8c97b01162e42596c93f12f62cb26f4c08700ca0c1c6f3c30b02a937962978109060e0c2455e848b0041373e1d783209a6f169c32b8c749a57046469b89bb0a5204244ef893f12f634ac38b8909123a246c6c88d8b13a626fc5558dc5860e1c426d1c6970c75342668489be9a9b0f1c3a94d378232249c2b089c70e2a244445987d90a52040c4d980f703720d54567cd0d0221249e03280690ade04646d189cb159e273c49389db1a6e275c6a689e30a4e112c2948cb9127e25ec2d38717121e) (ReplayFast.packedGroup 6 0x82048c09100410106020802080c72124031400d909200323e7c8490f9d200642488008f4721243d14085914a02123c5c8a50f1521e645288788f8f22943e347ab91ce1eaa3c6c8e70f191e2647387889053239c41447f1920a1fc23c2c9050f091fde48287f68f9724143e547c3920a1f0a3d0c9050f41206e48b881a90ff245c46e4875922e21d2408c91710211fd648b87f48f83245c3e0480f922a203a3fcc9150ff1207e486881e90fb24745ba449f923a127a208c91d08211fa648e87e88fcb24743f2416d923a05b242dc91d113920ee48e883a8f7b24a43de48579252226a14ac85705291ee642b87b88177215c05d484190ae21023edc8570fb51fb645987ec8f6f22cc3db4859916622823f5c8f30fd5074647981d08e1b240c386482192021c3240fc8fd0e19207647f870c8a07222c281481b910e140a40cc88d0a051fc64448502893f21f424f47ef90fe127a208c85908211fb642d8410858720841614295903e0a523f5c81d05291fa640c82948fcf206c14a41d18fe207423f2c7ef03a11ef63f681d082db1f940b647b98fd605b23dbc7e902d91ebe3f3816c81771ef405d40858f7202123d5c7b70109018e3d780628f531ea4031478d8f56018a006c78d00191e2e3c5800c8f131e2400647858f0a0032564c5a9159137ae2d38dea9aaf031c6ab4e5d80523972730c5a7167539362dc8e4c99330d1c64c45fd8b5e17f2175c0a105d5038601380e081c7009c07141f7805207da0fcc02903f103ee01c80fa81f300e407c42138076084a228c03d08a110de0158436886b00ac21a404d804a0132025c025009513ce05184f2809f009402740df804e037a6b2c5351ac92fce0228bf29a0b1dbc6824c498066312222ac04508a91116019844480a700fc02944f7815613da27ac0ab09e903b601780ec81e300bc07840f3805e03ca17ac0a905e90be605482f8837b029c0de4051807e0142581c28316051106019844081eb00bc07a42f781520bda104c031041106ee05381ba843b010c10e44478066111a221c033088511260198448840f00c4103420580620812101c031040537b62518dec878700cc1e14e5f8c061cb272ec5a70b6216cc3bec00d03f21df448a87f29cb706e41a383f89cb305fc2ba8e5780ea0f1272ac4890aa9394e244863e9ca30f1c5e94b1d9af21d4a47dc91d11f62c72381c4dd099e1c0a268c6fd09a21c12727c48909bd235647988d49b3b367438c48d1967e33ea418c90d10611ece48e88d08f4f390435880850f66245c3d387310caa194c0314e4d8cf218e425185e69c9706841c74e498ce619d403b4e4795361d12722c26f07191ec63d880849c870a7413d4e41876e1cd271fc5810ea938f606b83b706411eb603188a50f5938ee38385ce9c73191c3994e378b4223c647888f3115d38d66118d909c6730ac36d4e318d42293a710ce210a4d38be2d38a4a981f303c04247818f020032603cc07071938b61cb80cb064138ae3228a4c9c53076c0ec838c9c4f1a5c3b54e258af6321254ec4f3153a0212711c277071938862bb8750849307941244e1f8aee149a70ec58b0ed5386e0d585a09c33180c3944d778cae384a461cd771185385e243841e9c2b16bc5264e138dba1ccc708cb7d11d9383e1ca838d02e62ada5f6c68517d938366bd85f49c0701cc038868e9c0315843a38db98aae1554154817315d201da5d5c1a3034e2c1259ec91f115a2cf439a48c79756231a64ac2d104f5314e2b5856900ed311e0398075077d2f1e27886990c8e1b6a59dc717167617e25c3c39f145d2bf657e8b65806617aa44bc5a718a51bae37589871c0632543b88b6507c6225a5bac8fb0e192dce2988df495c3115c2cd4ac3886228ea44bcc951c06225a45ec1fd0bd11bae7018771192a1bac2c587670ec6311c361889787ca0262375c771117a225c00b80191272266c2ff86810e521c9c3a18ce10a6205fc62486eb077615bc54184ab0406090438248979c0632543b88b65158622f47018c9515c22dcc37585310a6a33843408a5714c628b452589f109f216bc17e80db112e142a583c043178d2b0e7018c950ee219c435d8ce10eca36e41bd8ae10c7a006462548bd9c061dc464a85a7117a14c43938df516e618141cb8e0b170e2dd456148bd8b4e380c3b88c95117a190c67086eb1c162e1c561898f132e264c21884f90a12225e44b8b071166240245ece030ee2325445e8e011c171b0c1ef87649c032e1c7008ac2917b1dc445e8e098c0a0d6c3944e038b262b72700c5a71c0122f65b985310ee21bac6708643192a381c7018add170e22f2703c6c31c0b0f8c3b24e038b2a164c2d38b87013238064c789971592264a5b9c7710dd633843408671192a1c9c30286e70ec61d942c585930b2a37d41f18099131e265c4c1899f1336264c0f985af09f22dca45ec5a7117937d66268d01805e00cc28f48bd9c02380c0f985d1117a23cc44a83991452289c515883789f23402375cdb90d861b0435d8c950ee220dc375858b0aca1d9c6238099033e068c2ae852f0832123a375c8370e8205fc3758771192a36e436086c3170e1aec1cb8df500ea01b41528e050032267c2d78b75133617fc54187270a263122702c0990b2a1d9c0d18b050add2dd60208045131e2dd44c14df5906e05fc1df4d8383e62dce2188b569507)) (q (ReplayFast.packedGroup 6 0x272c6eb8a59069a28ec38c8909121e244456a8bad176e0bf44e4899512b21aac2d78cc10be621f4107820d089611343da8785016e02d429383230a66088c08989ee83a33b64112897314fa25c44d689e113c6284453f8a61144a375c1a685790afa29cc38b890903a2243a78bc5b51e2b13fc43e41d195aa0bf42d7887d0a0213fc77585f50d5e1ed43c2825f03ce0742775c20f041a2a4276cc2251db225cc53e89e3142229fc5308a251bae0d3417e8a730b5e1c5c484887d0a0213fc7754f1387320c82775ca7d14220d3438b8911116224245db8ba705fa0d344d689710a0a0e646468eeb0642079c55787bf01c23c460db859c9e1f14cc28d4ed9844a3b645118a0f1d1a29ea76ccf0f129626ec5108a191bae3b62787ce6f125a24cc4188d2f174e1e6461f8399079a25ac4ed8a0d1bae0d145378f0d87ee34941108cc09e1713ac2cd4f098bd6179c15382029e0f12b427a4f05941a3b9453a4f0385d20fda77fc10306753bee1d08ec583de0c7a112c5310e4e1cac2ff822514be288c5078a7f14ee15ec350875106ba24cc4fc8799073222ee174890c844b14c439385ff1a0208942bb852708963b144f18a1114f2291c6eb84f114e616bc34c88ba9d8b15ec4e58a5b0d42375c52c85af0be62b544978dc09baf19dc77f8c530e85089629887270bfe089451289fd143e285473786a11b7713c46eb47938a0213fc09a8a90844b0bf4298872b06861c9c2ff8d011b76278c5088a79148e13c47628c530b363bfc45688af14e634bc6e885af0d3217d43718221044a1e4a762c5310e4e146c2f087429b770bf429887270bfe1cac6808e6f125a24ac498883110b622c477d8dbb18a60a0477f859b1d8a296c77ec4f114753b161a182fd10622c8c69785ff0a0a3aec2cd859d1dfa140427f8f01198200ec1cc81b9036e0c8469280e103823b12780ca6d09e228fa77fc68d0b721d14152829b0bda18ec31f843d09ae312a77ec81f0a8a151c58f85b1092612e4099847510e6320a77dc5310e560d0c3938dfb0a36032c2f08321072e1d2a77ccc030a113bde458859a9deb287434b8ef38b7219dc31c87430e8a2ba47774ef18b7219dc3a187450bce12bc777c17f0add3bb63cc89329dd706e4774c8ad0b393b9e2ff85e89dcb0ba41a283f69dc724b44958933106220ec3cc8ee186420dc472d83f902c202c40c28edf827603843e187e09dbb282458fc5af0d562c7a76dc92b0ea13b6650e86ab1b913b5e5e88e6e9dab10f420f4c3190fa30c2769c4cd09e93b462d78a629d9f1aac5314e8d9d1a3b22766c3d507a62a7a765c70f06753b261a687169d8f247456b8c3e9d8b1e243e24ec38a6e3ac2760c137154d3afe3e187a89d7b13c42314ebb8146027c2d04eb99396006400a801711153ade4ac89951392281452e81f3069a1c6475289089d6b23e44838c3e9d67169c47c4eb186ba1caa386c2fd0b4e1c32757c2fd10f93a7674e892a9d5b0d7439449038ca2240a755c30904391c363868ea996ce2472753c00d10c93a7617e8e9c9d4b0bf45a78bb710fa0c8c69285ab0b5a037406a83a1155e320c751c4330a113a8623a878510ed3a7e74987169d3b169c43e4e9b905e227a5c9c3cd1726247274cc7df151d3a5e4c08945136a1d541ea83d30e2a3a564848911169e216c43e88b10a16151c2a285ab0b5a166c05884b915213a4e1a98e91869227f2747c7191d1b241c745cb3f1cdd24761cc891c9d1309a431e4e878a3e104c2954e858b26165400c4e0f84ee383a741c4ef09d22a7a740c08b010e165a73fcbed00ee10fc2f64e7d85a20b540f14e7b84ee392431d4e799c9218e273bc09709aa39d6320829d04f139ce02280410a5539c64fa8bc713d533062d78cc09cdf0f343aa4e679cce39b6539864d14d539ae34c861e9cd306840aa4e6794e62dd45354e6581de273a731c5a70c9a173a5bac5a90b9d266e4cd8a6d0c9a29925b2c03116c926be4fd8a11148e13c40248462935713742cb80930d9d269e37686f30c71268e2df8710933f0294029499b8c8e195c5314997803e077c24686409327263c2b9851a931f147c0be851a9317042419d4979882a10e44bc4987874a195c49c898397c61cca4bfc04100860cfa4bdc07302a925e631c829d0d2925be2f6890583aa241249fc35d13cd24e60f98b10926b0d744f849298886146a48ec2fd068a245e0f9831e922b122c20f429d8c720a74320490d83720d441ff49058532080a481c1f1161523c647886e492030d94650402192ce008247fc95711fd23f64b788fc91e725ac47948e792e6239a46ec96311b922ce4a988b2914b252c45248a19286228244ec95f1139226e4a3889a911b253c446488b92b6222a04cc93f0131222649f8888910f24f4443403f805a00fa01ac93700692126011884880a700b40294051805a0142026c09d0099012e04e804a809f0274027404d806e0132025c0370095013e01b804e813324e404c40198032026200bc0170131005600a80988043268c01048ff9326008247ec9ab004123ce4d3802091cf26bc01048dd933e0082459c98f004122964c38020914325fc010489d9336008244dc983004122364c580209117265c010488992f60082443c9790041023e0478020811b02340104045808a0082021c043004100fe01f8020806b00d40104849926a) (ReplayFast.packedGroup 6 0x20c469283970e8a1d1c3218567153614545264df185fa14ec1e68399068a3b8c3aa493f81623b7a30dc3630c360d9e2b087470e860aa46a58e0106ce19dc34580770fd705cc0bd855b0a421f1e26a8dec8c3715843a3874305520d8c03283be86d32b0c1b843678ac21d1c3a182a91a9638041b3817b00ee2ba42ad80bf1cd10d9e15485611a961484258844300ee10546f840b7816e1f1c5128a1713fa25244c289b9144628641b38a210fd6286c38a8a17143213e42bd8909120e216c59f85470a8a1d543a883690d2e21f4779861b14391fae27c857b0e2a2424483885b167e151c3aa813507a60da474a4367942e28642bd836714363a8449888b10b3a1fac49f87289d4328642bd8c851dea1d423f5c5ff142a0dae6998a1e86cf15ec4dc898512923a847378305060613e4496892b125e24c4417885b116214242a385450b3610ac219843106d604cc1b384b9155e220464184f303e2196c17287ea9d4315ec4c289491cde13e4496892b126220bc40f885b116214242d585ad0b52151c2a2859b086604dc25c8ea09d2f16bc47c4ac3908224ca3e3c2fd016e1f1c4b889ad13c2284453f8a5514c213e45618a7d069a1c64484890f12222d3c5db885b10fa3744458850b0a123cac2d280dd01aa102474b85790afa3adc5358f2119193c8e24c85a29e4310844f089ad12e207940f385ed155e1e1432186770d02320c3da8a7314f2126434f86da9d6f07cc7524e97881215142cd84950972320c4398aaf0b6e11d2561ca5509f2284417e8f1b13f60d2c06d8f288f8f0bf405b8e970f8e0d34561857b0b0215fc5248959132a272452f8eb714ae1c644848907169e2edc59f8f210f6a3c8c43e85090a16102406a8785038e3232795c34d1df70bf477d4f23949226544ac84fb09fa1e140f38c8c9d6f0d3438c8909176e2ecc38982fd03e63adc746c3230e0e141c2e94ac39d1a3a5a3e3c7c714a6297c53d857b1cde15ec27c892d126620bc3cc8c7713f214d45c98a690e4e1cac2ff8343079a0e641fb82e914ed1f1e17e87c71cde15ec2c0857f149226544e48a5d1586295c7908a8f0f6a1f2c79389ef0696036c7918f2998ee22645b38f129e4716042bd84fb09fa3c8a793c5350e4e17fc52d8f258d423702791c99512b21e040f382fd0696036c1918835175a28ec02480fb02253c861e987530d2e1acc7798a589dbb079c0f78cb0958715ec17e8ac31e3627ba561c1f30696036c191883516b62b0c2884d478a5614a42298597012608725aac0db16aa31da3e3c92b10b624b417e83630f8e29444b489a513b2297427c857b103e151c2a285a5026604dc09a84671726299c16e8a6f1de619dc3a287430c7e05fc14d82d10ade09e425781d50bd90b76207892b10b624cc62885b708d611bc30b8781155e320c54783a103de0b7414a47c7925e374449687c70af629246a38a571dba17fc52d8a3b0d423bc62788ddc9dbb27244ca8959106220bc17e87270e5214d41a189ef1476036c191832103ce07bc1d18c770a223c7c2168c829a8f24b4418891c8f8f24c445887c714922e4c52b8edd14b2351c7784edd939226544ac8931116224b441882fd1dba14d44f78a3b0696036c191832103ce07bc1d18f0b19062c7c78fc4fb09fa2aba76ec93111621c9c6a3c5ff14b634cc51d47c79a8e3b743e34f1d9a6628e23e3c9330f3224ac42d883b125a20c417e83cd07320d1472d83711a4a0c841b783f7164604cc09b81e703de0ba416f8263102e204c3e380e109f2151440f840f0f0a26644ce89a10bfe3bc2786cd3313e93b764998799125a34bc41883cd07320d147864d47925a20bc6a3834306961cac29a89ed106e27aa6a3c1f3125a20c469283970b4e24b43168d470ba13a5e17e8a0f1406281427c857b1e3a28345e887510d2e3a5c5038ef31db93a5e2bd84f91d2d3c76502857b079a0e643aa89330f32396c4f28f1b8a6a3ac26fac3cd12b71aac3a940b792b602dc4fe8a23143215ec1e6875512661e6478d85310e5637d449fc1b9127d37d6298872b068626ec1fe83f905d20e5c6fa8a1e9e372b845104b958a021e12570c3cd06a62e5249aca1509e2287a05bc95b016e2b8449a834d1d8e295c747c57b1d1d3c662e98a8f093a2aca76cc66900c6238a49aced914ae299c2bd85311cde1cac4998799079a0e6472d89349db32e4c2bd8a5d0a621cac1e6891d07322edc4268e5b06ba27ba570c95b140a15ec1e683990eaa24b44998ba70f32396c4f2853315c23a7c5064ae19d6227924e5c263102a1f124adc0b714d628445308a2512b615dc48e8345106a2d9c5d689130e2e29f42988b0501ee1cac5088a4706860d744fd80491921256e51282fd14fe28444f189ad12e229ac1b1895b14fa272c48e8399106620b441a8ac715aa22c45708a469d5324345b9c35d13f52b86298872b06861c9c0f985a71bfe182c47c85d30c8612743698b730a0213fc3a1817f077e0a0457086690bf2236c1068aae9397272c5234d298d32340a4e5c5310e560d0c4f089ad12e2272c75488c0939707cc17e85a91396231445585d10ba6108428f80cb064620b442b88f915c217cc2fc86af0c2608342a486ad0f25272e5d98bb70ba634a4191495b94d63b1c50842258a6607460818528816f3b642bb822503a215ec2c0857f140a286452f8a5d12b6)))) (q (q (q (ReplayFast.packedGroup 6 0x14220b0c469093e3d642bb853b1e8a0bf41e683990ea605843218dff06c63d547a3416185fa0f341cc853b08d2127c7a287530d2e3d642bf85810aee3c14692882d16ce2edc41c8913109a0dc41b783f907ee04bc0b082bb013e0b6c17482e30e3229d44b489a50e021ec4641855d09223d8a782c53b08d2127c7ac85810afe0f347a2875303de07942bb83630e8a1d0c62385671bee0bf41e6839917763cf45b389130e323c144fb4f3d85fa0f341cc8bbb0a763cdc19080d51e0a27dc4d8897d0e32242441d8371173a0dba782c69707320f3417e8f61105a2d9c5db8839122621341b88719025e3cf47824f63899613d27b0c1e707320f3417e853b1e6e0c8406a8f5f107a0dc41b7813b05761f8c40a86ab04c53d7e0f9882f0fb22e9c38c89a513b2299c081852f0896290c283881f1ebb14247adc5a5084217b2283c0291dba141c275845e9eb314ec7a28e6e9e9312fc2cd4f45925a20c477d8f3705fa2c8c4998799125620ec5d383cd073220a41fb837106de349419082df0386035438a813b134a1fae3f087e30f0a205479c8262893f0bf429d89b5130228341e68399093e1c643a98755121216042bf8bb710763cdc190837106de03545ce446988d20d143f54c8b9aca26ca3f5c4691e921fac1b18f55191615dc3a78f451e8e190c7abc2fd073237fa7a2c3631eaa1a5c17e87450e860e5c62385671a4a0efc4168bb7054220e44268371025e3cf434b8e5b07ee0ba47a24f3d8e0213d4265855c991711a43f58c8b125a39ba3f5c7eb03e60d8c73785771eaa16047a38f3c9eab01940338365077e1d1a7a3cf511e8e1a344678db89e8f3d446dc856717623d1a79ec3630e8a1d0c6238567077e1d1415087430ace0d941cb874f0aee07cc34b83631eae2edc4268e5b07ee3cf41748f551e893d5e3a282a10e86159c1b2839703de079c0f9869705fa14ec1b18f370642035406d8f3d1eaa3d14174869b0d520fdc426883b06e20dbc589c13b1626098a7a2c06d1e8a27d27aac5ff0df93cf60368f4513e11fae3f583d51e793d464af86770d02258c34d89669e8f2a6c532869b14c51fae29d8f470afe1faa7a4cf491ea237027a9c4310a213d464968c8b9062322a7a4cf491b813d3e29a89429e9b082c6604f4988d23d242bf85810fd70f3449688311e6e07cc29d8f4d12661e641cc83f907ee027c17487eb13321a044d04f4d925a20c479b892b107607bc0f382fd0a761d141cb832106e20dbc06a813b0fc620544998799125a34bc1fb82df04423d2e66082629e931d4449987991e920f544144f498a7611a43a88f47925a24ac41d89330f3220c479b82fd16460f341cc8b931cb60fdc692832106e20dbc17482df05c6079c06a813b0fc21f8c40a82631e721e144be899913423cee1ae85ff0e513ce627d85b5103d11a679d89b7128e3ce42bb8db9119e159c2b282fd06c611a434b874f07323d144f28bbb81b6396c5dd83209e8b14d42948527020203fc0aa855d09a610642478e731e872a6c7a0c5c104da18ea234c9b7128e3ce42bb8db9119e0a042c08981128a26d429d83cd08d21d4a79cc3cd07321d5449987991cb6279424f83431e71127e4998799125620ec496883107320f344c08945136a14ec6928829093e11a279fc3cd08d21d5279ec9330f3220a61cc81b107f1127e1d082fd050a0f341b74469925a20c479b89330f3224ac41d82fd079a0e643f583f706e20dbc6928321010602c40e1813b0fc21f8c3fb878510521e340fc842b05d611a432c84ef093d3cee1a1834713ca3ce629a872a9e6f0bf41d18e9981ba0c823f5c9330f3224ac41d892d10620bf41e6839906e20dbc19083f7016204ec1578e988c3702dc30d87eb1be229fa79ac019002a010a799c32102c60dc2798c621092e189a6f8ca7b141e14ec6f84f2f8fbe20441318375016204ea796c5b90cf617b2794c4eb1c0301242324df1869a27744d483cd1d2a1d4c3aa84c90b023b8a3f5c3631be225cc4f18a1114aa29f42b0834d0e8e1d0c6dc839705523bd453586770fd60efa6f8ce011be22942790c65909de1b6a78cc1f30b4e354c35b8f189be3280c1a68991138a37c42c0857f1dc71c5c76fc90912262edc41d87991da70bf41e683991da5380676f83451dbe15843a3874305520e5c6a583631dc639bc2bb8e010aae1554034808b13b62a0477a8521139e19dc6f64ef583e62c5c6924ef383e6175a771c53b1d293b7e5068edf173f24b47498b9e9dbf15846a589b71b7215dc737461b816e14ec30d8a53141e29fc1a285311b2a3a5476f8a690bfe3b867928a769dbf1cac1e6891d07322edc4268e5b1d6f0d744fc4ea18d4229da74ac9330f3224ac41d892d10620bf41e683991dc1186e1b1861b13c60d9c52a461b85fa14ec30d89c712ae280c4e289911be215dc2c0857f1b7215944678eb71d2a292c34683cd07323b7c7508753109e2134418883b06420dc41b780b102c62e7615d8b9c9dbf0e6417e892d125624cc418883b0f323b4e190837107ee396c1fc80b102c20b7c07087c30f693ade1a1834b0e5614d44f64e95938e255c6f885771b72233c2b385651d2a213c477892d1d42190c54d8bb1149a293c34d8d029d431d141cb82a1079a0fdc72d875305d227b434b8a4f0a6a1c0476985269b731d1c6dc87429d2b07cc4ab89c70c5a) (ReplayFast.packedGroup 6 0xcfc19d83090616351c4bf4f27800a02dc7938f29940a0f344ba4f27800a02dc1e689751f561c5c52e8fcd12ea27244ca861d1272295c79389ef1f6e3f02793c9751b16246459f8f2692eb15ec7e0431b88ea21ec03189750019001618d8005142229547948f8f869a0d2c7c78a7c9e530c6c00280b71e523f2a7e6cb67124a362a7e5cfad14fa0e946c589250f32396c52a8f8f9d8627ea794c31b000a2954508853b05fa02dc1d28fad14fa362c48f891910621f6441c8321127229ac76189fb1e523ee417e8831064227ec0668a111a4a079c77d87d913c226b44b88f8f0f5a3e4c1ba88170572098c2da881f081a36542ff89af935e29e2794c0cb14aa310c28f84211e52291a7c7c18d1f1d3f263ef813a9f8b20c441e4fbf962e0c82002c31b0a7602dc1e6800514063efc7e28fc09f8f005c44d4fc586863f145bb8a0c9f8b0d3c7e1cf9b13c93efe7df8fc19f661d527dfc61d130226d417e83a50b0215fc6c5891f123220c441c8b3f06420dc41b7875301622e72002c34500093ef605880e09f77005c4794f339f3627da002c0050c3b0bf41d28f32800b14ec17e83a51b16247c48c87d5106220e459f8d251df60c841b8836f0ea61d540f380b10576160409d87e10fc61f0c3e5881501c203ec131861d103e1fc40028fb7013e027408a4f339c82247c48c883110723cca7dcce4117c638f27dbc57f0b020bf41d28d8b123e24644188839167e0c841b8836f0ea63ed60668b9c9f673ea44954ebf9d7e03827d8ce950ea93ebe1a68fad8e2e3eae4848fa996fa362a7d3c923116216727cec5331f393e9654587329f4716e42f64fa18d5629ba7cfc4e70b413e76081833b18820cfc184830b0a36104c0214f9b8aee08925dcc027004a2ee40894f999eda27b27cbc10302513e5623289c09f27349477d8f9183ce2a9a7c7c2fd1df60c843c680b11f1b1f8c09d4f8b962e3caa18dc0b7063628447c4c3451b16247c5d3883105fa0e9438c832114fa036c78d89fa863702dc1e6831a839f0bf448f89191062207c41c837106de073c30e826300ba07bc09d80d5064924d617e891f123220c441c8f8706e10c6e17e83a51b16246441c8b3f06e20dbc3a9875505760c6c6c58919167e1d542bf85810ea60e9417e883906de0aec1b889231162247c418882f0a761eec7c18935136a26043d58a8f0fc604ec06e83250a16070c7bc4935868a24d27a3c0dd064924d64178f830eaa16042bb8753057620c417e8d251e6e3bec19081e701b63db47a3431b8afe16046c5891f174e20c4417853b05fa0e9449a89b5130228343d88a8f0e321fcc3ef8f8302760c6c02e80dd0b8a0c940e181f8926b14ec49a4f8785fa3cdc19080d5027524d66c5891f106220bc17e83a50f7624d41a689a513b22a3c3ef8f8302760374192850b03ce3de27c1c4fd01aa142a49acd8b123e20bc3dd89231162246459f8ba710620bf41d287191a4a3cdc77d8321134a27640f380d512693d2656a881c9a5b169c6964f47936225f449acf7302c315fc7a440b786c602dc0b08a251376288c49a8367142d24d651189fd1e8e28841e68f83126a1d5449888b11e3634444f34f85860a2aba49ac9bb129615dc6dc8567119e3c6c4f381b91f0a212c49a8b6a9f0b26ec4a583fd07f20ba41cb8a1f17621d1249ac6971f0a1d141cb82a107f2214c45885a309c21c0449a4f858cfe1a2450e869b143d3e0e1a88f1b13cd3e063508a1e9eff1d1c3a2868d119d3d1e51189b9130a25244fe8363079a3d1c38a8909120e2d3c59f87530eaa13242c08e931ec607a40f886b701a53df60dc89e681a71ec45478f7918d21424219842b1906034c3c04f639ec628527b5c43108c13d1e4dd894b13fa3a4c38c890712262cfc3cc87530eaa1a5c2bb8f470e8a1d0c1cb8c47119e0fdc14d82a105d2287c38084f509961aac31e8a1c8c3716b42d5878082c30bf405b861b02c2283c53f8f6b13f20d2c1e68bba9ef731dc7bcc4fb09fa1e027bbc83516b620cc5638f589eeb16e42f44f738f621ed43c2849f19053dc60ec82789ed7283c1a28a0f0a763dac78d8a7a9edf15dc7b6c53503a12dbe07b8b6e9ed727744d4871912122edc1e68409881232320b0c61b02c202da234c0dd01aa320c3d48aaf0f420834026822a82c30584508834508d12eee1cc8bba88d328442348a7d05fa0e6478d89fb01b606e41908835175a3114523446993c226b44b882fd0a760d3438c890912262d3c5db883b0f323cdc77d8399191a0c840f380d51eca11a44148f6982760dc27b2c7e10fc61e1424f878c88d30d3438c8909176e0bf44f089ad12e23a945358399064232340f38efb1e6e2444458890f10da0f241e58f3d08d2291c273859a9eb70c2418588e688d307944f189e1135a25cc2bb84bd098e36e44678a470d1a141c22f8f5b10f9058623481611eca3a4c5064f6797a21d5218dca07140210c438a890917662d3c28485110e0e0c6c5864f65868a05827b1cbb31ec3169c5864f59886214243838b0c9e7b1c644848b4f1e79102638c8907167e1d542bf85810ea624245db8f3710762d3c0f3802905fa3c147ac84fb0a12102443e4f598f121e143f187b502760aec1bb4f558f62320c21985109e7b1ec43da8c83093e3c143c24ea5976e2ecc17e81f31d1a3a92782c4fd01aa31a224fc4fb084e)) (q (ReplayFast.packedGroup 6 0x2c142ab851d033a030c6f880eb02a92a063f58003141e0f344a3875512661e6480289e50a6e2a041ae82251a8e040c2958bab1ffd2a064998799200a279429b82fd07320f34495883b06e204bc2b0855b0aae147428d841509aa039c6f68ff711351fae001800515021fac5298777079a0d145dd89f91ede0d141e68bbb13f22e4c53485ff1e870d746104f2f84162f5a3f5c2fd0ee61fac7a183cd07320d1417483f7109e2134425883110762cfc1908d251df60dc43aa8753168e058c0f3818f0af61aa434d899513923cbc5474f4385fa293c52d89a112ca27547f1857b09f20f341cc892b172621f441d885b14ca16941b78c510a8a094c53684670cee18fa3f5c53b1e863f4c496892b126620ec3cc900f0fd5404608185350255358e08185351ac51fae41882fd149e26844b283cd07320d1441483f7064234941b8836f1df60b7c05881e70fd63e1a7e9c53b05fa3f4c5cb8581079a0e641a282e90ea60fdc354869b109e2134418883b1df60c84692837106de02c40b181e716253f4e4fa83cd1fa53d0e1a58f4320123c92800c4f10dc53ff631c8f5f8e7615527a1cf5f149d2a0617e850515023d0c4d4896d14be15ec1e68399068a1d54496892b126620c441d87991a4a0c8477d836f06e240141fb81e7026604dc16f8ffc9fcb0d2c7ef8efb15653d0e2828003000a1dcc7a18fe5125a24ac49988310f324004807c3cd1dcb0e64772500190760bf452d89a112ca0f341cc834507f20fdc1908d2506e20dbc77d81b705be02c40f38ffd81c21efc4078aaf1e2e098a7f2cf43079a1d542bb857b1fc93f8e6718a5a9e870014001900906961dcc1e682fd0eaa1d4c5a3857b0b0226544e48a5b073240147f186a9109e1eac41887e31fbe0c84066813a9503141429d83cd15023fec3aa85771e863ed611289f89e871d542c08b470ea627744d4853b05fa0d2c1cc90051fc6213c426883110763f7c1908fb506dd2a061e6853b0a0a2a047fd87529503000c29d850506c61a5c7fd85611a961d542bb85310aaa155c28e851b094610546f880eb01ce2a040aa8067012a02347a18dec9fd337ec6f885569e8b3fa42aa4003800a000c3978774810719bc2f3400380062f445068345010510262f682dd920a18fa041c083000a000c5e88a5113b226944b48a7b141a24ac42d892d10620bf479b8f450812297427c887d0a8a151c2d28467026e04d416e8b9314de299c33b863f0c7224142f486ed0ef13d16001808317a22834528853b1e893b4e2d285f493970c2c388408380063ff48008a0d14ba40241a289d9134a14144998799125620ec4968d2f10620bf477d83cd073220a4769837106de0fdc6928321010604cc09b81e70442038466089caa01b112c678500b94de16a453350099266401e3cc9005879a400e1cc8e5aa0032f440014fff89b2165a7fec00317a2141429d8a0d1ff70d1474a4ff989da192436d4ff786123fd62e087109fe70c2456f4ff18266151a001c0031cdd3fbe3558a709fdb01242304feb9be2156a7f4c1a10ab53f9e10d83389be305c405f80ec8007000c2bb857b1be229ec52e85610aae04bc1e68f331fc70bf41cc8e5b06e23b7e41d884c9be3000c76f857b14be14146f84edf9fc60d3c38c8909107615ec2bb800305fa3b7c50285610aae04bc1e68d229dbf3f8c1a78719121215fc2c0857b000614141e68fe7132a272476f4fe7907615dc17e85610aae04bc6914ebd807a00dc75e898c9fc7000c2bb8fc31fc608944d84fe5844a27ba7f1c5771fc608944be4fe3869a3b242bf85810a0a3b7a5cec2fd06420dc41b780d5031e2e72001c0031cde10262bd8995139228145248a5d079a10227eec6770e9110261a68ec912122edc2044003800639bc17e8fdd141a280c1a78c7301b624245db8f129fc319dc2f64fdd8afe16041a58fdd138a26445288edf18e53f7e17e83a319253f761a58f5f879a2eee17e8bba9dc7028c04f809d0b46045c3ea88ac8007000c5068a031cde26044a289b505fa16042bf83cd0ea63a4c1cc8f050e3224245a78bb71076323479b836f03860a1415d8f72800739bc2c0857f000627144c88a51069a3b8a001c005079a000c051809f13b2168c5df8ec88007000c4188f5f068a3cda7afc003174e3b244fb8a7b106215dc17e8399068a24743bc8d250642299c0f286811ebd000e2bb82fd107a000c1d18fd906e227dc09781031fb715747a5c52f102b106426984548007213c41e857f0b0214ec17e8399068a0fdc1b7837105be0b8c00189a5151e1f7c09d8f8716a63e0a001c53b1e0a3b2409d890f0fc62b5440a87ab000600ec7a54fd9869a1c6456b8f369f170d347c54fcb87aa0f4c54740b7879a3f02002c005016e3f2c5124fd786de0dcc182813a9fa33f546714fcb93fa3f2c1a88fd113ce28841e68fd31fab3c9c4954fd39ede1d527e8cfcb06a627f27e7c4a109e93f2e63e8a21079a2e2448c8925167e1e643aa85771eda279c7e0c39f19b93e3e21684649f1326ec00a8019002e22920f8c1f10cc62c2a794c9091e4f2df45c441e99eb210c433081e9135f32c42844005816e00145088f8914aa3e3c5088f8914aa362c49188b1123e2e9c3ec8831127229ac38c8a7d135e3b0c68889fa935f15dc78d85311b2a149c2ff844b135d001600280b71e520d147934d478206) (ReplayFast.packedGroup 6 0x1c54489879912222eb44838b3f144a0f345708b470ea615dc2bd8581143215842aa8ec913ce14cc7b2c51b1ebb105476ec4a308853b2628289b9130a01240dc8cdf0d6e045c08a839d151e02bc3e080e29d53014c50a40ff80a628847498053144227f450a80ff13ce28947cd8ae081ff1c644898799121e21b4512810d01fe287c2788d5d1c0215dc2bd8421143215842ab8d479be2148207fcae119be15ec1cb8a190ac203fa5b9cf810ea103fe340874880a700140018a1101fe0d1402949399ad2167a49acf5b0e21014e508805314d612e67e6893880a73f34029440f83723112029ca111f5e29f40298a5505fa0e94508901513f63dbc4b88a111622079c6c5891f105e3cdc4f08efb135a0e9417e832101aa3d9449287991a8e386c0d8840f07ee0f247b984e7148d103e48c8857123e20bc16f83ef1ee624d425c84f90a89014e2078a111f5e29f4282872f0eee17fc6218b11074a0bf419080cb148e28444f089ad12e2147c6c58421123e24943ec879900a60b7c113846108ca131c2cc84eb07f20f2c5478fe516e61cb2207ca111f5e29f41d282fd0642291c77d840f0a6e27ec0dc8e1b9f4e362a207c0cb074a28444f089ad12e2362c6a38923124a13ac27388b10f323c442ce8053156606c416f8a8e81ff000c0028a7f01fe28443b98a7905d20d141cc8e1b14220d141cc82fd0642032c20785770ee629e47548a55202a3db44fd4ea98aee284417485310a4e014c28f844b109e10843ec8dc7148d103e508877314f20ba41a28399081e29ac0f9891d10662edc404884d045e24341ff8ea9008e27ec0d590109d2f1e843d4440f94221dcc53c82e9068a0e642078e1b976e213448683ff1d5227ec0d5899f2021103e5088345073234940f282fd0642032c2078a55202a27ec3b98a7905d23a5c53986770b7217a438f872100a6267c5238853025a13c44588e1a9d2f28441a28f3707320bf41908d25202a27ec7648e97115234cc5234ec9819628441748345073227844d689711dba13bc29a859b0f92014e50889e3121a0ffc75489fb0356014c0964d2783720382207ca110ee629e417483450732103c5db884d121a0ffc75489fb035614dc4cf8d26881f1414508877314f20ba41a2839913c226b44b882fd0642032c6fd856114c2103c0db8f1107fe1f263cc88b4881f0d1477d82e907321f2420788a91096166c2ce83f71d4b13a427781b111e30f2454f440f85fa215c2a288f90a8e103c09b8f9309de125c478859a8f930d141cc8d2503ce0bf419082e90a0213fc7c9878909de1f142cd80e1116a1e6448640ff800628444f089ad12e229f41a687c914aa3b2448480ff1d4a29aa4bac59b0a0f06242d140ff800629fc5088a7d0f923b24487886d121220ec5db8b4f14aa3f64483834d05fa00147c3857712ea1a041cc8c8d202a0c840f289fb1f663d7434081e50e7e0e6452a89e313c226b44b982fd09f229844678fc30b7616f447380ff0a5e112c2834fc38bda17a437c82ab1892094c20a83751f6f04bc2ae4fb394aa079434082fd1eba03540f383990aee27844d6897105fa13e427d8a610f0a155c097837107920f2c3da84c70a0f141c5234f8b89de127436d4f878006284453e8ec9122222c4484883b176e2d3c48380050ef229544b882fd069a0e6419080d51fb227847c589ad191a079c7b281e50d0216742cd81b11f0e3d767ae88f89f0f32340f383991fb23e2c1a682fd09f23b747c384e306e20f2479e4fb1950e110274ac5b50f091f260018a1114fa0d3438b89091222244c5db8bad0f323a542bb87c9044a27ea3e4c39905fa284453e834d064232340f389ad12e204340dc8e5b121a03341b083c70796089c08a80f701f60cec3e48f5b08021e0274ac003142229f41a6871712122edc68e89fb0a66284453e834d07320bf419080cb0e2e2444458899f0b3a06ac081812492eb1de400247eb8a6614720e7c5610a39000e00187eb039e25d45018d8b12322cfc1e68fd30ea925d60e787eb079a3ecc3aa8fc3127f0d1c7e08fa9109918762788a00839f1fac1d2800305fa18741e68975127e3a546c5891910722cfc1b88755168e1d4c0c785771ffe3fec0e74e95927e25d41a28e950eaa15dc7cc493f874a0bf47db834b12ea24fc7d84fff9eda25f20e7c2fd123220e41b782bb06e2247c4188fff010a1eac54788170fc6073c27e8f790276079c7a34fb9888217b27dbcfcd202924fe1a5893f05fa3ee44ba89911f6d40561a58c649ff73db44d84ee39eda27d249fc9c501b63b8a30ec7eb074a0bf42828ffb0af616041e69015068a18746c5891f123220c441c8321127e0dc280acd8b069624943cc8fc092371ad4227891b17d13fee28283cd12ea3fec3aa501385ca197c36e4fff804e00a41924fe38cba1b6a741c0a10dc5351e6c58d690b352a060518e828fd7000c3f58a0f079a2a045018d471fa715dc5dd8f6d13c92eee1a38bba9a8f0e641e68981128a26d417e8755125a24ac41d885b06de094c6a38a0509f2207c2a28c510b4a119c504863f0cee169c5034d47879a1d544998799200a27944c08945136a14ec6a3853506863db4081858d133e04a40958f3f82ee06ea6a3c2fd07320f343aa892b10760dbc4998799125a20c46928829050a3cfa540c0030fd6283c1b18a810aee15ec50285610a62))) (q (q (ReplayFast.packedGroup 6 0x245c4a185351f2e1c8448b8f4312852d961ae872c96a316ac2d68aae922f003c0088013122e23f422b907512ae06e406d83470eda25cc3b980210e1e00cc037803112a613c45b2895f1f7217ac3218f510e3e1b6c5a888f496cb0bec83a8957001e0044009891711fa115c3b9834701b6254c5b287230e3e0b1c44d8b6f83e63ddc19142c780da00b4018824d04a20b1c17b4b65a0ea255c00780110026245c47e845701b606e43b98021068e254c278876d12e62d44429900521312d465d688b102222dbc2d0445788ae1c9c009800f002214d4450872920ea255c3878b6512be0d0c06d8953086233ac5a8835b128d2d464a982fb0dbf07cc696445788ae41d44ab80db1e36250a22bc0130022003c5a8895f0c06226c2ff802105d20d1448b88fd0e1e00c403790751f7219dc4b186990b5e190c4a9895705f63f4c183894f07320c8441985111ba22b5436f84570be53f4e0098011001e2d444af8603113617fc01082e9122e23f4387803100de41d47dc867712c61a6432188951ba21b72696c431161a0c8c3838fd296a341d44ab800f0022004c17d8d2d16a2259c84b8f4f87324262696c343068e3d3c3954b5192a641d44ab8431001e0044009891711fa0bec69685a71ab6228406d8ceb0b9e190c3a2839716a214426adc53506be1caa696c6d31ab5245e0098011001e22cc84f909b122e41d44ab82fb00d600bc016908112be34b4390909d01b6424a696d09f0e560ebc83a89572102257c84d891705f634b4840891706b6182a850c3af05d21a847095081a0ea420400990750e1e00c40378fb90c8640fa84fd09b122e41d44ab82fb0e1e004c008806f001e00c429a89531142036c84e895f1f72190c81f9075210142760098011001e10c4288889511322b1c5b3832303e6251c3028d370041426e84e909b12a542761a1834712863e5e017802d1f2d426e1a1891720ea255c0098011001e1c7c29a88a10696251c1838e190c0a253c4af8021074a34dc5458734922f004c008800f122e0d0c39685351b9f0d1c4504917922e20c448f907e922f1c3c5b2895f20ea255c17d80130022003c6e780db128614d4396835f11360ebc48b4dcf85f6373a84cc3071119260e4c18320a12f17fc696895ea12b0ca43b350939286065e0968129032e06ea848c6710c71423e1f18098a11b195c2788731124635a64588db48e730ebc2d18d690e71422e0cf855ca11315dc3b350878cae0082842c3e9004142063878033006217ac84085ff12cd34b60098011001e181444d8d2d12a5420e219842b154d4206387803300260044037800f00623ee42f586430c06254c66182e9113541fe0098011001e41f660d88a4a0f7190c32b85ed12bd41e647c8918a0ef13542ad50758a623402839c4550a5d41c60cc8766a0df066c0dd506d8376048a835c66307621ce228ac1f50a2941a633d867900ed30266048462984f1d143a185e902fe309a833c3bb077a314c03b84b10e85419627c8c76a0c7052c2ad5061923e1cca82fc2eb07fd41760ba8392a0b70e3c14d8394a0b31b6c82bcb350e2d415615b81c904c1414e1d7834503e64132828cd03209f2ecc476504d8c5a20c4825c5d120931c2418f504787ba0e32822c49508692a960f68aa4a0830ed481ec6630e6540e62d682ff10f90fa632b85a70d4241043a990390be623146978b7d11de1ccc1f486dca073195c81f9038a07700f481e50398d4241043a884c7207600f43a99039032a169c32b8e830f1e219462e84c72087100c22850418cae309281dd03b0cae40fe6bf88eca07b2acc81a503b8d42169c32b86db08ae317281cc6a10cae0af41598bd711861b7281bc3a516a70c845a9850aa06b131c819c195151d40c60668301064140be1d78347106218b4193831f01ae033438482ff0ba2174c3308663084a2a9a558c5af156139d63878e74a05b005c00c8040a05716cc47c50298b062fa277ac34d1de9409e295902589b22fca811c4db17e53e56051809d1f2940862c18750a03f23ec5b0501d89f2151a80dc0bd01d940660658fbea02f40541b74ad781b631cc56b8320a02b070c1428262a0233ecc4904fff838e07e2420c84112493fee09b813301c120865ad88209fcf0b841fb4c65868e319260fc345079a014c60f884a9fb30aa41df4fd58826110a6dec1f31b793f4e5a9850c9f8732745f58cfa9f67374436d4e8381463a0a5c1c68b17053ebe2dc8677006200cc2f64fa78d361d4a7c9c4f911f53d1e17e83a31e8d014e1cc8f02800b014c51289fd01fe00147c38577171224943cc80b71eda279a7c3c3cd1faa1d5205bc351016d3dbe32e87309ec70ea439a4ea986123f9a6eac8ad167a3c2c6414ae18cbe1cca002c0ff0e5e1dd4002439b884a1e0207fc053144a27f40028a2301fe1dcc50f83cd05d22854278839b1baa1d4a1cdc773143e1a84512422386a206e41fe40ff80a6288c51289b9130a25244fe8005144203fc50b8ea90e2a242448789071222244c4368b3f11621e643bc8e93079a2b845a387530aee15ec2c0869714320e6c4f381030a5e112c3558a1d0ce23dbc50d84311cc23d8c11184609edf16e4388863906120c2c24588a487370f340dc8cdf07fa0e741cd82df151e2acc27585a29d9316cc10685f497331c645cc890681ff014c5108e9300a628844fe80ff1d52) (ReplayFast.packedGroup 6 0x223459f893d126e01ac01185f321de43b400581cb03921884798862711f2190c64184c120da21cc3d8802108e6060c29d853d02ae2e5c5ea8972a1db087c87687fb042543be22b806d00220ab415e827b0ea6411c4b950ed927a008c4088ab320aa3cc2249c71912261e644878ad512122edc009800f0022087c2e289370066008c01884930c8617b483685a50b7200844b189530c961a642f985f5089a22948758fdf04261fec3fa878103f20c0418f4fdf857a3f7a875c1cb03820c7a42fc85f04253f7e15883f689271c644878ad51ba224243d98bb70026003c008821f127a00b4011803121d600846ce88fd1f5e258c34c85af20b21b7430f86210bea0b6c17082e70392082c10982471656124c1ac88130f5222844528fdf20a93f862dc8fe0a1d7004c008800f20da1a046ce88fca1d3169c2e7507b80260044007907aa1cf1b641ff507b8c8e195c83d88dd0b72257a872c4f90a153b161d58ec4a1c70f7c1c650e187560c7c86fc28907ed02ee06a80baa1bb01741d683ff21560baa86dc6bb0ef54366299851ea1af306c47e50d584ea0e52869ce97009543462998d00a19f1fdc0fc50cd898e17ca865c7911099432613a8640a18f09d41ef8394a18b1adc3ac50c3875e0fda860c27b07253e460f78f909d330eb474c50bf8aee1d8a85ec3af01b642e285dc2d1072942e61908831215f247c60d4b6f81b62dba853cf79151d429635887b098df094c637509f90ba1e7402680db0869424e0588138a11f0b3413d4ae1876a2b82836c033006218042f75037806600bc7bbc5610a413d462bd87550a8e0f1c097838e90871e344214f4f8cc21cc2752c40508e532d627c80db206d2e2e5c5871688af004c008800f1e9e008438780330062424c4878dd1196a115c4af85ed0c8633144a94457802600440079093196a243c6e88f4f0042115c36d89af89e222ca22bc011001e004c452845711e6424c4848bb7060e253c64681f51d4a07b465a890f1ba23d3c0108f21122222c45a7893d126e008c2e686d9214e168c4ab81b7135d3a96008800f00262294183894f0732427c65a909312261e644878dd11e9e008449e893700460ffc37183f7036e3a9265ac0130022003c4528307129e32d44b98f511eee255a65ac0130022003c22b88f3212624245db8307129e2294646839900da01ac1df8697196a244c3cc89111162423c7a780210e1e24dc0198023006242944a1906d0ed61d942bb873b1e22166c2ce85ed215e06c44af896303ea1a7c540506d865241b2852ce5b1a3a3c4e1e38d4b8aee1daa65ad09f1e26250c8528973020632d434b909312122edc007801300220c1c4a788a51a96255c79b89130f32243c6e8908f1e9e008449b806d00d6008c1df87490c861b6c36e82e105ce2a04414c3cb105132d68498909176e003c0098011060e253c4528d4b12ae3cdc7898943211e01b403583bf196a424c4898799121e37444848bb7001e004c0088307129e22947a7802108ae23cc49b802321720d6444d82e900a63cac37283c907962a0285cc06b005e00b4836812320de1daa836c06b005e00b41f2833320d942966a589570026004400790a49e27352c4ab909312122edc0098011001e115c47988a5060e253c17d834f01b63c4a71fc3d51c7d2b5e1a78ad6a16f0ff40b483f6a14f34042d181b9214d42d648888b1121e374437183ef0b451a9e353857f0ea142ce0f68f78a1630dfc13c50afa11e1c3c009806f0e8a1d243ad863909aa1534246508f801e004c008908ea15b0e7c39950ab89e2168a854cc550e65429e2998942a0f700cc018907aa14b0c1c4528f77129d42660fa83ab063d3d3e0078011002642640078011002642944ab8f4f12e622947bbc3991eed42967a789731ea2252a851c3cd2131427e0098011001e115c479909b8692252a84ac2750c753d3e7a7800f0022004c3b7908f91fa115c4798c8111493d3e7a79095211e25cc1948764a11f004c008800f0e1e00cc018908f12122df484d895f0bda190c340873111f9426e7a780130022003c8478907167e242441d8bb706860bec49e89370b4e0c1c452894f1ea20e641e68dc112ae1d545a3887d1e6e13e45ce508f9e9e0d0c84750959e9e0d0c0098011001e115c479871700260044007909512e61a5c4838b3f1b82426284acf4f0d861b0404c859521290de61bc83be8b8f2df43988b4f10fa171c284508f8026004400784570e3223ca7a7c0130022003c4528f4f11fe423c4b98f5180260044007909900260044007845711e60d241cc83cd0e3224244838b7d167e1cd43aa8f5111f9423e84d83e5211e427636085930ec5426e3b287670d861b042ca8098a12f1ccc47e50938026004400784571fa71c544794f4f8026004400788a51e9e3f4a840c1f319d941c60d381a107213f4e008800f0026229422b88f306920bec7e98ad711413f4e008800f002622947bb897300d600bc0168f971fa6048c837907103753f4e291810119d61d8a7bbc307129e0f340098011001e115c479834905f624f449b80230e3224244838913169e2edc41d8b3f0f320c8418f8f3706de0dc43a98755168e0fdc06a81c305120aec0c78f729ea300cc01780130022003c29085610af6222a696c1b907f2213c5d38cd499d71b0c360809888af115c4a549179e3e1fcc0fb445788ae)) (q (ReplayFast.packedGroup 6 0xc4389871521020d84484890f21a22ecc5a78bb71012255c5978457192212742158469126e1e92648c03312be07cc5d98bb71aa62cbc193832305260eb46484cbf87661cd2648c03312be24f4011849d085624dc6414c6f82160d024d7c3b701ae0c9a36fc1f30dbe1c24586494f89c20b6c37f494b884a16ac2e94937926e008c18082ff155d250e16d83f6858f1b0c1ec876a805b252c01880130022003c16388f30e3a243c436880912122edc5a78bb30066257c0168957126e008c4a189530862169c2e78b0d052207b45fb80d501b603744a7849b093e1194557879d0095253e49e893700462acc641879f128f2abc025844d08c1250e019895f127a24dc01181f308ae354c597843308561e9418082ff155e1e14234832707560eb43d444698066257c215843303e624f449b802301b6427c234828d045d1e96019895f03e624f449b802306463b1406d846888af00cc4af81f31eb10b1e22b82c71285115e4a389730022003c00988a5005a255c018845701b606e44a7833b01ee04443e98b4f174223f43b687a50e55253e1e383dd1776253a4a3c011001e004c452802d12ae26bc39482c7114222cc0078013002200cc4af81b901b610c46378c45128e18145e2802098df036c3e98b4f1ea52e960d88a9e935f004c008800f174a23f43b98021114a00b44ab80310066257c22b82c71142036c0dc89af115a1f54697811101ee3cbc19e49af8026003c00882c7114206e45d288fd0ee600840098011001e26bc2d14ba58022003c00988a5005a255c0188c1b123e20bc16388a1174342f43858c76805b41d4016433781ee30ea0cbc5a70be900be1e88a9e805b004c007801111e600b4450802f0022003c00988a508ae0cec1e3806d11fa0ebc72d8c2f109d00be009800f002200b445088a5006200bc1e3806d11fa0ebc5d08e5a80db0f1c01880130022003c81b888b0e3a346c489857b0f3225cc80183dd111900be0078013002200b445081b90e2a2444458802f11fa40dc680888b0a46254c2ce85a30af613c44b9896700d71dbc3b3402f92122df483f402d80d600bc0168533032d00c60098011001e22946e7909b12d600c403642c78a6a3e5a018c011001e004c1a188a500d600bc0168345128e0cdc018406d86862e92018c06d005a00c4123824d0c0a0b1a5d2c4571dfd0cde19b8123033206ea4b1c5551187137431c46158d8a163c3b54189830e06243aa449385d21c5c5d283f6858f0b2417b406f8ed61bb43b340538c862a4a019c0330062124c4b5806f00a6259c3408a8280a7004c007801100de3ebc4b1803300621b4c34c86150bde190c46182c700a5230e01880330c2a17bc321806f1f5e258c009800f0022124c4b5869906b6014e44d82e900a61b7230ac011092625ac30189530026003c44d806f1f5e258c34c84f105d21b8c029c011001e004c45283450c2a0f1c0378faf12c61a6447588f7167e1e64029888d07ba43ba381c2d304391856369806f1f5e258c249896b006600c434c86150bde190c38188c306b60b1a461c20b0026003c00886991136087417482d50dba23bc6978cc1154225ca381c011001e004c22b833906820d0c1ae835b01ee228444d82e90dba23bc3ea80130022003c6488049116518560378faf12c6004c0078011092625ac301889b0022003c00988a5068a0ba44a9869908ae185419c834106ba03dc450804920ea255c06d81130fae3744800461585d2082c30a86990eda25cc2788cc111861b8a30ac011001e004c45283451e3641d445089570092036c0dc822d013331145d6880a80df00440078013092625ac45288fd013225cc30a802100de41ec30190a11135185604c8973001e004400988fd092625ac452845700da01ac0198031150617fc1e286430cde17ac54989630b4a248448c86ab11aa2cfc6e086210ea631bc4464099892625ac036861512ce1dc42ff872906b632fc1f183e505ea0264675870315dd1856009800f0022124c4b586d30c2a226c47e907b114a00cc01890970bda16e44b190f78d3243b287ac2d5043943b617483af1c25425e03784570bb21c42037c06d006601bc01885ef0bd616e4348461586b6180c163453d96fa2132249c4930e2600cc01886150a7a190c30785ee8a7b004c008800f0926226c8768717121e37444848b7d0c2a0084174853d0dba1a6446e8faf212d14f60098011001e124c44d861500420ba487688a5075e1c5c47e890f1f5e374429e4615802600440078493113643b401980310c2a17b4321868111fa1c5c4848b7d1526252a30ac94b002600440078493113643b438e85b912c6169430a50f3875e23f265fc45700221d943b38ceb0d86069410e83408c2b24245be80130022003c44d90ed197e1a5c35589730c2a1d943b790d68c2b20ec5be80130022003c1e383dd07c60f944a7809907320bf42c9836f15ba185454988fc997f243c56a80130022003c44d871308ae17d41058cbf06720d04878c10306c132fe4898799120e2cfc4848bb7078e1d4c4b983dd129e0e6465f8c8ca1df1d4c4b950ed869a252a836cc2f11dd14f64b186990db9124e008800f002622941a48013001e004438c8909121e241c3d98ad509260e5c45283af07560eb41cc88fd1f5e258c2d7906d00421a6429e85f4a0db1a04836453d8026003c00889630b5e) (ReplayFast.packedGroup 6 0xd9404480870116195c32289df13a61db42e085bf13c6222435090fb17ba2b544978dc1137e1d442bb857b15963ae287dc44b1bc704242954d858b72274c2dd8629015602a4044808b1bc6275c3b987710bfe277c4f186d10dfe1aac321873108aa361448c50ed82a6156a6f1c5b913a643b46f150f99252270a876c62921da1cb43b689e306b626dc4e184f10b72274c34c85bd0b76222405685a512ee026c49d82e90dc623bc4758d2f167e331c2fa8cfb089a113c2c08eeaa1db16e44e9869906ca176430189c3136e43b44ef8749072e0ba427886e311ee1e644868c8aa1db180c4db85b913a61a6432390ed137518a61b287270c5216e42ff85d913a6275c3a18de3938632de4ef8929978e23b45be8d908c530d940338069196e378c4ef87430d1e16fc3148929138d18a64e78cb713ae0d946f189df0e86190c31489e30d4216944e18e2189e210c436d904f0b9d378e31489e3196e275c1f489ce996f273c39383650b4a02ac05480690c0a26dc4e190ef0a36271c2188de313be317c32186630cc21c0434b8cb7194b270c30289b7116e22fc5878b5b1d9217cc2888c8b089a32926f1c62913c60d942d287431bc6190c6f585cf089622dc6c2cb3f1c4118a6393836500d218a44eb85ff139e270c877851b138e361437589de9b0b169462f8cc9815602a4321864d1b0918a6369862913be33246e185b90ec6274c4e1857721e72f1c47a8d0b916234ca664c9bb139e18a44ef872b1a163322877c4170885342e32b85a503e617445638921152518a61b287470e86019c36980690e4e176434786291a15434620b8ceaa163155475c50a38ba61c24191509f8cf210ec31c84db083d313e0f98c4f1239426e322861e9dbb2a1c76e403180620cf284bc2770c7d41fe1ef86c70ed541ee42c8930a0ef16f42f650758b1a053c2ab50698a62146a833c4b302fe01da5cac4ff17292a762bd87151212241c4888dc91852216c59f88b1086610c480e875502c2166c0c682c1153940de1dd8744a0671d1c3a183bd17612a2627c8a88a05b18b441890490ba53f363308cbc82d33c2c2cd859d09ce05a454f4faf8ea62d1c0c482b5151d175e01580290bad3e7603188e30ccd3e5e38b8ad919393dfe83b85569ef726cc00b8019002a228279ac69914393cbe1058603139e270c30289d71e5e0d9438f860500ce01a430186950e8e342e3b2806700ca342a797c6430b4e1a5c2fa8d2f11de331273fc4210a42032c08b8459138539ee32186d70e920e5c1ff400f801e419a73cc00f20592e0e0078b829ce7003c8344e47801e391a613c00f184d36e60078db89c93003c7bf4e2d801e3e72707c00f1e69375e0078e7e9b9f003c6eb4d2d801e39ea68dc00f1c1d023e007808e9a03003c73c408d801e0232020c00f008125fe007897e8123003c0484043801e010a648c00f1ce50116007804498a7003c6294bed801e2fb2626c00f1c91303e0078c4c9763003c5d848cf801e233a57fc00f15fd2afe0078abe80ef003c03b4ab7801e2ada54dc00f15352aee0078aba97e3036c0dc8033022e3dec3cf804e8233156c08c855c92af05fc0ba83908d0f32440078bf11a021d1c4ab8c0f00861a1c44e8643011e00fc38a890917662c2c0f28d1b00e222946a9889b04961bd417b4d1b801e1c544878dd11166255c321888917622a6c0108cf311b934060078bf112ae303c6758521008a01040bd8c4101d91a1e6808c0f17e2255c34385370e3e33ac69687468d0f2fc468d8747181e255c44486870c0d34b6290817b01d91a1e3438de50886148268dcc0f12ae1bcc3034d01981e2fc44ab851b19d712c42214c0f981e32464b988f2981f22cc4ab8681004219dc46e86430e2a243c6e88cf297ef24245d990e897e322cc007895711121cec3a08c4d0042003c02080450a5e25cc2bb8d5d11e5255e0078041008a255c010897311e61c5448888b10a5e15dc69988b292e7003c4b94b5989461232588c29b21612a9615082f692e714c47394957801e010402289570e861d2466d8773072e239c47990a3188222844b5c3551a59259e0b9815492af003c0488561011a01040228957001e229402080450dd614bc62088f30aee22844afc3491a35255e2cb852e92a724b45d38fd2927b0a6413c4937897a40ca381c4f90af62c7a36fc43308562a9222bc5610e9238b4290406d801e010c02082fb05fa3434446403383da0bfc19140318e060cea016c0db0021008e7e68b1080271dbc3b2401188622d6436f400f801e004c008802d08ae22941ad88f306b2228403689570066257c018821f0e2a24245a78911175a2edc06d888b126e3a645fb803312be24f4011843308622acc3cf804f17e124de06d803312be24f4011870b0a1a10cc218842b126e1e74641804f0366045a445c3ab03ea0c9a036c953001e004c008896b111600b422b8359114206e41ad88f30e2a2444458890916fa22940368d1d0b4615dc2bd84f112e6259c03590d680db004c008800f005a115c1ad88f30e2a244c3cc88a506b222841e3806d21e6396a4b5c0130022003c016845706b623cc38a890916fa229481b90d68f4b40bc8574469981e0f5a22bc0130022003c44d802d0062229422b896b06ba41d445089570372036c64887d3188a22ca22bc03312be004c008800f113622940f985a7005a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6407789b306aa06e44848bb3222e2c2c3c18911175a442435b86b50d4225dc04d893b222a16043a780850f620ff41fc882b19060bac0b58caaa22b276c38a89130f3203bc4d98355037224245d9911716161e0c4838b3f22121adc35a8977013624ec88d91151905446e4ed8715122222c478848898112021c04585770af63ae44448556a233241c59f9112a22f276c38a8911116203bc4d981b906aa244c3cc8907167e442435089d70d6e1ad435586970e9a25dc05580a90136190c09287010eea1cbc6f0866911b6445688987b09bc30a3414983fe824b126c2d140efa2121aac35089db0206378407781249bc3040c4ed8715122222c44848bb322121adc35a85a7013624ec29989c3138e335c63a911505221d3c6f08f111e162aca092c71512122edc5d985a7014e029404d8089010e24ec04581250256032c1ac8f89111626dc0f99081165e0c9c24e83ad075e3b6288ac4310e2a24245a7851108621c544838b3f12122ecc4bb80a7014a026c04480871276022c065812306b23e244db81f301aa115c4a585ad0eaa2d1c3c285810f693e7e2bf8f9ea2271604888c3d10ea9443e6b28089010e01940458307061626fc7c480ed079a2eec6fd89c69113122c4445109a2120f3487ed0fd137d443606c871097430d1c5d0510997a6276c645875312661e6487e9108a217306c7c45109937e40144dd51078cb6320a58ec69b163a340a882c251049e074c1034889810e0194444801b04ee0552444c08900ce22240a98278a207106422a51018ce21d0a87fcbf30a5543f606c8dc492f310f44bc50fb80360552879c42d0a1136fe1708dbe9d570cec755833ea1cf0d4c38d45c78b8e10da77bc1d907293a0632f873305161b726f0c97701360f3c1e88a8e9bb70f3c35b8752983301241a88c189b8710842f34c2b884230aa6c9c0db1b1f306c6c2cbdf21c9358603188a69aa30c344444d1f87620fda665c4bd09921b6a65bc48b0aa931862d38c7495570ba41ff479b8d9e18ea3bfc5af0c4103be68f83551bb5036606c89db0f36277c1b2877f13c603bc3218cdb13ae2aac6b04629a1ce1682077c629139e03644ed80ef138e1c544848bb30b4a31e23bfc0d913b61c544838b3f15562e5c48888b11e22270c31489cf01b2276c07789c718c21c5448888b112122ecc555879b0b4a026c49d8b0d18ea3c2c3bf82910c223b62630c08b18ba14ac0818c6098e306bc2ce4c6193662aac06c8d1d13b52aae2bb8629139e03644ed80ef138e1694045871512122ecc4e18b0d1556317620d8454955714bc2938aab0efd249e14683f681df18a403490ef01dd18be1a0823d0675115e38a8ad90ba503be22b879b13be18a41b28521139e146c07785c10b7e222407389b301b2276c0458715122222c405e89c318c215dc7408d0519d2275a22bc79b13be18a41b28521139e146c07785c10b7e222407389b301b2276c0458089010e3e241a7871512261e644848bb7017e1c3c2ad862f0c6e115c3a482fd072e26fc1ca83c71cb524062b089268c5318a43cd89df0b72240463889d7115a31742bb8d8e98e302ac054808901161a0437f87050ede1b42480c629125a176465b89d706ca01a404585b90b76123c3cd89df19b6278c63889010ea132de2d280d913b618a438a890f15aa16e44e986990be6112c45685bd0b7622244e181090a5e32962bb8d3298d7054c1c94c5d8b7616f462e4c618b7e41ca62ec889011611545e7c1090a5d24062dc8de08f3703644ed87150f362422441c88309e518a606c8c2f13b507a632b8c5c81b3270c06c89cf0b72274c0f489d71b8624044f186290aee32a465b46299202278c0f489d709e203644e785b913a61a64314836521e6277c3b687430c861b6c47a88b10b4206e46a8490183d2275c27880d9139e16e44e9869900d2022c2dd848f06ca31c43a886939dee24c20f4c0d9139e16e42ff81e90c8637344ef86290a6214d44e389b30e62247c48c882f167e1a4c4f187710e520d0c5d089ba8d2701a404580d9139e16e42dd848f13a60d943558c710ea107a605580a90112022c37f87050ee21b4206cc6290a62271c4e18d8513ae18a42d280d913a61dfc58688b7167e2bc40f4890118c2277a0f4c9d31b0a275c2e283650b4a019c03486430d261bac4f186ab0ea2187c2338c7081b336144eb8bcf0c521c7c2d280ab01520364665870081b336144eb8bcf0c0a26dc314871f08620d942d28977013624ec34b86bb0dce18cc4f1874313be317c63886630cc21d44652892d105e14d428881e901b226ca5e7cd8513ae18a42d280ab015214d44d98c6b179e1bfc665c6430ce2317c4ef4bcf9b0a275c1b286970d7618cc4f18c7103722f3a635cd8513ae169405580a90112022c4e98c6b18be277c3b986eb199536164dd85c50c520d942d280a9014a019c6c28d930b82081c29887871386271c2e785d31a6e190c0f989df136e1d0c391871f04a1364e4e9877f1b2536164e186291aa201a41b285c51b0a43ec4e38431117e2d6c06d8510a1f743bc2904d858c5214c4032853501e918a603483650c52271c28d84171b0a110a6f1c53d07f118a631485a5011636144e790fb13ae1dcc4ef89c318be19344e985c10b7e222422a8de2a1f736144e7862921f6270c2d28c5f1c42277c350876d13c543ee6c289cf0c52) (q (ReplayFast.packedGroup 6 0x26cc04d89cf0c02026c4e780d90bda348488649b7803603b24d9c09b139e190c34080a4881f026c4e780d900ce13c44d989db0c0626dc20788ef05d22cb437186430d2e1a6455f85ed13a6075431d440f9366276c04d89cf0c060d9483487d5138e26dc0458089010e3e2464580db081d26ce61789b2814b02944ef49b39366190c1b28c790e92319e06c806700ca37141df4b65803a05524d9c8ef09e2029436d89df0136273c34b836501b2019c032869913a619dc31d8fdd077e0dfc38840a5a21a029463340a7874a260a052c30b014a26dc6b289b316ca271c0458089010e3e2417d834b217902965b2806501e6022c04480871f12026c4e7860305f62d944e383af1526247c41880a506860d7c85e89b2814b0bec05480a7014a094412781e5064a036c4d9833502452d9662b89db06ca37ec62b89db16ca39ec04d89cf0c0638ea73dc065221203b2732c3a50e6538ee29b835f0e592d965b28c669a970c1c5ff4b658a62026c4e789b71a962d944eb85ff0e592d964e18b6513660d942788e3b0fb2380421090689c7713c44778b2c9a9726dc5b289bb136606e41a189c3136e01241b28a93123e1f5408b80cb1bf52d9604d89cf0a6e352c4eb85ff16c9352e0458089010e3e244e184f1165a23b4687cb7d1525317e2d38c5e995f3b0c4d9409b8136443236cc895158e43a2077c4191ce9026e36c8365013626cc2e280a9014a0224043806700ca022c1ae830706120c2c7c489bf077e081c6578335048e26dc8938831123e03bc3a38d8b13bd03be36c80ef13c61db43b889df152a275a657c6d9013626cc05380a500ca04ac091853701e51b6636c809b1366029c0528caf13b6022c04480871f120d2438a8909176e0364065871105f6343a36cc9db0e2a24245db86d9137e026c4d98089010e022c1ac8f89123a26da36cc34313b603bc4f186d91a961c5448788090ede275c04d89b30112021c0458359060e0f747c489b703e60ba4114820b1087040c1a043b990860ee24bbc2770c751b664ed86d913be25dc62b4d05875e414c83046d98db2270a664cb4f176638ea3c3c21706711b664ed86d913ae0d9427887430c861e1c4db835320ae2cb263dcbb3176e412a3c3c5c506ca276c36c87430c86026c4d980a9014a0224043808b1f120d2438e89091766181c58581e506b2094236cc9c301de278c682871512122ecc4e985a90b8a0d943a186430b9e31d42108e65138d026e3c386d913be25dc62d809a92ef03bc4f186571992275a36cc78701362b1c487871513b623041b287430e8e1b641cb8b670112021c0458f8918f607cc4bb89b698f7036418f82fb0e2125de3c380ef12ee278a3c3c09b158e243c07789e30f0e1db463d478781362b1c490890f01de278c4ef871513b61dc44eb86298cae1cc204dc5a701de278c31489d71cf6026c3c387711a97276c63cc71512122df449dc9bb1836277a3c3c9df01de278c66485d0813703bc4f1862913ae39ec4ef878703721aec04480870116026c7c48347075e2a4c491892511621e641fc83c71a96167204dc9bb0c52275c07789e31cf6277c664877113b61c54489879912122df41aa86610cc606e404d893b03e60ebc7208c789e5f0fe41ff82b305d531e61fc83ff15660acc41282ea8f0f0d9473d89df13a619342e287870b4e31e273fcb7d18d939ee3c3862913ae169c07789e30b8a0d94682876f0e86190c63cc5cf084239923c3c3651386271c31489d701de278c3c385a718ea190c66d4787938e18a44eb85a701de278c4ef87870ee2332463c47878c52275c08680ef13c6036404589db0e2a24245be8c6d13a61aec62b86430c7234742bb9103178118a631489df0cae169c2e787870da61dec1b284210b4e41a44e38c5f13851e1e3c389db0c52277c0dc835513861c5448888b10cae03bc4f184f1196641623c3c5a70c52277c32b85cf0112021c0458f891aa626dc1ad87870e5532ce34b90bf0b4118a607789e306ca18a44ed876d0e86190c07789e30112021c0458f891aa62c2c4db897783ca0d6c05480a50e521cac79782468db30d1c4dd462986aa1c54489879906ca0224043808b1f1218a436c81b91cf51b660458089010e3e2436c871512222eb44878ad506ca1b4c2d38d531616173c4db81e512ee17e40dc8e7e92ef1c4c2e280a9014a082c303824a8c531b642828715121e2b546e885a7032e17cc79086291aa6173c36d86dd2252100c27882b1086a21743fc82128c531c544878dd11e422b542d385f3032e244c3cc891111622eb44848bb706ca25dc04d893b0c86196c3a48397206206e43148fdf1cb6131c0ca903b0f6a32643e580fa8db31c544898799122222c41b28cb30c861d241cb81b907fe1b642d14cb38b4e32ca71dce3b0a11399628d8e650a4144ae21881e8a25316b40e085d0a24f0224043808b060e3e2448e89be9913322410951258c8a1b72891c5a90c8a33ba890c57f17d1447e35b911d8ea60af40cb503d874e40f2683c7151a0e24225fbcbf70e29446e416831e974734bc5d15117803a03b288acd310ead443e6ba8752a21303644e540ef81de322c1b2910f22193c8e024835103720ba427885a1115a22bc40387d91ba208bc70085cd198532ae2198c2881df276c38a8911116224245d985a701de26cc0dc91170b9e3c8c4ed87151226) (ReplayFast.packedGroup 6 0x46062d78eb4a2ff0f6400b517d8d9a1daa8bdc74922f30ef48bbc3bb00ed45d63a38743077a2e0a8b9c46b153d45c63b79171181e0eec62951718ede40ca8b7c5a9194e193457949278526249a86fc28f21bd45b61848710a2d7055c03b819f077645a6135838ca2cf1c5c5a08dc0a2cb0e2489f51638d7a1afc00a5067a0ce16fc2e0889aa0cf18e431f82d10d7a3f1a032c06520cd40ce0329032801f01940074e7980ca39e25c1c065170539ce0328e729c8f01947234c2780ca309a6dcc0651b7139260328e4886cf01941b34dd780ca375a6e7c0651b9d34b60328d2c9a37019468d4d0180ca340200bc065002d005603280148033019400c4e8580ca3a12629c06518a52fb60328bec989b01946264de580ca3792607c065181d2ec60328bb0919f01944674aff80ca2bfa028c06500a101de0328076956f019455b4a9b80ca2a6a55dc065157545860fa8b0b05260c7a8afc6710c79457603285630abe01da75ac2fd1d6904c63d481310f69456e1ac8efea2b30d1c81851578b7616f44794fbb80ca00647dd4dfd80ca163c2c88dfca2ab01948aa85950b2600528aac0650b2a164c00b8e8511e5454e3b289df068145460328a9b0c75453e0328077119e11fc2aa4fc780ca00647e3514d89ae452e2ae8b330aaa45260ba8ed49c97069c7255147889e139c23151158d4244545eb51458abe156a13cc63f0c720b4413c514380ca005c00a80191119450631c863d0b8244fe1678278a27b134c20c848ca277007c243827aa27304241a05137861e0c344524a9d9b9213e43508a9c9dab067476a5135834e44c2899ca1f14360fa45115131833e155a897c4e90db51fe60fb82130ff21fca896c3e507c63e22893c2e707ed13b6276842f08bd424e2a58545031e424a886c6c10ec50bbe1778700a217082c0cb5109820e023287ec1a301913f3e2658fcea1f3001450950d1999222aa85ec2530c41427e6e08c232159426e2188deaa12f21f449587589ae335c4636508189b2026a823c2a50719411651290358d5628727b8c4a5091d3d5e83c87309e9328b40f989fe9e6b15742aa817502a93be603885749dd728c432b8a2c9dab030c0aa4dc78862371a762ca1f142e34dc50a4e7780ca005473c4e0f859e19026e6cf35143d372e2d3912a955313ec0f68aa89aa30f0c2ae855502ea12bc2ba4d0b9e92357a67bc1b9112231da663c219067132ee06d8347197532d60bd83c4995f0d6c1ca81d90439319e1f18c66993f164c362876298cf1b1c3b24b9185ae1b325b7c065002e006400a88fc96232eec4fc4b079252298a4f1c2c9049d277e16a808b80ca022a4edc12f0729275e10f89d293170d2c5b744798b7e11e228ac6510a291b2e185898a8d9301940b880768ae31b2404b86ca8adb15b4039857093a71d3400246df80521b7a001c74d0005273e01d8eea88f311e484f49c785fa32d24e1c34d210125e620b8978932f1c3c4cb49bf8b52426a4ddc3451ead26ce1a390bc930f0d14762493d89ba39da49dc5af198d24de0518936920300f481a48898b82425a207c40520890de6183904686cb16ec76a4119859a3dc207fc5df21a103660ef8b108157075449e40a9868a261a052c0e70191026e0328b068117005c707406580ca270a043c109006101964dd8065010e35f44ef40658116276c03289b31b961dc44f180a90156026c4e785ff0dfe1a5c06c8dc10231022e38a890916fa021c49d408990fe2a3a043c0651366021c4f1836519b5021e04d89cf00ca1d3439780d90112021c0458f89014a180407f81199b8a26fa052c09b139e01946e689db0e2a24245db89b301b217a40f28c8d21f901a62bd8ed680cf342c498406586f2022c2078bf30136273c052811900d224043a187790e9210f42988dfb01b2019c032852b0e2202f46a883be90d70c34388411993ae0de44f186a106f2278c03489d713be43e44e98777014a13c408c89db10d61d4449888b10b4206e4657486b86ca222208cc9d706f2278c2788715216a2f4a034c40f00d2110420a801d138e0de44f180a513ae13c421080d90112021c045886b1d722e444e990f913be327c388808700ca33dc08c4b918112022c2078379014a01a4884844090d715ec27c8ef90b350de6052840f08420364044808700ce022c0348c6713a6442c4ed836506f2277c5c889c70882007c20a87110c7e09e41c5855b1f123ae41d784f910d61cd2885cb91014a319c4e9910b081e036404480690882007c20a863f16221c42885c0a50112021c045871512122df41b287492216277a5c8c40f0136273c06c843d1721319e05289d721f2277c6338c9f86ca1d22551c1b115450de61b28c9e814b275c1bc80a4a2131b3c5434dcb8136273c05580a91b9542fe7b18ecca1631cd42ce829320a706240b44e7b89e241626b2c0cd0645222606c80890116278c367863b111218e2207c0d90136273c20785e71366275c6b280a593b613c405289d30c861a6471dd06d0db5359606c809b139e103c2f389b306f3275c278806700d2029434889d30c86022404586cd06ca036403380651aca1db4388874706f21d926b2c5af13ae1a6404480870116278c36d88ed11d61ecc59f861f19f6119c2bb857b216134860248351045d322e4568d32814b026c4e786430cee029263cc30707ba0ce2207c40f13ae))) (q (q (ReplayFast.packedGroup 6 0x37343aa91e093af28cc53e89d7141930366068714a4af128c20a8440a4a729fc53d8a77144627e41a78b44a47f14a491f8526a49b1a8451851f39cee2fcc29742d39212241c5be8b3f0ea628dc5398a79236e28920b7d24d088e176c0b783e7012e37b416987490ab605cc4e58154a1ff28cc51082fd06e10b4e926816f07ce05dc22385db05a610f44e5808e85a705bc22382d30bfe3526301924a981b24244838b7d167e1ccc3aa920485a705bc9298577249a0f9c16482d7012e111c91b87750e020b4c5388a7f14f6352453b42d38aee49341f380971bda0b2416985e5078e43fc8f98103067a0bec2ad812f181a29bc92aca43125229d28f9c051048e00148f98a330692495287fc32d21fe0d6430752559b3647ca87fc53921fd494e926816f07ce025c6f6855497732ee44a05251945e191c518520594e6191c53c416fa49a111c2ed8177078e481421e8f7f025e47ec66e875f0b1e476438882fb018e055404788fd007e0104446816f073e0ca41b8912d024620ec7bd884d1cb5481622385e50bb648142c78ded0e22156c0638e6900e646cc7dc524f86923eb2926c0951bda485a691c2fd1a45492e9069245248e000c924ca2f144e24a45185247943e28544948a1ca48b001451b4b25964a2532902c4470bb605dc66ec7110aae155406391a0888f111c66e81771efe054c8d0855506fa1d241c39204a4471dd43808606a40b0f749028711082e25ca8d0cded082a024266ec447226a0f1c91187491efe1d0c1cb91fb02e6073c0aa8ed50e3e031c7ae85550aee1d7c1f382d30a660cf41a191a10eaa24b44998ba70f321c7466e89f6a343468453e51ff94fe47fc53c4f499e92284a921c5892483006400a8c90a47f042491dc4530089488e911844724761ddc303860b247b14c41ad872aa477111c89a922307ce0b5c1648097246e1c043ba8dfb23f63dfa911cf7f033e48d42c783e3003200549115239945e28b45198f97146148de25484f4a46b3d742aa52198ab6054c648497b91fa42144734447888e0f0c22284170ab60e1c3884447a4320f0c90b83e707862a5c2ad8019002a25ec2235205878e1084902523392ce1d22918c1731da948be0b98748a3f702fc8fd521981260f0c90c855a993724b4495862d16fa326c4cd8730993729a45388c9b14ed48b653f8e6d1cce2a2c856522b94d629545238a7f1cda317a914c3e914e9399e7338a7ea44f28d4511891d141d48662228449003a25ea0bbd21902ee44d48bf5225875e286a90cc177226a005c167809b244a16f42f29218981b1c54484890710762cfc3aa8a37181a289290ec99b243a29a2912d2250b82486a912c093003e006c7bf922382aa01cc221522184e2078a90fc3df07c2005a90eca710c8a29da90dc2d7059e18ea90cc30903c52fae5f58a7ca42f069c0cf8558a42b0f941f18016a4274834908c005241f28dc51683e9146147ee0b8815482ef02548fd809702ee0f9a906c0051469482e59f895a82ef163c2aa847b02ed32765348a77193a29c20bbc01f1fe6110a079c129025605dc07952098b5e17d2903ca31143e2eec4fa52058aee48147b38beb94de299c53d895b17d6398a902ca7d14fe1c5456c8e66a4073b449018ecf08ae3e82901c753125a18b45d385d30e2a299a900c1f308ad47ee1868adf0b1247ea8ffca4714e6399c8278bc6a3f7007c8fd85549ce339c44f94ed18b4e3b428fec5bd1b8947ee23d8442a3f31de43a151f7842e078a8fac5a908ad47ce5118a21143e316450e51f1877a01da8f7c4a9088147b647f8ad71ef54216842889ca3d712cc31c51e980ee120c68051e7834606741ca51e58ac637ea115c1f3068a08aa594cb29032d478e1a68d9aa3c30e9451b41af8a5614a426c8c5c832706bc2ce81930229477e10791dd8d5e17d28cfc017233d342e2d78d0aa3b710c45d98b4f195a2aa65868f830a222aa42844f7f9efe37b42ad5019a03214828ecc5611c921d0c33b8b8302e605ec8ebcf7f0ab637b429051d58d7a1afc73b51d38e021bec16282970c020bd28e8c1510aad473e04980950d990c1618288f8a39b2bc43e84107820e14ba8e5c1fd15f9415e1a982e920ad30ae6e8886d0db630ac22f50d3836e06e486951c9908e0f5a82bd05719853b060998ec0a38f0d4c78151c58b2a164c04551c381fa0d828e0cdbd0c8a41428dfc1a1060e0e54725829b04f521061d28e6510820dc28dec30901191f9e41887e6a3770e541668340a3731b0c00951b7874a38e28dac219068146ce1f183e5003146c628f898f01d946be74291ad84320cfa08dc5210236146a8d5c1e11c8546965e78595234946a600c8453232104161f281050681469e2458638a34b2f3c2c9801498df0f9463751a385921c028d0c5771a3a27ea8cfc0150032239a8cec7f70f51466e2458278a17b42f41c64e1385d2384a8ccc0af01f5465e3bd8766a32b0e7c7e0919396f6213273cc6c30d8239e2126c24f049a0a7c17b4baf8d8a1daa1abc35700921c745d78112a3233a14297518f87ba1daa5e6cbcd0b3d092e0ed81d70495429635990a4a31b382c3b286c11ced462e27c8c68a313155c2aa814b090601da8c3c5310a4d39161dd8e44874f0d6c396437386ee0dcc181830507520e9c5534d438d56350c660518585d2088a8c1c273002d2c5e1a48b171919) (ReplayFast.packedGroup 6 0x219e1b6883910cd4b66371828d0db54b5e4f688bb14054b561ba83710572098a969d1bd0e2145f62c88093012a45f2955d2ab007e4b463bd92ce96472c8c4a452cf8b161d9a955d2ab0d7600fc70e52ab807e162c95552cd8ef61d92965c309011d4b262ed8710a58f46740fb52c58e2218bc961c5c1257d4b0631792bf817a010295ec155230613742ac52bb94964aa69548a52a57318e4168863ea10b00545b78017210a467a61ecc3d12154ade10c82d8921700545b78017113a242c01052b583f6078a959c0930d9e4a72958ca311b16287a957c6c704d218ea956c14f011946f618591bca5571dac9528554a5530fa452752a7a46a3dfc949851ca54b135c6f652a3874a0dd2950c52b017a324294fc5c1230618ea94ec145029e4a5694a8076a3870d0419c91c300814a6e7498bb495b32b6459752998a561c4408485c100814a5e2aa92930ab54a567a0808ca52706848fd52918aee4a328a2d287007e4512947c5890b1a14ac3658e771d5232428a2cf5d0886111403991451cd23b540d080c70c1a16248da927e97d72fac946c715120e2cfc733c7550ea21aac9404c6d94d629cc53f8e67151631b2945ca2d145e3d242d485d2a5130f3451652879eba110c2578554a50b0f3451a52839e9a0ce25f5ca33079a2faa940c3cd145d49fe00a8154a4fb49dc39a8c6d170d49e651a8a23200627e2938c6a10d5629b28f1d18723c614aa937c5ff0885499e16782c9055543061ec8307218146de137863e807f00fc8db9263882e3712902c6010885478e2c48e76a3ab069c93351b7807e49649374205861a08128c9ce7723aa122431e4e4f8b1e1b1472750f78d7618ea76ec58b0a4d394e90d826f0c7618fc24486ce96870e242ae493d919e0eec1c3c7791c9105be46783bb1c91019e32390f6807f05bc25792630bb61794033921b007e24f41c38fb90a32457430185ff243649e43888e531eb649b4185888d00063e2249ec01f02ee24f40d380188ec3153431c84dd0d9d0f0e2898c48870f00fc03392630bb605bc62485190ac2457490d83290c0249e41f34329800a28d451989ff23c6284a01fc06724c6176c90d85e502de12bc1948177007e17fc3018fb90ac21c441e383e524da0c24185914316de0e7c45280211136464c77243298a9a1d8431c412d9466362c510403f82de019c0bb92630bb649f42b185190a26457490d83c707ca06ec729871124da0c2c194912d1f76450c01f812d073225ac7bd4177803a122c0bb4067a4c6176c90283c3082610f41c380670c0617fc2bb83c71dba14d49228755126222c45a191a3947234cc5274b43a40e23460028d33144d019e1c39263078648140d3816f0aee17941e38589003248dc16782c911a2233c155873f23462d0c53e8a4314ea019c3aa4b438e2a241c59f8755148e357453c48d1a40a0e1c9318577078e2d0c30088d0870f0f0c1c39204878748140b792630bb649f428985890e2211541e148d191a246da928d27f24a21cc2902c16f240a0074938527f9b16287c6c88a1ca4d7247c48c8ba7167e1c543a98a7ca40b498c0b7927d0ac249ac93f8d490ac2144c1e381d1240a46da93fd26b02de49f493185ff24fd2d0e0028a2f146627fc51b8a130d560d345a1527f8ac2144c293927588aa02542669274a4d705bc93185db24d546de5378a7b148629d48db8e11178d49ae1f1926aa4fb31240b7527b83c6023a929ca2914aa000c50b5205a4a61c5448482d316fa37343988d8b249a4812935d26b24da1c4293cc095012649e43678f409ca709b400b85c11ca549e60d1819f011a0c2c0645277971228b2931c16f095e3f5493185130a5643bc6ec527587ce1dd48d1c2d7234549ce61e8b74a4e310540bb526f82de12bc221526d86120c2c048526ba4ce37b400a817782ee1572933c095033e37b42ae526382de485e25784489dbb376429543c3866614aa1c3c58f236505de0ba819f02a905be1e3817702de3b741e185db0bca486c90b843d226a0e1c931925b012249942ff86cf0c760e145ff5263870e486c56591890aae0244137837d0c760aac37886ce870f0e1c3b0863b070a1c421c3c557070e2ffa90bd263034e3b740b783c30bb6486c90b8177078e495c93484dd0032499c9325263a4ae15521e1d21707863b7491a926302de05dc89a925b078e3d7493484dd003225cc932526387b23b7290bc3dd1db90f0e76e816f02ee0f0c90b90ed0aaa498c93484dd00321112934c63d0712156a931c2d7150e023a76ecedd226a05bc2ed921b24c60f9a932c01512a5498e931913502de3b742ed8177087a162c90d926507cd499e2ff86cea4cb395402080451665498e0b78edd0bb6486c0bb9263034e24f400c9260a4c705bc76e85db02ee32dc9304e559caa0052930d25724c2110276ed265226a0f9c0b7913524ca2a6400c92350ec23b749318442a4cb05bc16b8edd1a6148a65338a7d245229ea931c0752281498603a82789a630b5c744914092a7239c2bb8952888f34c44ad416f888e49640b7525f8e2a482c483495392a61d5292ecacb2342155292dc01509aa43b292cc5db1b8946de5198a6f14f629d48db8a20a4ab29cc53f8a47125229e28f0c2fd10813166537925514f5303653f8a7314fa316453c48d18e2a30344838a7114fe234453b4c0d8e2a303448382d3167e)) (q (ReplayFast.packedGroup 6 0x108445281f3165e22dc59f8091011e010402192870aee3d14937807500e600fc5cc4205888a046401f8421040a39f471186370e96398c55c90ed0ab63d14479808f01220e0c94a87170c7a24243678bb30eb61d0c4854e638842398c25191791c462cdc37892ee8e9739f431b803f023211141028e2308421d2c55c874921da4bba3a5ce7d0c6e00fc08c8445040a388c210851720ce43b48f986390eb61d2c9775067888a39f431b803f0232081471184210aa61d241c7830f25dd18de01f8119088a081471185770c6e419c90284a321da156c4798383252a18f434b86bb25e1419e73e860c9c4722242a98c3c95731c3c2a98ab88c6f08142bb8445023200fc56c8637240a01cc03a84a321da3d1447980430082023c04892950e2e241c59f8b9997323516387834097334bac8f48d45233d2b661868e228c6f39f41028445023200fc2108ad90b4a1c3c1c6838f1c9618dc0a9906711e62294900889c95b339f41028445023200fc2108b990de22b625ccc577084249ec2a9838f061e2b6259bce630aa630f428b85770f360e54137827500ee05ec5cc8b3724b51e6e187837f011e1e6a979c57723e6154c1c7830f173323cc01088e7252a2e6293dd0ed1e8a18e483388f3114a239c34b917ca0ff154c5ea4e7d888a352c08c4e638ab60e0c31f4c3d861a4bca59bc1a501911bc62c8830f02a6431c92d4205888a046401f8421159615542ab918925fa128c244815104de398c1029205166e0e3418688f3011e4a543784b3784de05445658ae7054a2cdc93d85c112f52cde0a8907f187a3eea378cb3712150816731844502324624137855702a21554244803f0842182473e838d180e081437882aa9cfb2b2c57382a515b2170468d8e7d002d2b6647988a5113a226c74f81f315b1398e2228119231209bc01f8d5915ce2ffa222d3071cc64c0c08c803f26161f1c2ad8f4526024c342228749001e0e0c37686f926224c3a044c2c10d56267433483d101114c4610a82d8a603046498587c71e8a398c186803f26020e34138930f8b12005a980d307261a481403a811926161f1c980855aa61b4c0c306530ba6064a1a6c4d2711b11090e10b83390486078a984d2710ea14c1e9818606a60b29bc53d8ccd14cd4c0e08c85db10d6398a980c14b07894bfe2aa85570946052c03b4e63823200fc92e85770f8e43b447988dd252a162c73152958082010c94a52fd8232462497dc3bb0e912e3e67d869b171d2bce3238af31c714be61218c78a5ef29ec5338a2114de0ebc6664e959d2a1ed297aca6d15562822979c27707294bc65da88e69cc7339c4734ccd999a398a977c8f3011e02440468c3ca5db447c54f5221a442005a975c6bb23d14ba692c8118a5cf222404891f38c724ae436745e5800a47cc9308a2d13fe284c34d91c0823304642f28ee11eba110c257853125cb4a5c28e52e3a57e00c2970c6a10bf54aae94b8f7f1bda451604a91fa9dc3046477085db0c064aac3884d3da572145c69e46338c661c42770c1190bca00fc29883688bcb179422240a9940602a450b4b4b8b4e07cc5a5891c8bcb176c62492570bca3ee40398711134f156c7a28de6823304644d385611891269e4d38119228a3b843008c4917f628cc5068a7d14f62e247c389250f3202dc79952d396fa0ca2770c9a71dc229f453a86a114f64b2e5198c239712308c6e04ee1934e1c54484890716fa2cfc1948a351dc229fa8bec34d17692fee749871712122df4194920c934f00fc08c83c306d33b7470e84db08a90ca639a8269873e0ebc5094119a2fa04641348749072e0ca45198a6f14fa1aac7bf812f14420bf41b44329a2fa04648a282690e861d247bf81731daa1de43008e9306510da61e683691b810ca692280050e2e28bc48786ab15aa2ed449d857717f504668a2917d04d21d0c08c86010ef104663a187490bca176c01f860f0dda269c31d92570536375c08c817302f6155c0e785330a460d8419f4269a2fa4514134860106514ace04b821ca2db0f345134f5b811639dc19f4cdd8a52254e26c845484d309a48be91450bb600fc3078953021245b402049538c5e3d6c184830b19ba22341e68952a52b0d0c19f52619462000c50f51f3945e000c50e5183818601027e9c86f11e909a68a285db0a2e45f41348601230648dc8f987751fa547ce34b86bf22c6450c8cf8fc71f7637041a98b5ea30745142ed92d29fa7474c31d496381d6147228bc48912c50bb68c1927a84d30f048be91450bca176c01f860f24c210fc176851723e64a544618269125a1c445d3830906163f4a461c489118509a62bb92bd0a6606f41345295812a024c8de819b034a068436780c903024a528f9c5570aaa122440a92b323e62f3c965871085db147494b8489102a0bb42ab852b251e0cac94c52dd86922892176d2b323f509a695c8553030201dc13482ed05554af68a18e6f233d498692b844124c218e431f92b900e6006c95e80950d9d4abe0b98de6a5573d6c184830b111a000c452527b8c76277c93d86cea2fb45142ed803f25561d2466d92af22fa4b7296fc5570ab6163c6f652dd8e220c2418591a112ce156a957d14525561d243a185db15324abc2c8875b0e224a7c31d80d90616023a96dc37506de063409d52af9532451495587490bb6155c2aa8173094601dc95792d324fd) (ReplayFast.packedGroup 6 0x4a320b4ca110b5e29f438a890f15aa477c48888b112122df453f89ad12e227842bb87350e62167432a81b102d1083601f8601180a15dc2c4858d041a29bc6a1820b060e37148ab913906af0f6400a420d841a1c54484890712222e9c5be8b3f11621d443aa8be91d760b0481a86ab133a25845388a3f14122cf478590530a36148429980cb13e60d5c0c88a8f15660ed439a50538eaa1d44160915d0e6a16741409052841b42c44b489a513b229445068a4314f629bc51086ab1a861d44106892d125624c44178d2f16fa22c47c18c9b0e623904785844d0caa2a9a858c7151212241c4888b7d167e22c43a886ab0eaa1d441608ebb133a25845388a3f21621cc2919c6b70f6130166e285bb0b7a3014916cbcf1dc1485e82d915ca3ff3e0c22689cea3c7079c17f820d0f7945de24280909fa7121400c4ef980ea3be2770cd490a5d39a629381030a7138066a480450a5d374e6408a24980b205460280449b1315740a9826b04ce011422982ee9adf0a941c84d498b7616f40204c9b927629ba5cfcfd31c010bbe00c81510ab90816523900114f100fe177803f242e08124d3c3af14411e6e1cc8374807f49647708415007e0814209879a91a34b2c53e479b8aba05d42edced50a5d145e2788a388893306c50e43c3a36e09bc2a884890a2e416c3cd839085df0814289803f095e2e7c7ea852682330a6c31f403f823216342c4858b05de0f0c102854f0a9a15dc257803f089211042ed8603259200648f989a7119e2b8c9229309126222c44689260934f0c1c6a44119840a1584177858b07861534257842102323f54877927b257247fc7688577134d0466102915d0b120bbc2a7803f259210f45f9811924f6145c187808e98db280c5268a4b2382285a5d2c4f105d2374c4574b9f887a4ba22f2c5e52489269e64d930887870bbc102854d0aee12bc01f84210bfe18149378fd521de11242898561078616348f192b91b8a48cc63643c38ee248b2177c9a70b160bbc2bb83c314ea290c53e8d3317964c221e1c3c30e2a241c59f93091aba291a1e1cd8914f10bbe1028e69095e11244d382ef007e08142a78d6f119e0f0c9458ae3055a0a042bb8b9f12d226944ec8a6f14fa290c73385af123624c44588f0b1e222e942ce4b9f9ade18041e189a7007e08142a788cf25162b8c2bb8b9f05de35bc300803f040a153c46783c325164914571c3bb15c50bbe1028d6f119e0f0c2c785910ede48dc00c86c305dd35be4d385771ade162c8bb4d6f840a12bc7348d6f0891419e3558d709adf162491b89a70b160f0c9458205095e39a42ba817f0a9e15dc01f860120ce162c1c882c505a235ba946c18702d1315662a83289cd339a410285610a260f0c21e89a7082615dc210852b0206486438a890916fa49f492ecd1d13f148665108a7b14660e949824e69807e0814650c54f22ba0c1c82d49a78786105c102854d25724a2a1e1c205007e046425784410a9e0f0c8ae851720b60c3c6484517861a09ac1ca4205840a007420a8417134e145c2aa4beba4ba288a4d3c7490ab63d14388838112cd145e2c585171942081420a841705da2fac01f928b1cd235242248073134e48643054e7da43a39f453b4e69882a0074734528b8b12163400c527b8b1a498e29891e29cd3156c94b91e51cd149765228a53141e29a44c589f8a4330d6c6634e7d94e229145298e7d14d13bce7798b7514393bce5ba8ef3141132865f58ca1040a105420b82ed0a2e2fac30285ff0aee00742109219089201cc73492df245648ce7338005125a18b4945521997d614c490c522d8b1e16443b286c3003148665f58205082a105c17685170bfe4a9a5f5c205082a2fac2aa520595aa3d32900ca7113e628745c392811cb52fae1028415003a145c5f5855b1e8a48ca8bbd25522d3362462c4beb8b162faa83fc2f1256d2fae1028517082a105c176907f0aee10845f5922d146d41fe83f857724aa4a3462c507f8aee1804833d067146e29f453f8a11073e0d4c5c05067973e3e965198f8714f52e7e5cf8e669cfb16a434d8e209cc7285c0f98a029b13362438a4e238e9210e48bb4b999656084a485ca1d149a32ec4f9474b9d9e353a28bd2630409111626784dd0e010bb67a2851725720062102c119040a49649434205888a0bb41028119007e1f1c876855b07021d2c3a1871f0e421c4464881dd06711d2e08c844505da1f1c2ad838102964b2472b84428c6f1dc4705444585da081408c803f0e92111492e92ff061a45a2222c58b088a18dc3e390ed24b225ea222c4450c6f0c341c6863383c23712222c5ff0b863712176c205023200fc31b8445159615542ab918925fa2b9c0a88383054a0bb4319876a85db128c93784890e961704176474b894649bc244808f0d9e18ec2ed897a888b18dc1028119007e388c22283bd07761d0c03b871f09464862222c03f0232388c2228637072e10843a586f1004223f492c889d0b4e195c7d285ce8e9700fc08c8e230e96242c01f81191c46135455c879b0e211d2e01f81191c46176c28b879b17fd18de08c803f0e9218dc8c4826f1ab118de01f811915b218dc3788043008241fc2ad8d45071518de31b803f02322b64974874b121743b44bd438b8c7e0e2c388474b8aa60e3c187897a8c6f00fc08c8ad9088b08142ff81191eba43b444e86051136)))) (q (q (q (ReplayFast.packedGroup 6 0xc1c7229176a4f724444588909176606e409285a3093243a248ac5bf122949be2bf8581151e32fc559420f841e1adc0cb526184de01da92dcb7d1e9d47fe01e803b0bf145fe338917704de0eec55688c3113a17041868ad9041a42541c9819f002d45de4679188a2cf0f3c3a9510d890612d268fc2e31a3d22160318ab3110a2a3c27981890b4134ee2108d3b007d423e65f802ea0fb10cc33085ce9e3306dc2d14e7b89863a92644c4c7081a11425fdc6b51e31176607b81148aa73304536438786a60d544f242d38d5628ba0b4c38714fa0b4c63585530b7219dc0b485ed146e079458b8a248aa70e1c2a98a47043e29cc2d785d914f21a6453e89ad12e2289496e8c3f1212243c4898bb715aa1e646af8ab1089a2fec51b8c8d1d6a0bf41cc81c11f7e3f7c05a8c8897f70e1c53e81690c8639ea2a9c3870bb229e450882e914fa29cc34c8a25187e243c6e886dd0c86154a2ecc38705a61804340855382d249121c3cc6b05a60e1c33b85b90bda176433b8552870f0e1c5378bfb1466176453a9271079a3704496892b125e24cc697883b1ba21e6464d8cc1144227644d2896905fa348c1cc8ee506de0adc0e482590426290c5958ff9089e04c2729cdc1145130165368f010db50e1e2ec927117f60b4c61788d3125a399c60283870aee4a043218b830b5e187c2b384670aa90e1e72983869f6737045094e5397f6176460283c71cce15dc1698c6b0ef21d0c46782011ca617b21c3c5d917f60b4c9388e93070e3a7c930929b072e243c48389131ba22cfc3cc8dc113fe0ba46ee8fa38b320ffa5fdc5d905a605a45c183bd070d226e46a892e8bb30b4c34081690c0231ac2ec8005129a26244de8a33142627fc5138a2f1d263a7c35585af1212243c4838bb5176e2b542bb85810afe24ec76491df151e112c2268bcf1dc21e042f6830103ca23e405a83228bb31a042dc85ed11361d0c72482a5119d0b4e1698a7f0bb228dc53e924f14490b4e16985d914f62fec4958b7d02593a862ae81751ce52fee1698bfb0bb228cc7928a749c270e7c70940fd81fa01026d1ca770d424a143a94b359996131c4778d2f12752066006881885a71c542ec8bfb05a6368c2dc83cd120e2cfc3a98b3505fa3e026d1c5b918d628d438a890916fa1c44184830b111a304c8b44b35920e2cfc3a98f811d4224245be8ba7074a39943218da285a717645fd8b351f460b4c1a48a2285a717645fd8b350e2a49c41e682d29f4749c48b34e538e1e49ec084862e966b28d45138a31145e1c5459a8bc69c9705242ab4bfb8bb218045fd89d69b4720f4496836f0ea6094c6d14bfb8bb218045fd4e35874a0bf41b74ce790ea3f2a635c5e1007d044e1a58112981b1cc449084f11f6530169388752966f37445e345d982d217646e2493da2ba155a1e1d25b15950d5e8bb8a9682df163c8864169807e05a41ab85b90bda05bc44d91690786233c7ee83bd00ee120c87692e6878716e41528e5307863f7244dc5b90c021bb4482863a82df05bc3a1435786ae05a449e91f88aa747e42a988ce8bbb0f6c8bf4553854a0e1a1abc6011b8a1c3c2dd85bd06ae239c0a98c050aa6069c1ec8589233d154e82d8c6a86af37142de85bb0e1e18041ab915714de30142bb8d430416470c1ed83d90b1200521abcdc50bba16f42dd870f02d2180401f8e93166e15dc2c4889b0e861d2437b83bd077601dc25a8553181a31ac1ed835698d70e5484791c2981b339c46e489b919e15842a783bb20b6392c74f92671212243c4838911002a2d3c56a8b3f1162226a59bc5bd0b761c3c59b8c0d15961d242ab8d4900860df41a04c0d98ba15945728ee0966f02444abc1530aba20545e748c3861e31aa44dc8dd1166221c424889b114a23fc49d8cc112b60f440b091fe8d9f0c1c1c94169807e05a460685b90d9e38d44ab916911ce49bc4618b372436069c8cf4e359f46230c59b921b034e3eea367c5b9061a222413b8e350906122431d81ff00ee1b3c0a5921b18793e8e8b4926f11e5255e60685b902d2255c46191f309162cdc1e3921b034e005c9324b37918647cc24585530a9a120c61e8b3725e5255e38a8c0d0b7205a401f8907167e3e8c8b4926f20fa23f49738a7704ee07fc24186a1231201dc3a983c712ad41f601f8169181a3e8c4848b7d0b7245a493792e720fa120c244827703fe18ec8c480770d9e486c4ab526f861e054c6b78acb0aba394c90d8483091201dc9378014a0fb00fc83e91698916107c31c84db23e538d6444827703c6122431d82d50d9d30360b48e351819394661287529c6b05a46e291690e1e49c47288a7514f629bc8ab8d6f078e38d43a94e518e1e49c493d8e511add49ee2de8e018b7638028b4c57722d111fe2ab8555029611fc03b517d8896357a6b7c1531596416c1c7855d22ba05fc4b7c4a50ae905a601f860102d225bc2dc820d212a467c0a883db187a35ba4b7c1690b7242541068601007e30144b78fbb02a2069c61e81a71adf17b44828d6f040525be60281690c0200fc2dc9095041a25bc556863b0c7e1a5c2a9917d034e0c1c1ca517d8aee005c00a8f8922fa226a937c1a324dd3eee00a8fbaa4df05f406450958d7e425292cc52f020214e2823d047040548de00c8e7720e5083624486bd0c7105a61068a470c0229cc0b48c04a163457439a859d0502) (ReplayFast.packedGroup 6 0x87c36984f304da18442d388df167a2a2c514924f142d2d0e0f692d49517169c48d843119ae1c540148909121e241c5d98b4f16fa496c4368ad5167e31d47ca91ff0eaa198c54590bf14252cf64a8898d1382289c50a87151212241c5be925b167e40f472092b689e713cc53487151212241c5be8b3f0ea21d5434b83c71a364bcc44e85bf0916304c31c44f38c22087c36985a709e6237e52288df14a513ce2d386d30e2a2424487890712222e9c5d98b7d24b62b5459f88b117ca447c8ff8be90eaa3aec2798b43142e2cf4820802e96872cfc3aa8be91766169c66b8b4318e913ce2798a3896870a4494d4a8b9c8207b46418f1f11f2210618c850c84e73b5c51641079cde28a2069c1690a76034c4d289d914ce290c53d85a7020e29bc32686ab144209cc51992191cca10bc212891f1242246469788d5167e326c30f8753098e339c239427394de0edc35585a7148627644d2896906c639fc462892b193633043a984c7057a065404287b1102e09ca1dbc51515164102139c64d20aa45bc31083b711a6320c3168fcc820f034c53d857725ce44745108b4314660bf4083915d127a32dc2aa812f0906122403b814502923eec47986bf05e209cc98883a9078e190c4204107946628840b48a670b4e4b9c52180710cea0bcc01f812d123e18b46978fcd19fa247c41889230b0215fc14082fd074a27644d289690aee316c79982251c7a035c0da805106860c943db81e5025e091c2ae8b850432085c0458815020e23ca5a1c57725be19d45a14c5b99063b343d886b724d50dce21885a718b6317c33192751ec6247c48c862d105e34bc41c8372a4eb10c42d3892d125618b44178d2f10760dce5868509122e13ec0e081c3032e1d3c2648373031e3e3288ec0d314a229ec521816914ce27644d2896914422aa621885a70afe160462d8c5f223a198c48f862d105e2aa288ec5a72082390464187b10d6e48cc462892b223948ce2188bb3169e2aa2658c5110a1203746584f638afe16047b190bf190648cc3a94c5784de230c0fd88f281a705a4973821f0a76034c7688c57139a26647678a3d24ea298a62bc0d302d23b44973821f0a76315c4d489dd14e229147f792758e2a3ca6484890f120e1ecc56a8b3f198224ec4ad82bd098e240422681950f6a21d45958c8f0392084a62bc0d30e2a241c59f890f15aa24245be8e7f13a226744b0925b223e2874820857f0b024b2a121c091091d034e0b480d30c86090c62b8a688487034c62686750c8615dc0b4824322ba24f42aa817118c33d7429042438e2a24245d98b7d0e623182069c24301a605a41364243848600fc308857725ce087c36992611e52291452985a711bf335c38a89091766318414888de9f1b1c2c27e89170382070c0cb874f0d6e0ddc1b787ab02ca3e32930d15d127a155424186c90a413ca638a80d31e5249821d4c5c1041a0ea400b519b803e16fc8cd5261929a26244de926087531afc94f424381a605a4121826d94d21c544848b7d24ed090e038803f01a615dc97383a90b4e1c54487890715aa2cfc67e824311fa0424185852f24ea18ba121c5c104da3d0410686970d7e1d4c5b783c7237a090a67ec5bf0916107c67e8d008753034c14087151212243c4838b7d15aa2cfc39a87310cc215fc2c086cf1b160ea44dc8949130a4bb2367c94d142626244de86ce83f707ec13682aa91bf25b44d48a4514a6288c2d3843119ae1c5461481ed1212243c27e84fb0f0a3c7c5a78cc910da237c3ce85110cd2036c98051f7809611928b2c5bf09160a728b1cb89144d442e5c4888c81a715dc0b480d30c8619d496f871512122ecc5be8c1314d231865228c6114a5034e0b480d321af29a438a890916fa306c50d4d6f890605f403b40d3a5ce034c2bb92df04de47dc2bb92df05e601d4140930321ae054c1878d6f0aba12243ba84f50e020f6c8b150d7914a00d4424888711fa15fc2c087151212243c4838b7d24b62b5459f86cf9c824bb2069d2e70aee1c544848b7d121e2b5488591890e2a243c56a85a723fe24245d98be5120e2cfc5be8b4f0aee4c0c367827704ea435c2ba84830aba054c8b288a511fe22cc44388fd252a15fc2c08cd7223e41040f680d2a1af05f40a5855d0912435c87ec30f1ade43f400a46cf8e2a243c56a85a723fe24245d98be50aee4c0c36792b50ae91b3e0a5817f0d9d4c0e2df848b041a425417752b58906222431e86bd0d7e15740a9815116de221c930510b9df232dc565826f21ae17041868f41256a1a5c88550d7a1ae22928fbc5c103f60c348fb53018096126c23252ff8556230c0f281fb19ae22ca97ed06714dd2d0e1838b4325de469c35e86bf1f76054482d893ca34f346c47985bf234d2d0e1ed83d91f76122435e8b430c794bce0a9830f1ade2e141ca92f18b1a09d400a4d1b8b820c3468d52ef861e35ba847c3cf211d4bae1ed83d91f754ba60d8859e98b7198462d907c83e307c4545906aa5cf05a430652dfa2ba4622965ce41153d4b268ae873504de0e5c60352619212243c4838b7d24b62b5459f906b223e49ba8f8d1790ce21d227e3c0051459220600a8fc6897712ec2f944f38b3a166c0c487b1110213cc219849b0b9d39169308e4523e14ade5f48ecd0ea94a9e44084f2a4c30e3c1c6814b24c14a6e5be925b211d4a361e383cd1452)) (q (ReplayFast.packedGroup 6 0x1bbc44e85bf23d1041e467854d0a9e20fa017c2630ce200fc2d3802f0e921d0c29086f70dda05ec38a890f120e2b5459f8cfd221a01dc14d863b0e1e1d541e392c4805f2a2c38a8907167e00bc0834a8b84c61c544838b3f0ce200fc3a887550d2e0f1c5458e45096b120c25a86f70e852a2e387863b06fe1d22131c671119e15342a787151212243c483891117662b5459f88b1107e1d4434b829d0b4a2f948ff8262907f0eec13791b70e1e0e4a069c1fb00a64b9c0b480d30e2a241c59f917f1cde28b2069c47701a50c7618c8c3481a71c544838b3f0eaa034c946802f8e2a241c59f87550ea21adc5f489111162169c4878ad523fe24245d98be51cde289c63a8cd7052200ba069c5a701a5098e46782810ea21d545f486b722da00be75d8f0b1e2200ba0fdc16903f6299c02985770ce24b9c1318cb70aae1554241881522021bb494e83a911e6030c2974263948615dc23b8a51086227644d28969043e14ec46782810afe16042088a3304c60f342d38753125a24ac316882f1a5e20ec2e985110a12065c05a870b09f63e340e08789063a03743f18f6884c715dc467847714a2290c2c0857f0502169c21889d9134a25a4308872f043e1b4c3a786b70f561e3c0428a8f0fc61f14471881710560bac131883d107e18b441788b10ba6173c28885090cd202d47bc805f024a07b40dc80de84c710445198281148611dc5288431134a25a4308853b14420bf41cc86cf06de213413180070732348c1fd81b702751b3e5d9887d2166174a208c2f30ce24c0c1dd8c5683f705a402992e703f61c54484883b0d9e15dc8bf8a2d14364a2420846cf8aee45fc516871512261e644838b3f0d9e1e1e94487528d9f233c14085810afe26644e6821f0da61d3c35b808510560bac50d86c987320d241fb44778ce200fc2b085570aaa1d2465b87430a42120c37686c9253a0eec8fd41fb8ce200fc0fd410f8f8221fc08741fb8aee07ec2b085570a3614842998df083f715dc2d38715121e2b548ff890917662f944838b3f10da07ec23b86cf0aee1c540fd85a701a6243c56a91ff12122ecc436883b0c221cbc369874f09921adc2c087870862335c63a8f9505221eac3c78a8f0f8a238c08747878aae04bc5148d23142d11de38a81fb0aee169c069890f15aa47fc4848bb317ca241c59f886d0ace33f423b86cf8ea617cc0cb8195057a131c946843119ae3e5461481c1214d11de4678715122222c433886110d2e132435b8f410b0211dc281c0a3013e168a23bc8cf0502169c38a890f15aa47fc4848bb310da241c39786d30a761eac3c78a8f0f8a238c0878a2911fe02b450b82fd11f2140c212844d0b9e117c2758668821f169c38a890f15aa47fc4848bb317ca2444458886d169e10c466b8c751852144433484fd1ef2017c275812503da119408780de83f715dc2d380d3121e2b548ff89091076241c30889c11472289c2bf858103f6285417e88f908221d3c1e985f30f1e219464444118aae04bc69141fb944e241c59f88cf03f645b43a941fb850216042bf89c10b4e243c56a91ff12122ecc5f289070e5e1b4c35b878f151e21944718a1505fa23e46448f7917b2070489485d3093a19a2069c671260645dc1dd82f304de07ec97f88c311fd014e0b480d300a6104453392fd14f5104602980d302d21d2c0b484111da22f443a8875517d21aac35b89d1133a258451f871512122e9c5be8b3d0cc633bc147873288233fbc6a740538822014c0698fa484db0c243c3405384da10440b48a670b4e304c4968d2f0c5a34ec23b805325e623cc62d86ce80a74b9c0b4826d082229ec609892b16fa299c2d3892d1a5e18b469d847719ce014c35e86bf1f76069c8e84053878e4b9c0b4826d082229ec609892b16fa299c2d3892d1a5e18b469d847719ce2a2c4798153159641d48768b8524ca120c27a82f12446014c5104ce7a2ba1cd433a82f3072e315a609c41104da034c3a887550d2e0f1c97986cf9a36469c4798675189a122c8ae90628823034c0b484110e2a241c59f8755251205a42088a6901a628f41368715120e2cfc3aa83c70ea21a5c4848b7d133227344ae89111162414c68d92f318262272208cbd10822034c38a890f15aa24245be8755250a2fa492d88851f5641041e886ce910b39bc509441197a209b406984110b4e1c54484890f17662b5469d84771109316e61e86e702a20ea2545c5c104ee2bec1868d2d0c761224038864325be2c2c2c681e501364882442c7510eaa1a5c1e38d1b25e623f223bc48b19fa052c2b1855a8823104413680d302d21d443aa8697078e1c54484890f12222e9c5be8ad511622a2c23b8884982716fc2458cb721924a2a442c755078e4bcc3a8869716fa3aec5d98d1b0582169c5f291ff17d222148208b3d9baa0f443d84a8ba2ba19d49644885a3fe3aec45290b10916418c67e4477807e3d748318c4c8823291406986d3142a1c54484890716fa496c59f90411c8225444e0898d17d21d4435b8715177e2212136c61101a605a429d826d12d226944ec8a67148629ec52885a712362884208892b0ea21d5434b847711bf39bc51944f38432022a23bc3c714a229ec5218c5f0c8613ca208c4310b4e2ecc5be8b0d20fa410472081ed19061ea44398f1f08ee21f41808785089a1042279d2f3234d09b6069816925ce) (ReplayFast.packedGroup 6 0xe5c53e8a2525ba0bf438b8fbf1212032c5d98bb71a76458429080d2922f20fc23b83bd0776453c01788cf1596239c8bc81690aae15546dc838306fa0544306847b0dda1be4988919e88ef20fc23b891712cf25bc3a34917805e05a453585a70d9f29f42b088cf0502034e52a8715121e21b44848bb7169e28dc4d6897113c2289496e839905fa3e0c48e8c8d1e6e2b5c36f81ed148e1b3c0698cb088ef20fc0178a7d02d211dc4b392dd122e303c4b7c6f30e91245e52a8a7d14e61c5c4848bb314d6289428a85a7135a25c44f0891692cf00bc539816914d6169c53e89ad12e227842b088cf14aa0a0438a8909144a245e8ed8a468f0f10c452344778ce21e1c46784770dda1d1246fc20b16512226003830303864b6a41fc02f0ddd1e1e5658cb711ce09dc1868ad90726067c0a58c4d07511bbe3778a7c8e9730bc53e46ef9ba629fa2edc55d02fa25ba25ac30d072511de13793031e82230c473441180a623121cdc2cf071d098e17e88f8842b099c1c641078ac2303c052d1010e862ec46f2817323ad022662686bf1d11014e5d98bb71d1a21f2017c16900a600bc0448a6f014a15840838577190a24cc3cc858d03f628cc10a803f1efe1bcc6ab8967181d085628d853313ee401451041fb8ac240cc379803f0e92146c29083bd0a6603b408dcc39021f0c3c388410780a602942b0808925ce05a42ab85551b723d7440a86f30a4205c42ed85610aae148405f87490a3615540a883bb22f20df46f8847f08f6046c09088f31f76085419f40a5805e02245378a4302d2299c7688a51086202942bb8c851a8624b4316882f195a2c345ba81c10ca227644d28969020d02960b492e7005e02245218a6714a210c453789d9134a25a4768821f014a28cc087892d125618b46978cad161a2dd464d8cc103821944226923303ee245c3f98f8510f9043e6fa8a32814b05a49738053005e0224052410799622882052ca5114860294533843114de27644d28969043e155440a8a21021e480c0fa8106821f0f1c183915b178102965288a6f1486299c4ec89a512d2087c4678281020e0f1c1e68a33014a153c2c4858d15c63eea083c4311da2256c901892d125618b44178d2f195a142466092330382245a052c56522f2233c1e3830722b6416c1c685390aa23624293408982d200bc02980a50aee1d2c94885771da21cbc369810f0ac240cc379803f0e9214841cb91790196124438a8907167e041c38a891111623aec4838b3f121e2b544848bb7176632145f291ff143a0d2480c803311160c043aa875117d20f441e78089151e0e6c874410f9da21c542bb8907167e041c48888b1121e2b544848bb3190a2f948ff89d1149a07ec66b4107990a28fa052c02f00a64b9c0b4810f014a041c5318715120e2cfc944895a820f0d8c38a8a63147a3b3c4e68ed10a76242448789070f662b5459f8cc1127632144ad82bd098e1134480881110ea1554647846720aa0a1c30f40a5805e02940b492e700a6043c768821f0a76098c08386ab0822155c91a8db90a421c54379817123f6243c48389130e923b5489a8ad5167e1e641cb91ff198232141058f29067e027c050834307fd104629d87150d56243c483886d15aa2cfc8ff84111909041e131802f014a05a49738053021e041c2ab92350aaa148440a817123f63b545b641079da2087c5268cd70e2a24244838bb3167e31d41488e670a76041a131c02f147e02948b6925e814b014c0b492e7005e043c56580a50aae15546dc81510de61bb437c8749077645e41c1837d0e2a11fc23d8907167e321446e9311002d07ee63a829103f50296029816925ce00bc0878acb1da202942ab855502963d7428d85210a6603b2052c21f0a76029438a890f10da2b548ff82630d56104679489c508623e52131c9091766293466b8c750522041a052c98d0e2a243c4838ad5167e0292087ced1043e14ec467856105021c544838b3f04c6043c139cecf0f0d043e48888b1120e2cfc4878ad50e5e087c369853b23fe041c75d8c850eaa2fa451f8a4d145e043c7e542638e2a241c59f890f15aa24243d98ed106c6098c4e68ecf147a298c3a992090be632142bf82bd089a2404408887520aa323a131c9111162241c59f890f15aa24245d98be523fe041c75d8c85147e29340fdcf0b24662872083c90f15aa241c59f91ff014a041c52689c503f5041e4878ad523fe24245d98be510da10c47ca8c290e16041c0fdc6ab1e51041e5a784310a22287491980db0d9e034e275879f23ed02964e08a3f1472256c49d8cc10afe160415e878f10ca1144644842b185100be029872f0da605a43088671007e07ec0178a671486169c06981071466098c139892d125624c44998d2f107622c43cc8a21082229443a48c470e8614841e68d230dda05ec097807719fa40147a088f313ee4afc18580a4882318b42188b0d0b9e0a444d2896905fa07b440f8f1f11b63c2c3344273820e237a131c56104c62942083c671007e041c25a8671020e45ea069d2e7005e290c0b48a6703f6014c23b8a5101a628cc13188df125620ec2ab812f14420f346914263886227644b486110e5e1b4c46782811cde24b44958931105e332445885111e1616740b38ed881a710448bb402f83f6014c973816901a600bc1398671007e041c8f8807300ea120c88690ed1112))) (q (q (ReplayFast.packedGroup 6 0x1b1490e8a71193a353c894861f04261f3c7524e4f8ece0b5c7274eaf80de34ac0174e458de601bc01787670ec60b5c38a890916fa391436291b307ca3aba0ccc199034604aa757c731002a005c843889c9c6b120c8f547cf900221ea379c06f0ef50296259855480df00bc2c5802f1d4e00bc2c58eaf005e01bc56e8f2680df3abc0178edb1d5e00bc7938eaf014a1bcc1068a6f096e1f3c0178a7b146629443008a0d13b226944b4806f078e28845c489250f32246441c891f106220bc71a82fd1f060d1474c882921c2097412f8f728f9f00bc3e7876f020d1f3e757802f0f9e3c9e793806f07ca3eea793c3e300dd1f3e01786c1096e3abc53d80a50c0228345198a430e9a14ec70e83c7044a27dc0dc83511f82012442788530faa22c408b81150b3a064c057858701f61f3c4534eaf805e162c7578f269f0b0f84977808c841b16e41064f27805e162c7934f69a5a62422793c0a518d600bc79386810ede1bc466d8ce115ba233c2b2856705420a9427a85ed0e0216ec361806f19ca123c8454f27805e01bc0178f271bc93d8e252855c9e831aec3378eba9e4f02943008c6b005e1bcc3768f270e2a24244878913176e2b543cc8ebb18aa25b44d489dd146a29c45298a0f0b5e477c1f283e316de12dc5118f2b86a6323479588291e6e079c79e4f27878e02943008c55146a283c1a9871d12261e647da8f25a006288a766c5570a42067c8fd427f8b7a09fa75dc5b9243618ec05585ec9bfb233c3449036814b00bc2c5802f1d4e029248bc489122d0296052802f1d763b3403791b91bf93b36052802f1d761dbc76646f18ede1bc276dcecd00dd3aee0528a67005e3aec6f286ed1c3a29ec5288a33073e27644d28969078e290c182c5a70e6a247c316907d123220e44178431161a317c28485110cc61c2c27d837106de058c0e183049d7702940178ebb1d9a01bc6fe8ed78d861d92766c3e507c605bc7dd4ebb805e1bb470e8ebb014a29ec5338a33073e329c5be802f0ebe0f1c7668a329d7700bc2c580a514de3aec01786bb014a28cc70e83c71d9b28844269003044a27da75dca331e4e29ea746c30707ba46348a94e89802e006444e40a5805e02946f24e658d2e463a052c02f0b16029272ac54f242d029601786ed231e00bc0528de499cb49fc00c8ce48dcf1d8c3738cda9c9f0f945b74e4596fa49f26f2c58b1d1205bc0378da18d8648dc37cc58b0753068c0cf8fda814b00bc2c5802f0ede1bcc01f86f907523b4438a890917662df46d08de524fa25b44d489dd14d2288c5388a53195a02945224de58aae14848fd819f00dd368641d8bb716fa2ecc1e0927d12da26a44ee8a69146a288c5388399191a0bf428a81e51bca476c529915d0556094c1b783c700dd367e1ef8d1b011d0ea61d4802f0d763a32472c90916fa42b44848b7d1526284a3f8ce450aad0ea601786bb1d1200bc2c58d9f0dee0ea401f802f0d761fc465b8557221a39523f8cd9f005e183410f876f0dee0ea435d915d1e82368476b8715121e2b544848b7d120e141430886d30e9a14ec73284b71c9e0834225841b008a169405685f30bf20afc35c88e911ca2004109800b03961fc447c4e65802a00647324da1805e0f8c6d04e55a53a39168fd85209b3f00bc55cc58b07ba36821d4c02f0d760ea474446f18d761d8a1d4c02f0752162c03742ed8b7e122c17643a9805e1bc41f283a88de300bc3af86f10ede2ae438a890916fa0f8c72a4ab98e2a24245be86bb1df2367c0bb8e65228244fc24185510c7601dc387817d1d991bc601786f10ede2ae2378c02f0de22ae635d8e888de31aec38a890915723d8c68d8f251c8a052c75d827500de163c2c886f100323b6c5b74f258d76346c72c8c0704ea01bc2c78591003200547924f6387be0f843af83a926063d8c1e18f249ec73964792830f1e5323243884f259db623f2464c1531192230a76dc79111492ae635d826f0c7618f42448ab907be0f847c4879116dd3b5e1f2806e9b3f17046cf863a9d9b03240d183e323253aee31d870f07293abe0178ea787ba01ba72accb700de39948988e5495732ae40374e8d8de63a262c587629ccb442c47e4e45807e1aec03b8483221a49a437b87649beb0f8490f8019002a23fa6f2d163148936262bb8d1d1ef5353e56a8dd10d4a065c15886dc92eb1a9436a8975151d342606a86de99fb19646584ce7a52e1482667cea708a1326e667895a98b70d1c5d98b4f176e33245858c771f061b7c62bc70b1d312f962d38be4985f2a6c2b38c1395761d1a5f2cb0b0dbe173a5e0c56522f21d125b6c6452612350c5c7892d04160b6c3168d09048d2cf67578eda95c7054c0484a8b8e16142a4b7c5650e85259e15282a1048d251e54d8748922f0a7496f483f8632174a0f1c6cb04da25ea0b4c27703c500be01781690c0d07ee4f48f2513e9034e4f48b8913f102965d98b0d03ea48ca017c02f107e05a453e80d30ac2259c1cb80a50de61bdc01f8a2525ba406417e8a3722f244340fd40a58ac20292069c02f25ce291c10f80d30aee05a453585a714fa26b44b889e114aa10c466b87151212243c4888bb310da22c463a8f111e160a4464187a90f4228940f68f1f186a035406d89468d9f02d4070447789fa037a182cc831e3e0c1455740d3805e05a453585a7107e11dc48b86cf146e) (ReplayFast.packedGroup 6 0xf948968ba11ef52bde48c8839124223545148a1715ee348c2338fb695ef292c57b8a4c99cb02dc6104b11946a294c53f9285144648345dd835f13f10dce1af89fa86cf02dc1b3872d06e62c445094373816e0d9c672872c86cf14d41b38a2d0dce284a1b3c5350a7645343738367000a28545128a23129226144dc821f06e63e1a771c2fd13652c465888ce5146a0ca448f882f17423db44f44ce586b60012588ca2924a60d7c1b346e78dce28a451a89e906522aa65ef8ba08dcf0d9c3738a7f250a2c42373c2fd0652247c41787bb136625f44f589b113f62aa47c3436794a629544f68a17065214f480241fb8b4e339208ec4b309561c1205bc11d016e07ec1b385610e3e14742ab851b02e200fc54d92aa83f7047437385ff1cfa07ea373c1fb0dce04743028e7c99cb10c47c646e78dce182a3a0ca1b0c8a2872392d207149d09ce3b383e505ae0f1c13986c5225a46cc90a80151ef62eec47f46e7816e04740fd8ca90eda1d9c16b86f115ba1b9c2b2856707ca33920fdc0b7023a07ec3018c6b12de1c9438f8e490d1636e42b388cf0e820a9479690770bda1c3c2dd808722392c765128a471422262c4fd41fb823a2c741ad8ee3016e3db44b7871f1b72233c0fd914d945a286c5358a4b13e244c61e68bba83f707ec808ca25148e29544fd9007886213c406d81b9178507ee3508f9900a207ec7e5ca2712cf28548b68bbb13d507ee35085a70da610c471086430e8a259c1058bd7118a2b545a7892f0a223ecc06d81fa9f3328a450b8f9920123702771c11d163a18145278a65143e28c453c8a41023a3b8c06d8f53200e226258ec11d1eda2c747e34f8d9042142258ec5a7000a43e451489ff144e3d244f4843113161c2c5ab41e38c8a2c7205bc0b71cfa078a49ac7630d8a393a139c7670ec6319c1f2827283c70474182811d03c6180c05b89349c27384c4fe4935a1f224d4001924b0b7239ac38883090616223249ad2550b7239ac49a41e3823a0c140f1481983da20620f1d01103c539f67e5811c8153293c0548a2883c702dc59b81e3196e02dc8988bcf996e155438888150b8214bc5e7804083c7078c05b8b37a43a495473e87311f1a24845328a3d166e298a8a4ca770d4229fa89aca3514a629fc892c9f914464a145dd41e3823a449405b835b03c544c6184830b12f5078e77c86952336078c89885c112f62f3c40a8c5d09b64502898c711243646f493692369d8b3b1450d469589661a52892c0b7242544760468091011e3392886d2710d3229ca604cc090be5427e350909ea023047405b8fcb92de1c7c37cc7670c0e1d8c37c8c9f05ae48da7c6d25507d24aa462f8a409d1340443984c15802a3a22139c6c5228502de139811d183a181492280b7023a28d41398c1d0c0a001205bc0b7023a17fc1398c1d0c0a25bc29a8005129a26f44c48a2714263d244f48329170f40bc48f496f9f9614a205bc11d0bfe18145038a2d023a49dc4928799016e3db44f8427384e60474182cb051f1a461a139c11d12de1814906811d0bfe25bc915910d1da249f448f89190c5a34bc59f8c1523fe09cc1828a3f22da256a182cc63145e27445c39281060944365298a29149a292c52a8b910c9a427a864c2fb10f93f2e2938f8d902a08ea757ca3f0d56291a6f2cecf14d52e4652686ab14a925be08e87711bc9181e3b186070ecd1a2e345896e823f2b747dd411d805e01bc08f811d1d5e3b6c7c646079db62e4211dc5552292157208ec11f0c0e31ac037802f1f9608ec8e790b31db61b345c889df05a20b2c3b3811d119e1cfc39d8201055508ee037811f04753f2e037860e823f181c635806f023e3f2c307411f805e047c75786c50d8e3eec037802f0df2465a85fcc5b1fb71f4c65d4f27996e4ab42ab4d0981ba34226bbc7cf0dba2bc4475460985c21a946bb411f80de047c30745e3991a2872122ca29142632ec4f4411f8c1201bc7ed860718d609148e790b31e4e155426b86cd13be0b2c08ec02f0aaa20542ab8f4b1dba3b5429c811f023a05cc12385e30e913c9e01786091fb6181c6358245119e159434682011e4e17b2845c4d7091d3c9e76d8f269bcf379c9368073091d09fe0dc89f2848b01bc3048fdb0477181c017908b047615541228f4a847700bc11d860e848b3874853810906663f4c56f804084771d8c39f873b0aca233c70e8c6b040217b4933870f0b7a3c9c916827f247e091411d8525067942ce2b087f0a163293c50f8cbb13e9429e1f1876aa1171be470e5087943637348928a1ea0eb0d544f34fdb80de3f6c30750639fba155c152905382e601da81ecf89191a450a7edc6090c0e31ac7e5ce45119e3f741df81730aad2c4e1fb83f9055e06145894fc188962452303c06f0c0d3ed62d38a1a9f570e6450f441f89b6135c20f80909f4b2df49284edb89b64532619c0c31866157425285568c133abc03786091db63e365c89197005d3c9e2dd8c5d091e452a76dceaf09b645340174e6b996e3be47504609805e1824635806f0c1e39ac75786c70d8a391401792370df23a8422a925906d13a862458cb71d42466a735d2611c8b080479647cf8b5e39aa379c489053909fe79685ed04fe0aaa304c6f300de182410f802f1c8a29dc53487151212243c5d987b31ba234ac34b8f211c9e29a42d38ad50d2e065c53b853b096e)) (q (ReplayFast.packedGroup 6 0x6400b88b2a1bb005c47f50d38d322932862c5b90cde486a842c7731c1141de1cc82fd18ca24744f250318ee23822063c5ff018d40467c18be49f83235440e432599061ea455787f701aa0c84192834503f13ede1e58d229f673a8c7d28ab31f5f03742854fa58cb607d45854f9994f6179453347a78d661e9a7c6d28f0a4d056e00d815a810f006c0434f758b1a490a725c09f1c95379e0d38de69e5b13e42a540bb860202ea771c6d32219041618581049d6f0c2c89c4dcfa3b2373a5f8c34717e13a960db90dc973b13245ce4e7b82a643f2738c0a11f5d056e8b5815a810f0c2c0434e6b80324212725c02521a5379e04991be842316cc10845198a324aaa6d0c5af23bd367e2c5914a814f0bf405340bb89fa02ea044c0710111362e3638d9e9aef16cc8f14d6985fa4a8a0bbc177196d34b62e08d2c9a93158428d4d21892a39ea672c0972275309e24a8ea487030e049574b59882a2d62032c2a900c9308e17e90791b152d362f785eb170616ec2de85671c96237258ec6771ee92bce0d8859c84231a9410885f495871a947ef85f492831a8c54746f9830a04ea2fbc3cf21890836337820c849702c496a4099a0f20ca2023c0b7008e1be404c824b12de179429a914d0bee09f44a08a2913d2284c8038a269557036c2188bc292cf48c47a549418df2011c04c80b7049625bc29a85f704fa17948a686a11f32259c1e686a109e21d4c4a089311ad2279a4a0c6a10b4e388432c865b08621d4c5a6892d12561f647ca8ebd24651a3e50a900513d517de12580b7008e1be404c85e512de14d4579914c8bcb16e433b85e70bee17a213ecc231461026604c853512dd05561e68dc11586348a04cc099008e092c37c857102aa155c2aa84671e9603dc76a80c3021601c40b98d490e921c44321830906660cd46f3827d1fa60b6416d85e524e225043478a309283308c938868f8d1e1d4c496892b0faa1ecc3e7890a8d1f35dc94045e594aa27ec5398a79144a1f3c8e68cba894f10742e141558132011c37c85570aaa355c25380711daa055429780952205129e253874902e60efa253c4a70d1d02667b689410bca011c39d88cf0df2092c05b8b1d03ca08040028a29142628c44f489ff0372036c1748a27013234824a0cf6d0496011c8a68ed1119e0a0437c8af324e225045148aab146125069388c231da23e644a087411c4228524a0c2fd07323704496892b106231944d8894112fa27cc8ed89ea98470f343924b1d963a17a22f2c24b0df2011c05b872906b636e42b28567119e17947248b83054a309c58ec5ef0b763122588c3cd19352bce8088a7895df2c745354aab945e289c4bfc6451c411be60238773016e0ea46dc40c78ee6392434080c70e8616ec46782a505422a0c8f78704875315942b388cf17621d141b3c2a104e71c1426884f48497011c3b686f90dd6011a063c68b0d02309a054c7dd0275011e0548367018e011c391896e818f092c529404784e6011c05b87270a6a02a41a188330b7239ac3888afd018e07940eb888d00462292139c0b70e4e14d41b3876304e6181a1b3c0a9008e02dc34883670ee20ea21b3c0b7008e1a4405483430e4e14d40b78367106628d48928a5290670d9c40c8a2913da29341cf83cd0372326a0b7c7630ece05bc6d043a9962202a47b6835b06ce43e4001881914510d9e1d48a54818f031c0628b8520e502a602380b70e521cb429a836701521ddc34883a91032449451a481987520ca448f8919124a20bc59f879924021aac7d98c23174227a21d4ca2514fe28dc77189fa81530d9c02380b70e521cb429a80510ee2206451a8a2314ee27e4522839905fa2eec06d81b909e231941e38833106a1dac6e88bad0d2e3b6c1d486e3188a02a416d8a0f13be093a40cc0b70e521dc41b3872d0a6a0ea47d288ed103249221d4c0470b7239ac4e58711061225fc936808f0751206692382fd136639c21b3c047016e1ca4396853514a628a450b89ed073e06e41a383670eee295434883cd193629321b3ca531452011c05b872d0a6a27b4394877106cd1a4634885b90cde179c2f482dda4ae0b72348c5b90cde179c2f49257040207f413c45f7a4ae107e95c80ab0c7d0d9e1b385b91cd61c44184830b11fd0d9e50b834703720bf41cf8a4f132225545268e151f4a191c34c8af304ba096442688ab014e20a406b8a810b4502a604a91cf0ed6067c8ea85570aba3be42528691091e16ec2f3402d869600b2023caef0152294c023824b944629dc51a8eb707320bf41a181b901b60c845db835b109a2aac507404786ce2bbc05480b70e5a14d44fc8a3514460e6417e8a6914ee169c52980b71776036c0dc8347078e0c843b58833106a2edc34b8ad5175a213465d811707fe03dc02382db05d20cec19f8a0f0e1e092c185820b0432354420f897f0bee3f0436640a995de20647b68ce501513b164d989e88153292c1ad80a890332bbc4b78535103233966728a2d14363b8c4f84ce599ca247c9588dcb22c53396316882f1d8a2e844fa8d3713d52066577853b145225544c88a4b142e293c1cf86570b4e2a5417e8ce5123e27b43168831103e0d1c8188b9b0b9e101c40c4af78632142a577c3670ee205bc5778e4f06ce1dc43b3816f15de1b0c05b87290d2e307457b927c87530ea491b4af7878e247c4178af706ba) (ReplayFast.packedGroup 6 0xb661ad810f0086011c2c685890aee154429a852300a2278c30182d893c72aac10c89e3067d2aae045824c8aa30d6c021810f008e15dc72f8ed10aa249c4984892d1a5e17cc225852b02060b660288551261224c4458914d04fa2db46dc410f8086011c2bb810f05b2182c7a188c7918e245651b8a55144a0bf457748c7a29a09f40028a2713fe3c8c4f442d98086011c2c6858906b60b64279c52309e60cce19e833f0e1e0c2418583e7059e0b5c8b1808e85b30d6c021810f008e16242bb8f750e5a0b648a68333146e295453c89fb148e289417e8399037213c463285a1116220d2199c27d0d42169c3a8892d0c5a34bc69d85f308962454295929906663e3216cc103224a14ac16782d7102a3174320410f808e16242dc86770bca1c448f98c6b061215342f68abf054a3f72021c043021e0b6459b48b384f60e4216cc30705b214d40218dc50b7616f4459815302120324619817d01e915c61ad8e18865f15747b8855685b3010c0878b371b8a046e2dd85bd035e0424648410f8086043c08d82d90aa249c429a8571060e37141978c6d155615dc2c48523118e484c6a1820b068217741ec928b0b852aae6e2830724e2046c7688c09173e03dc297844b18ba106c2f9809115aa0774497834115560f1c4ad4c6d98da293a5cfd271173e36ec52089f5141606e41a88049022a1f4c5d98b0d03e6287a6ddd1031402470450a4b9f94da28fc4f98a091e0210c45cf8ef09813299450389f1147a01240dc835109e23bc460488ef08961f542ecc5d90a5d36e613f8f010b41231e5328a6313e228f40dc84f1179115467248a548a4b09fc27bcf010b450cbe6e2835b198e129c19784df8b121634291808b19e9129e2928c5d083633d410b8090865f0d6c6638dc5060e14d4028852f021639dc197847b083a45e4048821703c209341c9871f0aa236e2197c55509be159427b42d9a3d2043c0218571118e481c16c8a6b14f228445398ee32382289217cca1d14da414450442d9a4e23dd41ec85890aee37141838ed10c163174393872d0a56480c1978dbb24261d4449587b3217a1d241dd82f905b2078425350bd8c861cf485e521394da28fc4f98f23141136ee5328a63147a281c6dd8cfaa40f3714293841b1922078429483070c161d84393872d0e7e0cb41c648c79b8a47a4087804306b6331c7ba85270896106c648826d078e231c52a84471499231e4638e489eeb16242c680171ee9331e18383d9198d231e93885270896106c648826d078e231c5558447888e24ea555ca1d147e09fc4f98f011555231e53188c71275480e467854f0e7e099c1c950ed8e82287a724ced114d629e4523910314e5043e0878dc50b7a16ec38780430a6a22cc61985650ace233c624917917063924461871f053217ba619c153159643b42c48523091e032403980f49797159c4678c491706239e10085ee9167237401088e70122023c04688a1116648dc0dc84f10aee2f262d08bcb1909043e6e285bd0b761c3c0218c9102a6043c2c4858d002a47345e2c153185e04241ec80c9071e05ec07a497b979232ea087c5270a5230cc269855c8087352c08780432259043e6a58bc50e5e043c2df85c112f64bcc0a98b8507b20f6c735486b854a08223b0c527102a1552087cbc51a961cbc3b0886b021e25ea8a5c30f02120f641ed808b06791d86397848b0ec2452c65b855b2516052c13a864105ae3564900c2a9078930de0818c36978b352c8f8804314d2288c53b8c2f13f2036c0dc8bc5148930be1838f6d02060d7477f85890bba00c2021cdc517821c3c021815324022e141c992f11191010e2e085bf0e1e324402180410e460cf25e2c43117892f066178bc0a4031cfc8bc848321d947c61838dc506b6268c2e091eb0d96054c08483db170a47be04d833ca3d70104021833ca3d314d47b681031b8a162462e852aa3bf477c8db51e38876179a410c82118ed45ae13f92f49f0b0f741364b07960e2992253c3830ab6129c3884b0794d22c1c51e4e359c22340a6a8cd511f0a34326a8cd8b002e487c8b54d3d9c6a01da3b0c48b1a7a45a495c87611aa13ec68dc866f1c9a3ec28efc551072134360458e77060e34328edc577231d475e82d827aa3ab306c53f51d1875e22ea8e6c35b1cbd46f627891bc87530ea481951bf860e0ce28decdbf0dc501363ce8c83009a07bc1174ed386b631e46e2820b1da546e62ff8082a36716448d6c3e10ecd469e3b6868b9c921a2c8bc41b5836a167278cc8ad11de1b8c8cd85810afe3c646df519b925a23bc456919b0b413d660f9862d105e3d628cdc75707de1b8a8cbcf19156533d61838cf4a0a341446a95193905e1f544188bf0a31b2cb436d8699141145fe34c916d85c21b725e0cbc10e85431e1f0916a9b17362c1878153218d45ae0a88c3d1f0b024c2c88f8505df122c1774d8b8d8e09d46c585bf22c7122c32043898b1e185424486c5152e157477c8695071218f26fac3df1be9452e77c86949bfb1dcc6fe9032995f0c1c19d8caf068144ee3aa8751078e1a5c68d5139812605442ab855d094a396477c8575072605f473d9139091e007c13d5139891609dc046512da5762952041c5b9010544961ac91aca23b29ac33b8a72a21b31944f846918bfe1a4276bc3e31dad437600a801921b93b5e3b88ed6a2071a644bf50fd802a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x162c2aa8557102a02fc0b8852f0186067473b8e7906ae463c3f88ff31eb907fe2de81ff0bd105c605f858b0aaa20542ab83050a5e030c0ce8e7706ae3f4c26b926d1a56463c56f8f5d216502fe05f858b0aaa025c6f68093058e1fc205fc305017e1dec2c58555012e37b404987f107be1d9a05fc0970b1615546f680930aae3ddc6a487f102e202fc07681210126025c8c789df18f12396472871499bf0f8c8924c919c063f62007c00f0e8d31b6484891316fa1e64069832918d73c9451a4c6594d2288c4e18a0e989f29dc53889bf14d130e65db8b7d24fa489c5344c2f9aba2912610c6451c75305e5be883b1526348c51a4c09861a1a1a5f7c4f50dfd2fae5378a670c9a29ea5e7c23b091e0cbc0398ed4978b06dc1fc4afd837227c21b4c5a9189d0c162c591870a620c141ee8dc508360da2571c34513c9245e3168b9a8b1f163c3628489122e15742df8ae295cf15746ab8f34916703fc01f420395fa3c241018075088116460a883e10b22024c2ab8ae71df222ca4bfc5a912fd2e1e049808d061e2c1a59bcd750ea12c1e8eb83948ceb09bc33a863a9553054c5548aca95cf39642ab4ae580e6395a135c26b07252aa67b18ae493a30e6c73d49578c3e226c3a948c98032005c27948c794aa291c5128a1113f600b453548a58aca45e44678567153609bc8ef48a18e2245dc573867f0e9120ce1ad8cc689bf137c4fc48198b7616f404846e7861e2fba23fcacb04e2099c23f808e8bd716e41378e730c7d137e4fa83e913e10e260c483f8854f17ac15385e685f30bbc0a892ef187a0232177c093012a0bba0b7c35f1cbd011e021858b008e1dc40b740478086162c02388190dce0c1c8c78dc523d21a5c26f8beb106622841c484d7243a2c1c92385551cb20be41d7837904a645ba450c58b07ba1d9c8c789df18ba31e43918edc9067025489c44df8086162c02391e900a2463c34b881907ba4bbc3b386e706b6137c8f8826d198e042c73b921d06ae48fc77c871f05ee09440f28b071616305c76948198b161db43d2c3dd0ecd1b9e021858b008e47f48d3858b07ba37149778e008d2344cc512455192c226744e88a9e8a9b25744cc89cd153d13ce02280410a5d129e081835d23de3bfa1f3c3e71eb50e2e7b08a68818f181408740438716010c27980c7094e18143d240c789e6031c1c580470aee010c3b990851e3649148a68e67000a24b45148a13144e3d644ff44f3818e0e2c023858d0b12010c2a684f30716267c2a8914d0dce43e2279c58d0b1218141ad84f30e5915363b9867122021d14467854d0536022431f83e7011639dc6a240c78716010c2ff80c70d221e94253c38b241a267c25385518a6a15423d2c10f226a129e40c883313da0d1c50b439b87360e4a1d4c7050df60b2c17a438b808637f41d4838b14fe29545128c2f13f62aa48ea438b98420e2c0218dfd07520c1c6e284a7149a27b45018a3914a6285c1a881b9075e326c1e388a10f4a054c0848bc5195d228652983af132227144aa8a4b0e6a07cc5c347a58b7616f447f44a78752129c3d28a15143a318c50d85bb0b7a22945e789568f4b16945888c1b13e6247c59b86ab1a5e16ec2de85f31142112c91644a7860e288c5078a451fde2fac4fc8345009216ec2de88c711fa1f440a98109178a2cfc6a68cae87170ea4021838b094e30845f588c912aa27144c88a4b13da28e450b8e630f49232618389a316da23244508b11179f16342c483071f122f1445248a18b1a16241838f7b178a2282464c307134637145b68bcf1cb223246048b1111412fae52989f917d6288c5348a0f148a30ce385802c98430ea461744a78ee62f021e1c64d14390ea602186050752129c1e191f1245530265b691371e5222925b6c30d1fe92c465548c1a87531dcc1d444df89be0d6c1838cf50a5e3d2c19d82170aba0f6c04d81532475137e1ad8cc709be3dd2253cdc5008618141ad872d23e20f0c61c84a709be14bc07b908523d22c44496892b0faa2df44858b6d149639fc5294b6d973e27e465d8a2289bf0d6c66384de96233714021860506b61cb48f883c31872129c84291e9043e14bc07b8b11149629344f68a3914a6285c3268e7f03720d1c1d787390fa6045422e8ccc96232c4459b8b6d173e247c41787d51742242c6318a1a973f1cc460d84490c9a286a5b6c98d12a2285451e9193215d2cde4f589f318c627c2588cfef13f2288c538875319760f1c3eb9205237d0f0e02180c70785231e4fc8a230372176e06d8116871716e48dc866f24ae42541c5855d0ab64a2c62443c3860e0d6c6e28cc70b7616f48f5815302121b2c06483db22960f0c2c485da8fe73c842d384f1200210c458692d908ca16841108e4a86671fcc0fc427d9426337c4f3410f86be3082021c3330086011c2bb8b370a6a09f459b85350666043c02180470aee2c444634b378666267c0878043008e15dc2a888c704fa2c4690685b90e2243e417d9253000a3b12199c10f0eee010c023858d0b120d6c2b88e6b166e086419985230e552aae0dc82d987322c42087c2d9021e010c0238577155614d413e4aab85b2267c0878043008e15dc2a8827d84fa295453c8a1113f6291c5128ee3009206e406d8ef111ee1f6c1a2811684fb09f49389309125e374400289e3944e3bc44ff455182060d74079c08701e5) (q (ReplayFast.packedGroup 6 0x48dc1f2858b042a232446180b700de17942c582151192230c70e8697246e042c599844b0e2a2b3c484883b0ece18ac62e88150aba18fc09782530e220bec6d4879b1f692b3e5678a2c8c5718ac7af485f90be28c2464c58b042a48dc4648aa91c3a1d9c05b86cd0dd2042c59987690b16085491b810b1666112c5548e1d0d2e3b446d44aa98346067c3798b32918745dc33f826f0776230c5568d7515b213ca464c2150b1601bc5548d7519ea23242c8c1510b22007c1974d7587c2487c00c84f299eb08542c58b4d99ea387258bc4890d8a01bc49a8a990aba3be40a48c4d22812a5e5148b17142d18d63738fbb05de0f8431a8b4c914b0f7430a82f91a1922863b590db0ecd1b9e3628a970ec518d60a88c3d1142023431a86e6914322944504a9789122a5c8bb873b04de18f26b0d18f07ba33d603586cc98b7293c0358add07ca437240cc7111032157214cc29904f5047e8d9811e9033054c40c4bef87560fda5e7c2e70c961b725a6c3e10ed51d060dc89ea897b392c232447f948610c4533421580de011c10a858b07c61d9c3b586c30ef5085610a858b00de024c04b90a707c61b1c4ef8eb71e6a2d3420c858e842b08542c5847f14ea01bc52889d9134a024c04b8d8b07be2aa4537876b1442277c183834101ee040c6e289f722ae32ec53387d30c8a316a10ac58b17de162c67a858b042a1d0425e4b4d812e2f3c10d808e8e83162c5f78740921728546e38a1a90bf28a45168dc7144d1d0604b80930b1608541f190a713be3adc79a8ded016e1c54484890f10be2edc56a8a2f0e822d340f285e28e83429c34b806f1da21d0242fc58b214e1a5c037890f15aa16bc3a0c5f30896163e7348b32842b162c67a821507be4b4210ac3df0b16362c1b182ad0126025c037847f10be463c18387670d2e277c168821518f20d04373873f077a0eec1a180f7229e023c0df87191212243c4888bb3169e1ecc6e88ad5175a1c44081855523fa16945dc890b21620d8423391ff0bea3a0c10f82130ff63de4408858f19763ecc4f8458f9ba2286c3a0908705ce163a42fc06f0b1611fc1ef8d8b055a024c04b8955138a293470a8a17149e38741a48c3f0d32277c1688909121e24444898bb715aa2eb43cc85f32412112c59980f7020631e41bc89ed06c20e5c8bc81b91932087c875849110be0ffa6abc5b91b852bfe57f820100ed2b6e7fc91bc88ff1b0c56d421588fe08544674d5194a228a45258a171d8e280a6a6d04f1985351613f859c90bf0b9c42f4c918a2e293a37ac74719221d0a29ec6f5058a18ea096ca21146629ec4fb812d0a7a400a379c6f30ab934ee13d837899eb1b0c853421b87c6086c1848340984f37c45ea4bef8d8e429a580c6d7156b2ad44f44afb9af62f6255cc697216924d604a84891e6923ce1f191b481830304343476194e21f3c53b46f389a610641974607a39e34ea10ac3df042911fe23f90e28b1f1a646a782610c450c163d9877e854f103c5808c26841b12642cd417794e216a45344171988e1d220a7c69914c902fe3bd915280df02fc03786bb0b1605dc05b8170820b2474506406f860a01bc0bb858b016e02fc10680930b1e16e40a7856322ba39cc0ff82a70bd210f410088f3043a04120a7ccb70aaa155c2418145029e01dc73981ff11e5163e182806f148629d4278858b14ce163c2b08a7b0cae2bec744458f841a02542c58935017d083605f858f0b72083454c86c50de645722c7c06f060a29d40bb8a330b1602fc533820d15321b1424485610aba387453d812f14420f1c32b91e0841b0c1403781770b1602dc05f8fbb0d8e1d820bbc06f0b1602fc18292df1b16163c67a90c71f7501be3038ab9060a01bc05f86bb02e3162c1068e1d02ee05c422a8bef03462cca0b8c6bb153212242b1915d1b3e3134266817097df02fc2c586bb1c3a2fbc91b420d8b7219bc1068f070bd218ec37f80ab05e224125f7c17705924a1c76685630abe31345f74d3b833e1daa55ccab9017d33fe4fc8a451b6e29da57dc6971a55163e362848915f6163a49accb70aae11540ce8b3291e313c496c90010b4e2ca479085f30562320c22787b08ed331745f985e68c0f1da438a890916fa0ca42c587690c0e0c143bd8935017d181e2c580b7017e15843038ff71e4d1da605f858b25be33d447887690d8a35423b4c305017e162c96f8cf50ef60f743b44cf58ac219fc97d48f1860a162c05f8d8b016e1b1c04987619a56181e2b090b3196e4a1c21f9063163905c631e82970dfd02fe18280bf0c0e29ec521858b02e225bc51984bd0a660e7c4fb876122ba0a040dc8a33073e27644d28969144204b417e83471246249485c88b10f32035c2d190031052139c27588f08ec30c144b7853313ee15542ab8815025e14bc0ce80c31cf238741e38a2121fe3b7c72d46078b1615842ab8555102a1d842978533033a030c30390b31eba3fcc8d046078ac215542ab918f254a37c47bb45d98896116c2ec44bd8ef6181a05fc0bf0ac24574140858b0e9a14ec0b8896f0a6631544b689dd148a288c51a89f907320bf41a48c73037234747df89111226035c45887990b4620a425e84eb1ac2161a3f8ce1d0dd21d9a1abc77b0f490b1e2708cfe82e302fc8ae817107ba162c183918f20b61b0c36081511a1905c618280bf0ac21dec1ee92ce817f) (ReplayFast.packedGroup 6 0x3744436884f115a330c7788463121a46142d0812505260b041d6903a87cf005c920420390fa01b47c44011802a005c00c8973002e006400a88ff18b20f9c1ad8f8918223dec06d8347008e005c00c801511fe3ae427c88811f12011487e8011182a17fc10185971dc131667c48c111ef60d1c00c8017002a01bc3b88e8d1d7222344e386eb11f930461ae83e70ee23c6a1f3c019002e00548f5830707cd30263408cda9797006400b80150eaa13ce2bb84f297571cac608872c96a32a5c6438a5e969b28544f58b1b00de1db451d8d9314892cce5ef8c1a9637291c50a850513d6011c51d84f90f3715ec67b47879c061d72333c46f0d5a187a08cc06502fe16fc08c461780ca05fc2df85ed023312bc20a811900ed171e5be8b4f09f21cd43988509052605ac24e8c830f1a018c3e2886111c6185c2e380df062e1e1c3cd887c8b8f002405985c68c2f2d3c27c8509093a216c21884230cce1e1c06f80b3016221f430b8f2c8f0f2d3c284849d1f061e1c55745f185d213c402481b90b4622b445788070fb2374468b84630be2400258bd04d20c12b9e0388572959f29fc2bd8a5e957b1f6c08a4aa99cda29fa54cca5714be193452c4a97948a10c4534493594fe45243a8436ba0b632d41c743358a6203b41d3423f94622f7451640eda47a1db4298872101da040c1128cf1132e13644c78d4920de165c6b18bab047e0cfa135cb1b230d081e186826a81db14c405e89970c06042410391871faa01cc2b480ed1bf5081e29886031eba2a5c4cb810b084248f4390876d126a15dc4d58597012e081c28e85690e76110c8778a871b8a0cd453c8a6b148e29cc6998645115a18b48744335866a27c44fa8fc313e50cd67338931126622c43cc83350d1e40141b54335944e34cc518420782120144076807300e2110c87782f7003e081c12383350e212a5e0e785611fd5265e2989027160925be5f99186926b181446ec7731b2902f628f91b1017a007458289530a551d2e46e874a9217196488348dd890a2954417850914aa13e40238a6091931ddc6ca48c3861e3022452c1e5064d22260f9865720990a26226844f1521088658586dd22520a2411092c690cf1d7c8d7485f9436295c40cc4f919ed1fc65db887d20720c9c1808aaf075a320a3cdcb510b6a199a3c3d03905fe199c2db887c8ed335e46e0475d896615ba3adca75156229ba017c06f005d088e16f83c904450d3e1a783011ac91bc6373809705963c1c37d46e789a23c1c38246858aee074231ac4f914c118ae44a8b4f10da22ac23286159c96168a2f2c7d50221178e40a86388b231414023458f875e0ba486583f68b1701bc51540a79466029c51041a98eb61d740d440418a4e14ac2c98595018a010473b86c7132d15d63628454890b29543c38a6a848711fc5284231902e098210ac88903f1047e00c8015002e237205bc69920b102961cf8a1280df01bc023858b090a02dc08f821500de18543628489170a2a6449a81491df215d40529140842b02dc1218485042a162c5678fba816f090c242811f0b1602dc76d8e1d078e08c45998103025908c608f80b7048629bc0378a51090a29ec62c8a4318c608c453340b7848629bc08f82150b163eec5548e1d02162ccc05b86cd0fe2163c3b48a668b1f01bc242824314a229ec6318a42890b090c08f8a3300de29442c5872f090a1bc453a858f0c2a1b142448c9f170a2a641e38d9f025e1cec510844b0c7a0e6417e8e7d1f32290c12988671b8d163e242811f048608542c5806f1f7602dc2f28a6707ca38743b3862b02162ccc225806f14a21bc453a8a331486205462e8dc70aba18fc3888869144204bc12982fb10761e6a242c243023e162c24285e315ba29d45378edb0d3202dc70e83c7012a28cc03784d308a6290c2aa855d15ce2f2c0978a0d1de22884476883b1a45121612182150b163eec5548b4c823f090c10a858b07ba463c3b3811f06da162c10a8243023e2294242411fa31e01bc52889d9134a18d408f8a6f14ea358426d8b3301ee040c2c789f714ce191485f8a20890b090c10a858b00de16447dd411f8ede047a197c151065d090e2c588c30486232476d8e1d1a5612141188b33245a376211dc6850dfd08c62c58edb016e025410a806f09a6114c2668f350aaa157411d926d1df231240a48bed0dfe17bc17a824104620cf2242c8c90b16230c12184850bc72ccc081896e890b3b6c70e8d2b162e02542698ae688f7294c5278da514950db6360877a8487230c2c5836d0b1e3b6c3b18243091216e47fe42438b16230c1b6858f1fe6025410a85e3157a469423d84850485178e2c588c306da163c05b8edb0ec62b7425b809500de112c26984531e6a15545e589cb0e7631242d285ef0e2a0794484890f1222244c54b8bb715aa22c43cc91ff1b5217e415f8dcd0a06178c6af8a3112ca3cac50545e38bc628ba2c7d18f060e135c40c436d9186162c56e821500de163c3628489193e2e1454c86150dce367c09788cf0e760f1c22582810c7a094c38a8909121e244441d886d1162217c62d836d1216287a1b6c2fd07320db262dcc5b1496324451c8d510b46118c276821f1c95163e03788c30b1602544648ae709a6163a464c58b118601bc8c784db0b1d230e10a858b246e23244618acf87ca22824b7c06f0a7225ba461c58b042a))) (q (q (ReplayFast.packedGroup 6 0x3f723b4c7691de119f633e874315d212bc08f430f861e02326b9c6050a0a0d6c6b2cc430e5935862dc85e70bd2107c4828b5909ae18ea071c5b916da2ffc784830f087a0232057c115022e02bc0714d518d7a1afc00847f1868a07cc2d38bb3176e354c2e9888b06461274215870b0fe112ee35184bb0db5336e3c084291565333e31d84d70c7d32ee1ec90d4992f45e43b98569206530ee2d3842b086600ac69784f917ae1a845ee881f23fe1d440e5892b125e216c3d98dd1203a151474180b909821e14409887708ea19145c78af918a22c0a110cfa50cb608825b9c8371a82223c7458a3096af20bc41b4203808e080c2bd8a18885b290452283e91479080e50f879511522cfc5b9408b808e15b404587730eda1cfc2168a17143e286451284f90af6080c3ca442d992e011c2b6808b0eda1dcc5ab8995085a30ec27c8ccf19ee27d261dc9ef0372167445688a90faa2cfc65d875501ee0c1c1ad8c3a999f011c2b6808b0ee61cec64b8b570eda2654216873f09f2333c63b89eb1a66354428488ab0c06108442d85e70bde151c38785b90b7a080409790c1071d333e5a788ab1a662d324caca6114f227ec8328b4f115636dc5a6442d8af6296c4f7857b132a27244ac85810afe1a8451d80db068e06e42788db7178622b4457842d105e20c46e88c7718ae46f25abcc97008e15b4045876d0ee6087c1af85351cbe322c47f8b570af625644e4899514b628ec35084f10862169c710865b0cb23c64315862d19b52d5e5308a79148e121427c883709e2169c5ab889703ea0f9a645c047199e29e4523874b1915333e66789591392265452d8a3b14ae1a8427884310b4e38848cd865b0cb218b44178cdb9a5e32c458681c117ad333e667875526120f1c89d8cda999f24b44178ccf1a7f290441b8a64999f13e4495885b0a8a24c4458892d1a5e34cc4c68951147a169c5ee9039103e13042058301199d325e0238a490ada022c3b68a550af61dcc5278d3f0af63c72101c30704051e566998a148117011c2b6908506b6011c6ad8795192e386442f808b1476285440c89ea9aa3217c0458b1a90bf217c4f8408b9aa2287c0458a189aa310c444889f5011627ba448c0db037222442884d0d97662d3c8084cf587c20f7c0084ce78b2a00423cacc9719221e541ad859b11522cfc67383c707ba1d5452a4ce784da336e365808d0b7e37123cacc970302293c2b88c91002e1e5436d4c97808e15b42bb8c971322285c4e28955149215e42bd857d14aa1d8c3b38df51ab61bac64f8697078e28e44f68a4f149a36dc45788b51ba21e6456d83ad1cb5325e2bb87a5192d32de50f89e71b6e285264bc0470ada325c5308a251ab627ec8328b4f1156291c4fd9085196b36dc53c4c97808e15ec50c8a3b1c123c6c2b88a5b13de401c47f4c878af635ca62dc563008d03a6074808c959732dc565808c98b3361439844b584ee12d25e5c6b707a61d4a5b7c5b11e2923464688a7a939f2ed44fd48ff94d615ec52b4091834e37e2047c69b14e902360468091011e00420a2c1450ab523f68a0876a913b07b40038033063e05ac75f489380de224c31d8639227e01d489e489380de19e433d913d227e1902446d15d19cd221e1ad8a0891030f9400841bd87320c7c0de90771cc506f68868a4a8303434c527415d82ba06f40c044b18962146a3afc43113d51a1e601850a89e716ec3884409967e215c7a84203915622a442d8b3f1ea1022e6998045980620da00cca3d0c8a28fa00bce2b1495005632987308023006400a8017011600441e38e77008a467c1e68893111900d61068508802300447dd803511020d4c022919f0e3a241c59f8bca80db1c2417f83010f0a273c3da86b70be9011673b806f1d7200447dd8019002e0054101871b121201b427c88ff008a316a101c035110200441a98fba80db006400b801500da22742d3820280db3434036411f8cee16e4204406d80223eec00b8019002a13cc47f806f1d7213e46148421002e006400a84f311fe00447dd871512121a1c47e806f1d722edc27c8f89207a01b40f2887d0b4a16bc2f68677023d13ce2798b6f0d0f34340088fbb0e2a24245be8019002e005488544f3806a006400b80150d0e01bc75c8e77011634341a0888d006213cc3af923689e700d444080111f760d4c38e89071b9e047c2d78f8906c2221c131403580223eec00b8019002a00d447f80451cee316a151c2a305ed00d6279919f00de3ae427c80111f76316410f8019002e005401a8d0d111a3e241a4806d07321c644848913176e21f43cc903d0642438406a8e5c98b313cc8cf80111f76006400b801518b22dbc38a890916fa34348854c5b9882362491b4c5989e6467c6868011078e13cc8cf8fbb1cee006400b808b002a223419f8f8906820d6403683990d0e47b260ac1b31e5d13ce0088fbb0e2a13cc4838b3f182a1d3c5e54c15920e2cfc3a68e7701164af43aa8307192d13ce2798c150ea113ce00c8017002a13ca60ac01117a23eea608c4f916a9221e00b8019002a011473b84f9188223fa424c7531dda430a1f3c6590c55004673b808b1f120f9c29a8f7b002e006400a897311fe00448f5833f060e0f1c5dd888c80230f9c29a8f7b002e006400a897311fe3e2406d8011004243f4278888710920d6c44081b905d2012462287d70faa) (ReplayFast.packedGroup 6 0x93a3afc9fb23aa2f7c63b470d962227ba37acc770a121d7c4f8461d93f2294c30e8a448dd7296c4fa8a1f138e28c20f1ca1d143e078c50d44df89be27ea33ec67d15c6279a33ec34706a227f230eca23141e00b453444f79a0618748c64459a0063b944f243a98f0e1bd21b4c8ad123e0ca467f40a5996e288c0528d6a85bb27d449489f285931b14363801084fb0da452641d789e22b1436d40c1849a01b42dc86770182075c023867d0eda1c7c13e86770b72205408f90230c7109f6293852b034a26ac2cb84d50c71075e2988bff017a10f44cb80c5061225ca060c677049a2c7413e82c90a622ffc0eb80c11186073c6b042c98b7219dc2f382dd163909f62dc86770bce2c7421e82c8849b0cd4301824d0b7609f433b8b1d0bce0b2621d84151ae909f619a806d008e180c087827d13da29246488a4d037236242b8876d14a909f603683350c06043c023824d0b760ea4164887909f209f44678a5b01b61a641a381b909e236dc5e188ad115e1f546158459022d0b26301810f066a01b4023824d0b760ea4164870d09ee27bc37585708e1b287c6e68a1509e232dc28488af0842374471944f78372419406d834714b628ec286869909e210842f386430db623bc3ea8d2f022e11646af42c9969e22ac301810f066a01b402382c914b627bc6db8a3a85932d3c4558603021e0cd40368047196e0b244fa89eb1a6615c42bd84f6859301b4301810f169e22ac65b8335008e1c342b8424f8b7a472a126c24d042e02341858bff0ae21db4105806d0c06043c12789fb148e29e45398cb517522ac2127c35b049a085c04686cb078e0c2c5ff833500da011c301810f24e21d4c49689311a5e22c41278a5b1b6227d2127c24d042e02341858bff04160cd4023824f15622962127c24d042e02341858bff0416180c087806d0af62ac46dc424d8c06043c036835b00a2093c12682c91d523adc0464773980636da375c33500da011c83286eb13ea15ec6a089ea8e1b13e43cd86eb80da13de3b68994875301b413f89f314b228748328b4f115613da1b4c9f314b2419450e41bd945628a44f4906514250476237917280db217c41081bd0c0a04740368a3906d21c32036c06d0ee63c6c42f8821037a181408e83a90a621cac40c80bc831700144ff41078faa0452036c7731e361bac42f8821020e06f4302811d06d225544e28991149629245018a5513da285c2d38e6311ba245402483510372246c2ce88ad115618b43ea8d2f10b6252c08a8547031601b244dc20b1a8522463a28c4705e9217e375885f16361dcc78d485f8a0a041c08e87731e36217c3b98f1b1042041c0de86051122281450c802d13dd224608e81bd1042181428287731e36231c218889b13fa27942bd8890913704740de88210c0a14143b98f1b118e226c4f3857b1a2a20da44dc43103e62cbc45f8b5b106d2086083882104fa041c41087731e3621e40de88cf023a2304302889b0e161c1c1a581f315062c345a48d34950706f430281071042226c3b98f1b10f2233c08e88c10dd618d43858707149224564e2895503e60d2c02486d30e5e15ec0dc859d115a22a431687d510622cfc6a985d3022e261c642842f01ae3b6246ec57b1491233e51d84f91471230652b84f91495226e50284f9140521e64f684f913dd20862988773023a3b0c05e83690e5620664cb832b181e1c4462390ee8e1b28f450a8a270e1a28021d4ca4b1452280c3868a16820f1dcc083804686d31dcc64b8c0e84fb286427c8a16837b23743b98729210a06f4819827d06ba0474375891484fb23743b9872906861c9c84283a9037a1d1c1cb90330ce2190c08e874d103214d4410914d10f209f450b8a4d06d228a213ec4311de623045b3879904fa396c83b89e890433f2c51c481991ba1dcc0de90331d5a1d3440c80430d1120662bd83cd142628a440c89e88d130f3451540c9819202320dec7730e520d6c0de44ab8eca069c3b141bd8dd60ea4338811d0ee61ca41a1868918a62ec40ba88cf00ca190c75684ab0e1618d442f882110f206f450a89bb144d2086183838f072637140f090c08957231c4108307071e0e4c1e3825310be226c2bd84aa913728ec44b8a488957226c2558a4c9137225c58d485f91fe217c52548219f8e0014513889714511b9e51b82fd144906f63738879104206f243cc9fd13fe27948988a02837b06f443c48218e0e16a44108a4c90f3286450b89e70af610c48688d10837b07cc2e888bf11822d6c5b381bd145620dc51448219042287450c8ac91429208643c8a0913ca16a4410487983e62d544f789f3159227aa373caef14a918d631a8a5489571aac3ac889b0efd0ea63b987430e8a05fc1d4836700ed0ea63b9817f00ea15a425583a901160efa08ec7730bfe1a0408e87290e861d140bf82a100ee12bc2558a8304820ea208ec6810bfe1dcc3a1811d04e50a7e373829f0bd1130e2618261102e21e404285851a41367e504864d140d2efe38a8bbf181535ee166821c8ebf1d7c4f648d78bd217bc2dd8c490e91216642c88d68ebb1d1c3ae87448d271a4c7374c67993e319c6f980108cfb19f46bd46f1a0f6151a17ac7431dde1d1214fc6f1053e0bd26c5c2f50dfd36262bd8bc89b0b16e43378ee69af716e433b8b210e8605fc03b82a50c2e3ee26bac5b90c7e107c48291790116)) (q (ReplayFast.packedGroup 6 0x186c2e885cf03da336a311c6230c4a1a7c34e8e948c8313c453b4607804e26aa2f8cf37173908860308220818701bc061404180de01022c7c147238512ee2d384ba8adb01bc8b4453d828e4a6224cc3450b1d0a9e0d08606805f0a9c017424f803e093a1f2c5af0ccd0b2e165853c86130c2461b430b829a2e1a0abc3071975051e1848156811b051c0464141828202320a6c14d01190426084808c81cb039404640e781ce02320a9c15301190316062808c82af0c2c04640ad815a023200ec01d02ad006e00d815687830d442f8425191f629b2078c677010e29ec128804314be294c27c866f14ee190c38a890f1222374445883c101e230a436d8697229234ac2bb820c878319dc337808714f61c544838b3f121e37440218e7302be190c1e080870cde19dc3bd8c66878329dc52f89dd135225b453f914902fa40a44e886dc84a319dc337808714f629dc021864304a214cc4fc87210ef629141aa84f10e3a243c48389111ba22cfc4588cc5196624d2128c0431ce619e433b866f0c8616e44c7843d07821c44020855908aa15d412843c1948a29dc8a4893505ef35e4662425184a2164c5d7426da0da3312128c0430cf216e489e889303be1902078c4f9093230a2043c88d010e180c0218e730cf619dc33786430b7203c42b8415d84da27ea078c10f13ae3714028835b0ada1ddc1e080a504d21c4417d830b01e2057404983e50b2a0bdc3b582510d2e07944648347139630344f549d79446297c52989f920ca2d3c4558cfe926b2b3c49a48e58a6247322f0ca19000628aa23cc7511cde4932043c66f0cee39cc04385e10eee11e22f0c677010e16e42f08dc5241917862f0866f0c86239450f8f8113fa38d439849d187a236fa472c5e10cde190c4728a4f2142280a472c66f0bc2190c2dc88e50006272c8508dc513fd272e07689f491cb190c33780430bc2036c62c8a5b21422812136c9eb04da3c322f0c6770086021c337864314fe289453085e114aa2394398891f105e439406d853513f523965308a7f148e289453c8731123e248c41788b11a6641942bb81d113f5178673988e50bc2263c4b9c505188523962828d65148e28443378a7906860d742f889fa88273a142934087882619dc021888d0ada39cc2dc8c670a6a1c8c6e2808707822392390c1b913f1104e6338677008622342b68e730b7237143888ff707820c2c04684131e121c8407988e581e2057404983e502163aaa209c5e108261cb4195852a911b39cc2dc87110a620c24185898f087a25ca365c91f100e345a23cc5311b2a17844c7426d8af627ba0beca7f22922f4a021c06f0cee19bc0be80210086190c472404393a229fa010c06f0cde05f433d85b904da29d402184791fe6272c010426d80de19dc0be8e7304da1b2c0238a7d0d422342365c533158909b6446806f0cee05f433d8643008e294453d8a7d1466275c51089f70d42036c1d28b37221e029c2bb83c706863a84365826d01192236037867702fa19ec321915d15de22342988f751fd12bbe33d817d08f201bc33b8e73012e2bbc22a853123ca3fdc9504aef8c8622324e8c715120e2cfc6d1488d94f629f484f8a32829305240464479891610f4446417d82fa2744023417d8cde05f42bb864308f22bbc53a873112322cfc0378b9714f92bbe23c817d15de36042bb806f0c864b74612875495df39cc0a583c715de0e5c5f04aef88f2190c85449d19ce6052c33d89d088f319dc337817d14ee11e453d49d1a2ba156c2458559861e2ffa23cc577185d05f6739814b02fa30f425a817f0ab212242ee417d9ce6052c5b4830f0cf619dc5658479011a01940be89d088f32b2c244855d02ea054c03b847901190c3e186830e914b1d242f7839711492b8e2bd930884071c3c19e81dd006103b629a80ed008e296c5278a4115c629e41ae857b15de47345328b731916080a577c0ed01e52b8e571876d1d612b8e076804714b6293c53b80f3239a34fc417891f1593306c50f40f382060d744cf80f2958b03ac2b1851c81db2a9c761835d0a6e040c0e88a85131e136422a80ed10ce41bc4cf8d6281db2a9c29b898f1d8607441ae872d20de1ddc6b180ed133d2a9e081899695073d744bc8ceb0c7126ae2a3854502c6101455341bb82060d74183899f037526564a583bb1576314c3a1494b8e8e15ac72341bb867604ac094819901d606ea48ac5370a3215840e780eb128d233e29b872a91932f9c18f48c7866a2322461c85d10c2203c3d88aaf00c62c0c2be85011fe123060db85a0917f14c406380bc854f011c0378519243a0a9c398891f124224646978dd1167e22fc5398a7919e6291a45fd21d24e230143b0cc85117e24ea153c519243a3b44534851900de29fc282853b0ec229dc7f78a71172e3f0c496892b125e34bc3d98dd109760a9a3b0c51914ee01bc53f8fef14e2141429d8577166a461c2258bdd1bd6231469787b311de0a9e3b086db09e20a9a45fc5770896461a444c5311755146602385190ac241a243cc17b054a0efa28cc8790ac214646fd48798a62158428d81cf1efe37c41ae8dc511661cb242fc3e10021208617486451a9a36f2366d17518a61a3481b40c3860e0f743d2876509ba473c366915305a20de41ca83bd0186055a40cca3f1de228223cdc5ff19451e1e1a28a95075e222448f424f8c06) (ReplayFast.packedGroup 6 0x206640c851f131e445c95f4819887a0422125c0e1000e092a32fc43d0bd9138e2bc84e30b35197652d89cb20ca287a2a8c3af0932271c71c44998da6282424c8345075e1cd4492879925ea061c4908dd1036e28241748a3f1032330c35186a50cba197c2a849c7924237440338bc7140126ae52780671499266e2dd810892831a944a044ab8956381400848bf93fa281450189c713c9217e51d8a151472271c4f547978d82217c3b3472d8a6e0d74761872d0ee218143cb8537037643e23cbc53702522a4c48f8d2f117e298c5358797127522fe29b8d050376062a342c3ff05b61c021e1c3b317010e2625790ee857f17e415f85f286570f441c441298e5e04a45f5832b17020d241e1432b875e0f0a095cde30e6904a60958129065607448128a84865726ac09583c30e5e0cac54c899b03721a1460d8021124622c42ce85770af62aa47538ca282571cbc1958a990a6214d44f189ab1b260f0a094c99b117e031c0e8835d0206267c095812903363cfa45fc3c30e5e0cac54c89ab017a364c4f1432b80de011c195899b117e14c40028aa301790cb6298832c969314c4396832d86ba02f2195c0470a62190c01f872d132e1cbc037823f06560cb400280211b8a105c877810915ca07841c64b1b8f222312562c59319cd26f62c685890021134637e84d10da11a165628d9f05fa0e941b1872f137a23240f98a630ca627344cc8735123e20c461c88ab109a00a434289ab0372400c6da82231fca24dc70d4ac593361cbc3028ac515322bbc0234ac5958a2c6c1a389aa9637266c3028ac51356271c4f18aef8a620e9a562c0c713352ad63f190928d0b14d455a92250d092ad61ae8ab48d0b1cbc5548de50d0a2cda55ac53513361dc43954aa3837600824f1ca4d0c9a292a4dec9bd141e0d1451149bd9b3e0d141e1c3c3143526ae4f9864d13e125d65a08b7091fb23f40ce801a91fb460c0ce801c8dab166c2ce849b1545161635186d5232e25d2253c0b51a4d11a65f486b5219907de218870708ae31d40f981f503da3c7c3ce8c830936144423280db009507160e281f685db1c545bf8e40837b07b42e940898b0a4442010c0891462289c0108047037a0bb4079c53501e506f64f48db7115a20bc0de4089804228a40238a2b00da28d404485ff1426363c06d8f4313d1083e0a387108043083c4cf89ff0112284c1a2846914620ba42988021094e28d43b68ec31fe6196e05e843d04d5129e1348735124a1e6455a83ff0356358a010c20f13fe11a451882e914260d140448a370d4200844f18a350eee23dc1348ec30f322ad2234c53100da28d450980890bfe083c4ff8345144e1cb41ae89e9009206e405e899701ee04543ea90ae84d704244cb420f91ca022651689ab0112083c5139031146248f43b684a7146a42344f4420f811226ac10787711d860224107806d146a26ac51389ff13d20d440dc80490a6209ac2bb859d115a1f5408a811701ee032c4cb851e84d73074582927d01ee041e083891e841f27fc04489ab0c1611a46ca41f1884202f2044c20f00da26ac0448a2b0a6207c44ff823f86b62eaa0f8ca35146e15ec51681f1043e28d451689bd1312284c7a48269065234141a288c9123e2464330870b06020bfc418902d10ae181c1934089935628b4107806d146a28dc0448a2f05a619342d387311ae2247c2bb8d2f04d502264d58531041e08fc2df848b25ca316c8ae8d01011235447ba810b160908fe4d58ff70a6214f40848b050b121152107ca37135628b42d3920f146a083c51585190ac20cd4298906925ca10847a4848b0ba614f445b844b161e08fa107ca2d1462483c51a8a370af61a843a8892d1a5e24bc6e88931116228dc3508f21129a26f44c4859d0b3606e40db81b109d227a46df88fd0dba27fc32d820f150126ae5148047145613e44d58a37158a27a42bd8cf714252b1629a89ab158a28d490780c701e52b1629a88fd01e526ae0238a2b145a289c4d58a31158a27a45148773886213e43b98508958b14d44d582ed01e526ae5168047145628a40368a350ee2289c21884f9112e1424321864d111e28bc42b8c1d0d7615dc3b2854508ce34c44d549d1865228d248ac5370e59129e06382ed85da23f43b68d5a85db0bb448a8a2d094e284a48ac603021d23f61268a3705da28ac03688fd125a28b419a8a2716ae28a2176c35f00de011c29b8bab0a6e2b1428c89150ac235240e792e5153621e401f8b1d1eb900860108a2b14621a8447e89d1125d0086389851900421584176814717fd23f62bd8478894f171451a8eeb14622a5448f862d21d2108449188b1124237449078a271a6e28a451a8cc5178e1a5c5178db713d214c4834898f0ae601d425984a50c7223f438785930b2a129a029c1ed00a640e22c5c57f0af2162c51b44c989920ad43d849d78862196c1738cc911da330a234c469142628c410f8a2d20a23bac51a876d1466439c48789d19ba2278a234c06f14561d345188a2d0b4e25344de89890d461a944e88a3321ce244448988b10f3211a450983ad1386242c36a87b10afa4ba2234c35305d2471c1ff818708d12746516876d146a1e1c50949ab8b2616548a14015997e0054641908f214a1d4a449d25b25d91aa632d83ab03ea412a33dc6a922cd19e62c08c708b8f2d3c2e390e480a71c1c38580528ccf)))) (q (q (q (ReplayFast.packedGroup 6 0x291c52a80470c6a1d7c0368cb4908f0a245ec461780521e343d486170fc61e1443e84ff02751ede4d2896915211df62dc90f68c2f0a448ce86168ddf14dc11f468b90264b5230bc5c91ffd110e38a8909169e3e0c6148faf210510a618b8a8a880f13a42bc859a87470e8c96a40b381661bba118c57d15e50466274869d184102ce3bc80b3144a491453e92dd0dce08c452a8a370e2e24245db8c8d080e373c4a58c4707320c840658911116204644f1853313f5046628e851f0232110a203ca7301661de4512924514fa4b74373823114aa28dc1cc8a7913c225c44d6842914d61c5c0f68f970c8a16a47df8909121e244448982c3084221f40658dd111621e6405a84071052147c3c08a8f0a66278c34e8ccb139d10a610f85c523b22984539839912e226b47718c3f23022424487850109fe2edc6e88ad5179e4824875877c8463087c51b839914fa29e44b889ad0a0a1c64484890f176e374456a8c8d0642079406a823114d610a424a8a731dc646045e78f1f0665125633b8b211fc21d0c30b8c48885329ac0f285b303822ac42fa8a73223a1a5c7f08743150e3122161c9130f322e9c1708fdf07921a7c12e82c2846328dc53e871912122edc79b8c8d176629e44f08971135a1aa40f686df040b2d3c67e8cc881671de41188a731782265431a8a5514fa081453c8a6b0e2a24245a7850b092a4b74483842901663aca24ac99514aa037451244299782265431a8a6b14aa30a4530836313c225c44d6871712122ecc5a78bb710b63a8c6348a250d52014c5cb4205846229cc3bc836314fa29e44f08971135a45d434586771b9e2c842dc8a6114aa18d41cb9179144a4b7438c849115d212bc6148f0518d2242448786391fc203745db885b1ba21a5c0f28205063e0b9c17f8b9684631de41b18a7d14f227844b889ad046229ac34586cd14c2295431a8a2525ba1c647828c691212241c06e8b4f10b61424214831707563c5c47c85b7172e1e2424a8ab488531b3452a868b0c6a4b7438c8909169e14244898799121e374442d8a2518d203747828a6106c627844b889ad085245e424887b7172e16dc17f8c308f6f18447718bce8f171c3c17d8ad288531ecc34586cd0c6a29848ba89e112e226b43a2875d0c861a340ba842905f623ea214c611071e0e6c1c983c704f6094c1fb83f9037e0b8417381b1023a188a118ca79144a16a432289e112e226b41a487171f2e33b4484890f1222244c3d98dd10f3208c41a4871712122edc48385a906c627844b889ad11f210a405a850109fa0c845308a55072e15843a3442986923e5c2d48717120e23e420389130f322444458890f1ba224243d98bb70c8a33b40f681f513861e2c0068817105621842148baf075a3a640db843507fe0b8475244299f1612545d4423183da07d42d4864506c60bec1808319062a1edc5d78f8b0852125434f878b046218923dbc5a90c8a0d8c0db83f907fe1edc1e382e1025e06341ca83d704a6211c3118621098a02125d7c5a90f5a1ea440b8785080a26fc5d4c6250d3e09825cecc130e852e5e3c687a90fc61e142029092828b05fc0bd8145091603225c3c0e70a3d135e00f85c109ad2e0647f8b8107d22b3a5c0c57b14b52dfe7088d2896e700140104917922e18a25abc30f0e21245e48b891e90173064375880a9317147428d80eb1536388a230c99f08c214d44c588cf14a9262e230850501e51f6e619898a88c311844fd8a1116ae28441a881b914aa291c02487db0fa6045c06d8a2496af27ec52383c114f11f6e0368a7f14aa2d3c5d08a2488c3284452389fb009214c4230852b230e03dc2bb81b916aa1f5477444619422291c4fd804908962064210899701ee118443887db16ab06e41a881149593039c28e419f833e006a26bc63b0c7e135c2464aa7871a0f6c1ec80109543267c467caa7044a358c4c7906e8e4b23d4375c8b11b6d154651f8db713e50e262988dfb0712147a24cc76d0e4d089e11386971dc612643758aa88933089c24c8725154606042a88aa1119d154611385511b992a8e1ae89149543372c29a816f029d1c96113869913e61c946db8a3e8e4b22ac5be8c1b1b99089e93884990d2e272c53c872514ee287c0dc8c1b123e248c41788b11742293c5bc822717fa463a392caa1078e1db40768de91b2a1c924d5d00919c512669388498919f2afc52044998d2e2a8c24c86eb8eda32a47028ac4829f053c531449995521bac46786030d32126450e48cf8dd6182c7688abf155226ac34c8ee314c627cc1af912b03d2060421088cf21b20c24081822510ce039a4d5c69913552afe34c8a3e9357423453146eb955249c434b80ed14da29e45208abf00421bac5328c63073e293c6668421103314c405e46eb8d2e2aa49388a79157e1baa113c227143d1bae3018a0b1fe649c453c806f13960d440768dcd0dd620644d54abf9396463c2bb81b90b3a22ac5be8ac8955329dc34c8a7095473b8c53c49e3996a291a4e3c42b0ba526ce097854a90930d1416f83cf0d662122486c0890f624294810436b9be20daa113c9cb00420bf44d98a4f03720ebc4ea896506861cd48ca835b123e248c492802321720f2450585310fb222c43cc81ef0196035c486851f044e29042108db508c2386c275903a903314c43978819132e14c428d898f0ae601d425981af157d) (ReplayFast.packedGroup 6 0x1ce1878095065e069c72a8f45091e01cc0a88395061607640a88f7f0a3614840d281a7136e048419f408f811e29ba4eeca7b194e299a0a2c151071e416c2418c3d028a01da4ecd1fd0ab20c2a4eac10319be45524e7c6a522d9273688480c8939319543298142938b3fc408e40a9836e06c40548142938326145f749b98f121f8a4dac3ad1789211e3a5814280ab140c0a14037806e01544234617806e015430b47b780aa1eda4d8c0551f39110e01b80550885081602a8037040926b601b8055172d07de01b805503ed161602a80370b091b5601b80550da9243601b80551219250601b80551281230e01b80551185188e02a80370c45047602a80370239199e02a80370ccd132602a80370991224e02a80371125181e01b80550c0d171e01b80550b8d005601b80550029130e01b80550985088602a82209217015448549a9806e015468649a580aa00dc66d489d80aa22724d0c055006e3e423f8c03700aa1fc2144c03700aa0a224cec03700aa420a478c055006e23c24ccc03700aa2b6a192c03700aa0c924c8c03700aa46f24c6c055006e3c624c4c0551db1013602a804c930b00dc02a8dbe9303015401b8d0892fb015401b8be492e700dc02a8f2a929700dc5f8493780aa00dc937490180aa00dc65848cf806e015476048cd806e0154852413180aa00dc09843b980aa0ee2465c055006e2a72463c037172921c601b8e708dbf00dc02a86de90df00dc49b4867806e0154817480d80aa24023dac0551ba91ec602a903a8f5b00dc7bc47ab806e3c7a30dc0370c3517c602a80370be11ea602a803717f51e9e01b80551e791e4e02a80371ea91e3e01b80551ee51e3601b8a80801b00dc0064789806e1e223c0c0370f011e1601b80550f251d7e01b87848e9700dc55746cb806e01545474635806e01543da450380aa00dc3d84373806e01543c74353806e01543d54085806e0154042430980aa1e3216dc0550f59018e02a8062853f01543d4424180aa2aca0a1c0551905044e01b8e5c8147015401b87a6807b00dc02a8c50807704a4546403991fa14aa01bc143014600ec01e80370b4a16bc2d3899d1332021c01c85fb0d2e02844d686a1134217fc6c286fd0e52090414f40a18eca1d8c90d8ac4806f00ec01b91ff119a203401c8999130a02848ff80391332232c437814306b626340a180a3006e00f45bb8f6b132100e64c288cd11962eb416d89910286028c01b80391e3615c44be898101b6044a16dc80d0286028c01d80371b2a2ddc2ff86030686268468b8980828726940a183491309050e4d28143135a028c38b890f15aa47fc2d78c671339050e0a1898d014600ec01b803d0e2a243c4368ad508c63af42fe8bd90bf613844d0899d13321a5c33786010df5050e0a18980845b0d64184414386a6028c01d8037007a1c6c487880910da2b5411683730bfa2f642fd82db134226744cc86970cde1c044c684e108c5028e4c28143135a028c4d283490e2e24244878b7d10da306c4d4876f1d7a26821b9c03b007a4b82115c43d028d050e3a680a30ef200f401d89a5069239844cc87750d021c64484890f176e2b542fe899d0b72050c0028dc51311050e30085e903ca37146468988814700ec01b803d014626640a189ad130a0dcc4d083e917ae26a446588cd10de20341158981066a26446e3898c86e72614051899900da26a401d803d16362f620a1c0a3133200ec01e876d0ee226a44d08afb0c51041e26c886708a9028e01d8037014626044c28107135a1db43b889a913420d143658c1a820f028c0a189850e9a260401d803d068a041c4d085ff000a00841b985fd133a021c0418d85120a16e431f84150ab10dce4c28b1b1351041e01d8037007a1a840834143930a028c4c0803b006e00f403689a10d420d14083c5fb15d6345a051c603021e25f412689a9006e00e40dc898518360d1c08340a18456260204ec5bd0b762e1a03ec3e1071e2b644d1814c80f709dc137814d0286120403b407994b601b452e405980aa009474b804e80af01540128037153d01561b989d9013a26d41ad837313b202744da80a100fa01ec03c805900aa015c0518b79066a180c30289dd138215344ea8657207e330a051c37313b202744da89c5008e27244e080a30a062734455824d16fa277460d89b8814710c402b8059013a028c315883688c3191482c43e7811a01da1d3cae922f103be0778146813b02744ec83530e2e2444458850286e734e4281409d843e0dcc4ee806d13aa270404e83c101e626c21a5c10b132d02764dc809d13620d2c1d3409f8a6e233a04ec9c1013a028c04f900d08c5027e04f80a310da22bc7cd85a0874f027404f89b10a6202f41f3899710e203dc55e4373937242bc10f83a701e60e9c1b9821f15410e9e1b987d90faa270404f89b1074e27141f3c1f11f290e9e06d8c4486e71f5404e809f0a6a14c44d889c50696176a1afc35f14f211841d388c7148e180c535833514fe195c4a58d7f115636dc1b98baa874f0d7c53c894b08c2087c52a804714c20e9c31a816f14d6291c24284f1106e225c4eb83e6874f27ec3a5894b074e11823a5c35f08c2180c3a588ad13c50d7e036897314aa011c31a835f0ebe28921afc06d08c2252c1af8baa92e735cc230494b92e6289429a8461129622b4455874b16fa09348ea494b93f6)) (q (ReplayFast.packedGroup 6 0x74c10e44ab80922d52080c1010ee212ac36086c3158a393a255c1010ee24274255410180de040447286eb14ee29144fc86410c560d2c39286da869714c490e85850d8a1b1c008834b0179161690e806f0ece161429886948dd7294c67f8c0316a118ae11386970a621d9c3158695895e02f2315c2270d2e01bc2c2c6eb21de2a0a080ca77148a01bc033896d0202294c27c862b0bc229a45a8889713ae2d3c32c88ab0b0918ae5228a7700de019c0808a5309f219042f08a4514d22d4454b889713ae225432c8dd11de218aa080c101148a19042f08a71044e29dc037806712da29a490e86db11de23b447a862d1a5e1ecc4588c4f15f22c2c14286950aee2b142cf82ad15791a568be91868203178408083890b7e1704073410182022a0c1a582c8820301bc375906900ea129434a863925721b14562801102022c12472c8e5141e27e452283c114ed2396301810f13f22394529806f00ce288c8328b4f115640c467f4b359c263ea447688f6882b16ec20a85e695d73e8c3714a9990221b2a48ac60b122926360b988fc92f316e404385e892df0f1c1b7490181aa037442342238092088c4378b3491ef340c6628a00918744f422a84db0c71202e2298e16840f15ac5d8415b8ad2314c2b0917902b6081a1a6c34d101521be3e58634901707cc5ae440f8d321f3c3bf8f210dba230c20744b9876237846ce41ff92823772033c80b14b212e452d806714ae07fc502822723822862405c0791016297c3b68c6690a71d14701875c901712e452d806714ae07fc5028787143112e60ff8a0500ce295c0368a5f1432214c0ff8a051432019c52b806d14be01e43b886bb0eca12e41ee802089730d1425c46378ee20d8c5d78636837705cc0ab407983fe2dcc389880b00f2297c0338a5703fe281450c81bb10a72a6468241bb8fb6292418389a303fe37142e08531037609ac05e480b80ce07fc5028a57143207cc42989ef101628ea429c6d30fb629240ff80670c162a8a3edca19147614140ff8a0500ce295c3ed80f313dd21263aa85f707a2140a3b3d0691bf6265c5418979258507fe0ff8a490ece1814577476783fe29243b3833514bd1d9e52d806714ae195c50c81ff14922a4c48f8921124618b46e888b121d2108451d8a5b00ce295c32b872f178e33146db8a590d2e27bc29890690dd62acc34a84a50c7217042df8b868dd714c4834898f0ae507fe0ff8a5f00ce295c4ac85a71476317c3318661143210c460d891f0c5a20bc58681ed120107fe0ff89ef0e2601e451d86eb0eda0d7c0338a5709e225642d386a11c4214d432c898d0fb2371c6a0844b1c3d1bae0ff8d5b13dd07fe50c80db00ce295c3898a3b1ea62d3c4558b3314be36dc03c4067943207fc1af80670eda297c2f089ef0dd62c4452446eb83fe0d7c2f089ef00ce1dc452d876d14be14c48e68a0523a2214c3758a3a8bc314d48e6899f013e03ca0ffc5e114b617fc7a181fe8bc317843a680670da61dda3b1c24110dd07fe3b189ef03fe16f432d470d920a411a0ffc5e10e1a1d34002802114be28646a58a5903fe190c549891f15d624620ffc0670372178452f8a19075e1c3450283510e9a00140108d4b14b2326c1e888490eee17fc4ac85e7147610fc21e804904d60d2c4cb81ff12de03dc03b84b716aa057c28187d31392343a3b1c9ef0bc2292452f8b1114311c3650c8603021e239452485e10e1a297a2f0c0670e2601e450c824d140a178451d8ef111ee1e64807802123fa37142dd803102121c8c0d745e18e261a8403c40679e3627bc2b8806714be28ec389807907822812033c571140a1d8c1af876714b6286403385e11537352c52c479783de050a3b3c5ff1d5a27bc50c85ff16223654524476397521d9c03685ff14be2a6c4f78637073e36545248735123e20bc5d08a188c6f008431b87970ec52a6e79d876798ce089c52d8ba90ece0f1c78d89ef147615c45028a9b23092ea62bb8c6714b215c45028ba900422ebc52d80c314be019c50c4baf87ba1d9426e8ed71d1a06940d08cae97532ea403685ff14be3ab450c8fa91a2627ba5d4c571140a319c52d82271e3628ec4f784f11de206e471b4b998cde180431c84cb0df52e5e34f811c972b2e6431a4b41a1ea18f259ac1b906a22d548cc81169637097412c811c95f7018c4304af391de23ac575cd2f167e1d82573c395059a2c1a32dc5310cb500c60a3810900612a7654e847490e721cc0a14adb85b62384335496f8b2e25ba569cad3087a0cb2569c32d1fe609aa55ec1b7036204724ccc1b7036226621b3c56918a61cfc1b342f785ee389255ac0970d82362a559c07515cd2a6e4288ef092c71cec4b18a9a955f097c4674aa1887a0c3a473cc530a26239a54fc5770af633e452e4a9d90ea1b2a341c43f0d0522061f18880952316e420f85ec951f21e42f64a8b91de22b460589e1198522164428a249503366469949e39a2227c24f0c1b11309124e2498a06927b16bc3508b350ea224b44958d2f0f6617cc26087ce811f089c047432f860e0cbc00846838d0617ba379c9710d562582177c9bd0de6461a039c93d00e60bbc24585bf1e8a457413791b7055241c249ec073003e05440498307065f0f6c5834145968230fa039c15100e624f418783db20b5048653e8b2914d501ce039830f034e069472a81451e89) (ReplayFast.packedGroup 6 0x15dc30e46ef8dde296a37ac067187e2972377c06714ba0d2438b89091f52164452f46eb90460baa33cc0b11f9118760338a5d06921c5c5158909120e3ea459f8a5f1cde2984303c76f1c0e171e562859180d62b74440456d85c2077a26ac0670e2e29720b4c30d02d10e165298c8114a1077e04291c8818b1c443b5863b070a18ec31c8ebb03be205421e80c50a5d1316550878a888b169c5ec82bf17290da63c685a08047306c5f183af1192008c193870b05fe151c2a28b3702c613141b4440f8f9e0f941f0c471081d081e1038e0722aa01aa103cc530542081c44083df888a2b721bdc3e107be0044360867115ba135431e837b0e8915663ef819889af42747058011158a46b223acf9314a1113658a88c6845f1b5c4a0818787ee061c1ff4025804a00a4117442d8d8e2b12212c52101962292211c46b0a890b7649390df1a0d08fe1af872f047e00140108755078e0c1c16e43f5836e35b21f4c03f0f82306c49188b1123e20c41d78369000e0bfc1908d1101c10da660d891910ae1d541e885f7075e00fc31a87df118e151c0cc836885bb0dac28e82dd0a3d0da685c8311860204e211fc72f047d0b76257857302ea2b3213ec43f087a01bc44685b90e22230c020424f84ee2b6457284d6835b0ebc48f883122b20d1c3168d530b4e24943cc85cf10ce3f3421281f503da1d2c4118c150285067e3af8876820310c45ba40c788ea424a052c19f0725021e42b901c80f323dc32b8a3d1de2281a022c07900de019c0528045206218dc0638020808b01e4052808700de019c27c8505008a2ccc37a40c78cfa031a052c0790a6a040c1ae85051e3603cc542810703a1021e2f081ad020201e4037806709f21cbc33e824f0c0615c40528369169a364c41782dd0a12021c6ab41ad835a093e183810100f201bc0338bff248e364c16e89ea848f0f74183835b049e0cec0f8c99b1b8906b6080807900de14140108329123e2484491882f1ba222c432e81ad0c0615c45a68cb7178e008c13e81e512f106b603c806f0042031c033410180f201bc03390310ee217fc3948f1b068618dc01080c78a0a22fc42f826909f20ca448f8923124a20bc3ea88b10f32031c3dd850921e608c42bc84230446279c0118f831f5e2682063c0c71efa35b2063c2fd09f2306c1d78cf71b1e247c48c88c913ca27ac06a882f10ae07bc0f390f30c0e142203cc35f0b22019c2bd8f8709f201e408081ad0af63e1c01086d3129207c449589311162031a0f8c3070ea22ffc81a41018b22019c0f8894914360c4465f8f4f20d609041af857b048e04041c5c6b5007d0c4648f882f106e28520f8c35f0b22019c2bd8f8703e1091e1af857b02021d420f8c57b09f206b660d83af12322cdc59f88570bee02242a28547098a1b2c3ef81991b1d05be50a80db13d505760ae835e80f301e448c8b3f123e20bc1af8505008e019c6ef865c80f305bc39780790eee3c6a03cc7350e620a4c282804700ce0d7c03c81f1148105be1af872f0a0a06b43988735052605bc02380670af607c45208a1513d61a845de906483e30d7c282804700ce15ec6a08965139619744478b4f105e2cfc45587b5224217dc33c850282df14141af80ed0a6a011c1f4816f147a23fc6a041ad86be141449188b1035a03b429a804702de10b45c08d32835b248c458891f105e0d7c282804702bb019c32e815d0af641943ca41998162058c09c416582761f7c365410186be24ac5be8b9f0c221cd43988293126222c442d84f90af615142a3849702ca040451e895d1a6626c2080c92b16fa1cd4496882f106e0ebc50a40c78b3a06e42e340798af613e43508d410ea227ac500892d125624bc4178d2f16fa216c6e885090a163b247b79013019e181a022ca1f13ce285450b87731435010e495885b125a20bc28581630a8d00fe04485f70d9500b601f802d060e15b2016c02d06ba00fc4cf853502063bfc54281d1067a0664840403f8202011403c8a4503e200fc5348043018e00b60f88a530202011403c84f9007e2a5c5228a6914fe25b44fc80511446187401680db0a1a223c44a8899161e2b1c3cc85590716169c17d82ff060207940fa83150622091c1058bd717b217d422686b70f020a2441281ad07a20bac1fa424786b60ce412383c712851b1641b8a52808b07c4023404394ee294c02280428ab304040f88a53007e29a402385a7158201e20f8c531020208fc507855913f2291402486c50aee461c58280f716aa1f5c436844b148a283c298855913f207c47f646c58ab204043908a7f1b5a32143aa8a710a6215640808a7f250a0c1c5b680bd134609aa25fc4bf0a064a9a34ac5310c82182c6b346418a6208fa2acc55902021bba2c2c1d1150a15dc2258da68ab315b418385588adb0404906455986ba14dc0e88a8502063bfc26c833d0137069c04d403f807e17fc7a189f9007e17fc2ac804715a62de22acc03f0bfe29142b68a0f020229fc03c85591692265c51180f7135612ac51a87d70fa2038c56a8b3f0ec229c22acc101159e01e42ac8a528adb00fc2ff8101018e27e41ad8b7914a6011c3ed8acf0ab313e467b8a22807f291453b803f020229fc0238acf1a81010e5678d32807f14c453b8a45020229fc3bb87270c06452450787691de228d44758af3167e29c449a85b90ab2010c01f856c83a7))) (q (q (ReplayFast.packedGroup 6 0x2f5c34b8a5b0ce20ce401b82ff03da1ef48b08264867317044bb40378026019c52e8a190dea241c0058959167e444c6ed84d70b4e0d2473080b114560c1c28391210d96243c56a833911f20c0401b8a3a867325642068781134602b2005c5070c22019c52e84d70026286437a8907167e24444588909176e2ecc397895900161d545b183390b4e0d2417f81ed225245847888457093a2622005c06714ba135c0098a190dea241c59f91131bb64484365890906921874003800b2072014c40d461d8026019c52e84d714321bd44838b3f2226376c890863516561b2c4898799121e2b544848bb717660d244ac85f1067226d43a987a904250ce61058a190dea241c59f80670026376c8909113016228ac1e38307172a0d0419c821f21e117c62d3834922c20b740fa83010e9e115c3c0840317b5141e26b801314321bd44838b3f2226376c89086cb1022243c56a89090f662ecc058874d14b2321428a8cc120aa17c226bc0670026286437a8907167e444c6ed91210c6a2cac3658875121e2b5448487b3016228ac52b84d70ea60f1c1838d4b14b216bc28385870bb333042e5c2130392002c6474587843e0d84941450782063d341a044d78026295c0588a2b0d562a6a263c3cf222616740b083ef0a061e5c11443f1926e049439840b181622862141c3cd10e20fc43ef824105063f5a23ec1b91a3a168c2bb85d888e703f46204013802628620c2c7070b9630d206fcb4f17661424288870709fa037c3e28309051e0a4c2ea40b7841a10d205ac749072e4062009c18514be019c52e80b114560d245308013016a02dc52d87170c8a243c52b8ad51562082c0cf42158b76197a0cfc3dd060e0d047f9899b0e2102de0588205145502d60338a5d016228ac1a48959016a0c040cf820514b502d60338a5d016228ac1a48959040a296c38b901f0d3202dc0cf8909121e13bc2748009016a1ecc6e88fbf0f9e2f3c1d68214840b1dbc26b419f8b5e1c5c34c80b71212243c27784e90f662b543e786211abe2ac420584730392067a009c0b1145629841ee8a6114b2004c10280b10b3228aa0c8c9950e760642117c7490323301c1378c52802729840338a5d016228ac0c28a5f14b20dec52d801306921c5c4878dd1139e244c3cc895922f212440c8869705921b6c36e818309d226140ef89b48323019c52e80b11456346c1de917915760e5c530837b14b60d2438b890f1ba2273c4898799122222c45d68ad512122ecc3b2873f045e16942dc85bf0ed6295c05685770b9e174425d842108ca292480c85210632039c4f781b91cb604440c881de88cb3c444be422f816228ac55b863904ea11f45688010802706140098a3a840b02c451582c9060e01f2009c64314be019c52e80b114560d245308719121e24446e888b100260e5c67083dd14b613c42cd85a30aee0fc471390008027019c52e83490e32244c3cc89111162243c43688091ba2296452f8a610026081403084eb093a04946da859b08ca117c0d884c70b0e228c453887f0f460dcc0258fdf05be0fdc11482c103e63774332401380ce29741a4871912261e6448888b1136a06dc1e380132156296a009c6bb002508160338a5d14b2297c0588a2b14c22564117820514b60dee35d876f06f61d92102c3490e32244c3cc890f1ba213c4102850715b508be0338a5d06921c644898799121e374452c8a5f016228ac5308959149226543b78a5b09e208bc283c92705ce4b640c386a50d46077a117c4f10e32244c3cc89111162243c56a8dd105b60904470822f0cd623c42838d5c8c2f0c043af41859b0e06122f8ca590b5e29842bf8a590d561d4c79886271276482415e840b08e621d440642058862169c38a8cd7121207d40f682048b9313bc7f1459986f2463c13a8ac482b715ac0ad44e582e6006a26ac20b18dd07e641f8c3483670ebc02e81b3135e38f479782ff104a1fd40fc446181ce0d821f3c98b01cd0da61838aa7057726341ca42af85ae069c26e80108497460c1a0407b84ea09bc03d801108fa33941f3421590e611ca0c2c18509a9063e33082408313169c2348892830b019c52e83491431059e4c6838c8163062405886f5122222c40b383ef1dfa168a0b3c39903120d8c058868914c20f1c37a89130f32019c52e834907fe059c2bb859915721daa0b3c6f51212061405883c90796019c52e8bb7191a0d2417e83990642244c3cc890f1ba220ec0c4895907fe059c0dc818f140a261c3c686e3165a0bf44c3834907320c8434c822f0d461f0440889730495063e1ff81670b8a256410f818f05220a1436e83750cf225020c7c78d0dc61b9411787df0fea08520c2c0b107920f2c0338a5d06920bf41cc86f512122edc1908c8d122222c44878dd1107606244ac8a571dea07b40fa818502ce0fbc3c686e5121619642e4880f10fa191496a80b50c2d06164ac813b9e220da2058c39900ce29741a486f512261e641fc82fd12122edc190816703123b941fb90e1191a20ec4ac836f1a46070c0c280b1055e2c4c09d87e10fc61fdc184835303f2139434e846083130e6417e836300ce29741a4861d14c21a240a28dc11cde2d1c0b283f907ee062426487bf0dea24245db883b064217c469181b703723ef20b2c39905fa213c426883110760c841b78d230576063c058816302c9187652d83630dde) (ReplayFast.packedGroup 6 0x46dc5568419007101ce25984b080a318e45438481131e01da017c51b132612cc25286388047285477889fc80370c1c011801b00e600bc4d18ff702a6055c5c28010805f006c28c830700461c44028802f06ba030c1b58388818700bc00d805106ba0c1c011871107b20bbc6f8838880a300bc5698022805f00bc183801b00461c442988b79116641a428f898f00a2106c62e84d900623db44db40518046006c0399263230e0f64650402f8036008c1ad8b790c061814017401b860e01441ee801b06b620cc7c2833b01862c1c47e815d80e205cc69d40c380a20f74183801b06b603d419d401b80a2008c00d876d132a030a00dc01b02ba014455981e307ba0c1c1bc8bd502ea23f46bd834080370574028863707ba008c183815b156605a40f18bd5054e05d400d41e382fe0f120b4cad90b8209dc584415d80a20f741f4816902ba2b6461e81732402093a0aec02300a20c1c0b489a307d20f740ae81e282d3008c18381690e220824084841720d108260288023060e0fa41ee8209067505a6028863707ba0c1c0b48341043638a46578173054e006a0b4c05107d20f74011830702d231e4104c35d03c70dac6fd416983b20aec714415d8a6e2b22052c7dd02850146011853100a200b4011833500a200b4052815d004601b43058aa30a7a008c18387110b86105c05e415d804602942f0865a814b0c1c56f802300a200b419a835f001615ec0ae8051005a0d7c005806d047e02944358169048e24ac5d9892f1ba21ecc42d81bf004614140f189fd1416281c4a286a11f4a282432289bf127a45fc17b83e11f8505a62e08168814b24bc6e8892b0f66008c183815b0e92029433f85c1041205a2123c307077a0df447e8340847f44ec98441e382ba078c2e084b510d605a20f1c051005a01b41af8307261224ac49789330f6637443cc80a5072e18cc1ca83c703c6396c1a28f03139502967688023060e056c03687491c0602920aec30703ba1c4207ac30713462db4084405180460144397869500a20d7c005802301ea1cb42bd835f025235fc49588ab0ea237946a2906706bd03d60118307134637142e0826b004637142e08307134603d45c380bc81eb14c401140519a961cbc01180510eee15c41af800b0af61cbc3bb8ec3261224c445885250e5e0d7c005857b261224b469787771d8624ec22585310a5603dc07a40518bfe008c57780230bfe2a8c2988819132e03dc02880f5925a24ac3ea8b7d1836022e4fe89e709562852028c5ff06be002c2bd8023154608fa011c08b005a05741af80f500a201145018955008e002c46e8a17068a306c48c8925167e215c3cc8023048e07947318a4f1b0a292a0aec08b005a01140288637149e05744928799142e091e0228a030f0e0ebc52585e125ad05760228c1b142d03d6028808b005a011450180f502ba18dc527415d808a29343238b7f1b2103d6028808b008e0d7c0168045001623741af8045149a011407989ed018306e42ce88a9167e3892045c08b0bc2030407a410f9406293c51c83c113d9040627c857b1a82285467b89ea811701b402880f50116182c08040f580a203cc03680470016030c1af857b261224b4498882f11620d7c005857b02ba468a045cdc500a203cc02383070a7a2db42df808b0e4604243a282f5077a2ba407a80c906fa0e0c5a08340820337140368047060e190c08781010e760194429875d0c624172080c101173a1c8c29e410180da089c028804700160fa41af857b261224b4355862d14ca293c53681011481043e6e2806d00a2011c18387290e7a080c0458e0311fa0e4c1cd91aa81172db42df803080a3011c1ad8833048e01b404583e90cba2e74377871f049a043c02883bb128e1d2403882a322090eee1dd8aa522091bbe123808b07d2011c32e853d9b8a2db42df810919ba14f21f4c76d173a030a123c02d008a091c023895500160d8c31b835f11ba285c1d78c1b166e35b448c86b5036e2cfc1f483ed0ea9091e0168045048e292c52786570e62247c697912d005a01141238a4b0b4e0d6c63c820b106617d434b8ac5231d091e38986ef048e19e2377c02d008a011c46e874d0ae200b402286ef0c061ddc59b86971f622e42377c045075e285a32ec24d00da089c005835f0af619745258955149e293400b8c8505ee350c5c78fc3125a24ac4978d4f05ce18b442d87b31ba244a4207465d86be002c2bd806d044e1d444968931105e22c432e8d3302ba28f429a85848db706c41e883f8814b01b41138519060e1d2432180a504a6188460240a5814a0e32061c06d0eda030a355c92f1ba223da344c021146519e61af8a7c8ccb11c423588468cbf1c6401486d303ea07b40f989071d66244c3cc8907167e24245db84f9118e13fc28088270f021e243e2865f146e0e647978321037206dc070465f8af60e2e1c5875087cf0f9c28e461d86924262155c2f30555141e4c48669136a06dc47083d1079e3e7c042416b83e6270c1a6831f02d6242a0ffc2e915860ffc0c381b70f1a07fa26bc39722f20ffc24881b70285103622780b19332168a033c241110500de351912e8017019c52e8a190016320452f40138cde16e431d86391f9e474a005c06714ba28641a480b11456004c37a8909121e241c5d98bb715aa2cfc88991211bb61b2c40884d70b4e141c308800b1652)) (q (ReplayFast.packedGroup 6 0x8743178aff0b76276400886c1231e133c37f4087860e0f740d28341010e07641668383160d021e043830707ba0e540d2809511e602fe15381370022137426d852e812b021c0d2830707ba0e541a0806f054e091c959801b060e0f7405f4087860e0f741ca81a5068201bc0f88087043a2b1400f8247012a41ca043c14d034a07c40b9812f072e0c1c1ee833b068201bc04b809305aa00748c7857708aa006c037800b06c233c439a8c7f1232021c52841f182e62fb418383dd06760d04479862f046617bc562918f0a5e1b045f941a5834a07c20e7cb0704f601c447e41a587ba0c1c037810b834a09c408541a5a3ce091a085c01b158a463c3d2810b06da00420a6c3dd060e01bc0d281cf231e05341238271158905361ee8307049a0d04573830707ba09341a081cf231e0694037812f029a0b341c68173003a025c2bb845500360c1c1ee833b068629ec38e890910b6093c678925c849f01bc005901d14a5053618383dd049a073c6f4918f034a0044267824f071a05cc09b8bed0299093e0e7918f034a0044267830707ba09346f48e43029909360e7918f0206006c2bb8237a4ba29ea0e7c3dd060e08dc0e7824d21762c1a126c06f11fa01c40b98c9506f108de0d283dd060e01bc11b8247871a13941ca42378036069416880110d8213741ab41dd80361dea0eac3010cc906961ee806f012a024c0ee81a5033a0da48c78e4f065e07540f091cf0dd21bb42f441dd87ba0c1c1a081cf231e379c0d08ef6839f006c18383dd06760d0c1a0820b14f629c434b8b8c835b08dc97c41a380361a5c53d833b06820d0c46f416f8c7601ec31c414d80360cec1a0821d0c5e08e437f877a826f006c96641078d720dcc47441018b7e459469e40f3834e068c2ae8d6f019103b613a83d920fd039e00d8969146629bc09b81330cc902f61ee80b398aa288a04cc09918da027c38c8c3f20e9027e00d89f7144224fc53d4099942628d464086888117006c10f85a50cf227ec52380b3144a1b4c0dc8c73121e24444898ad511621e641fe8e5b136a0a2c0458bfd0a5d022e4b8844b057e0bac412824109d636d203cc33b06820d0c1058b3a8093371418380450192054c0a6859720e5011e53f89fb0a660c1c1128cf10206371426c841b008a039c06481cf029a165a022c30703ba17741a0402d8e2e19e2010c0b30037022c282804700161c4c01680f3013e006c08080790cf1006e0458505005a027c023800b09f2012400d8099004100b60458045005a012412680bd0a6a03b40e881070aee0d7c3508d410b0a28f205ec08b008a00b4126835b0a0a011c024801b048e1db412740999396287c7d580db05fa2d4a045c0490036008404c808b017a041c0b789cb143e3eac4b28a4f0a620cd48e6802d069629940d6873482df02f4045809904d205bc50b4269820e01242988335239a00b41a5862b181905be04c84f1011602f4083801b004227b40b7876d005a3ea44558db482df026404580bd020e27b40dc84f100de012400d8571149605bc127c24f18ce0ea20b7c02d0cae1ce2083c35b020614d454281d1020e1caa05ec08b06b6012400d802106be05bc5278a17008e1a8400589ab13da178429a85851495022e00d8021000a027c024807901da022c52740998092006c0108a390a6202f4016826904fa0a641ad8bab142a29044a88a3d00de002c17e8fa9152a169c30489170cae026446288ed124224640f481ed03ea12ec46388d51072215c3c2840f0d150a6605e827d003600b402492110092290404f807884fb14c400d8021239a17840458004817b012400d8021066a09f42f0808b142a290405e8a0084fb0cd429880490546182c24c406d919e1522024c06d053209f432080488547006c5b9429980da00b4023801b00421c4c0058fd10cf209f63b88e090091006600c8a40848f05bc123426b80de002a123c04700160d7c2bd801b0042091c23c892d126220bc45881691a7d091e52785170d2506a60d482c8844f06dc4f041938c422c6c30f416f866a2222087c259064902f660f835e811719f429880bd132e03dc02480790036008450589cb1482287c25587d31f5200b43b6808a813f01241a1867d0bc224540794079933e043c04f82470eda01e40c9410f80de0124079810f0eda319c113824f0c8613dc428816e849f006c448407980360084016839f0a6202f40248791109a23b4127827d0c5601e2127c01b0042089c59a864722d5091e024808a82df0124079810f0eda319c113816f032727f450a83c113cd05be037800b0036008417e839908b24b5c1e384f916a6422406d816f02d22e944f2408b96ee3654569860a809301b401680490116006c01085310f360012024c045003600845018a391712247c49189250faa1f64458879901e627b41a88049228e064c111408b80da00b4022801b0042022c5018a4b1712247c418891d142d062e0948d7e811701b4016801b04d2062c87c87710e6a2ddc48f835d065a1f544cb80f70115062e00d802103162ddc3b880048317006c010806d005a3ea43e9835d065a10844cb80f70316281c4f884ab1479062e036802d003609a40108ccd1696062c443877118cd07560ea8298847f2a641304209902e4152087c02d008a043a0b4c59b0b3a13c43a040c3861e35545ab403984de0e341c8870f061e) (ReplayFast.packedGroup 6 0x87600d88d08437006c3ad40a78036029a10bc01b08fd083600d88a083e3006c5f541e380364baa0ecc01b134d073e00d92288377006c91c41a58036163a0d1c01b23f1060e00d8f3282cf006c1b0415d803628320a6c01b12d104b600d87788217006c5374105803629d2080c01b0ee903fe00d8a7a81e7006c52140ed803614e206fc01b14a1034e00d8a20817f006c4fb40bd8036183a04cc01b14cd01be00d860c80cb006c53d802f0cf201bc2bb857b0016019434b8d5111a20be41e389a7221d019600d802f14f6294403786790af6002c2bb8099123e2464417883900ca006c53d8a33073e00bc33c83cd0af6002c2bb8a21000a43fc5d0812f13ee15745b4822d02123d2a032c065159602fc05e8ef903c62da4187838e80cb170419c8d2d04ee0c3433a814b072601948c440bd959602fc77c81e316d20c3c05e40bf829604040a940bd970a0e6c5b480f30021026600d8a7b18362882037c01b14a200bc33c86111f0e1a2404c91130eaa17dc1e383072242021442486cb102e01bc0308265134e006c4b487351ada247c48c8923037220bc45889f7041a456c2848a0d144235dc3d6406f80363e1c34483070eaa0f1c037896902860ec439a8d6d123e248c0dc83ed100e22c44fb810322b60d045068a210416131a04cc01b14a201bc4b486110da624ac4988b7d1162306c39887351a22166c1d8849b1362037c2e2824280df0ecc1fa402f817a02fc04c80d3005e1b4c03740e5a5a62d82037c611043e01bc0058c5512da28d45348a2305fa0e642d383491f7e1c5c484891317662edc41d887d16de1e648b08c8d09f214040f688c70e96204c41387bf25aa3cbc0dc8ffa817f006c63380bd1466042c05f40bd81321aec8c780ed1589026604c80d30d7601bc05e809701ca03fc13a8c070c7618f42df8ae5091903fe01780d3003603fc5108a2314263a4c63e40ff803603fc194891f10622e9c74f8a67020a28ca07fc01b14f628d45348ec7141d03961f180bd8d762b143b580bd1102006c04c802f0d76134c266860d0c7a1bfc14b8ab4817b1aec562918f158a1aec3b580d30a5e0f1c08180bd070e31b438b40bd803628344fb83510179029605281388133313432180d3005e0264072810b00de002c0818711028e03fc38a8909169e2df43988a690d8a291207fc53301d63a1a072c01b025a190c06980ff029a29ec51a89f901ca33520a6c01b0c8604b46338731123e2e9c38a80bf146503fe35d83c70ed615dc09680ff0d12050668e89e881ff006c35d83c70ed615dc069864318ce08dc6bf89090e2a02fa072c90912262df43cc90ad24f102f600d8a7b146646544fb409980361aec0698c4d025a1c3c2e085bf0132190c0a685930ed60f1c08480ff0a520394064812f02ea148429c810b017a0d2460b8b6081cb006c07480e50a710266884859502821dac06483c701ca02620a6c6310b4a190c069802f0d7600440a6801b14f60f8c83f8c64829b006c00886310b7e1704321802f0d761cc448f8ba707c6042483f8ecb06861c5c5338a0d1a0a2882096c6bb189a463c2cc81bb1589034e3388ce10ede4404338837b0d7601bc0bf83bf05420a6c1ef91510b7e312c8af402f829a16e435d866f0c72119c096806f01421dbc06980fd02ba025c1678b590ed615dc0b38533005d059e037800b0e2a24245be885b13a2151427c8b8914a5057635d866f025a16e431c80fd00de2b143b5815d16b23d020aec6bb0ed619bc09685b90c7203f42698cf124ae3d0207ecad1067209d40088ac501f9034e35d80d30ed60f7435d80d30ed6431433785b90c7204b405585ed018a495a069c66f0d7616e4050876f029a04b42bb8ac504ea1c544848b7d1a3a034a0a6c01b0b721aec3378639021627dc050876f037229ec0a6815d0dfe1804506835114420ebc0958f131ad9057600d866f0d7616e4050876f14f604b41628ac50ed60f1c51089a7068e04aa0a6c06f0942132c37b8415091903f624384d301fa14ba096c66f0ef9042e00d86bb00de002c5218c670ede29ec085876b231e08945198a51073e1cd427c891f105e14242108f410485042e00d8c670ede29ec3a689690aee2b144ea82ad141a28844d387351ada0d145bd891f036e06c442688ab10623c2c2cd84e70a060d4c0a188451df60f5c68f40bf803628843b786bb14f627dc05f81b90aee386a05fc01b0ed6463c1e3812c812b006c6978ba70e2e1d6a00ec08707ba0c1c0378095012602fc1a0821b059a0e341ca8cd102e6007205fc095012e021c1ee806f06d20b341688c79231e0d0c2bb8103017e00ec92e40bf8036021c04a806f012e0f741b482d1231e040c2bb8a7b17d627dc6bf8d12812b0c1c03783dd012a042c05f413780364bda05fcb07039e059a04ac08707ba0c1c0378341012a085c58380bf054e33440ae801c817f2b1400d830707ba0cec1ac8343010e0d8c8c786970d8200440c1813702521cc448f8ba70e2e269c05f4137834629a205fc01b00de002c3a68a7b14de299c5f589f70e6645bc0dc89210256235415c83e503bd025600d830707ba0cec1a183410416021c037821d1da207647148247072a0e5c0d0918f0d2e02545378e0d13b902567688b8a810f069418383dd0682021c7148379059a390c13d807500e20a5c04a80bf17a9025618383dd0682))))) (q (q (q (ReplayFast.packedGroup 6 0x75633c8689079a042c4ad89330f3209340ea851b0a6602fc80280d2849b0bd4949800a83ab1f1c6f69145078102061c28749072e45e404080bf01cf0e142e285330a363d7417a836d17e633c2040c679021a02041e883cf00fe039c496407f870a042c03f8c8481cf034c1a388311a5e45640a680f304e2065c5ed90eb0511020606983470372042c64d867880ff15dc12683c10946351a036c10b01661944327806d01ce020433c857b079e1d5c495885b12661e6449888b10f6624b46978689029a344405f830701a601fc1a2815d014b065c10582a280ff20c42d48001136a0c2414f87e3118e01fc0ea881e80ff01fc313825b118e1524188881e8103039c03680b30cf2042c328864f06ee042c2bd87511256216c2378081029a15142a484190a0206dc05244198af62f3427380f286ef02cc33c857b021619440a68c85126222c436a4303836e06c402a40e7816609c433c406d816619e418180b30cf20f341b1857b0216194432785a9029a20ec42d841900da18641bb80e680db02cc33c857b029a042c327865108321ecc42d85a900d9106642d857b0831039e2a380e7212d0dde385854306ed01b6313854504be13fc03644198d621acc3098549026a04cc02a43039256338a059c5c503e2181c05940e78d120c0c073436190b60d84238854486c3216c43e901d0606233a067c0cf06690abe0ee8c66840b09fc32281c5837227d2059c10b020a191404c40878216191c082404189e22304545869d198900ee50a80b3007600bc50f80411436034c043871712261e6448888b1121e21b46e88fb5129209ac05086970d461a9411385770afa1dac4a08503078e1fd416e820505d21b5c0e28cec840b42dc102422789e2302c20c88c10362089a059c03b005e287c02080d3010e1c5c48888b112123ed4135887d09f2285c157844b01660d8450a4211842211421b0d0ab0372040c4f3421190c621943c0821106e50abe01d802f143e010450d80d3010e1c5c48888b1121e2b544368dd11f6a25245ed82bf0d46285485584ed036206dc4c282278a0608164858cc2816714bc6208577142a33a44f3403b81a6010404380b30076288a059c041010e181c05940fd846209aa059c0d314363ed450f8dcd21da1c5c5948ced1212243c0e08bb31ba2353c0268d030ff1021e15780d28083010404380b281e316bc7ef91dc81db16bc3568b30816702cc3b786811b663024623817f1bee0d8427a87010d86171a059c0b301a5021e020802f040a021a020c0d3143e252413582ef142a1c74484890f12222df46e8886d1162010405086971b9a03c465285b90c7618e4062876b01da495c07e8eba814313c46ee86e305c2028422784190afa18d43d085a3044e06e47c591f6814313c496c8ddd08c6111c22f404181a6287c1778a150e3a2444458890f10da37442788041043e108c231845f01424b64223cf8b0c2902860698a1f05de1c744848b7d121e2b542118d5f143a03c42dc86970bc60282211c44b0141106627885a11e16089a050ca1501a6287c177871d122222c46528526808328540698a1f05de1c74487886d1ba213c44fe80a10046415c21086971b9a190c22f85b908962a1c31c84a300821c42078c6430e6203c2050c9fd143e2cb46ee86430d2e37342dc863b014224147f081dc87eb13e483c873487d31b7424d86e2809b017402640518b7e0142000c2ff00010d7e35e835e82df0ce40b7407180e217aa1f1c53b0ae50f8629d859687bf14ec2b743d78a7612320acc53b02b1002e2ad800a8783155c00543bba55a002a0a9c153001505260a4800a8763157c00543a98ac6002a1c4c56700150e1e2a7800a8297052c005415182a2002a1c2c56100150e0e2b2800a86fb1634005437b8912002a1b6c58900150dae245800a8443120c005405b804e26b2026c05b04410096012804c82fb05f407f4001800222721b4c5d70ccd010e27c804286c31dbc1ef435f8b722e621aec3490d510d6e23d80de86af180457f435589f2108a1a8c02712010d2e01589a4866b00ac4ce43318e2a03fa186c5bf101509de1838aa680f709dc03d415b861a056a197d2dd0cf10cb659c814c85f33a440ae409ba2b6026c15142f79cce1d4434b909085eb155400542ef86920abe1aa89e71d26040c177820b04320bdc34b82af22b630b4183814715aa284c2fd844b05ea46441e692dc85ef3a4c177821906aa279c17b915b028e0be45128e850ed50be6749835513ce08b417782f7185a2b548ad83071426086410583cd19820bd40778a1c85ef082c1aa89e7078e0cc417a844b0e2a243c56a85f90b4a1c4217ace930432040c29791c5137a1c5496e897500150bbe1a18e9306aa279c08182a3067e0c1c0a382af05de14bc04885770e2a241c59f888507c646a2177c3c7028e0c1c3878e9306aa279c116844b08a6205444092dd088e28747078e74855f0f1c1aa89e702061a5c157852f09b61c54440890716d64b7216ac55d00150b3e511834901fd0b1626d89df0da20b5c1a042bb8a5e133422a42a382060d6419e4299820a400407942978b7616f4084428b8206449213ec1b906aa16844a783fe8037006c2c3427180363e82134c01b08c1081e00d820684cb006c23a424f80360e12090c01b0241093600d8a9e848f006c4ea424380361eda11bc01b2015) (q (ReplayFast.packedGroup 6 0x179a001c06d021602540af806304e207c449888b1125620ec2d780bf0306000c344807f8a66371408181ae800703fc04c814d0c860f3403f8c53070a034c14083990102000c1b786490402094c08282ab0c020d9a03fc3cd01fe05343218749072e0dbc12e828701e61a4c27386d480c7034c0dc810d02be03fc085809500da02640a68643068e07f4130868904e637840888e5b078e01fc183892d125609c441887b30b5e068c6498062834712442238f308223057c07f810b00da02640fe81b9029a190c0d1811109360e142bd8271179909ce130868902be03fc086864310962cfc03fc10b1c4a0e1403f917a84c3042c1a38aaa83fb0d1c0dc874d0da604b436682d90d11057e085815f01a6306c48c8b3f03e3060c642415f8216194c32a809500ab06e40a680d303b20d1c6b6812b217216042bf83cf01ae0152088c397075e1d2407f4095812a07c4088806d02be02620d1c3ab075a018a0afc0050d12059c1308dc4827f24dc6884111812a02fc0d1811101be2c44069411180da02640d18087027e07c439781010cf2025405f81b905f6042c32180d303b20bfc180834704e607f4100815f078a326c1e3838f022202920afc14d02be27243a5840101d2023408480c884e7180408582150bd21a0c2de827319360bcc17883c700ee023458341a383e2025403680990c8603fc0d1813f0cf21b340968601051a17a434191790e92239c08d428d817e034c1a3860102160804629874922f210fc212882d167e389403f41a380da03fc0f88679012a02fc0dc870b05f602640a6864301be034c17e834701b61a2414681e5040210440d187490da60e5c8bc8327092220d45db8b5b109a3ebc6f08062882333dc2bd838908210a3606980df017e0a348bc8745025a180446b437782a60322146c67919ee15dc2bd83831b8a2b7c1e085bb02a5098614b820283e307c42bb806d013204fc119cdc5231e48b426d8c5c83e3025417d806d0132190c0f880d305fa1a2400e8dc507ba0a5c19d834102ce08cc11e85ef035e10fc289917a83e309ac04a80bf01be0ddc06d80d2827f07c43444095812a037c17d8533020606bc388409580da113c07f80950cf2042c2298261051a0a441438459027e1c2c285895b12661e64493831301a5116633c870905f6042c1e383cf07a23bfc8ad8103068605741a080d304160bfc180827108b2200c1144459967e2c3c57891210bfa189c205824288a71c2c38482fb0216124424b849d0a12223c59f8af104e2256c6e08627078e1a24223c25322f20e32130c26101a603fc33c870b029a190c17e82ff0602111c369895b00c624b44178fae888f1a2433c8105025a068c7d38745125a24ac8bc882f10b6111c1c1426181fe19e417d814d0c860f1c1e683cf07a21a24081834101a6082c13086d3025a068c3a29179070615ec6a1426186020bfc38587090cda018c46d8faf101e1d2c4668503111e09842368af10c4d113e04a86790e16042c0a6865501a60bfc1808c1b123e2464491882f167e22c47d7911312b605841e7878e812b0254069872f0e161c24611821b803a1a2204ac26b0e160bec08580ff01a60bf417f83010d120f7408186071dfe0d0408283430416192c324821b012a231444f8b4f088f3ebc285805b0a111066138875080c7018c471866c822304bc00e867904e202a2059c271166d02a6385857b0de21d42052c4f302a501b6052870b015201b408580b30cf2194432785a9029a044406982ff12b624b44958933105e34bc3d987990a160c5c18980dd06a21b6c1fb83f905b6050c46688171606189c236840b06063f7c2fe4411870601da1e9d113168e1b2a09fd20b111d044633c810b01a61c2c0a682ff06020f441e781110606140c1a981430fc63ebc06e83ad169e20bc3d788ab027e15ec78841118d6215fc3a8892d125620bc3d98faf05b6050c40b874b04c211b457640a581521a24036810b016619e4328864f0b520534138844709fa02941e383cf07a20c1c1e980bf01a606e420c834701b61f4c4958111224221bc07d43d38206456c77f834102ba034c1a1820b03e610440cb40a580da111c27d84fd021616a40598679015209c43818651029a256c496892b105e20c469787b3014a0574764819717b61d7c409887720aa2bb42608c8e814b02a43448307016619e413880a500da042c328864f029a02fc1e980d2888f02cc33c80a900da042c32885a9103e24b44ad8679021609c458f857f0b0216a443e88c5103e234c38183cf0d962044211826103923302211c6cb10ea16a45768c8f081624ea20ccb4f176e0f4e06d83471d3234d401981430b9a1eac28640a980da042c05986510c9e0f4c05443d5829a1b2c121824103da3d1a1e9c6790afe16042bd81f1021616a40a683cd04e2256c496892b103e3ce441d87b309fa0f4c12e825f04850f4e1b78c8f073a21ca1c0c37d06da00421bbc4f90d0e3442054c10b0b521944059806d0c9e07c4069814d021619e4138837706c6399c59e83cd07320554495893109fa13ec054883b11620dbc079825d04be3e7c3af813086ef13e440f9097113e0f4c1ea89c50a8907c617e80d283ab344405f40818eb2425c49584ff10760dc4557836e80db17140f880df0166190c03683850e9202040ea85211eba0bd400581a102e643ec5b2838119a1) (ReplayFast.packedGroup 6 0xd0419d8167047a08e41634087836a06e47cf8849007e050c30d81f51bc233ba022c00f010e025c2998dc5044a2a1408184d908360f8402281e30615025e00780870af6030405f408780fe09d4177800f0e32241c59f87550ea20f1c6e280e7012e37c40d083e1096e02bc0438de4815f34744f5408785de1c644888bad1772241c59f85f712261e64458890917661414785808707363714183828c812f0c1c1ca81e11bce2c1c04b83e0810f3c2c5dc8a1d13ce021c0da81b90f7e050c05785a11bc20882073c00f04ea0bbc38c8907167e1d443aa83c71b8a0c1c4888bad177217dc458904522423abc78580e7051a0e6e629859d05020c0a146c2ef0e32241c59f87511d9e4c242d28755078e244c3cc89111162242442d8bb30e5e40cc2908421082e115c2e785c303ea0f1430981e113b61522073c3071be2039c1ca81e1160d09d62bd800e81cf0c1c6f88097073631741de901b0a5d003e397838502f615dc0078a250cf2257c023404983723462007c38502f60df41c080490aee003c04c8419126222c407381d4844311745ba4049870a265413a812d082219c4110917a801f0e140bd836d051a147429085231eba003c155812d1762388c024428d870a107478780eb051a45e421c8206883b0e140bd857705de1c644838b3f0eaa0f1c1c0836d1be2117c005851b0a460c1c6e291b5008a1074036417b82f60f0417a85331be2318223dc5bf090218e223ac22100160dc61b881511aa111b6290843d0bbe083a11acf5d21de18fa0bdcf6505e905ce0bd817308be1482040c08115f1048e11a812288c7139c2bc85a088c3154c53c445f80161f1c1e0428d851a2ec43a443918722008222cc70b0a95114e181859c889f241c59f84478af6399a060c0c1021511065478520882335448af440d8b4e1a8c59843fb8af62ed21e2ca3f0e9a258409686d30a0d0c562f681e519b10c162be86ca85b73b44135871d12122ecc1e2830514da29944fa927323ea09ac38e890714da299432881b9121e2b54076864f12261e6448888b1175a259401d81f303da0b6c0da847d0afa111216dc29f05b6231c41588f9062a3cba1e2ca3d003243a2182c71d121e21b44888bad177222c46e880a10d3215420ebc1050216000c05f80f30d32075a04ac3cd0eb20254495825906090e7e712867887232dc41c2874d025a2fd4154c7430e8e0aa417a83c115d2414a1c3c37b05e90dc60a583671a5a054a1b3c36b0b7e18e21b0c2750d8e18ea19bc9391c810b1e3a882c70b3503460a68503048603440a1432782960f0216cc22105e90b5e8208e4111250b4638a912317ee242448781ed03ea216c3d98dd11a9e103a155c14b00150a360968746850f0d1c05f427b803a28d2134c0ff059e2ed20afd179071d027e0a983c0812b13e41e687591256216c1aa8360810f17dc4864003800603ca036c14704d24b8a001c09f010e03fc0368099000619e404a81050c8609ec47a88b102be081c13080bd00c5057e278815e84f7042c08286991de20574278827b1fe6108421e827308961ff46af427b8216041434c8ef102ba13c413082011fe602fc2dd8273089622e46af4273828e04244798ac50a5d08062f68dc50402314c3a488790a4109861238224812b042c04f8105000619e4135809504c203ca058c4f1115623b420380b084c3037c27884f90d3205341328d0b115623b420641b389f2151480e8471086e058c57d409f800619e40368099026205c407f810b0ca6195404a8643013205c407f86d3029a00743448b89123e248c492883111621e64130821f0c02018c08880d3028e04244798ac5044a02fc04f81b9068e06cc1e48e1b0ec6168a130c0ff0d122e2448f87d5073e057406983451192079410a80f3028e081c05f809f02ce0cdc255420799e2254c11241718ede30241038db28263000c33c81310c0e03fa098c095000619e4069826b01be042c2d783af07e901562208c4902e1000e001874d012a01b404c810b029a190c138826104e604c413380ff0202021c32a86530c02015415682f10e0a0a1c2708397166e1cd42bf89230606365a02ac74d04e2042c04c827304ce03fc155860102021344179827b051a0e5c88783c7060e456c02a80be855702643008110851b076488783c71ab10a1e300870509a21bf416b82d107220e340a5870f095a0d5a133c5af0e9a07f4096860102220a1c2bb8381190a0bc449587b3051a0b641c483830e7e01dc100826705550b663a4800b22f2119c20a84a10c4e0c3c37f825305ae0e52146c38702a61d242dd91e322f10a1e30081110476052c0a985bb082a179c1ab84af05e908ee30083c105aa0e241c18415091e422c03b84cb05e608ea098c68900da0254001826104e6087c08585af04e21d3406f814d1b820f34496892b12663ce440f883b0f3213f410e872f05b20dbc1b8828d04ba0a1c12f86490f021d7c09887fb0afe084c6a142d98732034a146c4fd06de0dc412e828704be1eac3af882311b61f84175866d07f6017c37c427382161c0c06f42618006037c085809500da02644e986890e060c1c6e291fd0b760a5c0a981f107820db41c081e3237507c611f81f11cb108fe1838dc523fa02941cd8381245a205416a41fda2ea1d140f8c38322f1057e6da80be822316f445e4081857208fa031c5bb087a))) (q (q (ReplayFast.packedGroup 6 0xe143a48397144a284c1e682ef0e3a25ac48389e7167e22142bb83c105ea14cc3f591fb033a2054296400f80020bbc0078a250af61c744838b3f0ea2352c822400f80020bbc0079045143a16bc512871d121e241c56a8b3f0be61d442258577245a371200cc2ef000200840968dcf0d9a00641e682ef16be0e4200cca2f14621a6c1fd8bb5070a15dc15440018002181c01b8001007600641a2834702ba098405f4041829a000c08586990325006601b8105000201046338019115601bc299822519e2081c4b1842d0836205414e805080df02fc6db80f280330004020803b006e026400c8689020a0e6417e8bb7063e07b40374121826a3eda037c03b17663e9441d86110b4e0bf4135814d16de21f4077806f01e5010601b8099000200ec00c8689000626ec020411387923f9a083c3690d95039e129896e806f0064000803b04d6141439782ef01ce28b417e8399020e18440178a650e2e3efc484890f1222244c5db883b16de374456a88b10f32323441481210226437c3c18291050a0f240dc803706ea0d4c3e28ffa8227169464680cb073225743888147022645644f8853302063a1a089c1c7022600343c082e911c6250436e83e90cd50486414839905fa257475a8ac30a02048446381190c6a0a4401b41218382070c2fc8375089614fc67889e282331e043a581ff0665041e000803b01ce0064516839912ba0bbc13585051da2298c3038a65029e1c5c8c08909121e2444161850109fe03d46e8886d15aa22c41e58bcf0142357c225821119e215e457e813a81eb0e6417e8bb710762dbc43e8c8d0642348c1b785010a7e04cc0e18d1d0f121f1436740ef85fa231c467881307460a7a073c2ef00021c5c4848bb31802039c2d380ee81cf000401d801905de039c017871712122ecc60089111162243c56a886d1ba22edc518835d01e903062d380c081eb169c0178a3104d6289c060c0a10d4a0302073c03b1da21c5c4848bb7164a039c077c03b07323bd417e826b0a0a2edc43e861d191a0c8428084ff03da231c3c487c5016e1c5c41383991222244c458879910523cbc1fc83c90c6a15e409d40e784d6141451787171212243c5d9885b0f66374456a85150c0e28c4073864522522ac2073ca2f146206ec3228699139e331420740c189e201bc20680ae816f06dc253403989fe140489181191f2e19140f6917f118e1d2c31a885d0afa089c05b4019800200e400c40af8606168a00cc01901e600048b88105013200ec08588210083057413081d680330064020409783da103a020c00122e20bbc38b89091766300448888b1121e21b46e8826b147a2994050814f007300e404b401980fe006201cc533132a2db44b183e718a615ac2b4873f04de00e411a8cf5061a2e1a00cc00122e20bbc38b89091766300401d826b0a0a025c00c800122e20bbc04b82db015e10bc020409787ba37141838b6d01ea268c765834102ce08641398ac50aea463a020c71712122ecc60089111162243c6e88ba709e201042bb8097231d02be000917113ea0bbc38b891111622eb44878ad5015e15dc68e40afa31e1a5c23e8bda8033290451f801905a101066dc86450081025e34b826d040a168a049c59d0b36101c2778302810f0eb4485406f8cb232f2022c7550ea20f1c34b822e805b11c42378242801f0e144ca812d0ce21d2423a91788003003c0008a250cf20cbc3738a3714d60084016890912222edc4588c8d0cbe0e14037817b13f615dc6884001801e011404380d301321a240008343068e02fc2998a850206074422584d907c2338c2d381a7125a2e8c19f400181e61a242bd83cd01a60bf42828b931356338c05f892d126224cc2998a85106234bc45887990896438478588290b4e246c0008444810f003c02282ef010e3a3c5134087801e0114177857b0e322424483891117662cfc4588ce3110a1d44785894d145a1a5c04b8a2f010e27a42998a8503a2136462e83e101263fdc0778710810f1c644838b3f19c6253448888b11e16244c3cc8909176e06e40438bbf06020d3c32f8a30812f17dc3a885150d62114a022c00f070a05ec2bb806f008a02fc0698689037221548024045801e01bc177871912261e64022868f144d0116177800f0e32244c3cc89111162241c59f838502f64a442bb837d00de39bc02289e880df0e143f58f0f1eba0932022cff7070a06e45df8a311aa219c41b38749028e04241cb83f904fa0f1c317806e801f1cbc0078045144a19e40238021148e31cc0dc86d3121e244456a88b108c6025c5398dc501ea169468e85770afa14bc22585f3057e041a04bc0450cf21cbc023800f148e06e45128c73122222c42318909176629ac19785151a3a19e463989130f3206e453583630afa49ec04b81df0d5e0af4090409792e20ff44da81430992140c1588120808b003c0228097015e37142df8206815f15ec06980f3132a04b405f83470372371407a85a50b7e1704056891b1b5a0c1c0dc857b0ce226542fb87550ea2022431a83c70d2e1f2c1178341067603ec8bc873f02ce08f411c86ff09c212a42d08521115a032c2f24097808a2654096867105de025c2998f9b132a1c5c5da89070d2e2cfc19c875507ce0f1c39f8190812f0bbc0228995025a19c438c890712222cfc45882750eaa1d441e38697045e45e423d830f01ea) (ReplayFast.packedGroup 6 0x2e38a8911175a241c59f890f15aa002c0109271025a00046e0809d15c6024423c8a2f0aee357c225852f01ee040c122409d94da28c4712809080171c540109271000224245d98c01013a241c59f8dc1001602b453182ef012a2872056c907167e243c56a875319f6444c33d86a706e6219485a84f11abe011e644804680170084000800a813b49c44838b3f1b8224245d98c0112261e644878ad50f662edc7688a4f14da29942308c850ea60af4465846922261b2c21188110392287c2f89054812b2ecc5db835d169e19ec88986a700a61b2c3d387ad1f5d002e0058a4e812345d40fe83891705022e0fa8988810f042c2d78003029a0252040cbb3169e21f442085d480ff0bf41cc9017191901e618083351082174a00dc103003501c628a814280df13e47d7406b942e2e440a28e5280b3160c2608544808f410c6144045879e0b8456190b707d20ee2020c1cb042500de38b8909176e2ecc281816b172a44a404390ea80631144109880110c9002e0058a4c8033140c00bc98512161b72007c4f91d45002e00b8a4b142e16a41a4871719da2424487890703ea07b43d98dd1167e33ec7d3869b199606540404001801e00040058171006219dc2dc80190e2100c600780f30002002c0b8810504d6034c001810b00621a241cc85af0d323314476883b0f6604841f287cf0efe0104238846b04ba096412f81b7026603440b640318016003c000817100fe075a005c00f0cf2034c000800b0cee373c2dc812d00621a2417e8399079a00dc671892b10760dbc129863f0c76333c37680630bce10fc1eb40378062000400585b90cee0e147ee8441087a083a018c0011a96002e007867901a6000c08580310d120bf41e682711b8216bc0aa8957125a207c09784670a860e140054031801e19e4085800300021b34096868104e216bc01b8e25125a24ac69787b30c3e119c02285af000217cc225830719e20d9456f816700610116007867900021b34096810b0d0200dc7128931116215ec3008063040e075201bc001001e09c4085838504ce1d248bc83bd087e1484787901b02ce080c6e24019828e10f403182010179003e00c800f00760bbc00080370cee16e4022871712122edc3888047073208ac3c540478b721c5c4848bb7164a2444458890f10da374433b826b144e028434b80c50aee2a02022c001006e16e433b800f005e006401d82ef14620bf41cc871912122edc18f81e5042a083a01bc019001e00ec13582ef000200dc36987171212243c4888bb71ba221b44588b25008a0bf41cc8c8d1f7e0794065826b1fe6011c10a81470212032415381590ad648ba023c68d18a611b2022ca27145e1a640504037801e006401d826b05de00042828037008a25945188a6d14821c5417e83990b5e3efc484890f12262dbc43e80f5176e2b543cc850107960f2464680ed0d9602143e08781105602dc0f581e71e5d01163b78c091b6642746298569054a0a8427a82150e0211543618ac5002202440354037801e006401d82ef00021a343408c5314620bf41cc8fbf019611b200cc001001e0bbc00c800105de003c01b91710076011c5208a3f187e2afc484890f12222edc6e88ad5175a22c40228bcf02b6357c225895104d601640498169055a14cc209847280b3357c22589510aee15f4293852f0a6603dc4f581b9193204542d184ef0f1a368402c404780020bbc007803b006e1c644848bb7008a243c6e88911116221b4135804717f202846ae869723b5011e023843d0a260c3c08d8710808f45c40238d1d13ea14cc04e8dc4808f15dc1194045a2e21d241cb9179098a10fc2908425019602f418a85bb0b7a0f7496040378d9a1cf439d80370a423c3c6134037887a177c5ab4019a2e200ec01b8019017a038a01bc5b90cee1d241cb9179087e14840658314803316e433b826b18a615a413780711c8a333c21e83d6801f00dc007800100321a0436982ef0a0a01140238971148e28dc92286e70732087c30081110e2a3efc03180ad1212243c4898bb710762dbc56a8799191a04840f28b1d14e623ec07880ed0c6a02143e1875f105602dc0f5905e808f0bbc59380010af62cfc67184470b720bdc40a8cf10281011601b800f0002006434082ef0b8a0e143a48397188e1c5c484890f122601145db883b15aa1e645238a37248a1b9c6468829043e180405a81e5163a05cc22f8a7300ee04bc07880ed05020dd431a81c3219d011601b8385000200643408749188e1d0c4838b3f008a15dc1be838106da399c6a890c509ea4a7c2dc863b06ce0b2c16686ff0c020692022c3c112ce0bd201bc001008a00dc6a58a72806f011439780471a3a01142d7800105de00dc38b89111162291c39780470372118c086890f15aa0d8c2bb857d060e371414b922d08960afc2fc81df0416022c0b3833c808b00041778019006e1c5c4838b3f0d0215ec3aa875100f20f1c34b85b9008a44ec31d867522f20ef41bf806e80f300dc2bd800105de1d5488987510bee448471283c71d5e18d41838dc50e2a1f2c7f985a50b760a5c48880ad040e2eb445880fb04fe27cc08a85a108b601e2037cdd71c9a1804386405185fe185a01bc00f0002006434082ef070a1d241cb9179087e14840658cd9062a07942dd85bd0d061804036400f85de28940078a131d1e003c00080190d02)) (q (ReplayFast.packedGroup 6 0x1f7c01888ab121236bc2ce403189f22d3c018404d808600045c88dc88087010c5398045145e4a0402687550aee0124002404d828a2872022c0450055010e2d780430056002c0268045146e0bbc51286e7248a012438c83990c020e044848ad705e208645db89fb191a0d64124404d808600ac17787191212243c4838ad5167e01147338577009200144ff82d30b1625342c08753078e3b246ed801b8f661b2c31a887516561eb4864801a8093002c01586810c02012438781470bce10ec20a835707120bd2024c00b00561a0411d8601008a3fcc38885bb052e48b415d814907760b1437f82f31bee01dc1c18748808b3fcc1838dc50b760a5c0a98045013e0e041ec91ba808b024439f823e8087000452a802b05de01ac38c8907167e32142bb8dc51fe616ec0f8809e805700ac00080df008a19e404c800b02621b4c27c857b021605341388e25163e225c054892d125624c402180b9105e1ecc4588ea30a120f943bf82310b3610ac03381cd04aa090a022c02b0cf209c404c810b0016000409880df008a13ec27e80d3009a02fc0248577190a24b4498862d11621192026c14d03720d1c06d8057009a32145e4892d125618b441787d510621fc408b8221129501362bf85810099015e1a381b9079e256c64d892d075a18b44be404d81b60d1c1a982430f9a00cc07d897a808b00ac33c8271013208dc085800b000204c406f80d3008a02fc024857706da321458f892d05f618b404d8d5302b90126081852f0896426c0794045829a036c0268045190a24b4495882f0faa20c404087f10091013606d887d11f21f4c45b888f105a354c28680498862252a022c5810afe15dc1a381b905fe01241e7895b12ae326c4968467075a20bc02282f480930bfc180863504861f2c21580fb01023f6a022c3890706142428580770502033a015c02b0e2900665d980190a2a2d3c2d48053008900ae0158a6b12122edc5a78bb30002295453985a912e20bbc5128053018a145400c80458f5621f418083350a1a0c648fa403190b6142c0cc901c80571c54022802b120e2cfc3a8890910b62d3c00080891cde01245258a6309f21ac4018850a80930114015800119a6232c52640458e2a00ac4838b3f008a32145314045920e2cfc01580011da2011466985f712c224444588f111cde243c56a89131212444c23483530c6a0bbc50e87e30f9a0124029813d01f21e9c05d81f50ebe10ac22b40459b562932015c57b1da216042bf857705de1c64484890f120e1ecc56a8b3f0056298c6f287531bb60f1c944808506e60c1c3ff887b003736a4904844b0b96006c297402b80020bbc2bf8581009a1c644898799120e2cfc4878ad512123b44015804512c202b450e40458e32241c59f8dc1121e2b5448487b317661d4c1e7808506e61ffc40b887b008a2ca2015c2ef0e32244c3cc89090de600ac822404d85de29345258b9100d6285c59483630e2e24244878bd317661ecc56a83cf0a2a02141048422808b172c211890320a900666568070801700840968019020a011400580910af63504079400b801604b402286770e862c840bf800100ad011600c80450002037c082814d001618440108099013a023c27c87511b1a24b4495892f015202e4316882f1a5e30ec42d8dd117ae2f7428785451e4201340e5805902c6102c18d408f813a006404c80450002037c0828021011e1a241e68dc1222a24b449789310c5a1f646e888b10fe603ca047c00b025a023a04ec0190132011400080df020a002c01085770af615fc2c080d3013a1a2405a80c907120c9a064d179001604b472340b587060b6204ec5a7079a370417e8399125a24ac497881f0c5a20c4697883b1ba213ec27e8fa517ae0dbc79082b707a9011600c81050d42008200cc12d00160064022869700020bbc33b8743164205fc01083fb0122015e1df82a50929011633b8743164205fc2dc863b0c720a6c57480768033008400082ef0e2e24245d98c01013a02d402b801914362ed438b85810afe24245a78bb7018a244c3cc8907167e243c6e887531bb6011c02240c598ae3eba023c4ef216901162a6898525b20eac7d140198e5e000401082ef013a02d402b871712122ecc60089111162241c59f890f1ba22e9c79080190e2e24245d98c01120e2cfc04a85810afe1c5c4878dd11e42241c59f8dc112122ecc60089130f3224444588ad51f6a2ca45ee804d008a0dcc057886509e2011a02bc2ef0e2e24245d98c0112261e644888bad121e2b546e88bb71496285c790835d17ba112c5da85770afe160429780f7020627b40dc8c99022a261402b83cf07f902d638b8909176630044898799120e2cfc4878ad5149e299450f8bb5015b169c6d48bb7169e2ecc02987531bb620343d685f11f5e3a8c3d8409d80421a840108f81000238c400582ef0e2e24245d98c0112261e644838b3f025a2994465802b1cde28c4047cb9d07120e0c8bc8e4680571adc35a85810e9e014c4da82dd0f4d00a633b863b0c72241492b8fe080331d5c8cd8f1107a20f3c2748018804f00ac013802921462522018d01d0ab200fa005c12d0042002c08280030216023c04e80ad125a24ac4978d2f0f6637443bf87cf1a06331449e8ab1139e357c0e4840b006102b61cf8dc101221a2204ec0010042002c08280df0216023c04c897f01e5) (ReplayFast.packedGroup 6 0x142414f89a90dbe10ac19a80510c86000c18f81bf072e0e64344830707ba2f541bc807d00f6094c16486390fca16fc105824a809303741d68b52807310c46c184f113ae12f2018c00b04d60bbc38c8909169e00e458c84f9122222c4483803b006208c4024802f0b22298c768857704c601ac47d40498e32243c6e8826b12122d3c58c806f122222c41188f0509f214245328407001a244c3cc8ad5009100362d885b30f0200344a088611f16264421b404984d62d3c83289f109f21d3443e8eb505f610a45168ac307ba077c8ad8492806300e4177800b007609ac38c8909169e01bc27c891111622edc8c582311e0a142436f8c8d003200c430e804880632d3c27c85090856003c0378b1910b6014401887e110ee15e40634019969e01bc58c801880730004177871912261e6448888b1175a243c56a886d1ba2242441d8bb71766002c01d826b0e9a25545258e2f009a1c2c30e8607149e00e406080fd00b206dc4da83ad0b3a101c561831f0a7e00ac0ef81ed10224b5202cc001001609ac4aa803b0c0e293c01c8a4d176e1c2c30e84ff107601645148c8d01ea0f240f6844d01de138c31a40598002002c3038a4f12aa019c1208058809b002c30380011c5e0bbc38c89130f322444458890f15aa002c01d826b0e9a293c02681b7136a0eb42ce8407158615f475a81de809b0004005803b05de013438c406789223c848bc86970b3101661ee83070f3e25040cb820b18f20d0407b810313da059c0dc8115043e013a026c909122222c45278a4b04d62ecc4aa8bb706ba38bc43e8eb5060208c44849039122222c44878dd11766013432c84e3139e041a026c90f15aa242442d814304821f743a5894102722f6c205854a80931c644848b4f00de2ecc024903918620c0419a81f880931c2438c8909176e2d3c007861d207216ac022c351030a0c8a01fc82f0f5d00ae2bc83048053028451c400b8002002c01580490052037c33c857b007e0264026857b19c60114344404d8b7213e4338892d125620bc42d85090a8a108423385e70c02047a022c5b90ce21d443aa8697078e0134033403f89f219e4069814d0da600fc02286891d3a338a022c57b06c60c1c02c892b12620114018405986c613e42bd80890bee1d54018884d115605842ce859b10920fbc25f8061001e223c20483ed09ad00c65a78f83006100fe2bd8837111e22545a78b3f158e22ac2fb81610b3a3c2c18185a703ea2c32014c2ef0092002c015867100021c644848b4f007e295427c8509084201642dc85e71fc218044829245023e00a466786ed074e09da02cc2ef0e3224245a78a5509f212142844031969e13e4284842b207226e4018403f80020bbc38c8907167e0124005802b0ce2184401f85b90af62dc43a883c70d2e0134033803500b1019e183816f02bd01362dc8e4d0c0200a201fc2ef0e32241c59f857b16e22444458890910b62edc0448ce3009a285c52581611a3a167401f81b707d61f7c3e085a700ce1c2c367832080cf151c1888c30806b15ec27c8909120e244488c8b4f10b62cfc45880350a1215142fb9029080a2a72026c907167e015a024c00b005601245ff804d0b7219c40a3836706d61afc31f841f01b22c743768b20809300ac308800b0da600043978049029a19e406f8099009a1a241e680d300ce1d542d3892d126218b445880f3042e3c2c78885d30116173a033c0490cf2002c015804d0d120f3400080df01a62eec05f82fd013215dc2bf8581020614bc0798217102a169c16a812f03f6055469184fb09fa1adc41e82430c5a06f2024c00b0056013430886d300021cbc024897114aa29ac51b87151212243c5d98b4f176e21b417786e7144a187474c8399064203544be89891d4607dc5234049801600ac026800100920f3494483cf07a2253451482ef14261c644848b4f176e010e06285a70e32241c59f890f15aa24245d9846900a6010c31a87a700a207d44e34049801600ac026861100ce0bbc38a8909120e244c5db883b167e1e640388e3f179601245a383d3102201fc50d82dd00d101c638a89130f32241c59f8909145a284c4a682dd136a014c5a391131bb61e9a034c5030f7e1c644848b4f065a1e4c0a18cab24f611da033c00b005601340008a290c221c5448489071ece2edc41d8b3f0afe16046ed8085102e01fc50b404d8ce20dc4026838308e901360ab830722f20e3c1c983db04de004403b837b07120aaa024c1b7073a0fe2021c5a70e32241c59f89092242014c61887ad0d9500ae021810b0002037c33c814d005615ec27c80d304e238940438b1f125624c40358045916208c2015c043021619e400080df029a00ac2e280450d120f3406982fd073200144ad892d125624c402488311e7220ec458857701e60dbc7888f0b04be043a021c043000201340338a5514e61c5427c89090dce23ea033c715009a113c021405980d228a2026c059009a010c0008a5509f229cc4b8830706c6002c01586811212243c4888913169e2edc47d8ad511621e6428585090462032c2108a2508520bfc03582ef0af241944fd80c500ce03c40ef406787f20fdc0d5806680d7216c27c8545006211c402887e080cf25c42bc806714220b8c16f87a680cf040c30082a306b2048c2f7404d86c6010c0268bd100ad0166177871880af15ec5b8838b0112)))) (q (q (q (ReplayFast.packedGroup 6 0x2433b85b900b200b4402884d10d222ac4768039050200fc148804b05ce09ac203868900920e6417e84f916a6044c1fb8c111a4a03541e380bf105a40ac01e403f801a04143978001001600c42e280090cee16e402c802d109a21a445588ed00720a0413580df100a00ec344803f00970d141a382f9017e16e4081822d048e3d2c13c403f85ce101c024839905fa13e45a9811307ee036c06a83c7017e00f412b81eb0fce349201ec2e7048610040a3810322b60d040ae820b03de08a201cc26b0076037c344803d07320bf4308810509f2053401c8adb09de127424b81250b3614240d581b90aee223c05f8c67020620e442b854b025e06a431d80e70ed500e606f8689007a0124082814d007e00e43c685a307e61b9201fc40700920e6417e84f9029a2d4c08980db0f1a140c0578b2d0f3a012c7c780f2807b0e640db806f01ba04cc01f4039939e0412016c00b00760034004805904d600c433b800101be13e45a7885b0a12419421080bf1522119c2a2857702063d2a004c00b04d6000400680df020a00ec001810b00121a240248039007a0964173839905fa05345a7883b0f661fa47c1836f03d60f240168622809308c40908839115100e6005803b001a0024344810b0006000406f8105007200f6135814d0d3202c4079403985fa09ac0a68b4f0f6601bc7c1803d079204743e74009801609ac006810b0006000406f810509f200c401d874d06c6015401c884d115608c4203804900120b9c1fb81df05820954026826b0216000c27c85af1f821882026c7090c42234c46c882f15ee0a52024c3dd060e00ec1a2834705f2456c05f400980120004005826b0076003406f810506c600c401c88ed115608c4203805500b6019c085800309f205342db806911f2070c88d40098002002c135803b001a037c0828363006200e447688ab0462101c2e2805500b6019c1ee83070216053402480091f06223c44c8af116ce16bc34c81a30649012608580490b6a0132033c70906020bfc026405b84d6042c00181b700de0374788888f11322bc43dc85410f9d0136085800309f2053402640398b8a037c02a810b04d613e45a7850b00720b9c033831300b6061c3e4823080b70bfc1b1810b04d60534035857900b5019e132826a80b709ac27c8b4f0a163e0c3d983630216000c0a68709063201ac3f4857704aa463c121869708e2187a01cc26b09f22d3c285850900de1ecc42d805507ba0c1c1b1810b0006053401c81bf00b615f40d8823106aa151c45788b5036604bc0c68dd10f3213c45968b0707f205741a18cc680b716dc135806704a6096c1ca811d13650156135810b000605341cb83ad07562f541bc812f04a60154455823100b609ac085800309f205342d78069903a2354033c621172e189202dc4f906020bfc18b86650a163a6c22c405586c609ac42d87b3007240742db85771cca188201ec39909f22d3c41d885b02420dbc12c825f04ba00f42bc878e809b1994024804d09de109c24f882f0fdd013612083090d961f8c34f81390c3e21642a540498216000c0a6875f04860a7c170869f09de1b8201cc4f9169e142c2848f8310b600e424f805a807313e45a7885b1f06142c3af86650fc2424a006c00d0053181c005400d8002002c01d83490e3224245db8b4f006209ac01c802909f241942848421001a19dc2dc8fe10bce0794646831f072e2c847ee8049152227a408184a507be05d40bc81a91d7618ec482828b0155012618383dd035a2b64386400d801600ec1a4871912122d3c135802909f214248c580d5122222c41188bb7018a00e4591890f1ba200c42e28251080e003443e40298002002c01d83490e3224245db80391646244c3cc89111162243c56a886d1ba200c41358a4f009219dc026831f03ca3f8402c8055150e1a5c01440599a9600c2026c0310b72002c01d80010732371451440498002293c5db800b00760d2459180310b8a09ac0c08a4d1c2a17d45e788fb1e2e082c280804914520e6464690eb02310126005819f006100e6005803b06921c644898799122222c44878ad510da37444848bb7169e09ac3a682fb0e121c2c17e82ff009203148c59065163208c418b85090842013401c800b006228c453689f507ba19dc2dc8fe106c2179c0d681d3108500e62038ac300710136005803b04d60d2438c8909121e37444368ad5122222c4024918b062e08c45a78b19176e031417f830105fa1c2448987990e9a01ac2bc804d00720b8434f8aea809b15dc518918f0d2e29046d480f10511012617d80310002293c0248bff14990126005800112aa09ac34c802880731e9c0ef91268063002c30380310132169c005826b0002037c27c803b020a01a40248869115603cc27880390b450126018800b00760124000826b0132169c06f84f9169e142c189887c80930004005826b007600c404c810501be13e43a6804d109a22ac46288ed0462101c02c81b7136a0eb402483ff05fa15b202cc10504d6101c1188069029a01644c280670482250414c40698cb210cc36c800e80cf3e940fa83ab1bdd01661358407029a1d3417e868900b2463c2bb8ac50b360ab427781df1382024a02cc2fb029a1a5c0cb8f210416261463786dd0592000a026c00b000209ac01d8031013204142d380df09f205345d98b4f176e3e94037800f1f06) (ReplayFast.packedGroup 6 0x9ac0308629123220e44908dd1123e34bc32b814d0b4e182425d809b0d12327c6f48cf5085a022a04dc2fd1eae231c3c2868a80ef001c03080170132003c0178237173e247c49287990c5a00bc00180d31aa609ac030803f1eae13fc28086d3029a141400c8b0b03da231c3a588270f7e07644c180b71e5d005e003807900ce005a014c0611f520f34737884d2006060a00bc00700c2076433c80d30132003c282801706c600a4001810b04e2026c5498b17076e2bd48b7891f123207b46978b3f223e130c642402980c207640698d7d0da619e40309121222600a46828a93162e057448f892503ea34bc3cc911f0a06208c1758f2f218606e41e380bf00b70c1c8ad40298cf201840a680290aee15ec02d803107820b541d4836b06f601dc18781e320b500a633086630c86444c89085f70ea2212418186cb0d2e050c0148337124a13843cc8684805341047a78e410481005e06980610d12005c326802880030004134409d80020f8a032c00100c90076000801c8137000409b40978002093a04ac0011551024e000817c81230004390408f80020872045c0010419021e0008c6a810300048a4407f8002368a03ec001241901ee0008fee80f300040e7407180024a12037c0011cb101ae000896c80d30004538406780020402030c00101fd017e0008a2280bb00040ee404d800227e2025c00114a501260008a76808b000453f40418002291201bc001141d00ce0008a348053169c17e8fa9074a37fc462892b162e11a4660911f1c7e07b45ca40178002169c06980ff029a1a2417e8fa9074a23144958469223e38fc31a80850d961f0c40b801700521ccc0538b17123e246480a881f107235a40b186ce80530e9417e86630052390448c90b9119220e40b18b42802f000407f80d30d120e940a6801700521ccc0538b17123e03340fa862d06d100a6331818e802f0e9417e80d72171001e00090d70002001c01d826b001e141400b8029055e000438b8909176629dc7d28c01121e37443d9885b0b4e48745548c9d14e2353c676826d012d00a600b87171212001c0c5871712122df44878ad50c524ac439a8397060e166434b82c909aa065a00bc001000e00bc36985a7007609ac38b8909121e244c5d98bb715aa1e64600818b14e2011428a870b002e0eb40db80f1063e0ffc0f981ed00920baa00bc00104d61c5c2d3802f008a24245d98a710a2a244c3cc890f15aa1ecc42d8bb704f60e6464680f103da00a446383e50c9e0a7a003c001000e1c5c4848bb31802244c3cc8907167e243c56a8dd10d22008400785a708d2447c88985030c6a2cac019914914ee2ed479085f5002e15dc01b83ad044a010445d84de80672df416b40078002003c38b890917662df4600800714fe306c512400780021c5c4838b3f121e2b544848b7d1766169c0038a230096444c02640078da6366c0038717120e2cfc4878ad5223e169c23491130a06208c365887f0c6a244c3cc8909176e2ecc02e805f075a06dc79781f31aa62cbc18f866900a2100c49d40078e2e241c59f890f15aa447c2d3846922261b2c3e089130f3224245db8bb30a0a001c1d581f522c2222c63d83011a4e3782003c717120e2cfc4878ad5223e169c23491130d961f044848bb70a0a090493d8061000e03840194061800227e438b8907167e243c56a911f0b4e11a436587c10c6a2444484850500c21c2c367834d201a1112030c241176621f4180805106d20d2c678849708961fb2021c001250a256c021405b876219cc23a405987020dec16a4055800211a431a8b2b06e621ec5388fef00a738942ec404d87860622025c6630e660a3c2e84049918e209a022c001120e098c13d4043800228d4942807e807b1bec7e78638805b00044b68a35250a0bf41cc81451b8239bc5a381650d920cac1fc82b50992208c175805d00c243847e28282801f0004016800f0132073c082800101fe037c2d3865701a607a4398891f0c5a20bc5cd898104d6439406f4027846e00fc47c4019876a07d4826400f800200b41ad800121ae00b400782ef004e00f2007c001005a00f41988909120e244459f88b105de000453b896d001e09ac04a8020801f014c42d8bb7169e2ecc27c918b00de006400784071e0a30a42218981085632e4824875f07421f8443b80c6807b00045118da5143d00b6000803d01fe037c03280030132317c07940278e3224245a78bb716fa41040218bb3004e00b2021c709008900f61778001007a294c6cd8a16807b0004024803d190229a201ec00100921c644848b7d007a09ac01784f9173e05dc43e801d009500f638c8909176e2df45a78049007a000438c8907167e24245db8b4f12da29fc6ed9113008500f6820803d16460114016403d8e322424384870b0079012e00082fd146a462c09483171b39011638385ad0b563a8c0224049800200ec51189491436289454687192232198c484890f120e24445be8ad5167e22c439a81610766224a01fc00105fa086a01ecbb3169e2df4029887d2082390403c403980020b3a018c14b189a0dc2016c71b1212014c38a890916fa41045d982ed20fa050c3d58c3106020cd418e8456805313fc28087810f0a19940158548801b13c421a400987020022005c36b05a900261c383c102a20042000c0290002003406f80310b8a002c01d872f020a)) (q (ReplayFast.packedGroup 5 0x16bc03081d9000600ec01f826b001a0fd44c180df019614cc28f843d040d002e002803b005e1b4c00580110122013438c806912261e644888bad121e2b544848bb7003a00cc0438399105232341e483ff0f060104076850304461baa008c005005e0074072400b82060014017801d007609ac38c8909176e4b4c03480330b5e0e6417e83211512032c02585331d0e081a004c14d00c2042c00182710b5e2a4c490891911aa2cfc3bf83e50c3e0224642895b057211c431a80510e6d00160058011000a002403080d30cf21a240ec80651836042c001827112420c1c2d78e51190e2cdc46a83c70aee1dfc30f825308ce0e3403782f4801300640058011005a001438c8909121e241c56a8b3f002a01ac03e80372242015c6ed9113001201a403d85af12b6321476483c70aee006a004c03102ae016400440118016004403080d30cf2037c0328b11000609c405f8e51011e0f1c02d4011802200666e9804480231b4c005802b043e1c64484890f120e1ecc56a8b3f005a00546ed911300321c644838b3f06c6015c033800d00620d7c38c8907167e0d8c02b8009860e055c004801100de0f6c1c740158e3224444588907167e24245be8b4f001a17143698a8d0f76446439a81610526361c65f8ddb002a140c4d887bf093a04942848511037211da016c097142d00ae10f802b0e3224244838b7d167e00f4223802c8057087c308871912122df401e802b006a00b6194802c8057012c7d48a2880170034005806101a619e401580050d120764183806100262ffc2bd80b2805719e4014868900ce19e403080170216000c13885af1526321c490891911aa2cfc30f8c8508ce15dc18382d523fa029200bc6010cde020c031843f002d00a60308fa9125600a2005c00b008a366c512400b80560014021800d0e2e019c4838b3f0016014c0348e250025014e0098907167e24245be857b0ea2112481a86f32232028a009c3071b8a47f42dd829700da0dda005c0130d2e1d443a985770af60f1c018800b0185010e0728032805700340158a250e2a2424487890716fa1ecc56a8b3f2242376c889808506e61ffc43d803d2242087c1838bff143a40d42d78052807b0ca402f402b801a320402287151212243c4838bb710761ecc56a8b3f2242376c8898085102e010c013c21f060e2ffc00cc0690b5e015200bc30f0c0216e4337803d06ae04446a8808d01d22732006c0070132005c135806100ee04143148923116224846e8891f0c5a246432b80d3029a003c282801903b241340f6808b021600fc0138b7522fe260c28084ff0e961e043df885d005602dc2cf84ef0019022e02e81050c22) (ReplayFast.packedGroup 4 0x2ee448987991162241c59f890916fa07146ed84b907e1002e489879912122df41778007000649c46a583af15262c045184001801e0434177800300420034008806b00be0124040804b006e1c645a280011212243c02383cf07a215fc5a78bb71ba220243658503018a3bc4005401185de000c38b890f1ba2320450f8f8100450036003822519e213642998103040e06bc5f9801f0019003e177800300421c5c484890716fa2cfc007830722b60f1c3a9808118363e02007c00325a601fa006c003017a3c22005c02505ca0902004cae11c821a9c3658f6f048100166a5801c80070014001802f007609ac1778039068a076401f810b02ba0d1c2d780bf04c20fd406f4003800a002c0698287001e002c33c80d300c20014001834503b2019c0ae8fd100121a2400b8064800719e40308343001a019400182711ca2023c1e383071dfd003e00580d3000a003c14386790686043408182250a6633c40c184d9001a0f840cd81a7024e38b477f833f1d9603ac18381db102a027444d807500e609e4085400d844a19e4086818300c20d0c1c0834502ba331c7c3868880170bbc002c0050076002c017803f0006003405f806103b2053439889830372248c49280d7119204ac458879907fe1e0c07982b31b6a16742758762801b0014017800b0216))) (q (q (ReplayFast.packedGroup 3 0x340c0628de10f19003617780030e3224445d68bb9120e2cfc4878dd112122edc5a780210016017c04880490102012c02691130cf6448404985db018a140c023879d1322013a005c2ef00061c644848907167e24445d68bb91162243c6e88b7d1902287c7c089e71d02172433d813e8013000417780070006008400480490102013466a8b451212243c48383fb00e20f441e787b315aa2cfc013801280130bbc00380030e3224245be8009142a287c01e89291a962872004c00305de000438c8907167e00847d6800b0ea62ed40ca82ef0e3224445d68bb9120e2cfc4848b7d001a19ec004400d85de000c38c8911175a) (ReplayFast.packedGroup 2 0x8400081050d4201e403081d901a6002c06f8b11011e02fc60d910f060e24841e38dd122b60a64174815c8017034c00180290d1204140308d4b001303cc494810a8003000417780030042002438c8909121e241c4888913169e2edc6e88b3f175a1e645dc800d0016017c04880490102012c889867b1bba)) (q (ReplayFast.packedGroup 1 0x1746338008800b001402080010076000c0248c3f122222c4487886d1ba201ac135805d18ce02540504005800200ec1a48007000a3da461f40018006) (ReplayFast.packedGroup 0 0xa000c08280610002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305314 : (runProg 6 (evenMask 217) (s2305314,get4 s2305314 0) p2305314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h51 h52 h58 h59 h61 h64 h90 h91 h100 h105 h107 h115 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305314 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,(R Z4036 u100 100),Z884,Z884⟩,Z1640,Z2686⟩,⟨⟨(R u7 Z296 7),Z3689,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1057,Z1884,Z2790⟩,⟨⟨(R u107 Z507 107),Z3840,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 Z1226 57),(R u57 Z2083 57),Z2909⟩,⟨⟨Z682,Z3945,Z682,Z682⟩,Z1460,(R u48 Z2392 48),Z3319⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3539,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,(R Z4060 u90 90),Z952,Z952⟩,Z1693,(R Z2722 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3739,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1097 70),(R u70 Z1935 70),(R u51 Z2811 51)⟩,⟨⟨Z569,Z3877,Z569,Z569⟩,(R Z1292 u58 58),(R (R Z2168 u105 105) u122 122),Z3096⟩,⟨⟨(R u71 Z727 71),Z3971,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3596,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z988,(R Z4109 u100 100),Z988,Z988⟩,(R Z1741 u100 100),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z402 65),Z3783,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1130 7),(R u7 Z1971 7),Z2840⟩,⟨⟨Z607,Z3903,Z607,Z607⟩,(R (R u91 Z1374 91) u123 123),Z2291,Z3204⟩,⟨⟨(R u1 Z795 1),(R Z3991 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1529 u90 90) u96 96),(R u121 Z2532 121),Z3413⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3641,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1025 u5 5),Z4139,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1823 u44 44) u52 52),Z2770⟩,⟨⟨Z443,Z3816,Z443,Z443⟩,(R u32 Z1172 32),Z2011,(R Z2883 u64 64)⟩,⟨⟨(R u6 Z635 6),Z3929,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1427 u90 90) u96 96),Z2361,Z3257⟩,⟨⟨(R u65 Z837 65),Z4013,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1576,Z2579,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3512,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z897 u90 90),Z4043,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u1 Z1650 1),(R Z2695 u115 115)⟩,⟨⟨(R u71 Z302 71),Z3701,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1069 6),Z1892,Z2794⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3859,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,(R u121 (R u91 Z1257 91) 121),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z695 7),Z3951,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,(R u107 Z2419 107),Z3323⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3548,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z973 u52 52),Z4079,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1699,Z2727⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3758,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1103 70),(R u70 Z1944 70),Z2815⟩,⟨⟨Z577,Z3881,Z577,Z577⟩,(R u91 Z1349 91),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z735,Z3975,Z735,Z735⟩,Z1491,(R u57 Z2493 57),Z3375⟩⟩,⟨⟨⟨Z161,Z3613,Z161,Z161⟩,⟨Z999,Z4114,Z999,Z999⟩,(R Z1745 u100 100),Z2756⟩,⟨⟨(R Z417 u105 105),Z3789,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1144 71),(R u7 Z1978 7),(R Z2853 u115 115)⟩,⟨⟨Z613,(R Z3907 u90 90),Z613,Z613⟩,(R u32 Z1388 32),(R (R Z2300 u46 46) u61 61),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3997,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1536 32),Z2548,Z3424⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3653,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1034,Z4151,Z1034,Z1034⟩,Z1853,Z2777⟩,⟨⟨Z454,Z3825,Z454,Z454⟩,(R u32 Z1181 32),(R u48 Z2019 48),Z2887⟩,⟨⟨(R u6 Z647 6),Z3933,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1440,Z2372,(R Z3261 u125 125)⟩,⟨⟨Z849,Z4018,Z849,Z849⟩,(R u32 Z1589 32),(R Z2589 u122 122),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u51 Z911 51),Z4047,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1661,Z2700⟩,⟨⟨(R u71 Z310 71),Z3708,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1076 6),Z1905,Z2803⟩,⟨⟨(R Z550 u44 44),Z3863,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1271,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3957,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),Z2424,Z3331⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3566,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z978,Z4086,Z978,Z978⟩,Z1707,Z2733⟩,⟨⟨(R u1 Z373 1),Z3762,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1116 7),(R u70 Z1950 70),Z2820⟩,⟨⟨Z583,Z3885,Z583,Z583⟩,(R u91 Z1359 91),(R u107 Z2252 107),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3979,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1496 32),(R u57 (R u51 Z2502 51) 57),Z3382⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3617,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1003,Z4120,Z1003,Z1003⟩,(R Z1768 u43 43),Z2760⟩,⟨⟨Z427,Z3803,Z427,Z427⟩,(R u71 Z1152 71),(R u71 Z1994 71),(R Z2858 u115 115)⟩,⟨⟨Z622,(R Z3915 u100 100),Z622,Z622⟩,(R u32 Z1392 32),Z2311,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z814,Z4005,Z814,Z814⟩,(R u32 Z1544 32),(R (R Z2563 u52 52) u58 58),Z3432⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3660,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1041,Z4160,Z1041,Z1041⟩,Z1869,Z2781⟩,⟨⟨(R Z471 u90 90),Z3829,(R Z471 u90 90),(R Z471 u90 90)⟩,Z1196,(R u48 Z2028 48),Z2892⟩,⟨⟨(R u70 Z664 70),Z3937,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1451 u61 61),(R Z2378 u112 112),Z3295⟩,⟨⟨Z858,Z4025,Z858,Z858⟩,(R u32 Z1601 32),(R u51 Z2613 51),Z3483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z929 91),(R Z4054 u90 90),(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1679 65),Z2710⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3715,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1089 70),(R u6 Z1918 6),(R u51 Z2807 51)⟩,⟨⟨Z556,Z3873,Z556,Z556⟩,Z1277,Z2161,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3965,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1482 32),(R u48 Z2444 48),Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3589,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R Z4102 u100 100),Z982,Z982⟩,Z1724,(R Z2747 u125 125)⟩,⟨⟨(R u1 Z385 1),Z3776,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1124 7),(R u7 Z1962 7),Z2830⟩,⟨⟨(R Z601 u5 5),Z3898,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u91 Z1370 91) u123 123),(R (R Z2275 u100 100) u112 112),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),(R Z3983 u90 90),(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1506,(R u121 Z2519 121),Z3388⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3623,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1013,Z4135,Z1013,Z1013⟩,Z1803,Z2765⟩,⟨⟨Z434,Z3809,Z434,Z434⟩,Z1158,(R u71 Z2002 71),Z2875⟩,⟨⟨(R Z630 u69 69),Z3921,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 Z1409 91),(R Z2326 u125 125),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u65 Z830 65),Z4009,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1571 91),Z2568,Z3437⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3668,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1051 u69 69),Z4164,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1879,Z2785⟩,⟨⟨(R (R Z499 u27 27) u43 43),Z3833,(R (R Z499 u27 27) u43 43),(R (R Z499 u27 27) u43 43)⟩,(R Z1215 u96 96),(R u57 Z2070 57),Z2903⟩,⟨⟨(R u70 Z674 70),Z3941,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1455,(R u48 Z2384 48),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z868,Z4030,Z868,Z868⟩,(R (R u32 Z1610 32) u64 64),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3508,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z892 u90 90),Z4037,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u1 Z1644 1),Z2688⟩,⟨⟨(R u7 Z297 7),Z3690,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1060 6),Z1886,Z2791⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3841,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,(R u57 Z1234 57),(R Z2086 u43 43),Z2910⟩,⟨⟨Z686,Z3946,Z686,Z686⟩,Z1462,Z2396,Z3320⟩⟩,⟨⟨⟨Z35,Z3545,Z35,Z35⟩,⟨Z954,(R Z4061 u90 90),Z954,Z954⟩,Z1695,(R Z2724 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3752,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1099 70),(R u70 Z1938 70),(R u51 Z2812 51)⟩,⟨⟨Z574,Z3878,Z574,Z574⟩,(R Z1293 u58 58),(R u107 Z2203 107),Z3097⟩,⟨⟨(R u71 Z729 71),Z3972,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3602,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z992,(R Z4110 u100 100),Z992,Z992⟩,(R Z1742 u100 100),Z2753⟩,⟨⟨(R u65 Z405 65),Z3784,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1132,(R u7 Z1973 7),Z2841⟩,⟨⟨Z609,Z3904,Z609,Z609⟩,Z1375,Z2294,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u1 Z798 1),(R Z3992 u100 100),(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1530 u90 90) u96 96),(R Z2537 u115 115),Z3415⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3644,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1027 u5 5),Z4148,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1824 u44 44) u52 52),Z2771⟩,⟨⟨Z446,Z3817,Z446,Z446⟩,(R u32 Z1174 32),(R u48 Z2013 48),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u6 Z638 6),Z3930,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1428,Z2362,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z840,Z4014,Z840,Z840⟩,(R u91 Z1578 91),Z2580,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3514,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z4044,Z898,Z898⟩,(R u1 Z1653 1),(R (R Z2696 u100 100) u115 115)⟩,⟨⟨(R u71 Z303 71),Z3703,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1071 6),Z1895,Z2796⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3860,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R u121 (R u91 Z1258 91) 121),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z697 7),Z3952,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1471,(R u107 Z2420 107),Z3325⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3550,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z975 u52 52),Z4081,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1701,Z2729⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3759,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1105,(R u70 Z1946 70),(R u51 Z2817 51)⟩,⟨⟨Z578,Z3882,Z578,Z578⟩,(R u91 Z1351 91),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z739,Z3976,Z739,Z739⟩,(R u32 Z1492 32),(R u57 Z2496 57),Z3376⟩⟩,⟨⟨⟨Z162,Z3614,Z162,Z162⟩,⟨Z1000,Z4116,Z1000,Z1000⟩,Z1746,Z2757⟩,⟨⟨Z421,Z3791,Z421,Z421⟩,(R u71 Z1146 71),(R u71 Z1988 71),(R Z2854 u115 115)⟩,⟨⟨Z616,(R Z3908 u90 90),Z616,Z616⟩,Z1389,(R (R Z2301 u46 46) u61 61),(R Z3210 u122 122)⟩,⟨⟨(R u1 Z806 1),Z3998,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1537 32),Z2551,Z3425⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3654,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1035,Z4152,Z1035,Z1035⟩,Z1860,Z2778⟩,⟨⟨Z460,Z3826,Z460,Z460⟩,Z1186,(R u48 Z2022 48),Z2888⟩,⟨⟨(R u6 Z650 6),Z3934,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1445,Z2374,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z850,(R Z4020 u100 100),Z850,Z850⟩,(R u32 Z1590 32),(R Z2591 u122 122),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z919 u27 27),(R Z4049 u90 90),(R Z919 u27 27),(R Z919 u27 27)⟩,(R u65 Z1670 65),Z2703⟩,⟨⟨(R u71 Z311 71),Z3710,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1077 6),(R u6 Z1909 6),Z2804⟩,⟨⟨(R Z551 u44 44),Z3864,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1272,Z2154,Z3052⟩,⟨⟨(R u7 Z704 7),Z3958,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1479 u125 125),(R u107 Z2425 107),Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3568,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z979,Z4087,Z979,Z979⟩,Z1710,Z2738⟩,⟨⟨(R u1 Z376 1),Z3763,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1118 7),(R u70 Z1951 70),Z2821⟩,⟨⟨Z590,Z3886,Z590,Z590⟩,(R u91 Z1360 91),(R u107 Z2253 107),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u32 Z751 32),Z3980,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1497 32),(R u57 (R u51 Z2503 51) 57),Z3384⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3618,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1004,Z4121,Z1004,Z1004⟩,(R u107 Z1783 107),Z2761⟩,⟨⟨Z428,Z3805,Z428,Z428⟩,(R u71 Z1153 71),(R u71 Z1997 71),Z2859⟩,⟨⟨Z625,(R Z3916 u100 100),Z625,Z625⟩,(R u32 Z1393 32),Z2317,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z821 65),Z4006,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1549,(R (R Z2565 u52 52) u58 58),Z3433⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3661,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,Z4161,Z1043,Z1043⟩,(R Z1874 u5 5),Z2782⟩,⟨⟨(R Z472 u90 90),Z3830,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1202,Z2034,Z2896⟩,⟨⟨(R u70 Z667 70),Z3938,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1452 u61 61),(R Z2379 u112 112),Z3301⟩,⟨⟨Z860,Z4027,Z860,Z860⟩,(R u32 Z1604 32),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3530,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z935 91),(R Z4056 u90 90),(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1682 65),Z2712⟩,⟨⟨Z315,Z3733,Z315,Z315⟩,(R u70 Z1091 70),(R u6 Z1921 6),Z2808⟩,⟨⟨Z557,Z3874,Z557,Z557⟩,Z1283,(R (R Z2164 u105 105) u122 122),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 Z721 71),Z3966,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1483 32),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3591,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z984,(R Z4104 u100 100),Z984,Z984⟩,Z1725,(R Z2748 u125 125)⟩,⟨⟨Z391,Z3778,Z391,Z391⟩,(R u7 Z1126 7),(R u7 Z1965 7),Z2834⟩,⟨⟨(R Z602 u5 5),Z3900,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u91 Z1371 91) u123 123),Z2276,Z3198⟩,⟨⟨(R (R Z789 u96 96) u112 112),(R Z3984 u90 90),(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1516,(R u121 Z2522 121),Z3390⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3629,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1017,Z4136,Z1017,Z1017⟩,Z1806,Z2766⟩,⟨⟨Z437,Z3810,Z437,Z437⟩,Z1163,(R u71 Z2003 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z631 u69 69),Z3922,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u91 Z1410 91),(R (R Z2327 u105 105) u125 125),Z3245⟩,⟨⟨(R u65 Z832 65),Z4010,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u91 Z1572 91),Z2570,Z3439⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3670,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1053 u69 69),Z4165,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1880,Z2786⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3835,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,Z1216,(R u57 Z2072 57),Z2906⟩,⟨⟨(R u70 Z676 70),Z3942,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,(R u48 Z2385 48),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z872,Z4031,Z872,Z872⟩,(R (R u32 Z1611 32) u64 64),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3509,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z895 u90 90),Z4039,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u1 Z1647 1),Z2691⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3696,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1063 6),Z1889,Z2792⟩,⟨⟨(R u91 Z512 91),Z3854,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u57 Z1235 57),Z2117,Z2911⟩,⟨⟨(R u7 Z688 7),(R Z3947 u90 90),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1465,Z2398,Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3546,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z957,(R Z4062 u90 90),Z957,Z957⟩,Z1696,(R Z2725 u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3756,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1100 70),(R u70 Z1940 70),(R u51 Z2813 51)⟩,⟨⟨Z575,Z3879,Z575,Z575⟩,(R Z1294 u58 58),(R u107 Z2205 107),Z3098⟩,⟨⟨(R u71 Z730 71),Z3973,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,Z2488,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3610,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z995,(R Z4111 u100 100),Z995,Z995⟩,(R Z1743 u100 100),Z2754⟩,⟨⟨(R u65 Z408 65),Z3786,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1139 71),(R u7 Z1974 7),Z2846⟩,⟨⟨Z610,Z3905,Z610,Z610⟩,(R u32 Z1386 32),(R (R Z2297 u46 46) u61 61),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u1 Z800 1),Z3993,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1533 u90 90) u96 96),Z2541,Z3417⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3651,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1028 u5 5),Z4149,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1825 u44 44) u52 52),Z2775⟩,⟨⟨Z448,Z3821,Z448,Z448⟩,Z1176,Z2014,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z641 6),Z3931,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1430,Z2363,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z845,Z4015,Z845,Z845⟩,(R u91 Z1579 91),Z2583,Z3452⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3515,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u51 Z902 51),Z4045,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u1 Z1655 1),(R (R Z2697 u100 100) u115 115)⟩,⟨⟨(R u71 Z308 71),Z3706,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1073 6),(R Z1900 u69 69),Z2797⟩,⟨⟨Z527,Z3861,Z527,Z527⟩,(R u121 Z1260 121),(R (R Z2141 u44 44) u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z700 7),(R Z3955 u100 100),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1476 u125 125),(R u107 Z2421 107),Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3563,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z976 u52 52),Z4083,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1704,Z2730⟩,⟨⟨Z368,Z3760,Z368,Z368⟩,Z1110,(R u70 Z1947 70),(R u51 Z2818 51)⟩,⟨⟨Z579,Z3883,Z579,Z579⟩,(R u91 Z1354 91),(R (R u107 Z2221 107) u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u32 Z745 32),Z3977,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1493 32),(R u57 Z2497 57),Z3378⟩⟩,⟨⟨⟨Z163,Z3615,Z163,Z163⟩,⟨Z1001,Z4118,Z1001,Z1001⟩,(R u51 Z1749 51),Z2758⟩,⟨⟨Z424,Z3792,Z424,Z424⟩,(R u71 Z1148 71),(R u71 Z1991 71),(R Z2855 u115 115)⟩,⟨⟨Z618,Z3911,Z618,Z618⟩,Z1390,Z2304,Z3211⟩,⟨⟨(R u1 Z809 1),Z4001,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1538 32),Z2560,Z3427⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3656,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1037,Z4158,Z1037,Z1037⟩,Z1864,Z2779⟩,⟨⟨(R Z468 u90 90),Z3827,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1190,Z2023,Z2890⟩,⟨⟨(R Z656 u46 46),Z3935,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1449,(R Z2376 u112 112),Z3291⟩,⟨⟨Z854,Z4021,Z854,Z854⟩,(R u32 Z1593 32),(R Z2592 u122 122),Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3522,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z925,(R (R Z4051 u90 90) u100 100),Z925,Z925⟩,(R u65 Z1673 65),Z2704⟩,⟨⟨(R u71 Z312 71),Z3712,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1079,(R u6 Z1912 6),Z2805⟩,⟨⟨(R Z552 u44 44),Z3866,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1274,Z2156,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z706 7),Z3961,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1480 u125 125),(R u107 Z2427 107),Z3335⟩⟩,⟨⟨⟨Z88,Z3569,Z88,Z88⟩,⟨Z980,Z4088,Z980,Z980⟩,Z1715,Z2739⟩,⟨⟨(R u1 Z377 1),Z3764,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1120 7),Z1952,(R u51 Z2823 51)⟩,⟨⟨Z596,Z3896,Z596,Z596⟩,(R u91 Z1362 91),(R u107 Z2259 107),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u48 Z752 48),Z3981,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1499,(R u57 Z2505 57),Z3385⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3619,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1008,Z4122,Z1008,Z1008⟩,(R (R Z1795 u100 100) u115 115),Z2762⟩,⟨⟨Z431,Z3806,Z431,Z431⟩,(R u71 Z1155 71),(R u71 Z1999 71),Z2862⟩,⟨⟨(R Z627 u69 69),Z3917,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1394 32),(R (R Z2323 u105 105) u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4007,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1550,(R Z2566 u58 58),Z3434⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3663,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z4162,Z1045,Z1045⟩,(R Z1875 u5 5),Z2783⟩,⟨⟨(R Z473 u90 90),Z3831,(R Z473 u90 90),(R Z473 u90 90)⟩,(R Z1210 u96 96),(R (R Z2059 u100 100) u112 112),Z2900⟩,⟨⟨(R u70 Z668 70),Z3939,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1453 u61 61),(R Z2381 u112 112),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z863,Z4028,Z863,Z863⟩,(R u32 Z1608 32),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3531,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z947 u115 115),(R Z4058 u90 90),(R Z947 u115 115),(R Z947 u115 115)⟩,(R u65 Z1685 65),Z2713⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3735,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1093 70),(R u6 Z1924 6),Z2809⟩,⟨⟨Z562,Z3875,Z562,Z562⟩,Z1286,(R (R Z2166 u105 105) u122 122),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3969,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1484 32),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3593,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R Z4106 u100 100),Z986,Z986⟩,Z1727,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3780,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1127 7),(R u7 Z1967 7),Z2835⟩,⟨⟨(R Z604 u5 5),Z3901,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R u91 Z1372 91) u123 123),Z2287,Z3199⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3987,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1517,(R u121 Z2523 121),Z3410⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3632,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1019,Z4137,Z1019,Z1019⟩,Z1812,Z2767⟩,⟨⟨Z440,Z3811,Z440,Z440⟩,Z1164,(R u71 Z2004 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z632 u69 69),Z3925,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u91 Z1411 91),(R (R Z2328 u105 105) u125 125),Z3246⟩,⟨⟨(R u65 Z834 65),Z4011,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u91 Z1573 91),Z2571,Z3441⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3672,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1055 u69 69),Z4166,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1881,Z2787⟩,⟨⟨(R u91 Z503 91),Z3837,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u57 Z1223 57),(R u57 Z2074 57),Z2907⟩,⟨⟨(R u70 Z677 70),Z3943,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,(R u48 Z2386 48),Z3317⟩,⟨⟨Z875,(R Z4032 u90 90),Z875,Z875⟩,(R (R u32 Z1612 32) u64 64),(R (R u51 Z2620 51) u59 59),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3510,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z896 u90 90),Z4041,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u1 Z1649 1),(R (R Z2694 u100 100) u115 115)⟩,⟨⟨(R u71 Z301 71),Z3699,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1067 6),Z1890,Z2793⟩,⟨⟨(R u107 Z513 107),Z3858,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 (R u91 Z1255 91) 121),Z2126,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z694 7),(R Z3948 u90 90),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1466,(R Z2408 u43 43),Z3322⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3547,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z963,(R Z4078 u100 100),Z963,Z963⟩,Z1698,(R Z2726 u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3757,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1102 70),(R u70 Z1941 70),Z2814⟩,⟨⟨Z576,Z3880,Z576,Z576⟩,(R Z1295 u58 58),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z732 71),Z3974,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1490,(R u57 (R u51 Z2490 51) 57),Z3373⟩⟩,⟨⟨⟨Z141,Z3611,Z141,Z141⟩,⟨Z998,(R Z4112 u100 100),Z998,Z998⟩,Z1744,Z2755⟩,⟨⟨(R u65 Z411 65),Z3787,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1142 71),(R u7 Z1976 7),Z2847⟩,⟨⟨Z612,Z3906,Z612,Z612⟩,(R u32 Z1387 32),(R (R Z2299 u46 46) u61 61),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u1 Z802 1),Z3994,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1534,Z2547,Z3418⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3652,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1032,Z4150,Z1032,Z1032⟩,Z1852,Z2776⟩,⟨⟨Z451,Z3823,Z451,Z451⟩,(R u32 Z1178 32),(R u48 Z2016 48),Z2886⟩,⟨⟨(R u6 Z644 6),Z3932,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1434,Z2365,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z847,(R Z4016 u90 90),Z847,Z847⟩,(R Z1584 u96 96),(R Z2588 u122 122),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u51 Z905 51),Z4046,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u1 Z1659 1),(R (R Z2698 u100 100) u115 115)⟩,⟨⟨(R u71 Z309 71),Z3707,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1074 6),(R Z1901 u69 69),Z2802⟩,⟨⟨Z538,Z3862,Z538,Z538⟩,(R u121 Z1261 121),(R (R Z2142 u46 46) u58 58),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z701 7),(R Z3956 u100 100),(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1477 u125 125),Z2422,Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3564,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z977 u52 52),Z4085,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1705,Z2732⟩,⟨⟨(R u1 Z370 1),Z3761,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1113 7),(R u70 Z1949 70),(R u51 Z2819 51)⟩,⟨⟨Z580,Z3884,Z580,Z580⟩,(R u91 Z1356 91),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3158⟩,⟨⟨(R u48 Z746 48),Z3978,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1494 32),(R u57 (R u51 Z2499 51) 57),Z3380⟩⟩,⟨⟨⟨Z164,Z3616,Z164,Z164⟩,⟨Z1002,Z4119,Z1002,Z1002⟩,(R u51 Z1752 51),Z2759⟩,⟨⟨Z425,Z3801,Z425,Z425⟩,(R u71 Z1150 71),(R u71 Z1993 71),(R Z2857 u115 115)⟩,⟨⟨Z619,Z3912,Z619,Z619⟩,Z1391,Z2306,Z3231⟩,⟨⟨(R u1 Z811 1),Z4002,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1543 32),(R (R Z2562 u52 52) u58 58),Z3430⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3658,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1039,Z4159,Z1039,Z1039⟩,Z1866,Z2780⟩,⟨⟨Z469,Z3828,Z469,Z469⟩,Z1193,(R u48 Z2025 48),Z2891⟩,⟨⟨(R u70 Z661 70),Z3936,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1450 u61 61),(R Z2377 u112 112),Z3292⟩,⟨⟨Z856,Z4023,Z856,Z856⟩,(R u32 Z1595 32),(R Z2593 u122 122),Z3479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z926 91),(R Z4052 u90 90),(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1676 65),Z2706⟩,⟨⟨(R u71 Z313 71),Z3713,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1086 70),(R u6 Z1915 6),Z2806⟩,⟨⟨(R Z553 u44 44),Z3868,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1275,Z2158,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3962,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,(R Z2432 u112 112),Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3570,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z981,Z4089,Z981,Z981⟩,Z1716,Z2745⟩,⟨⟨(R u1 Z383 1),Z3775,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1122 7),Z1958,(R u51 Z2824 51)⟩,⟨⟨Z599,Z3897,Z599,Z599⟩,(R u91 Z1365 91),Z2265,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3982,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1500,(R u57 Z2506 57),Z3386⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3620,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1009,Z4133,Z1009,Z1009⟩,Z1800,Z2764⟩,⟨⟨Z433,Z3808,Z433,Z433⟩,(R u71 Z1156 71),(R u71 Z2000 71),Z2863⟩,⟨⟨(R Z628 u69 69),Z3918,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1395,(R (R Z2325 u105 105) u125 125),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z826 65),Z4008,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1560 u27 27),(R (R Z2567 u52 52) u58 58),Z3436⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3665,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1048,Z4163,Z1048,Z1048⟩,(R Z1876 u5 5),Z2784⟩,⟨⟨Z474,Z3832,Z474,Z474⟩,(R Z1213 u96 96),(R (R Z2063 u100 100) u112 112),Z2902⟩,⟨⟨(R u70 Z670 70),Z3940,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1454 u61 61),Z2382,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z866,Z4029,Z866,Z866⟩,(R (R u32 Z1609 32) u64 64),(R (R u51 Z2617 51) u52 52),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3534,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,(R Z4059 u90 90),Z951,Z951⟩,(R Z1687 u105 105),(R Z2721 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3737,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1095 70),(R Z1926 u46 46),Z2810⟩,⟨⟨Z563,Z3876,Z563,Z563⟩,(R Z1291 u58 58),(R (R Z2167 u105 105) u122 122),Z3095⟩,⟨⟨(R u71 Z726 71),Z3970,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1485 32),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3595,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z987,(R Z4108 u100 100),Z987,Z987⟩,Z1736,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3782,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1129 7),(R u7 Z1968 7),Z2836⟩,⟨⟨(R Z606 u5 5),Z3902,(R Z606 u5 5),(R Z606 u5 5)⟩,(R (R u91 Z1373 91) u123 123),Z2289,Z3200⟩,⟨⟨Z792,Z3988,Z792,Z792⟩,(R (R Z1528 u90 90) u96 96),(R u121 Z2531 121),Z3412⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3633,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1022,Z4138,Z1022,Z1022⟩,(R (R Z1820 u44 44) u52 52),Z2768⟩,⟨⟨Z442,Z3813,Z442,Z442⟩,(R u32 Z1168 32),Z2005,(R Z2882 u52 52)⟩,⟨⟨Z633,Z3926,Z633,Z633⟩,Z1421,Z2360,Z3247⟩,⟨⟨(R u65 Z835 65),Z4012,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1575,Z2573,Z3443⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3674,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1056 u69 69),Z4167,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1883,Z2788⟩,⟨⟨(R u107 Z504 107),Z3839,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u57 Z1225 57),(R u57 Z2081 57),Z2908⟩,⟨⟨(R u70 Z679 70),Z3944,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1459,(R u48 Z2390 48),Z3318⟩,⟨⟨Z878,Z4034,Z878,Z878⟩,(R (R u32 Z1613 32) u64 64),Z2684,Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305314 ok2305314)
