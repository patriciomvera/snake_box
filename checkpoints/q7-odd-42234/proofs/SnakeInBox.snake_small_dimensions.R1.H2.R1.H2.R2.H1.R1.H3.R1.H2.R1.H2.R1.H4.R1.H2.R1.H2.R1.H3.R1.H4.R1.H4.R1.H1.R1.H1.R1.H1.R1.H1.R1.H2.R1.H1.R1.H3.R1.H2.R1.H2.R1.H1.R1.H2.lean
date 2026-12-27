import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2454558 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 139104127639781) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 3506535) (lf 11208532131) (lf 11208532131)) (lf 7010609527555859234970) (lf 12544200349672429731860)) (node (node (lf 385055) (lf 206716307046488) (lf 385055) (lf 385055)) (node (lf 92919941079177) (lf 15301640197) (lf 92919941079177) (lf 92919941079177)) (lf 35738356260897) (lf 6241869909)) (node (node (lf 117110136348821) (lf 3244301) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449600047) (lf 16912449553) (lf 7449600047) (lf 7449600047)) (lf 125908377247941) (lf 106993846205060452603936802)) (node (node (lf 1946378261) (lf 3359035) (lf 1946378261) (lf 1946378261)) (node (lf 828761849185206420) (lf 16912449622) (lf 828761849185206420) (lf 828761849185206420)) (lf 7315628109) (lf 66527500755045))) (node (node (node (lf 1597603) (lf 7449960527) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 3482023) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311925) (lf 990910679573102740)) (node (node (lf 401425) (lf 1121531562716496056) (lf 401425) (lf 401425)) (node (lf 58827831861283) (lf 11274616839) (lf 58827831861283) (lf 58827831861283)) (lf 141300197728441) (lf 121510733455517)) (node (node (lf 83573018345606) (lf 3227927) (lf 83573018345606) (lf 83573018345606)) (node (lf 11215841098488869093392) (lf 105564391079976) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14564335815) (lf 55531981545509)) (node (node (lf 12684861589) (lf 3195205) (lf 12684861589) (lf 12684861589)) (lf 4362543157) (lf 5302214727) (lf 1908965))) (node (node (node (lf 1122439) (lf 16040960177) (lf 1122439) (lf 1122439)) (node (lf 8412490009117514285188) (lf 3219847) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557138605) (lf 5973401625)) (node (node (lf 82814444134824463330082835) (lf 139104060407996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053944579064422562) (lf 15435874311) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570601027) (lf 778319)) (node (node (lf 119307280507017) (lf 3391779) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557187603) (lf 128654940913716) (lf 3557187603) (lf 3557187603)) (lf 1044953874766004360) (lf 128108474179749)) (node (node (lf 12819112095) (lf 3424597) (lf 12819112095) (lf 12819112095)) (lf 35737953443865) (lf 8781650092566125297862) (lf 13355938164705535475786))) (node (node (node (lf 1286289) (lf 1153052362061512880) (lf 1286289) (lf 1286289)) (node (lf 127005338427555) (lf 10200743941) (lf 127005338427555) (lf 127005338427555)) (lf 4362592303) (lf 12765570287955624935450)) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 12885426193) (lf 11879686309) (lf 11879686309)) (lf 1613893) (lf 6241853473)) (node (node (lf 10404368998033204142098) (lf 3359023) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538930286613) (lf 126456722931776) (lf 33538930286613) (lf 33538930286613)) (lf 129207314768067) (lf 13208337187768711561254)) (node (node (lf 106113677910173) (lf 3408225) (lf 106113677910173) (lf 106113677910173)) (lf 1116998273120665752) (lf 6107586579) (lf 1071985919098699946)))) (node (node (node (node (lf 286739) (lf 139104127639725) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 3391851) (lf 11476983971) (lf 11476983971)) (lf 846779546229620890) (lf 121510330785989)) (node (node (lf 1433745) (lf 1693419987324829752) (lf 1433745) (lf 1433745)) (node (lf 97318121808009) (lf 15704342533) (lf 97318121808009) (lf 97318121808009)) (lf 11806208975238779568176) (lf 68725718605909)) (node (node (lf 7822230220957683957892) (lf 3162383) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 102264782405656) (lf 12819243183) (lf 12819243183)) (lf 56630687948871) (lf 15369789603)) (node (node (lf 4093911069) (lf 3178813) (lf 4093911069) (lf 4093911069)) (node (lf 4228325415) (lf 136354072559706) (lf 4228325415) (lf 4228325415)) (lf 15906480331) (lf 1621353597059760168))) (node (node (node (lf 172037) (lf 13503516619794991923246) (lf 172037) (lf 172037)) (node (lf 88255274414894044227608580) (lf 3473779) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 68723570810909) (lf 47834326425623)) (node (node (lf 1450129) (lf 208915598770268) (lf 1450129) (lf 1450129)) (node (lf 102816082665643) (lf 12482723847) (lf 102816082665643) (lf 102816082665643)) (lf 106115288670369) (lf 139103053717661)) (node (node (lf 18143619768341) (lf 3424537) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783081) (lf 125355600674856) (lf 106114751783081) (lf 106114751783081)) (lf 14564335813) (lf 59930162274341)) (node (node (lf 1302559) (lf 3211591) (lf 1302559) (lf 1302559)) (lf 4362543145) (lf 7449731143) (lf 15638241449))) (node (node (node (lf 1122313) (lf 17248936113) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 3441021) (lf 1368103) (lf 1368103)) (lf 139101174472861) (lf 66526426865689)) (node (node (lf 14161191059) (lf 901182) (lf 14161191059) (lf 14161191059)) (node (lf 4094009387) (lf 16643981319) (lf 4094009387) (lf 4094009387)) (lf 6644392003) (lf 52232909938719)) (node (node (lf 119309428007061) (lf 3227941) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959840803) (lf 116560715481146) (lf 3959840803) (lf 3959840803)) (lf 58829979607107) (lf 1044961022799544484)) (node (node (lf 14966579355) (lf 3359063) (lf 14966579355) (lf 14966579355)) (lf 106115288703145) (lf 14027448525) (lf 131407546245323))) (node (node (node (lf 1417349) (lf 679987) (lf 1417349) (lf 1417349)) (node (lf 1035923583082487942) (lf 12080021509) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 4228341791) (lf 122610379350171)) (node (node (lf 83417800140907063963435012) (lf 3350935) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218149) (lf 704529) (lf 15906218149) (lf 15906218149)) (lf 55531042086981) (lf 1585318751787155488)) (node (node (lf 102814874558611) (lf 3375413) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363446580124630417428) (lf 14227783764) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1053962173263995074) (lf 131407143526599)) (node (node (lf 864779649745649808) (lf 3539297) (lf 864779649745649808) (lf 864779649745649808)) (lf 11584834534455804051482) (lf 14295916691) (lf 59930565189677)))) (node (node (node (node (lf 1204357) (lf 16980484301) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 3195245) (lf 15235113123) (lf 15235113123)) (lf 68723839311931) (lf 121510599237781)) (node (node (lf 1695879) (lf 136905775325369) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123428) (lf 16912449541) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11806208974138999439392) (lf 8389369941)) (node (node (lf 47830433718291) (lf 3293455) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452267) (lf 119856968712216) (lf 16040452267) (lf 16040452267)) (lf 15503777987) (lf 15772442819)) (node (node (lf 6241624093) (lf 3375425) (lf 6241624093) (lf 6241624093)) (node (lf 3422871575) (lf 136354743648356) (lf 3422871575) (lf 3422871575)) (lf 14832738501) (lf 128108608659625))) (node (node (node (lf 1220741) (lf 16040911055) (lf 1220741) (lf 1220741)) (node (lf 99517413499043) (lf 3375481) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187757) (lf 12617969311018801217558)) (node (node (lf 1812111379) (lf 1711436585126035516) (lf 1812111379) (lf 1812111379)) (node (lf 129205167038635) (lf 14227767303) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545776) (lf 1135028616763637916)) (node (node (lf 84628054252200188107210772) (lf 3195163) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11879686313) (lf 138549740404776) (lf 11879686313) (lf 11879686313)) (lf 14564237449) (lf 13134568224772871192612)) (node (node (lf 2080595991) (lf 3195211) (lf 2080595991) (lf 2080595991)) (lf 8120639529) (lf 14966989007) (lf 16712016041))) (node (node (node (lf 6198790635083801870468) (lf 17248919729) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628003282983) (lf 3383707) (lf 56628003282983) (lf 56628003282983)) (lf 9298023808194401632412) (lf 136903762026649)) (node (node (lf 12013756563) (lf 17249050873) (lf 12013756563) (lf 12013756563)) (node (lf 7315267629) (lf 10200743953) (lf 7315267629) (lf 7315267629)) (lf 14161584323) (lf 6376054815)) (node (node (lf 7969822186296669536392) (lf 3408169) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12148170899) (lf 126456320278586) (lf 12148170899) (lf 12148170899)) (lf 120410416455883) (lf 61029942616163)) (node (node (lf 8191210140627843104918) (lf 3490135) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280873) (lf 5839167571) (lf 131407411962059))) (node (node (node (lf 1679533) (lf 2023603) (lf 1679533) (lf 1679533)) (node (lf 22542605918217) (lf 12885426181) (lf 22542605918217) (lf 22542605918217)) (lf 106115691405471) (lf 122610245066907)) (node (node (lf 99516071190675) (lf 3514795) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 15301640209) (lf 3288719399) (lf 3288719399)) (lf 14295802051) (lf 7181475939)) (node (node (lf 120407194820755) (lf 3506485) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973740181) (lf 128657088397396) (lf 101716973740181) (lf 101716973740181)) (lf 5167996997) (lf 135805189808295)) (node (node (lf 2617548835) (lf 3424613) (lf 2617548835) (lf 2617548835)) (lf 105016045559979) (lf 48933972369429) (lf 68726792429613)))) (node (node (node (node (lf 1335431) (lf 9298226494919463764140) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 3211631) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860077) (lf 8117540287063797563540)) (node (node (lf 927837191354318982) (lf 136904835801273) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 1105937) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744817) (lf 68725718556749)) (node (node (lf 5838659603) (lf 3195157) (lf 5838659603) (lf 5838659603)) (node (lf 8781505959783715651750) (lf 136349643374616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027382981) (lf 59930430972003)) (node (node (lf 14832345243) (lf 3522881) (lf 14832345243) (lf 14832345243)) (node (lf 1396146674166186006) (lf 138553901154406) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 1695823) (lf 16712016103))) (node (node (node (lf 73735) (lf 1076488969238724782) (lf 73735) (lf 73735)) (node (lf 125905692598437) (lf 3473785) (lf 125905692598437) (lf 125905692598437)) (lf 103916399665309) (lf 5973401685)) (node (node (lf 3422740499) (lf 139104127525053) (lf 3422740499) (lf 3422740499)) (node (lf 129205167022243) (lf 14630469639) (lf 129205167022243) (lf 129205167022243)) (lf 9445602263833815416992) (lf 778331)) (node (node (lf 101715094462613) (lf 3178785) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466419) (lf 12080300084) (lf 1466419) (lf 1466419)) (lf 972891882010476680) (lf 130307497681093)) (node (node (lf 6375596055) (lf 3342673) (lf 6375596055) (lf 6375596055)) (lf 66524816023605) (lf 16040714443) (lf 59930565173323))) (node (node (node (lf 368669) (lf 1153052362330144976) (lf 368669) (lf 368669)) (node (lf 88859811084653856798556166) (lf 1106053) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4362592315) (lf 52233044189259)) (node (node (lf 29138736029715) (lf 141304157634752) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 12080021521) (lf 11879686315) (lf 11879686315)) (lf 15235342531) (lf 6376104025)) (node (node (lf 50031738724379) (lf 3162411) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 116561118134336) (lf 1482805) (lf 1482805)) (lf 129207314784459) (lf 61029808365607)) (node (node (lf 2214830105) (lf 3440987) (lf 2214830105) (lf 2214830105)) (lf 136902151184537) (lf 6107619411) (lf 1071986469458690250))) (node (node (node (lf 647185) (lf 135255098540210) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582280) (lf 704517) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 105015844126878) (lf 999920078253801626)) (node (node (lf 117110136283283) (lf 3211529) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 15704342545) (lf 4228243499) (lf 4228243499)) (lf 125908377182403) (lf 6913024067)) (node (node (lf 981871590655615122) (lf 3424567) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101716973625493) (lf 15301640278) (lf 101716973625493) (lf 101716973625493)) (lf 6241787981) (lf 9076843046387410583718)) (node (node (lf 2886000675) (lf 3359079) (lf 2886000675) (lf 2886000675)) (lf 103916399583387) (lf 51133264076821) (lf 15906726117))))) (node (node (node (node (node (lf 155655) (lf 130307900350669) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 3539303) (lf 11476967587) (lf 11476967587)) (lf 855787295844221098) (lf 12544182333624451366932)) (node (node (lf 647199) (lf 206716307046456) (lf 647199) (lf 647199)) (node (lf 101716705222823) (lf 15301910628) (lf 101716705222823) (lf 101716705222823)) (lf 35738356228129) (lf 8389369947)) (node (node (lf 6641530511650192507012) (lf 3260685) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91277957943850287122169894) (lf 16912621692) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8412670172895966150788) (lf 15504023779)) (node (node (lf 4093878299) (lf 3391803) (lf 4093878299) (lf 4093878299)) (node (lf 846776247694688404) (lf 125358956118106) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027432139) (lf 57731273498665))) (node (node (node (lf 873787397950718084) (lf 7449960495) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 3359091) (lf 55528894341157) (lf 55528894341157)) (lf 68723839311917) (lf 52232775720983)) (node (node (lf 663569) (lf 1153058409375531192) (lf 663569) (lf 663569)) (node (lf 10994520702001000833058) (lf 11275395112) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115557105825) (lf 139103053766861)) (node (node (lf 86871620378758) (lf 3277079) (lf 86871620378758) (lf 86871620378758)) (node (lf 11215908654132681342992) (lf 116559507521576) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14027382921) (lf 59930430971973)) (node (node (lf 14832345237) (lf 3227973) (lf 14832345237) (lf 14832345237)) (lf 3825639465) (lf 6375989323) (lf 15638241449))) (node (node (node (lf 1237127) (lf 17248936169) (lf 1237127) (lf 1237127)) (node (lf 8412526037914533249156) (lf 3375485) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557138589) (lf 66526426882073)) (node (node (lf 10134659219) (lf 1153060608667254972) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 15436144742) (lf 1417261) (lf 1417261)) (lf 6644342851) (lf 778271)) (node (node (lf 119309428007063) (lf 3457315) (lf 119309428007063) (lf 119309428007063)) (node (lf 483379) (lf 136351522422836) (lf 483379) (lf 483379)) (lf 1663051) (lf 130307497435301)) (node (node (lf 14966595743) (lf 3473749) (lf 14966595743) (lf 14966595743)) (lf 66524816023593) (lf 1712209) (lf 13355938164705535475754))) (node (node (node (lf 1417361) (lf 1153051262549885104) (lf 1417361) (lf 1417361)) (node (lf 783718705347707014) (lf 10201636888) (lf 783718705347707014) (lf 783718705347707014)) (lf 4362592287) (lf 12765561280206010400794)) (node (node (lf 46731190542357) (lf 3227907) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 12886089792) (lf 12685025453) (lf 12685025453)) (lf 46734412128323) (lf 1585318752055656528)) (node (node (lf 87421711769747) (lf 3178801) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538661720085) (lf 128655746220096) (lf 33538661720085) (lf 33538661720085)) (lf 981897982156300482) (lf 13208364209916567142438)) (node (node (lf 106113677910169) (lf 3440993) (lf 106113677910169) (lf 106113677910169)) (lf 1531963) (lf 102157552558725185994768402) (lf 1941613)))) (node (node (node (node (lf 548883) (lf 16980484325) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 3441003) (lf 12013854883) (lf 12013854883)) (lf 855786745484361882) (lf 121510330785941)) (node (node (lf 1695889) (lf 1693419987324829752) (lf 1695889) (lf 1695889)) (node (lf 128104984289445) (lf 15704563818) (lf 128104984289445) (lf 128104984289445)) (lf 11806208975238779568160) (lf 68725718605901)) (node (node (lf 7822230220957885309060) (lf 3211535) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040468655) (lf 105563317338136) (lf 16040468655) (lf 16040468655)) (lf 12027664488512300269574) (lf 15772475619)) (node (node (lf 6241394717) (lf 3277117) (lf 6241394717) (lf 6241394717)) (node (lf 4228325399) (lf 138553095848026) (lf 4228325399) (lf 4228325399)) (lf 14027432133) (lf 15638257893))) (node (node (node (lf 303109) (lf 16040943847) (lf 303109) (lf 303109)) (node (lf 95119098552483) (lf 3506547) (lf 95119098552483) (lf 95119098552483)) (lf 95507501207548606221221916) (lf 52232641372183)) (node (node (lf 1712273) (lf 208915598770236) (lf 1712273) (lf 1712273)) (node (lf 129204361732267) (lf 12483354682) (lf 129204361732267) (lf 129204361732267)) (lf 141300197695665) (lf 1135028616763703500)) (node (node (lf 13745439023113) (lf 3490073) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702697) (lf 126455112319016) (lf 11879702697) (lf 11879702697)) (lf 15638077637) (lf 13134568226422340206660)) (node (node (lf 2214846487) (lf 3227975) (lf 2214846487) (lf 2214846487)) (lf 4362543129) (lf 7449862223) (lf 2040041))) (node (node (node (lf 9739988966106397196292) (lf 17248919785) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2751782947) (lf 3473789) (lf 2751782947) (lf 2751782947)) (lf 139100905971885) (lf 8120901657)) (node (node (lf 10403111059) (lf 770110) (lf 10403111059) (lf 10403111059)) (node (lf 7315234859) (lf 16644104312) (lf 7315234859) (lf 7315234859)) (lf 97322144410151951708749891) (lf 6376087631)) (node (node (lf 6789122479188201341064) (lf 3309861) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840787) (lf 12482953274) (lf 3959840787) (lf 3959840787)) (lf 12175256455500821782594) (lf 1062975421309026468)) (node (node (lf 12819095703) (lf 3408215) (lf 12819095703) (lf 12819095703)) (lf 106115288703129) (lf 1712335) (lf 131407546245291))) (node (node (node (lf 1679493) (lf 203416228479026) (lf 1679493) (lf 1679493)) (node (lf 1035923583015338118) (lf 12080685108) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 516143) (lf 121510733439179)) (node (node (lf 83418980732527781374738436) (lf 3416479) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 1187926) (lf 15906349229) (lf 15906349229)) (lf 11953868503918561476612) (lf 1585317652275527712)) (node (node (lf 120407060603027) (lf 3391797) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464594523139899412) (lf 119860995244116) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1053962173398212802) (lf 131407143526567)) (node (node (lf 864779649745617040) (lf 3309923) (lf 864779649745617040) (lf 864779649745617040)) (lf 11584825526706189451290) (lf 14698569923) (lf 68726792478797)))) (node (node (node (node (lf 1335429) (lf 16980484269) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 3309933) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 33539064504365) (lf 119311307415701)) (node (node (lf 1433759) (lf 141303956185305) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 16912523388) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744829) (lf 6241820701)) (node (node (lf 2080579607) (lf 3326223) (lf 2080579607) (lf 2080579607)) (node (lf 12819226791) (lf 125354526933016) (lf 12819226791) (lf 12819226791)) (lf 15503843527) (lf 15772442787)) (node (node (lf 10805813403) (lf 3408193) (lf 10805813403) (lf 10805813403)) (node (lf 4228177943) (lf 138553766936676) (lf 4228177943) (lf 4228177943)) (lf 15906480325) (lf 16712016103))) (node (node (node (lf 1351813) (lf 16040911023) (lf 1351813) (lf 1351813)) (node (lf 125905692565667) (lf 3408249) (lf 125905692565667) (lf 125905692565667)) (lf 106115557187741) (lf 12617996333166656798742)) (node (node (lf 3422724115) (lf 141304224653533) (lf 3422724115) (lf 3422724115)) (node (lf 102816082649251) (lf 14228185172) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595545760) (lf 1135028616360984732)) (node (node (lf 84628054252196339615170568) (lf 3244315) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953460909) (lf 102266661453876) (lf 12953460909) (lf 12953460909)) (lf 15637979273) (lf 13134568226422339960868)) (node (node (lf 4228112411) (lf 3342667) (lf 4228112411) (lf 4228112411)) (lf 8120639513) (lf 16040730831) (lf 1925227))) (node (node (node (lf 237585) (lf 15906513073) (lf 237585) (lf 237585)) (node (lf 6912548903) (lf 57349) (lf 6912548903) (lf 6912548903)) (lf 9298010295745849426076) (lf 16711884953)) (node (node (lf 14161240211) (lf 141304224751809) (lf 14161240211) (lf 14161240211)) (node (lf 4094009381) (lf 10201735192) (lf 4094009381) (lf 4094009381)) (lf 15235326147) (lf 14967062734)) (node (node (lf 7969822190145161576584) (lf 3424553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550824099) (lf 128655343566906) (lf 12550824099) (lf 12550824099)) (lf 129206509478091) (lf 61029942616135)) (node (node (lf 1318945) (lf 3539287) (lf 1318945) (lf 1318945)) (lf 136901614280857) (lf 6107603027) (lf 131407411962027))) (node (node (node (lf 918828892453732484) (lf 1859795) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89462576903014139050622984) (lf 12885991488) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 105565935583406) (lf 122610245001371)) (node (node (lf 117108257235091) (lf 3547567) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 15302008932) (lf 4228259887) (lf 4228259887)) (lf 15369543875) (lf 6778806339)) (node (node (lf 120409073901723) (lf 3522869) (lf 120409073901723) (lf 120409073901723)) (node (lf 99517816152213) (lf 136353669906516) (lf 99517816152213) (lf 99517816152213)) (lf 6241755211) (lf 9076870068535266394310)) (node (node (lf 2885984291) (lf 3457381) (lf 2885984291) (lf 2885984291)) (lf 105016045559963) (lf 51132995625029) (lf 13429720636300764741676)))) (node (node (node (node (lf 1597575) (lf 1957999) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 3285391) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860061) (lf 990910679573217428)) (node (node (lf 1187857) (lf 1153058410315186392) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 1187975) (lf 1400875) (lf 1400875)) (lf 141300197744801) (lf 68725718556701)) (node (node (lf 5838725143) (lf 3227925) (lf 5838725143) (lf 5838725143)) (node (lf 1450033) (lf 138548666662936) (lf 1450033) (lf 1450033)) (lf 14564253893) (lf 57731139264549)) (node (node (lf 10805813397) (lf 3547567) (lf 10805813397) (lf 10805813397)) (node (lf 1396149973103722518) (lf 136355146301546) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 5436465223) (lf 136904835915945))) (node (node (node (lf 188423) (lf 16040960233) (lf 188423) (lf 188423)) (node (lf 125906229469349) (lf 3506553) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021045) (lf 66526426882133)) (node (node (lf 5570224147) (lf 140754468831452) (lf 5570224147) (lf 5570224147)) (node (lf 837765199746654370) (lf 14630838362) (lf 837765199746654370) (lf 837765199746654370)) (lf 1597507) (lf 6376054863)) (node (node (lf 119307280507029) (lf 3211553) (lf 119307280507029) (lf 119307280507029)) (node (lf 434227) (lf 119858847760436) (lf 434227) (lf 434227)) (lf 1044949476048404616) (lf 130307497681061)) (node (node (lf 6375858207) (lf 3227987) (lf 6375858207) (lf 6375858207)) (lf 31339638497305) (lf 14966972615) (lf 59930565173291))) (node (node (node (lf 630813) (lf 1153052362330144944) (lf 630813) (lf 630813)) (node (lf 96218610196643) (lf 1187845) (lf 96218610196643) (lf 96218610196643)) (lf 4362592315) (lf 51133398278171)) (node (node (lf 46730922074131) (lf 3162371) (lf 46730922074131) (lf 46730922074131)) (node (lf 11611234469) (lf 12080783412) (lf 11611234469) (lf 11611234469)) (lf 14161633475) (lf 6376103969)) (node (node (lf 50031738740763) (lf 3195179) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834789) (lf 12885606464) (lf 33538661834789) (lf 33538661834789)) (lf 120410416439491) (lf 61029808136231)) (node (node (lf 4362346525) (lf 3490139) (lf 4362346525) (lf 4362346525)) (lf 136901614182553) (lf 5839151171) (lf 1071986469458690218))) (node (node (node (lf 253959) (lf 16712130791) (lf 253959) (lf 253959)) (node (lf 89464347826477860678565896) (lf 1089622) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1581121) (lf 990912328639266970)) (node (node (lf 99516339658901) (lf 3227913) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468971) (lf 15704662122) (lf 7449468971) (lf 7449468971)) (lf 14295867589) (lf 6913024035)) (node (node (lf 981886983818403986) (lf 3473719) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103915996881045) (lf 15435874390) (lf 103915996881045) (lf 103915996881045)) (lf 7315529805) (lf 9076870068535266164902)) (node (node (lf 3422871587) (lf 3408231) (lf 3422871587) (lf 3422871587)) (lf 105015911276715) (lf 48933972254741) (lf 16980484331))))) (node (node (node (node (node (lf 286727) (lf 130307900350637) (lf 286727) (lf 286727)) (node (lf 12013838499) (lf 3178857) (lf 12013838499) (lf 12013838499)) (lf 855787295844221082) (lf 12544200349672429617172)) (node (node (lf 9961593105864873607174) (lf 206716306915384) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168335497) (lf 15435874309) (lf 101716168335497) (lf 101716168335497)) (lf 35738222010401) (lf 6241869853)) (node (node (lf 7822122132367603810436) (lf 3293453) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 92369177608216) (lf 11879702699) (lf 11879702699)) (lf 1630279) (lf 15772459235)) (node (node (lf 6241361947) (lf 3440955) (lf 6241361947) (lf 6241361947)) (node (lf 846777897163456660) (lf 126458467762266) (lf 846777897163456660) (lf 846777897163456660)) (lf 13758980293) (lf 66527500754985))) (node (node (node (lf 1089541) (lf 7449927759) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 3391859) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723839311901) (lf 52232641470535)) (node (node (lf 1187977) (lf 2072701) (lf 1187977) (lf 1187977)) (node (lf 10994736874783114616866) (lf 12080021511) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728433) (lf 139103053766813)) (node (node (lf 86871553228934) (lf 3375385) (lf 86871553228934) (lf 86871553228934)) (node (lf 106114751783085) (lf 11274993704) (lf 106114751783085) (lf 106114751783085)) (lf 15638143175) (lf 59930430971941)) (node (node (lf 14832607389) (lf 3342661) (lf 14832607389) (lf 14832607389)) (lf 3825639449) (lf 7449731147) (lf 16712016101))) (node (node (node (lf 1368199) (lf 16040927409) (lf 1368199) (lf 1368199)) (node (lf 8412526040113556504708) (lf 3391869) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472885) (lf 8120901717)) (node (node (lf 10403094675) (lf 7449862207) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 15704342535) (lf 3288703019) (lf 3288703019)) (lf 5033746499) (lf 52232909938767)) (node (node (lf 119307817394325) (lf 3522851) (lf 119307817394325) (lf 119307817394325)) (node (lf 417827) (lf 138550545711156) (lf 417827) (lf 417827)) (lf 58829979623499) (lf 1062977070778040516)) (node (node (lf 10671579287) (lf 3490133) (lf 10671579287) (lf 10671579287)) (lf 66524816023577) (lf 1513254010252525584) (lf 13355929156955920744490))) (node (node (node (lf 1679505) (lf 811091) (lf 1679505) (lf 1679505)) (node (lf 8486285992611741450374) (lf 11274616837) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 516155) (lf 12765570287405265141786)) (node (node (lf 46732801155093) (lf 3260675) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 14227767313) (lf 15906250925) (lf 15906250925)) (lf 55530505150531) (lf 1585318752055656480)) (node (node (lf 102815008792731) (lf 3211569) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782372) (lf 136352327729216) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1053955576194228418) (lf 13208364209366475784230)) (node (node (lf 106113677893785) (lf 3490145) (lf 106113677893785) (lf 106113677893785)) (lf 33539064487963) (lf 14698586323) (lf 68726792478821)))) (node (node (node (node (lf 548899) (lf 15906676941) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 3457387) (lf 15235080355) (lf 15235080355)) (lf 1548349) (lf 117112149942421)) (node (node (lf 1302663) (lf 141303956299961) (lf 1302663) (lf 1302663)) (node (lf 101716705222793) (lf 16643981317) (lf 101716705222793) (lf 101716705222793)) (lf 11806208975238779502624) (lf 68725718605853)) (node (node (lf 1237015) (lf 3244303) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 116558433779736) (lf 11745452199) (lf 11745452199)) (lf 12027736546106338197510) (lf 15504007363)) (node (node (lf 4093878293) (lf 3309885) (lf 4093878293) (lf 4093878293)) (node (lf 4228276263) (lf 126459138850916) (lf 4228276263) (lf 4228276263)) (lf 14832771277) (lf 136904835916005))) (node (node (node (lf 565253) (lf 16040943823) (lf 565253) (lf 565253)) (node (lf 99517145063587) (lf 3539315) (lf 99517145063587) (lf 99517145063587)) (lf 95509714830349899919622172) (lf 12617996333166656897094)) (node (node (lf 1204243) (lf 208915598639164) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 12885426183) (lf 102815948431523) (lf 102815948431523)) (lf 141300197695649) (lf 995415378645057692)) (node (node (lf 18143619768329) (lf 3522841) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953460911) (lf 128654135607336) (lf 12953460911) (lf 12953460911)) (lf 14027366537) (lf 13134568226422340206628)) (node (node (lf 4228128799) (lf 3342663) (lf 4228128799) (lf 4228128799)) (lf 8120705081) (lf 14027448523) (lf 16712016041))) (node (node (node (lf 9740061023700435124228) (lf 15906709681) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56627600613411) (lf 3506557) (lf 56627600613411) (lf 56627600613411)) (lf 139100905971869) (lf 16711885013)) (node (node (lf 12013723795) (lf 7382745150) (lf 12013723795) (lf 12013723795)) (node (lf 3288703013) (lf 16912449543) (lf 3288703013) (lf 3288703013)) (lf 13356277955) (lf 6376087583)) (node (node (lf 7969714099905612644488) (lf 3162407) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550840499) (lf 119859250413626) (lf 12550840499) (lf 12550840499)) (lf 12175328513094859710530) (lf 1062977070777794724)) (node (node (lf 14966579351) (lf 3424599) (lf 14966579351) (lf 14966579351)) (lf 136902151184565) (lf 1712333) (lf 130307900334283))) (node (node (node (lf 1417373) (lf 2023651) (lf 1417373) (lf 1417373)) (node (lf 1384489) (lf 12482723845) (lf 1384489) (lf 1384489)) (lf 516127) (lf 121510733439131)) (node (node (lf 83418980840616371454885892) (lf 3449251) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8707709976289488486564) (lf 14630469649) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 11953940561512599404548) (lf 1859683)) (node (node (lf 120409073885339) (lf 3424565) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608667668) (lf 125358553464916) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1679437) (lf 135805726941351)) (node (node (lf 864779649611399312) (lf 3375461) (lf 864779649611399312) (lf 864779649611399312)) (lf 11584834533905444192282) (lf 14698569875) (lf 68726792478765)))) (node (node (node (node (lf 1597573) (lf 139104127590605) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 3342701) (lf 1351717) (lf 1351717)) (lf 33539064504349) (lf 121510330671253)) (node (node (lf 1695903) (lf 141303956185273) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 139271) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691389105) (lf 8389369933)) (node (node (lf 47830836387863) (lf 3522835) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452263) (lf 126454038577176) (lf 16040452263) (lf 16040452263)) (lf 127007486173379) (lf 8634112179769926238370)) (node (node (lf 10537361557) (lf 3440961) (lf 10537361557) (lf 10537361557)) (node (lf 1396149973103820838) (lf 128658296356966) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 15906611405) (lf 1908967))) (node (node (node (lf 1613957) (lf 131407411994831) (lf 1613957) (lf 1613957)) (node (lf 125906229436579) (lf 3424633) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472891) (lf 12617996332616565440534)) (node (node (lf 5570207763) (lf 141304224653501) (lf 5570207763) (lf 5570207763)) (node (lf 129204361715875) (lf 704519) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595480224) (lf 1826911)) (node (node (lf 84628054252200188107210760) (lf 3277083) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953460905) (lf 105565196386356) (lf 12953460905) (lf 12953460905)) (lf 14564335753) (lf 128108474425541)) (node (node (lf 6375596059) (lf 3178833) (lf 6375596059) (lf 6375596059)) (lf 35737953542185) (lf 13893198023) (lf 61030211084387))) (node (node (node (lf 368657) (lf 17248886961) (lf 368657) (lf 368657)) (node (lf 6912532515) (lf 1105925) (lf 6912532515) (lf 6912532515)) (lf 9298023808193998979228) (lf 136354006204568)) (node (node (lf 7748434236364146507923) (lf 17249050817) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315234853) (lf 11274616849) (lf 7315234853) (lf 7315234853)) (lf 13624729795) (lf 14967062686)) (node (node (lf 7969822190145161560200) (lf 3457321) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824083) (lf 136351925076026) (lf 12550824083) (lf 12550824083)) (lf 120410282221763) (lf 61029942616103)) (node (node (lf 2214846489) (lf 3359067) (lf 2214846489) (lf 2214846489)) (lf 106115288604825) (lf 5704933443) (lf 131407411765419))) (node (node (node (lf 253969) (lf 1859763) (lf 253969) (lf 253969)) (node (lf 89464347826477860678582308) (lf 14227767301) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 105565935583390) (lf 999920078253867210)) (node (node (lf 99516339626131) (lf 3383707) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 15435874321) (lf 7449485359) (lf 7449485359)) (lf 117111747289283) (lf 6778806307)) (node (node (lf 120409073868947) (lf 3359031) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447589) (lf 138552693194836) (lf 103916265447589) (lf 103916265447589)) (lf 7315497035) (lf 9076870068535266394278)) (node (node (lf 3422855203) (lf 3506533) (lf 3422855203) (lf 3422855203)) (lf 103916399648939) (lf 51132995624981) (lf 13429788191944845393964)))) (node (node (node (node (lf 1335443) (lf 7449960551) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 3309935) (lf 29140078370853) (lf 29140078370853)) (lf 35738221977645) (lf 972894631594852500)) (node (node (lf 139273) (lf 1153058410315186360) (lf 139273) (lf 139273)) (node (lf 25841543503907) (lf 10200743943) (lf 25841543503907) (lf 25841543503907)) (lf 106115557171377) (lf 121510733455565)) (node (node (lf 84023517438318590189256710) (lf 3277077) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737416622121) (lf 98967321215016) (lf 35737416622121) (lf 35737416622121)) (lf 15637995717) (lf 59930162520133)) (node (node (lf 12684894365) (lf 3490115) (lf 12684894365) (lf 12684894365)) (node (lf 1396149972701069334) (lf 138554169589866) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 6376005711) (lf 15638257833))) (node (node (node (lf 319495) (lf 17248936173) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 3539321) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021037) (lf 48934106603545)) (node (node (lf 3422773267) (lf 140754468831420) (lf 3422773267) (lf 3422773267)) (node (lf 1053937981860438178) (lf 15301640199) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4765294659) (lf 778327)) (node (node (lf 119307817394327) (lf 3244321) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959857203) (lf 125356405981236) (lf 3959857203) (lf 3959857203)) (lf 1044953874094915720) (lf 125909316706469)) (node (node (lf 10805829787) (lf 3375445) (lf 10805829787) (lf 10805829787)) (lf 66524279119913) (lf 16040714439) (lf 61030076801099))) (node (node (node (lf 630829) (lf 1071986469257216176) (lf 630829) (lf 630829)) (node (lf 127004935774371) (lf 1089553) (lf 127004935774371) (lf 127004935774371)) (lf 4362592287) (lf 12765570287955625001034)) (node (node (lf 46731190509587) (lf 3187075) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992683) (lf 12482723857) (lf 12684992683) (lf 12684992683)) (lf 15235375299) (lf 6376071201)) (node (node (lf 50031738707987) (lf 3260715) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834773) (lf 119859653066816) (lf 33538661834773) (lf 33538661834773)) (lf 129206509461699) (lf 13208364209916567371846)) (node (node (lf 4362346521) (lf 3318163) (lf 4362346521) (lf 4362346521)) (lf 864792845361676440) (lf 5839151123) (lf 1071986469458493610))) (node (node (node (lf 385031) (lf 16645021926) (lf 385031) (lf 385031)) (node (lf 97318121824421) (lf 14630469637) (lf 97318121824421) (lf 97318121824421)) (lf 35738356260921) (lf 999919527894007962)) (node (node (lf 117108525703317) (lf 3178765) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 16643981329) (lf 4228243495) (lf 4228243495)) (lf 15369609413) (lf 7181459523)) (node (node (lf 1286173) (lf 3506487) (lf 1286173) (lf 1286173)) (node (lf 846777897163571364) (lf 15704342614) (lf 846777897163571364) (lf 846777897163571364)) (lf 6241755205) (lf 9076870067985174806694)) (node (node (lf 6644129827) (lf 3424615) (lf 6644129827) (lf 6644129827)) (lf 105015911211163) (lf 51132995510293) (lf 15906726093))))) (node (node (node (node (node (lf 548871) (lf 139104127639757) (lf 548871) (lf 548871)) (node (lf 15235063971) (lf 3359083) (lf 15235063971) (lf 15235063971)) (lf 855787295844155546) (lf 119311307530389)) (node (node (lf 1302673) (lf 1693419987324829752) (lf 1302673) (lf 1302673)) (node (lf 101716705222821) (lf 15436128358) (lf 101716705222821) (lf 101716705222821)) (lf 96716463925156082222497824) (lf 51133398294605)) (node (node (lf 7822230218758660702340) (lf 3326221) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702695) (lf 98966247473176) (lf 11879702695) (lf 11879702695)) (lf 56630687883331) (lf 15369789635)) (node (node (lf 2214830101) (lf 3522875) (lf 2214830101) (lf 2214830101)) (node (lf 4228325427) (lf 128657491050586) (lf 4228325427) (lf 4228325427)) (lf 14832738507) (lf 66527500738601))) (node (node (node (lf 73733) (lf 7449927727) (lf 73733) (lf 73733)) (node (lf 88255274378863047984037892) (lf 3424627) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570810925) (lf 52232641470487)) (node (node (lf 1319057) (lf 68726792364093) (lf 1319057) (lf 1319057)) (node (lf 10994736881380318609451) (lf 12080701492) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197728417) (lf 139103053717709)) (node (node (lf 1253401) (lf 3408153) (lf 1253401) (lf 1253401)) (node (lf 11879702701) (lf 119858042454056) (lf 11879702701) (lf 11879702701)) (lf 14564253833) (lf 57731139018789)) (node (node (lf 8117414157133615939732) (lf 3162439) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8120639541) (lf 6375989319) (lf 136904835899561))) (node (node (node (lf 1630343) (lf 17248936145) (lf 1630343) (lf 1630343)) (node (lf 8412526040113757855876) (lf 3416479) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139101174472877) (lf 5973385241)) (node (node (lf 12013707411) (lf 901214) (lf 12013707411) (lf 12013707411)) (node (lf 3020251173) (lf 15704580202) (lf 3020251173) (lf 3020251173)) (lf 6644359235) (lf 6376087639)) (node (node (lf 101715094446217) (lf 3178789) (lf 101715094446217) (lf 101715094446217)) (node (lf 417811) (lf 105565599039546) (lf 417811) (lf 417811)) (lf 58829979639883) (lf 1062977070778040484)) (node (node (lf 12819095707) (lf 3539285) (lf 12819095707) (lf 12819095707)) (lf 66524279021593) (lf 14027448525) (lf 13355938164155175485482))) (node (node (node (lf 1286277) (lf 811059) (lf 1286277) (lf 1286277)) (node (lf 1035920284480454790) (lf 11275378728) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 4228341807) (lf 122610379350219)) (node (node (lf 46732801187861) (lf 3326211) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 14228267092) (lf 12684992677) (lf 12684992677)) (lf 55531042021443) (lf 1585318752055590944)) (node (node (lf 120407194837147) (lf 3309873) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608782356) (lf 138551351017536) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1053962173398221003) (lf 131407277777063)) (node (node (lf 725166411895472272) (lf 3514795) (lf 725166411895472272) (lf 725166411895472272)) (lf 11584834534455804051498) (lf 14295916739) (lf 59930565189709)))) (node (node (node (node (lf 9518817198302440767492) (lf 15906676909) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013887651) (lf 3178861) (lf 12013887651) (lf 12013887651)) (lf 35738222026805) (lf 121510599237829)) (node (node (lf 1433735) (lf 136905775456441) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 16644087928) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238511067168) (lf 6241820749)) (node (node (lf 1677910035) (lf 3260687) (lf 1677910035) (lf 1677910035)) (node (lf 12819226795) (lf 10201251864) (lf 12819226795) (lf 12819226795)) (lf 13893165251) (lf 15504007331)) (node (node (lf 6241361941) (lf 3350935) (lf 6241361941) (lf 6241361941)) (node (lf 4228276247) (lf 128658162139236) (lf 4228276247) (lf 4228276247)) (lf 15906513101) (lf 15638257893))) (node (node (node (lf 1122437) (lf 16040943791) (lf 1122437) (lf 1122437)) (node (lf 125905424130211) (lf 3252619) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187765) (lf 12617996333166656897046)) (node (node (lf 1543675923) (lf 1711436585126035516) (lf 1543675923) (lf 1543675923)) (node (lf 129204227498147) (lf 12886007872) (lf 129204227498147) (lf 129204227498147)) (lf 7121298999747529801888) (lf 1135028616763703452)) (node (node (lf 18143619751945) (lf 3162395) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751766697) (lf 136350717116456) (lf 106114751766697) (lf 106114751766697)) (lf 15638143173) (lf 13134550210374361710628)) (node (node (lf 6375612447) (lf 3162443) (lf 6375612447) (lf 6375612447)) (lf 3825541145) (lf 14027448519) (lf 1908905))) (node (node (node (lf 11342651529) (lf 17248919761) (lf 11342651529) (lf 11342651529)) (node (lf 3154452519) (lf 3539325) (lf 3154452519) (lf 3154452519)) (lf 7084401006900703232156) (lf 14564368537)) (node (node (lf 14161207443) (lf 7382745150) (lf 14161207443) (lf 14161207443)) (node (lf 4094042157) (lf 16912539772) (lf 4094042157) (lf 4094042157)) (lf 13624713411) (lf 6376054863)) (node (node (lf 7969822190145161576596) (lf 3227943) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12148170915) (lf 125356808634426) (lf 12148170915) (lf 12148170915)) (lf 12175328519692063703115) (lf 1892455)) (node (node (lf 14966841503) (lf 3473751) (lf 14966841503) (lf 14966841503)) (lf 101716973658265) (lf 1728595) (lf 130307900137643))) (node (node (node (lf 1679517) (lf 2023635) (lf 1679517) (lf 1679517)) (node (lf 26940786663461) (lf 12483338298) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405487) (lf 121510733373595)) (node (node (lf 86321931657363) (lf 3482023) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 14630920282) (lf 1433647) (lf 1433647)) (lf 13758931139) (lf 6913040483)) (node (node (lf 102815008776339) (lf 3473717) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447603) (lf 126458065109076) (lf 103916265447603) (lf 103916265447603)) (lf 5436448843) (lf 131407143297191)) (node (node (lf 1335331) (lf 3391845) (lf 1335331) (lf 1335331)) (lf 105016045559987) (lf 1744981) (lf 68726792429645)))) (node (node (node (node (lf 1204359) (lf 139104127590573) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 3162479) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860085) (lf 990910679573217476)) (node (node (lf 1695919) (lf 141303956054201) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 1187847) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744825) (lf 8389369885)) (node (node (lf 5838675991) (lf 3178773) (lf 5838675991) (lf 5838675991)) (node (lf 16040583343) (lf 128653061865496) (lf 16040583343) (lf 16040583343)) (lf 1035941177349128326) (lf 1876069)) (node (node (lf 12684861595) (lf 3473729) (lf 12684861595) (lf 12684861595)) (node (lf 1396149973103820822) (lf 136354877866086) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 8707854109071898132676) (lf 15638257833))) (node (node (node (lf 1105927) (lf 131407411994799) (lf 1105927) (lf 1105927)) (node (lf 99517413531813) (lf 3449251) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665325) (lf 1777753)) (node (node (lf 1812127763) (lf 141304224522429) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 1106006) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933327044768) (lf 6376087639)) (node (node (lf 84628054252200188107194376) (lf 3326235) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 7084346957107568115856) (lf 116560312827956) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1044953874766020804) (lf 128108474425509)) (node (node (lf 4228112407) (lf 3211601) (lf 4228112407) (lf 4228112407)) (lf 35737953542169) (lf 14966972619) (lf 61030211084331))) (node (node (node (lf 630801) (lf 17248690353) (lf 630801) (lf 630801)) (node (lf 6912598055) (lf 1089543) (lf 6912598055) (lf 6912598055)) (lf 1564735) (lf 1794139)) (node (node (lf 1220629) (lf 17249018049) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 11275477032) (lf 7315365933) (lf 7315365933)) (lf 14161600707) (lf 14966964382)) (node (node (lf 1269787) (lf 3522857) (lf 1269787) (lf 1269787)) (node (lf 837768498751226002) (lf 138550948364346) (lf 837768498751226002) (lf 837768498751226002)) (lf 129206375243971) (lf 61029808365639)) (node (node (lf 4362346527) (lf 3391835) (lf 4362346527) (lf 4362346527)) (lf 136902151184553) (lf 5704933395) (lf 129207851638955))) (node (node (node (lf 385041) (lf 1728691) (lf 385041) (lf 385041)) (node (lf 89464347826474012186542088) (lf 14228168788) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 105565935485086) (lf 999920078253867162)) (node (node (lf 117108525670547) (lf 3178761) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 15436226662) (lf 3154468903) (lf 3154468903)) (lf 125907840311491) (lf 7181492323)) (node (node (lf 837756402579759250) (lf 3408183) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447573) (lf 14630469718) (lf 103916265447573) (lf 103916265447573)) (lf 5436448837) (lf 8781695141208057757862)) (node (node (lf 6644080675) (lf 3539301) (lf 6644080675) (lf 6644080675)) (lf 103916399648923) (lf 46734814781461) (lf 13429788191944442740780)))) (node (node (node (node (lf 1597587) (lf 61030076833839) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 3342703) (lf 55528357437477) (lf 55528357437477)) (lf 35738221977629) (lf 990909030104334484)) (node (node (lf 270353) (lf 1153058410315055288) (lf 270353) (lf 270353)) (node (lf 58827831877675) (lf 10201653272) (lf 58827831877675) (lf 58827831877675)) (lf 106115557171361) (lf 139103053766869)) (node (node (lf 87421443301523) (lf 3211543) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416605737) (lf 102265856147496) (lf 35737416605737) (lf 35737416605737)) (lf 13356277897) (lf 59930162520101)) (node (node (lf 14832378013) (lf 3178821) (lf 14832378013) (lf 14832378013)) (node (lf 1515577) (lf 138555109113976) (lf 1515577) (lf 1515577)) (lf 7449747535) (lf 16712016101))) (node (node (node (lf 581639) (lf 16040960209) (lf 581639) (lf 581639)) (node (lf 6641602578041397330052) (lf 3187075) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100906021021) (lf 8120901719)) (node (node (lf 5570256915) (lf 140754468700348) (lf 5570256915) (lf 5570256915)) (node (lf 1053944579064430763) (lf 15301927012) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5033730115) (lf 6376054815)) (node (node (lf 101715094462601) (lf 3277089) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557187619) (lf 126455917625396) (lf 3557187619) (lf 3557187619)) (lf 1044953874766020744) (lf 130307766132933)) (node (node (lf 10805829783) (lf 3391829) (lf 10805829783) (lf 10805829783)) (lf 66524279119897) (lf 16040845519) (lf 61030076801067))) (node (node (node (lf 9887797121271134814212) (lf 1153052362329948336) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338443943) (lf 1187973) (lf 127005338443943) (lf 127005338443943)) (lf 532543) (lf 12765570287955625000986)) (node (node (lf 46732801122323) (lf 3195139) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 12483436602) (lf 15906218155) (lf 15906218155)) (lf 8338874188302428700867) (lf 6376005665)) (node (node (lf 10404224882845128286226) (lf 3309867) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 29140480991253) (lf 125357211287616) (lf 29140480991253) (lf 29140480991253)) (lf 129207314800843) (lf 13208364209916567371814)) (node (node (lf 87045020344130017658339344) (lf 3375457) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1116998273120764072) (lf 6107586627) (lf 1062978719843958954))) (node (node (node (lf 647175) (lf 2039929) (lf 647175) (lf 647175)) (node (lf 101716168335525) (lf 14630821978) (lf 101716168335525) (lf 101716168335525)) (lf 35738356260913) (lf 1810525)) (node (node (lf 117110136316053) (lf 3195149) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 16644186232) (lf 7449468967) (lf 7449468967)) (lf 15369674949) (lf 7181459491)) (node (node (lf 2214830107) (lf 3522871) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163571348) (lf 16643981398) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315497029) (lf 1908841)) (node (node (lf 87650737709102135901454371) (lf 3457383) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 102816351084699) (lf 12544200349672429731908) (lf 15906726061))))))
set_option maxRecDepth 524288 in
private def p2454558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9438184ff0ee61d2430e8511046a17a401146239a5e29841e58a710c4629e26a6c7870f0a2a04542870309fe1d2430e82350bd2179c0114cfd87a622724e1ca8d138633f43d5839f1a5e354c5304d4b91ea34464e4862c994329e41c58cd493e7194c45049c3951a33f44e18a691a5e2984015802914f232846a5887b150a0cec1b4896f12e223bc47889f3138a3444451877f18a61e945404d4b9a5e29844e18a6914f2328466cc653113d3286015802907b20f6c5388a6506760da44b5897111d623c44a889c519b2344444d887b150a094c22f8ca09a2318dc3288d1099b300ac013877f19b133f66a68a8c999b116c66a4c27946e27324e1ca791a5e29841e9802b004e352c5388d4d199a354c3bf8d5519fa21ec6138a8514ea33244df89c311d623bc4a889f318a62a043d38a6504a609da6aacd2f0ca629826a9c653114535465f4862c9a9f29444e44d4d9a96235c5384d4b94f2338622f8cd4999b18dc1e9889f114621ec54287b119c23332311c6231a93117c4654cd999b209da613c87114b6009407f8c2706fe34b61738380999b1dfc3d287991a5a33326a3cd47150934b65428d2d1501351e6298a809a8b08ec6634d438e0a21e263cc02b00520cec63c4d4184761e8c69fc7050ff21d1a2cfc59d0b3d32461e48c909a7b23cc51e4cb5805a00a465a4d3b869a10bc1be4c9784a6325a69cc3c9066a12ba474c08511d2244a69bc41707d134d643a87da9a6726fc52389e09a630cec1b44d2f822e29e2696cd0f18a534ae0ba840a9a5320340394d27888a22fa4abc8f312ad34963fc885c92a728dc4a94d238f622282690cd191159314e016802b18a5347e27f87449a3b20444314d1b902233da68ccbb912d9345e5dc89c09a2b1bbc3ae4d138dde1d82688ccc914e9343e67c89509a1b209c4644d0b86260262684c8ed13c5341e3c9889a9a0b33ec4c94d038d821ba42cfc59f118d340641288c699ff26242164ccd8056009c3bf87b1199933f61e6889e99f7291c4b54cf9948e27ba67bc81300e533d609b8cf3947633c64f3892a99df1eac44d4ced89fe1d22675c81d0ec933a627d861699cf25d4528899099cb23b451a492f947e24ba671ca35146e2652670c25314c9337e0e7847699bb232c2d588c899b702140b0890b126329044984cd984a61e4c5424cd788ae335635e88ca99a71b1c668c4571195333e21d8404999b09dc5324ccb8d8e232a664c02d00523312663c7a90e8d33162e88602998710444564cc191de255265fc86b12d229445114cbd89ea185a65dc81700e532e63cd8cb787ae227265ac6910c0932ce4128cb18d82231a657c6b5118d32b635388ba995722b4654ca33194f291c5224ca5904e233a61ac02d005230d2651c3cd11393286015802906760da41ca8c9f979a25a264ec8eb13f5326e3d88c6099331ae44654c978f0a30ca64acc8b0ee530ce0158027186609da628cc5112a9324e35a88ca99230cd425c4c8f90361dd2646c7751917206c4644c89881e0f9a643c5610cf932164698c838f622272640c8f312e531fe1eb8c7d866a0a5a63acc75137d31ee35a88ce98f30da463bc96b18eb23ac639ca33110931c6223807298df28cc523896b06d131b647889c498d7234c44f4c6993e628844e14c6786d231964e289e712e1318e52389be98c30f444504c5f97e225ba62ec6f718b720743ae4c578dde315a62ccc291461315e016802b0e5e30144434c558d0622b2629c6ef0e5d31465108a38929f28bc4a74c4f87ce260647a8980989b18b42d488c698970cf4624c02b00520da2619cc3312a9311e3c6889a988b200445e4c438c9a226a620c5090c5a16ac3ae4c3f9036233a61ec3cd1877235c44e4c39945e26aa61bc6f710d51b162ec86c50a1218b261ac5d30c0530ce4778a39110d300e601896a9863111425c495d94362572617c33d082e0d92616c33b0746094c1b48761185725a4614ca5113f1309e438886f0c3618741bf81a5184b16440394c238dde1cb2610c37f10ee0d441a7861d09e2008a60fc44100e5301e2c38c06983b1d243a38593101e01ca606c5bd1819306e15c87e0983309743cd8778982f20ac3f04c1590f621e2609c6f10fca1f02608ca43181f29445034c0d862e0262605c70f0045302637887c6980f162445d43f790ee0fdc33b4c0593de300e5238a329803046c08c8bfa97ff25ec5feca2113fd2fee12a8257177f2efc0074bf981ae18025fbc405039e19da5fac1750ced2fce238840497e323bc4f94bef822e0e5a5f6c25307292fa65f489c897d7237c0074be991ea26f25e9c00f04462f4a5f3c5ed0bd6008a5f2c6a300e52f8e21f880697c30d4c1aa802297bf1f6c3f082eb0b1201ca5eec90b17b7017c47088fe97b3236c0074bd78e2215843ef4bd5801e2f4e02f88db147e23f25e8c395179f28c45e6ca5112e92f265e48908979726bc5e4ca3f1369202647489b8900f20244038072978f0d342178404978b11944644bc3884222aa5e0c55b09bd2efe04288df1482242a5dec90b01092eee4548bb991da29225dbca2314a228c25dac4d3099e1f625d9c0ff0c392ec61d68884975f2ea45d583b1075a08ec5904bad89fe185a5d5c39f06fa2ea61d383ad16692e9e31f8b7897472e8c5d2c6450c7e2da25d1cb730c722dfa5d0c031018a06540bb808700e5) (q (ReplayFast.packedGroup 6 0x37b41be84e70876003c56f834b10d5377e0a48ddf070538163f28e038d2222a2700c67f118137fe33f84e10c3d37f63f188c09bf72b7c6fcc1dd08b6122a6fbc2530ec137d62ea85d717a937ce0ee888b146a23b422c8995091537c61a78351004537a637887e709d21caa6f1c89315ae088456d8a45144a26fc10a8de31bd137be3c988d11139249609a897514a224926f6c6f10ba2375c30180d7070137a63268ae715d617446f44deb815602a43f188629bd32bec37886370c06375c06b8383081a377456f843b1bcf2c0c6f2c7e51155378e4498ad70432087c51289bf15f61bc431b8a9714b6026c575864d0ca62b9c56984e909ce17446f086010d26017c47e88dd11b6003c1a3886a9bc32a5c52d809b01b6038c5ea4ddf88762b7c6eec34310d5375e19c886a9127289410a8afb0de202a4052889315ee375c57f879b05320f4456d833b15d621ac2e88ddb8c9a2b9a6ecc5050a75375e4498af7042a02a4052808900c61e5c149824904ba0af414c87170f2e0e7c31b80ab01520224043806500c6221451888f512ea370c6eb8ae308ee117c1ca88c906720d0c40d8adf10ba218440c88b50805375e1ea8ad31bab045c5754dd3815602a43f187e510c623545814dc3873e0e6c1cc845f0676370a5f5ca4111bd238647084e717d537460ed8bdd97ba02126e6c6bd0c5d36866d087c481db245c0764d99822e0e624fcc33b072d224e4df821515f61bc431b8dcd1b32224c44b8aff110228c447a89f9103a02a4052875f04921ebc14947c78f8e1f0c2ba854a9b7f20746aa48938de218dc05480a5051e0a64124889315fe220451888f513f2371a6ccc74f137e02ac054808b011237346df87e31b31373e07083669b9b085431b80a9014a1dfc3c0872705322bfc1e8864d0ca62b6c5738aeb15a633160728cc49b7f27bc10a8afb0de21cac2708dbe9b9728c44404dc9903a2bea6e3c81d0ebd3716207848a9b872b6c1e48ae29b832a5c52d809b021e044c5fd4dbf8e9e02ac05480a50116022454d87af052614ec13580210a2d36f6149881b04921d7a6ddc3b9067a103c1b24db988062b7a6b5c5d11ad536de34085fe9b6b1e743b94db391fa017a6d8c4571191368e35a86b91b4536be21083b91b3b36744564bbb977628d26d6c6370ca62bac5698dab8ba236a607286009b4f18dc4404da5877e22126d1c67515dd368617d82a29b3f0d045ecc8dd17b1367652488ed146a22126cdc4211159366641c885e9b2f0214414891113ba287214fc29f0542197c32e815902ba15242a28bd4935f28fc4d74d95899e16142814d938bca19da656c8d51b2231c44088cac9b2322fc45e86a91a35363e37786f1172e20ac5cd4c71889231c26c6c58f0b161d126c5c83304c21dd26c4c5910a05361e41988609b03018c03280ab1032218a6b0cd61102a205c6c04d858e061d226c1cd61102620446c0cbe500e635fe22488be9ac322ec45e844717c9353635c8b88986706fc0e584b497cb1a945f248898b7216b4430414f9386053c53283b111112556222837e91df144c3b948899ac2270c4448c7914d122264e18a791ac230cc0a78a650056009c4448a3911de255413b839319a930ce0a78a651ac229e44e18d4d186629d26bec7731af71ad469e4d4d938634bc530864f01fe35326bcc7950ee9353652a80250efe353261fcc3f10c135de51c88829a7b206c463497392e634f44414cf7833e165467b4d75866a12c26b9c4f30e9135c61dc88849ad33014440414f829e29a44e183a7029e29a44e18d6914f135be31d8cc89ad318fc63c414f938634bc5308a791ade18dc3278a75199226fc4758a33110234bc5308d6f0c9e29d453c83cf009e053c4e18a5b14aa00943bf8d6914e235c40f281e3066a0a6414b823b046e2a040398781150a097c2e68099106221826b8c77f1a5e29841e7804f021a052c19a84b906f60a626b7c9c314f234bc53083cf009e04340a880ff14ea18ec66489bf11d628cc4408d6f1a5e2984086804f079e054407f8a7502a6066c53c89c314b600943bf853f0a7a162c6b4807314e208dc19782989adf29e44e18d2f14c2043402783cf02a203fc53a863b199226f447a89c90ba235b62828d6b8d7a18b26b4c63b199226fc4758a3317613576519888099430eb4441414f9942053a6adcce51101053e4e1814f14d2358463c4c978a2620c43b949c58fc61d12311c04f02a5053e311877f138634bc530814f0c6e356c445414f8c461dfc4e1814f14ea29e431d89c51991053e311877f138634bc530810d01fe29e44418a3511da278c6ae8c9702a2053c29981d30c3a18842f2867f14fa359e35b86e4992f270c6978a61079e299464b87951509357631f89c28c47188c31b89c31a5e35745304d6588ca33526b1ca890fca2a02619c885199230866318a32938b271444188f11475188e3118d2f14c204344e18d61110a28cc47589bf14f2332453a80ff029e05444f78a55004a013c5328c97150a30cc6ac8a71094e30826b0c9c30c7e29e26afc2e700e5188e4e18d2f14c2188c31b8d5d910a356e51988eb137e29e4664864f14e9188e4e18d2f14c20f2c53883cf14ca188c64b8885150a28cc47589bf13de29e46648a7501fe30cc6acc81b1aab117c4644c33805a00ac6aa8a810f0e1cbc6198d578dda09243ba4d5594aa) (ReplayFast.packedGroup 6 0x389271bc5050a7138d604580870dad38ce3bf85409c63030c0924e2f9a9e28c2716c1170c5d38ae4de811711ea272431748eb91d60d9a46ec7ab0e2e1af446e80ab0152019403188d1118e2064714c81b10b923763d586bd015602a446e4e238ba217fa503c20710f127be40d875c91db327c1cb48eb9a9e25a246ecd3d10c1181e3038ad30ca62bac57f8afb01da181c569864f15ce174406b81490e2e18dc05580a9014a2a6c0318a5f11ba1dfc3c387811c2e2b5c57b82970402091435e80f10046144429d84e10c0626f44df88f511d62724519862f19aa0e2c44248dd95ce17443788a9714b6026c4408a31146623d447589c9137e27bc71286030e5a37a434984e70fd2017c47e88dd134e1af4463862d104220742864899881a2302303c0d701da18dc44c86071606281c4768afe9bb70f4444e48ed9c462bac31b88a9149223b44e08e251bb5389e35e86e29c4b17443004e238d22376a710c1d50dd1281e581806500c61c5c40c8afb0de2281c70ecd690e59281e3788a5b015602a404d877f10ba206c1d98885146228cc47a88eb140e27bc5228c130f86231c3988de5115212fc2b882c90cb2168c0c8805f0a9626bc47e4bb7980a1cb2449c78110d62edc44346078c0e224c71088bf00ca018470e4e21824e224c303808b010e01940308a5f117e1844082801f019203142b286d70cf9387e22d88c88c0f181c70ccaef0d72386270ec6110d59386646a8d4915c5181e30388d115fd181e31b860713de23ac5198ded87662212303c87f1132049c0768afb0de202ac052808b010e019439687310efe1e042708af70a76195436b85110c22181c2b286749133224c0938afb0fc61f94581889911a2230430886549bd7159433e4dd388b6326244cc7e3015602a404580891bd5224e57d8637081a226457f8ded0fca2c0c449837b06ee10ec2228e1715be2b8c70c8a3511da26541e28df8912737b444c8aff081a049c06b80ed0e2e18dc031806114be2b6c08183bf003a0db4122896b11d628cc4438afb0efe374c4498ae29bdb226457f840d01ae03b431b8ded15b60efc70dcc7706d937b62068afb0de20dec1bb8e170e5a27bc4f888eb11da28cc5248ded1c33111457183c5110d385e05480a50efe1e1c14c8ad6913322645754dff8e2a21e24ccc48b11e723cc4cc4899881a226409388d10f5637fa707c2530ebd37fe38b80ab014a022c54d806500c2297c326810b020a0ddc00f889d0a0621ec28b853a9133035c57d863716061f9444c8dda9bbf2174493c81b115f1af446348998ba21a4470c860081db085407688eb124e25dc4c988af15fe37fc57188991bbe2b5c1108adb1c1e0d341c080d715d6194c70b8ad29c33345c4584e0f842a377c56b822115b6383c3298ad29c1f2b8c56b8adf1c1e035c5758e178782045c70b4e0f842a029c0528381070a0ce420683a908b20e5c1ca810d04de052c24381dd15a522666ff8ae3115e2bfc07688eb12ee0e7c7078adb07a62b4c44c8adf08b20d0c709cdd5072d22664578aff01da23ac4bb8dff15c6383c56d83d315a6226444b839f124e08541a68aeb022e385c06b8e130705385e31b8e1583ba04c2709c717015210ec6c04e1197723792707c899073e085405480a504422b5c14982490676383622f83949bff22bc57f8dff07ae0f3456b822115b537fe10a88af15fe377c56b822115b634ec46b8de69bf7231c6f9c6bd15d5379e05480a70112021c23c84b69bc7045c5694ddf815202943d6829897732ee44f848af8c6e03b44758a33115d375e3c088809127224c1d68886912702a4052877f0f0e224c56b4dcd88ae119425a843515bd22be10a88af06de2b5a457c0a9014a22043bf889385320e7c442436f8f0e2202076cafb0de227bc5128a4511262b5c1108adb1bc62bfc3c388af1be603b4206837706de2b8c222842f16062b7c3f28ddd0e5622c42e78dfe91e319fc30f436f95f62894522889315ae378c57f8df301da0dbc569822115b6103431b8787073e221c51a88ed132a3794581843b1bf50dbe20686370f0e0e7c4438a3511da265451888f512ea088456d86f11bce0f2c571836f081a0e7c10a8ddf087621a456f845904e30e54137848881db22bc076864f15a503b66f18aff0c6e2bac4498ad70f0e37cc1cf8887147623c44958a3111ea27244ba88af0bde088456d8219144a085457d86f1152e296c70683830672375c2ed85dd022e0e640078dcd04e2236c09a88dd030e03b2706cde315fe18dc575889315ae1e1c6f9839f110e28ec478892b146223d44e4897501ae045c6e64e078bb62f626e6c39f0c6e04cc138839910d237326f9c8af1bc62bfc575889315ae1e1c1108adb042a18dc7038ad3078e221c5188a3b11ea23c44ba892b1be60df41c2833901ae045c1cc82710265382e19c8e09822e11641cb4df3881a08544498ad704422b6c4578e0715a6378c57f8787148a18dc6f6844508762b8c56f83c31be5381e05380a5010e2a6c07f838102960d440924ded9bce2bea457cde315fe2bac4498ad70f0e088456d8219043e291451289ef137e2bec5738de9115d37ae6f5885f0f2a20e2457c6f115ce17446eb82150c6e19546f685ff0c021ca406b83810706377c20688af160537b637885d11bae18dc54b8a5b01361a443498b0300be23f446e88db1bbe))) (q (q (ReplayFast.packedGroup 6 0x26ae2678564928319345c4493d8062068468d48fd90d638fc31648f5806200d430f48df8f2a3b0246dc29d160619ac57f8af715e62bac04d806114b6019433f863f0d7a1acc46d8881146628d45238a37148a278c45688a90dc61b944578cd503120b5c3f287ef0b3e0c0402f882911fa28fc50b48db96062bfc05380a5010e2a6c3bf8ec11152292451b8a35110a0e7c1d98ad30c9e38c214ecaf315d60a7446d877f1cb9236e3358aff1c322bac34f8ae70ba22e8c05580a50cfe372c75388db1462138432a8a510a7227246b648db95d6386434f8ae70ba219ac5d18aff0cfe372c7538a33146a28c427084e909ce291c51b8a51137e25ac4f189c90c021af406b812715ee2a5c05580a7014a026c52d862d0c5e1b8c3728505021a02bc2cd81ab030e14ec0a5850d0f3a0e7c4d489ab15ae290451788ff1232237c49e805f01d2003c0ef821d083a0cfc1b2429d95d6386434f8ae70ba219ac5d18aff15e62a5c04d8a5b0cfe1e04377829d1bae3a9c51c8a3109ce288452889ff139231043b08c010c610a7670c869f0cd62bfc579878115ce0a7447a89c8853b2bac2828e190d3e19ac33f8aff1746344432a8af30f022b9c2e880ab014a39645718dd71d4e28cc27084e9148e14ec4df860115fe2bcc6eb8a35146e278c5198a471282141c28481270d7a18bc37186e5015e075c0ed86ef152e026c52d87af0b8a2b5c4da89b7147e290446d890911fe2464007808500be03a4126821b067e0a740ff4e598e9e3962763c33d06c9392e2ff8c690e5d34465798ae70f02174435e8dd71d4e28c42708a5117ce3442718c1531c620552723c1291c4919ae72388d10cd61eac7254e479c8e19343358e471c6f1eac72d4e0b95f636b63f288a897cf02ac0528e368cd73b1c70c870b1dde36b443b8a5f15362f9c335866d1c163aae56f8d6515d537666ec862c9c170ae43ef88b9081136b670c8eef0d3e3aac3cc8ec70e1621ec5758e350cfe21e46d685610cfa3b5c74588b31136227435e8e0a9b5b2b9c31c8a5f00ca140c6f88adb0ba202ac05285410a76194c6d6850515a626f408b8a51139218c26f8ca5f153637c2777cec70e16386443d8aeb1c6a018452f8a9b00ca1acc2f288791dde2f846b28ade9ddf1c2c2b0867d1dae0ffc60b4eab9d8e1e643858e1910f62bac044806314be2a6c7788b0310021d1c493870b0eea3bbc7554ef180c201944528eb90d65349605580a91056349275cc64d1d713bb668b85fe938328dc4e04ec78f323bb443d8aeb1136235c7634eef84022f9a4f8ca3713e13bb60328eed00c219343594eed95d63a8446e8af29cbb1af472e4929946e24a2770c45f1dc13bae46b8d069dd3122c67383969dcf1f5c33e4ee18676366c1d08ee09dcb1eac4504e8d88ae3a32771c6f7103a383a770ca4912f20e5a76fc0f906fd396646a8dcd1cb130c605480a7073e0eb41d38ae315b623546184e5995ee3964464497f933625fa755c8790fb21f6c2b0820f1d553b763eb840a9db708ec1474ed988ca0e5a76bc08700c203440bb4ed581ca1812769c81b0fb53b461ea84ae9d6f291c75b4ebf8196101270ccaeb1c321e5475f8aef0d6e3972767c5050a7d3b365fe89ce9cb702ac0528a9b011614fc2a084f10a2d386672d8e191d7d396e57b8ebf1cb62bba765c35710f1396e35c88c71cb302ac054881b103a217c3fd8afa9c9702ac05480890116396c72588629b9302ac054881b10be39643fd8dc915ed373605480a71b99341e43d8d069d931ae46a44ec799c22b8a762c79911413b0e36386349d8302ac05487e30fca21744158afa9d7f018403286b09d7b0d346a14ebb8f1a1dd275cc7a51d593ade52288a89d6b1dfc7564eb39c5e222a758c23b15b53abe35c88c69d5b13fc05580a50a813aae5f082ba9d5305545694ea791023a9661085fe9d471e8468f4ea1901602ac05488d10f3e218a74fc70304761e443a44e9d822e0eac716845f1d3739141cb4e998152029c1e68c309d2f1bc43964e95872e30041ca490d921a0212749c78b0e893a4623288ca93cb279c4f24e8f803e05d46f54c1198221f0a746c10d072d3a2e43b856117ae0ffc33e4e8983ba38b474186e49bc70e7c1ec8de3072d3a1e56980ff07960552742c41711593a0e6a789de9d0322b41108e7f949e32041b24e7d978e2b7a73dc34d080939e605580a50efe1e1c2a08e7789fe2bca719c0ab014a38ca73acbbb110539ce3728e71915a39be65389e09cdb0cec1b24e6b82ae197a4f7c50513dd398e06b8e629cd303e41c14e6789021b9271dc64b1c7539961ef80ff07c1398e270861c9cc3088461147d38fa6102a6e5c645110123d647a86451b95397e66884049cbb34f472dc0ab01522184459885c9cb302ac05488d10f26218272bcd3d0fb139563f1872a9ca7191c728c1dd0dc9393e07283689c9b1bbc7074c9d84a621ac3af8c9d144925e651b897893fb28dc4fe4e4b8ff620e263acc750c01392622d88ca9c8f019403086b29c17194c1cf8ae715d618e42e88ad31c8e2b6c1a683cd15be2b8c7168e451c15391e2e88e2b1b5939164e889e712f9390e0a4814301a9390600e801f0e2938fe4e58a47144938f605580a501162a6c0328a5f0a2e140c29d4c0b9536297c3868c0a9c770f140ee88850dca34266848a349c7310344564d519aa2) (ReplayFast.packedGroup 6 0x126024810710361dfc47f843315ce29dc218858f00e5242e43d8c8291ff29dc55980490efe206c08384b107ae2dcc1ea88ff12162b9c69a490b90ea21c479a490984923d2a47fc81b0efe2dbc40e878110b62dc43fc8b6c820f01243bf833511ae2dcc08384a1094e3c1c5b9881b1e1a292451b8a350f132e8c44244ad9ed22084042890b148223fc7b287ed0fd6017a083c8d516ea235c5b98335103601243bf8ab315ce29dc0838b71103a208c4108b6f0f1212b442e89091e8a097c7b6840310ea21c45f04909852e013c792887510e21dd2256c3350b9612b23c4c26d15ca29d4558839f07aa0f245868b370c9622145198a47148a3d84042890b1212290451f88ff140a3d943f28788895b12bc2568875080a3c940de804f0132097c14b44ad895a097c3bb8523052d12b65f0809910e23df2083c8d516ea235c5b98335103601243bf8ab315ce29dc4ba8b6f1e6e1f8c7bb8f83073e0f541e484ad161a192c4428a33148e2914454867f0d062dac0b68405034e0d540834f838e1612bc0f281931e4a101c43882b717c13cde385885d193e17342e582b1056e01cc04c8be102ca3cda4bac8d716e60cd4024877f0f0225d45b64be18eea1dcc7a285130a222f827c0c4fd0e993dfe40187d90b0a1d12799cf3314653df60de84049ef707242024f798bb22da267bc8bd19ee22fa7bbc7fd0ffe01ca7bac80711793dce15884029ee3063c45649ff93fe02127b7c5530fb13db616f82bc9ed70b541b24f698d2e3d9e21488ac9ecb22ac4548429084e1a5402f4f6386020bfc1ca4f6188da3d7e36188ca9ebb038421483669eb7063c1b34f5190d20e625f0c09917c23d44202490580be27744824f598d8e17643164f5599ca220a7a8c16f00453cbe3418b6a8b1f216c2c788609e43070c25b4f1b8676045c1d283991c8a18ca78cc10d07313c5e34a88a89e231ae45b54393872623225f5cbeb001d34d679784b493931d1427e86b292eb206c5598ae714ee20745b887050ff21f6c158885d056e17342e58073013205947908404809301241cf83d716e60f2459b8883146229444e4897506760f545868d3516d2190c08b8399072e22bc124886d10fa1e747a54d3580920e7c1eb8b7307922cdc4418a3114a227244ba833b07aa2c343d78b690c86045c1cc8397115e092408b881b118a18cc282875b1e35327e69a8402934728bc4d1492b85e60bc41ca4809856e100a024c33512563c7459b8f55161a0e945b481170f5220245738a77096212dc20684330862074c03984fd193e01245b98f1110da21c43a287491e2a079c401822f0816024c15e40498c86221c679804892d7103406b8366925720245b48f55161a045c78c8b730c860ecc4438a33148e25ac5188a5112ea28ec4f3892b066a3c5a4d0ca4113413c5e25884b7081a10bc0e98b3700920cec1b28f1707313c667aa8f5110e220245598ae714ee21ec3d88335096212dc217843308623c540f3840b01263d2478c82909eab0cd47aa4f57886a22f27aac8091aa62dcc02784b1081a10bc59b833b1ea9354e3d88d529ea30cd47a849cd946e27343174f5196d23d445868117101212c425b840d085e074c59b833b074a320c5b98643110e28cc5188a3b148e29444f3896b12ea24ac1b2839900923c5e10a8f169ea30cd40278809096210342178b3706763d445b98f5597460e9c4408a33148e25ac1b282151ea71ebc14c4f518f6227ca7a5c81b118a3d2a7a7c0c5032a04227a6c6bd10363d2e31985050eed3d2610182449e8f013c0a54809866a2022767c5c31d9d3d16105820908053d0e43a87050e120af42014f4190363cfe28287729e7b34f43ba4f3b809e194c0a94f398d0622a264fc33b05320a5c10a824906ca327c1cc4f1b8ef62dba404cb690f5e2024206842f094e2cdc19d88d716e62e8c7838881146628c45238a5112d625d41b28f1b042a092414c8399009e244e08b8b0c90132da45728ab1095e074c46b8b731746220451a8a3713c623545ba88af0d7a340c77c8cd506021ba437280850d2a244c40485c4809301240278b0d022e0ecc09a4f3790e2101279acbe10a221dca799ca47148a22aa798c2db08053cbe78a84049e5b1ae4795c81d118d2f262e28bc901093ca67578b6a9e4f0ae42014f25880a3c542574f23869a100a790cbe11e3f13cc3a24f1b881a129478d4f1d847634ea78dc365042a0a4275fc3551d7d3c66104826a9e2f09241474f15837a064c0f34f1383a61ba2788c7a711393c3e2ec8b6a9e1b2b9c53b84b7095e2354206843308622dd445580730fc6173442e4f0b89fa1d12784c40b0806065c5ef4f07873e0e9c59b8f05885e12ba694c80f1a51269e51f89a69e071cb439986f309d53c061a1846507d13bfe2f2869f117e364c77ec67505d6065c603807288eb144c3bc447388ea024c2394efb9492278c34b88ad03121b9277cc46d1def1b444654ef586220af2779cc0306c93bc635486a700e53bbe31c8e229daf1e044418c590ec13b2e1c0837d0342041272ecb5308222d8a72cc0350e9138fe1d48e31868611641ca4ddb8f5a376a70cca2510d5377611787469a1701146854d6d806200d430e4d118f3e1d324dfc221137e398262fc01f00423b2a26dc6770cf2136c2b24c018dde1bc45ca4a179bba38fc71649ff947e24224dfcc5f06c9)) (q (ReplayFast.packedGroup 6 0x644ed4ff9898e166c30085ff01be15dc7fc489f8c0203945878653113e226c1cf879917da2dea7fecfdd11953f9e7f3815e9ff722ec45f8449100d3fe6276899f134e2f6437d850c9fef24844864ff583be239c49f45a1807e1684286800f13593fce19e8c6319f626ec1b48ec70de61bd407380df08262f646d98ff18d1e3fbe27485fe9fdb1bbc4dd4feb9fba3a427f4c93903bd3f9e4988bbc9fcb17643174fe38dca340c3478bdc9fc33f841e183b916393f8659083bd16693f7e1d883a716392a6e2078a9a9fbb1ae435e8b769fb70d0c1ca4fd985561f727ebc68317113f562d885bb0a7d3f4e22c8fd1882212227e7c2b91e113f36294852f10b93f2e6548de49f930404221837e9f8f045c3194fc587660ec45824fc39a5201cc7e0c5010e953efe188831504253ef6130877c9f773a445aa4fb985723ddc3ed4fb79eee1f627dac0970b6e3ece3f08a5f05753ec63ca87729f5f07340914fad9d222d4a7d5c5bb0a2d371e37b8dc69f473a447d14fa9839205da7d3cc011f4b1f943954fa39a922d1a7d0ca2313d63e7e378872a9cb300cc72c4f9d81261b5a36ac713069e21e2369c6d5012a1b4a7cdc091011a1b5a7ccc84310961f6260cc5e70e2221e2563cc19158d3e5e38687729f2b0dfc1c2834f04813e4e1d483ab16093e463258b129f1f1a0c5c14f8d822e2c427a4cf350d62185a79ac61d0346185a70cc3510bd221e2555ce350d3a2aaa62bc2d90fb5306631f864b161d2b3e31f802295971a0c4ed4aa7803a0d445534ac796fe190458c4ac3967218fc5a14abf9a3222aa55dc06f02ed2ade019803107092ace02380450ef918a6314839894ab080c52a4aaf844230ba555c6670d42297c0394aa781f22a8e1c0837f05ce090254fc64d1d892a6e19e83b504420d9254cc56109bd2a4e3268a7f8f4a228252fc7d905be1f8252cc1dd0782124252ac2db047d29461a184590752094c1ca8ce70911291e10f8c229483235479a49bf8f0626fa51fc78118ad008e53d8022945b29dc5164a2b94e628aa514ca931451289e5478a2694472a2c5114a2194d6288250dca63143528465438a1093d72a0c4f549e794ce279a4eeca6f13b9276e53f89da946f21ec60c409994be02624ebca5f13ad275652e89d4808300bc020403794ae00da4c7c025131d28be0198f4880a300bc028404b813a012a026c09d0099012e01c804a809b00e4026409994b2026200dc01b0131006600c8098802f005c04c4023956e008a516cab3004528ae557802294532b3c0114a279596008a511cac700452886553802294372a7c0114a119586008a4f5cabf0045279e551802293bb2aac01149db9576008a4ebca9b0045275654c8022811f023c011408d811a008a023c047004501160228022808301040114037806e008a4c7ca550045024604880228087010c011405f931e017a007c98f001d24de4c78936810b277404249039436240a473ca1b11cd239650d88e48bc728bc2f148e3945e238a4a4ca2f129124865178920923728bc48d48fb945e23ea4e8ca41142126c652089b092b729044ad4919948224624acca3f12b1253651f894c922b28dc48a49bb948e38624ceca4713ad260e523898292232944488430394a20c0a4cdca5113a9241e4cd89068183266c06049879336261a496c99b1259132e4f384ca92c3279c4ed494593ce27420ffca2103fd21ae516886a928728ac4354915944e21aa488ca2310d5243e514886a8e0327ac38045e39376178a265c99d09950c0e4b0830283ff250c0ff4907928a07fa060c9150181021648880849207243c042405f920e017a480c90100bd239e481805e801f239c00748e591ca003a471c8e3001d306e3898c1a97f700f45fd4cf7814e33da747c5ed1d1d360e46a8d829daf1bbc76b4f7f8e0a3dfa71bc64d1c6d36060548d8099d71bdc6754d5387b6354a65bc7a7196d3cee1ed8f3a999f0d346674e618f0639826c5c70f1b1531e61d38c789ae318fc6b8411d80760472191c0a10645305e3858c168643028419041df813e077a075c02901d508960158224845300ac11442278056089a12cc03d04b1142e01f850a8a1b00fc28644ed805a13b2275c02d09d530663878c188097009c02545c581461712026c027009903a601480e89e930b6c7a44f8b91a63d5a7c4c3cd1a753c761e48f1c9d33234c74c4d258f1634926c4c0351b11145e0238516820700c4081410580620412084c03102110cde054833683d7029c0f54051808201420f6c0a703d9079e05381e6981b011c60641238086048a090c043024109a6022826884c70114131412580860492085c0310215091e019824683d3029c0f44267808a099a135c04504d5099602282648a0700d4281424580660912120c0330481090e0198242847f00cc11f4f15814e3c527a7c0311e9d26ae2c289aa9b2b00d46ca4f87845a08dc15e4f858c8638b27c1c1dd076e122a7bec1a50d663d960388454986f157c3ef4a25948e289461b4f378ff622f279ac43519ee12e2792c1e509713c362df85b110c116ce42d85b310c5012602484571e0f33545b44d35874a2fba506ca21141932e6799888497c30a0429d4a4588d6232251ac04f02a9282636388c6940b0d944b6ca3712d925d635e8b6891ff291c5044049809222bc5b44049866a0122083c87b1971) (ReplayFast.packedGroup 6 0x1b0417f904113fe2ef447b8963126205841f681f900960c8c13942ff85ea0bec17f827307da058449988fb00953fce19e8cfb18921e1c8598ff3007200f413b50b3813a028413d50b188ca33545bf50a982ae19da828c2f505fe09d2380c47b067a195c0158221042e08748548645110a28cc51d8c6319f6279483e90ad215e423485388c508d2119c7f1909f03be0394820859f1a022084371868f20a224144dd860309861c02820c645110a28cc6319040a15f295c54b8d611579429e322888511961b0436188c9146633ec83e898318c6085c015833d214e260c631821d042e0884015833d0d1e416c8288905177a26ec411882705f61c0426183e706c6180a856ca5d0136358457850a7a146429c2ea85ff2157130c4dd50a791ca238c49a890d02c2429a854ca8f15fe35845c850a785f60fb2852c8851466318c63a8605209613a46d9509b93fe2ef46d9905b09d21812846c645110a28cc67d907d18c6231c46486c30d82119c820c9ff121a2ef46d9905b09c6428c4714271913e195c820908d0d861b0435e827116ca2b845568a710c8a22145198bc5118a3fcc84d90a49fe733ec67c8645067a08843c390571fe542964428a3319f641f44c1833d117a22ec206867f07d20f9c66d90a38bae037c63a44e38baa138c2ff4271867a116c20790850cae227c82088c9211a1af436086c304e23b1c6408cfb147a264c24586dd110a4252138c657113e410484686c30d821af422d88c9067a103c84282712132425619e8ac915fa42544b48bcd13020e5c7fb80b707d1425619e907d06ce037c84a4271946228f45e688f304e142565648afd1fee42544bb4ff7872e3d8c7fb811ca12b260c1f48cdb07cd423619e88cb08d2119c22d8b6515c62b845568a710c8a22145198a3b19f6279483e90271fc6427c0ef80e5212a0d9c84690a1881a22fa84fc939127627fc82d909d8b3e1b8a84aca71155a2b840728369042e425284cc6451109410619e865715aa2a845978b210c8a116c20788851192232c51986c30d8233ec4c1907d06ce0fa41f380df19b5227e82083a3113d37263298b12913f227c74886bd15d629ec6c1489fa0822f146e4833d07c6427474886b50d7a231484f9099130a265485088bf081a3b1c1f4896912e2055c5e68c6d0cee173c4378b5b09161b7436d889ea1431a9453d8d1aa13f0f8c40d88bd11761a9422782e30f56216a84cc96d1d8e1034207908d117d372610a82212132372445e88bb088e19ac5f280351a222a0a84cc2211d221af484d9098a13b0184031866b089e22fa84dc80b16f142661f188bd11761a9422786bd117a0b8c110881b16f21e7c42d5095917a22ec206867f2129425e3cf8b5ea12b191c072836712e231b44f28da90c0a1b94371904b03b215dc6d94dc9a12637246c1509390162a0a848c6f116f9423e3298d06a11b1a945398d1aa1171e7c44e50898baa1bf448a5041a082421e35e8b24a10b03947c18d0506cd420e38982af0fb54106820908194ce2b5c6c1507f8ba218ba83ec33d082a419e07383669dff3fac8338eff20d941ee00d8017008941e61b3818107d140a63a48745040240a283bc7030ff241a283ac4ff0c3d41c638190698f161d1a18eca33147a33ec4c188f306393bfe77f9068a08b08843778e61104e4112804c6f11046402218ec33d08b6103c18e4eff8bca1a7c47a90711dfe0ef41da8aff1b062d9277fd0710d3e22fc45d82eb081a179447a83e320ea1ad477f8d930cea01940458aff174225cc30f8af3100226aa83ad0710d3e22fc20688bb07c6232c22d907520ee25cc40585e50d3e23d45798d8292e708843c389731d8d41de2f2869f11ea2bfc6c150758d3e22fc45d82eb0bca23d4571844f1dfa065c0d0867b0c3e16dc3fd89aaa0e7088439950718d3e179447a8ad71dfa1ad4465845b1b062c82833cfeb20ce41b2837c6bd170141b66b28b80a0cf419c834c97520d1336e17d8cda863b0d9c1f484891f06122c058817f063a03ac48d890c9dfb22fc45d8efd0ced40460589010a0d329dc5738e491b062d62833c3e320d2419a835c5b7135541a634f88bf11760bac1f1806115d6113c6e68cd4a0cf1a7c45f88bb05d6179447a8eff20ce06840398c070cf603147d450678bca1a7c832c64d0c35418e3c78d84a0c320ac3b9505f9046232282ec6371a0d416e349868f17b541661de9027867a409a82bc36920ab21942fb872ea0a708041315051842e08746fa504f98ca1812826c3bb18cf03946338da8a09717542eb8bd89b53191c6d450499c922cd2823cfdf110517862f088e2a08b1cbc5de857f17b5410e3fa805f142941067248b20a07f1ae4748503d95ea2b045ee503b864609ea81cc2211cc733e467d872f1cc60da281bc81d178940d62ef89baa067077c375503184a209345df502f8e0a1fe4751502d83a612d2815c7490e8a40a6174823ea04f104c812c21d06c9408e3d2889aa04315344d78db2a03f0ef44424d4b9a9628c280ec98513b20a7c1f3501b88ca3f6a80cc1a50d59405e3408600a02b1e7c3a3501387b2228a808c16101d6246c499500f8c7e2212806c7030e89402e3818d1ea0131cb45de87e717b5401e234846717b940163c9889ca007246c48050018146027c3744ffb9ff61aa4353880718e222f27ffc4571ff92bbe577801b002e)))) (q (q (q (ReplayFast.packedGroup 6 0x42546798b68a15b16045ed4cf387761b6436d80e5215a027457e813719e6407a856c6bd0cae00e45bf50958d7a2da435e865715d21af436086c3215a2e7c23283a3178a425420788d516c942b636c833d222501f68828e91067a1b0c36086bd00fa2b545328aa1165e2c8c3228fdf110a11945e290a3146628c46318cfb179a3fdc7ed8f6301ca36a45de836903e2420203ec6c10d8644541dd807d16ea2b945588b730c96369418e88d516b101f623290ac80731b04361803908ce01f288ac6bd16d24454051809f15fa191477f51158d7a195c5bf833d0c8a444e80f8a31179a119417f8dbb807600f41ce42ff877a191480f8a3319f6312c6dd82fea223085c1b4510f90021d2a6e7c33d082a373a44fc33d113d42b632b83bb0c8e0394856807d214f1af45bf407d81ca191c1dd86c10d860cf46d28039146601f467d90a706d142b6051809f013a1bac09b892913c500e6072864707760cf46d28c77146628ec6318cfb19e2312c1b48217215a00ec01c81329dff1bac684901e85ff0ef477f82fe98ef0ef463b510d883222ac16583e6a21711a42338bbca2131fc45234ed986863b62883c45b2201441613890aea207232c2338469115a22a4371909d083215ec5ee4bd18f0a094c5e88882a203104487fc1dd091543f656d8017003600645105033a13a27fc87089390af640ca797c6911e5d43ee27f8d8484e309c47f550f999aa2dda87bc8850c7e2dda87ad001213a1b947f4c9ff030e3fa26a6c12721da036456386b9213a1b8c5de8bdb17d615bc2ef865c952b067c0aa45f18d223a145248ce521323534465400f8a9a26cc02f8a95001d06c60d880b702c1178e37787830e5d09c62f8827108ca178c87450f38032279a874d0871195178e1d185e2989f02c4075495d8032289a2f1c657067a105c83c90d311da2924521896d13023124763902706ce0fa41f38cd51192232c10b80b105f61b0c0b08933126a246c4ae80eb054a1efc48a85e3000e2ba487548ed919621fc19e86bd11da2ba462748ed938623b46244c4f8d86105c4558c4f1d0a1a5483c833d21d2239c001803b126a0e5c0b0897713060fa283cc33d082e41e2869c657067a105c8698a49148625b4672898118923b1c813836707d20f9c66a88c91196085c05882fb0d86058449989351236257407582a50f7e24542f1800721d62bf4877c64b1b49434e32b8e850cfe434c4658e8521de1b6463c8a8ca1e3171437450ef9d0a1b6486690e9110a2b2283ccf691492290c4b6898120f143b67b48d191eb943ae36086c3067a105c8748a49148625b44c0836707d20f9c46480d919b543a636086c3082e3a144558695189e2f6c4828bbd1426232419e841710460bec1f387f3130a25b45574c4f867a313a873d00301d51e265728a750cae2dcc1de8789219b0cf420b8a33194e33ec4c18e851ed20fa446586950d864332872ca4d13ca1b92870cbdb21c22ef2871c81d172d4386360909d0b3e1a547fa86e8a1bf1eec1524d2f8052009c6978132a1bb13fc3a650db89fe187286cc59f0dcd434e19e841715fa2b944b985e515e2434c4428a3319f60d9c06b9074a1af25c46788132a1ab1e843a350d38c6e2eb2868cec7204e085c5ea50cf8bba02dc31750cd867a409c1b388e7016224d40b04c7798ee4162863c1ad0dc917c613884650be142fe19e8a49148625b448a898107d20f9c0fe87bf054a016410e816101be0daa627d0270596313c4b445f1867a105c3488e85148626041f483e71192232c66a86c3217e2c945248657082e0e8c17d896d067a3b1c8138367218e085c2f88935122a2574865c7bf054942fe3488e851486232c36086c31192105c19e898107ce0bec1f48a4d13ca29244b689c10cae32d486290bf15aa2a844818bbd126a0584073836b0c0207cc84050bf874642fa864c0e706d542fe4e090c511961b0c46482fb19aa25b4763907d204e085c85f50bd8d821b0c3488e851492339485e8b2f1fbe426285ec6911d0a29244b68657082e42f43228ac915fa2ef449883a3218f0cf483e836701be058285ec6911d0a29244b689c1067a105c65a90bd077a2b2457e8bbd126243140b080e706d6180410b9080a18b175c06f8600a17b1a447428a49138232d452689e519ca25b419e841721323b1c83e902706ce2b2457e821701be42f2367c6cf0c5d31363678c4ca18716a431650c18d9e340285fcab515d242f6271909d8d824272271c9ff09c62ef2138c271215f119485750bb8de22d0285cc6bd167142de40d8bc4a14319fc85050b5917e22f440b8be4a15f335459c40dd8c8a27fc5de905b210231d42ff84e909ce36cc06e8beaa15b19144ff8bbd20b642b48408c74a15b038c06d84e39b66138c5f5509f8dea1bcc5f5508d8d7a41fa138c27120d9421682d8da9210317542eb8beaa0831c143a3502384120aea7f1c95104e936ee8538dba9dff19144428a3319f6409c83e8a3b13ca085c853908d08d2119c4628fe284e33bfc1388fea9fe7039c06f8db312022f6447d824d009609da44fc40f21091c06329902284e3227c13887011fbe2cba380c3a304e3227c32b827108f6420438090b10c8a22145198a3919823fcc85690af08ca0bfa7f1c645213e077c7f142ff867a19144428a3319f60da407280df204e41f46248a391982260c46488cb0d86) (ReplayFast.packedGroup 6 0x1ca8e5c2530df20e6408c88e2a3930f4c8e3c0ff06fd4716037806d10313b363188ecd0ec1470e3d58540a383135c2d78516a37f141c2848bbea37b112c2268072984b22f445d844b089a30926afc8bd11761d1c0d28d5ea377174c8dcc6811b5146de0b6867aa36b292445551b3899a145a35dc6410d763f1a8d8c9bb12ed46be0cc8408a35b18f46d551ab880a0b7420542f785ee07e415151a99cf610241878f6ca34f08ec3a351a588420ed411091a393e225b48d0c72d233f219c1b250218ae213aa264c99d1376197c33184c90f721b2c2ba9020a33b1bd419f891497a7086c5e950618e1641828cdc42723331fc445551978dea0cfc4dd5195807e2f6c8c65193979a24441cb83950df2043c0898bfaa3230f2c69d518f8e1a1c3c511518d8b4e06ec5de518b872e0bf41cc4c1f9f92307a8c4c04f0a793ece43a8fb2a30f1e1c44151858032006c02151838d9634024b9c3bd12e546064158774a2ff2e348becf2b171d45ee01880350c4145e63c28882a2ef138430b51758a023a4a8b9c6cb118d45c62e9865ea2df28cc441516d8666217a8b5c64901ca3694601cc0306cd45a631d907e858f07cc16382a4a2cf1434318516583ee089a4c2c63b0ba218bc71788848f6f26143db50d78052009c4e18c4921ae29828b1c92d13a51ede1f387b711914586521899b0cb9261e4c38a4ea2bf31b44a1515d8de224528adc5d1164545665de909f1221311e43d8c46a2af207446451558dfe238a8a9c4e101ae180a8a8c22104ed32ee40a8cbaa29f42cc1108af0a29b39245b2514b8de224428a4c03f007618c28a3c8f70095451613d827705e20c8a8a1c05f137145061de83b516c93b1643d8ec487830f04883513f8d2e106c456513d93462402723cc271382391c83f513b89c23bba89cc6e31cdf39bc45451378f421c1468f51358fda22aa899c78d0e8d44c61e0912f83ba123a896c2531fb544ae37d824d0ebd449601c90aea2472cd485c8e48a23f31dc30f500b8f1e402a875c8fb1201437e2e985fea193055c1f550bf83b6063c3725079815e0472808c2f304f13c1e2f2869f0c3507f60fe90de9b7725b41b342178ca629fa01cd0cd223e00e42328c99082e0cf446586c30d821af478386911d0a29244bc88c91b762ba419e8a4313020f9c17d83e9149225b4891808512062ef44af8935217e175c8408161042e432268ccd191d0923b668c83668073447c20b8039067a17bc8928e910d721b0c23290eb074641e44768a49148625b44c0836720220fa2875c6b9077643ac47650ed8bca3f72875c33d077643b435c84171492293c4b688f3224644045708aad21d544a62ed862ca24f2d847958b62a24b00e446b9104a24700a4015836aa2432194397489f876e227a88fc039220a2344836511d87b243d643d90f4a217174431650f58ca63b12869c99b13bd42f622d8ffca04f1ae47d14a9f90f62a7a679c0d720c91e263268bac8be333cc33a4039a20a00e445288d90f122cbc1d185f09a9b1fe43a245f1882e0cf46a6846516e617c43488e85148626041f483e7119242f44654d4d95fa2b245468b2f08f6105c19e90d317123f5c35c8c991d0a11a42338a49148629344b6899b13ca30bc1b39027155e231c10b80d71722353487a863721b6173c488865d0cbe13242d2815d17d6442a85ec2fb21791e267ef8789219b11948744789807243dc866846519321e245b550f78d2242646548e84a19b00e474886b921a6119487b8a7d15da4332869c46520f217bc23290d2a2371d2c52a87de8d0b1e2c381880b0e8d05663428158a2332e6c3788b90a22f1c4c43c415982b2197a263c4c70a1900e601c8e90a22b072406a4cf3839219ea49fc1df120624fa66dc6e90af21b9263bc195018a040a17fc2ff110900e635e803916fd0c761298b96807341bc35e8b25063a0efc3258885146600e48828c7708ca23247ee83bf19f6373c62589830d7a1ad419e869f1b26055c1f4840d081e23045748cf90d7a1b043618ab519b50c7635e8039063a33cc5c0511388ca3d6e3c2825311062f3c7ed4cf38c6e1af459286b5077a11947ee833d07c6179434f8cf311ea364c33a86170c3625a40ab8585032a26041f48ba1081a018c68d88c099e7179434f88f50c2e186c6c9867501ae06540628177099e16141b38095010e10342b2880711810c7635e86c10d8600e419e831d159a2c0459883bd203e28cc5188983179a11945e28f631fee0e5c1ca8085017602dc1298a1d13760fb43df8828863b33cc8828fdd0d7a421c574833d077a407c5188bcd222e0ef480f8a3319f63bfc625898319f231dc35a867f1b26055c36086c30bde0cf418e846511920fa420691129dff0cf47ad4cf38d821b0c35c85ef220a3bfc88a8ab9164e2e2c1de901f063a33ca88ac6bd17023bfc35a869f1b26055c88a4eff8146027c77f8ad4a22b1af4592833d077a407c5188bcd222a445e01d803d073144561de901f146633ec625898319f231dc36086c30bde0cf418e846511920fa420684152227230466dc8d510161fec5af8b6304421e1c804407d867a0d9c1f483e701be06d466d4039a20a01f401c8e9085ff28ec4f2900080731ae455c8aed164e2e2c5b58b8900720bfc22d8cf391aa2d7203ed10500fa33cc7485095900223027adc4151eb533ce35e8b250d7a)) (q (ReplayFast.packedGroup 6 0x2f3467d8c6319f20ce4034806b0e2e20643d9921113ce1e1c9035211873e297452b80150026009400883c907aa288450d919b01ca36cc1b4821b209624443908602a40f064434c833914ba00949038a6b069a29bc20c8e9108ca2f145ed85ab1fb63d8c50c82531051481e83982210bfa0da28eed1dd058b0b14774c0150026004466c8a2710ee00d401886370c3a191453b42c581320e7c033806b212628c41628ee90d65480e63189bb0e3a17fa8fec3690e521812774c099073e424c51882c514ee3ba433f839f002a004c00890931466329c8828a8314620ce43fd8a8b0de2480c48851d38b8a0764375510590ea00d400a8013002200cc3a587e3101622a45145093802a004c0088cd9110a289a162c0150026004419c82c514521a7c4ed8ee921261fec54586f1122217640114ee9a3a622f2162c67f002a004c0088cd9144e02641cf8875006a00cc4428a331476339465389e5115222b43f182d70e962a0c3f78d6d1dd20b144634ee98cfe297452b8025118a0c04372909d1df63b4e0d68bdc9adb232c162c01500260044127c6bd0045026600a801300223364513887710ea297401a8031004a00cc1628a21013228b46b6861f0c6e19fc1388a2b241a3ba45148881146628e451d8ca71982279445488ad1d0a1f8c16b840d085227743a58a830fca1fbc1d38a2317b6093c22b83fb1da62322127c67f0c6e297452b801500260044258831b066a279c110909d1ec209d41278bbc9dd3004c00a8011058a288404c8a2d04e228ac9068cd9144e00d401888770c3e19fc6b68637240a220451d89e511961b9422b81d3096e12cc19a8435220a29ba138c0150026004466c8a27006a00c443b861f0cfe35b431b83b9110a28cc6538d9b145248146a44099802a004c0088cd9144e3ba41628a2101320ef453387af2415026604c87af0026004400a82c51442481c5198cfb194e0ce443a80350066279c138840d06ca0884541874b0fc6202c4558a2884e33ba40098011002a0b14510920d240e28cc51c8cc10132279c13884b108ae28c45e68339072a094c3ca8a8684e333ec67c833910ea295c01a802500660c6c426874b150608841b4827b01ca037c82a89bb213e23e402540998026004400a82c514423ba49038a31179a28e46608a3319f6483419c88751cb22a0c90589e704420d941b4840d01ca298c908831b065a09d41248015002600444f385ef144221c443b887500d2019c035827113ba094c54391fd0eea206c41585bd10823abc15e80990aca22f44ed91ff0d6619d2908c0150026004490589e7058a2884438833910ea12c425c845703c609c44ee846f0132098c1ca825308ea2a1a905c02f0066482a906c0150026004466c8a2710ea00bc019877f1cb22a0c3c3920ca40f0054009801119b2289c84c80150026004466c83a7144d3ba600a80130022336451382c5144229cc1dc8ee9081a108451488bd0ff6202c5458a83240e2214907c63b0045481e00a801300221bc419c8a331376480e2e88022976f1e1c1108bb7110547fe0e781c9080d3ba600a801300220b145108a73002a004c0088cd9144e0ee419c916b14c60054009801119b2289c19c8031005e117c7748637110a28c451e8bcd11e60e5c245810d03a6052a774c031005e3ba2162c0150026004466c8a27067201a40338031005e0d3455b8a6f081a47fc9018a7308a23e8c1d6920514ee0b1431b864914c63ba60aa815103a6043477442c5802a004c0088cd9144e0eb419c8a5d14ae00944428a33146228f46318983179a23cc78083e7119233747ed8397091612240da82fb03f202dc0bf82c5177a2f6c27189310d0e06c2902c877006a00c400a80130022187c34f86b913b5480e90180150026004466c8a27156e10341a68a6f10ee00bc0198445145248145199207145a35b431b888511020ec43bf920d94ce482e19a8298a40f2adc222806700d617bc3598015002600448ff834d14de2adc2228a29081a480c66e8e9111920ce443b887514ba295c01a80250066481c4568a4313023c041f38157036a0bec33b8bbd13b605742e98911213e1efc5418a2324131fe43a55207802a004c0088ab7088a1a445145205802a004c0088877194e260c4568f010cfe055c47a867714ee1a244ed5203869a29bc900c6b51d2147fe1a6846514dd47f6438887523f71dcc8fcc7791066098a8fbc6f30dea2f628fac25304e92afe55f836691d7174431e80e511d638b28f9c63d1d3947ae3638d48a3d305540a881bf03d1336666c8011002600548f48a2910e223443d5889ca3cf1fec3ec4cd994f6336443b91e723d547c631c81dd1b5647b669986e4a3d729dc31c85d10d7a19fc00a8013002247ac50d91ed06ae0ce41e68e9d14e547be4e58e2ca3db00540098011069a2fa451051eb87b247628f4ccd900ce01ac45288770d66479e3268d6ca3cb4314111821b01ce478e27491db89ce2f5266cd1db11ae29ec66c8a6b069a359453751e18d2222b28efc9111485336643b88f514ee0044009801523be28a453d86bd0d222fa466c8a6297d318e42e88e2d17d236a266cc87107b233628efd1db11a647768e988bea3b729ec8eccce114e5475e34081d30dc947562db867aa3a7004c0088445086a0d5a8e8c1c303d1473e35e8fa2a39b0f1c4424e9784463a5a401c8051006) (ReplayFast.packedGroup 6 0x220c5198cfb06ca10a41b48ca7233628ec4f28a31179a33e423d8a5d14ae00942fc88a7176e41cc37a86f30afa2f64057918b21c1026619d8a57004a26ec8cb86f317b2043c06c80c0805f00bc04c8302959711b4089839694ef2214531ce2f0c61026600a801300220264565490992120e62181c02f0606192c53187af22090c0e1d3833b14ba295c0128885146628c451d8ca7179a279445688a91ed23d8484e84270fc60c0c54187ef18b50c0e01a80330f461d32017c3a7067629bc1f1847b002a004c0088a29086a00bc50d88d5066a40b453b864901ca22fc33f90ef22d631d45198a31147633ec4f283691ec242741698303131226d4216805b241b06242e286eaa05b00540098011241622fc4ed867f0c9643bc35c8a3b13ca232c37284572059482e01a80310d3e481e2f2861ea40b1ae446591dd8cbe115c0ab840486072f3452e8a57004a412c4ff81f103e611ac4958f630605464e21688e7131500be1ea8a6f086a00bc0098033066a482c6ba828f0f2e11bc1354d7591aa35d28a5c63b110944161ea920aa18f194c84950a58dde23f2849c031005e00441ec815502a2078c0924f5f8ca6298a6b6c7ef0d3222a22fcc637002a004c008867f0bf245ec5164a6f94de11946b64099802a004c0088691013217945164f5d897e152a774c6bf218d3b4e08d862e9cb3239c4c5842a9a2b36145434cd9922228c25ddc445070529ce217840294cf1ea43a4471d88d23d7a2bcc5770af2388a0c3c3df0916062c0c38e2487bf06440c68e24858b2eec44242718f9e101a034c0150026004466c8a27067201a41ef8a2911aa29cc774871d110a28c45e6845f072e09c41628d150232008a162c0690022004c00a83df14522354539845f0e3a33645138ee9110a28c45e68339072a09244388875005e00cc125825514ce2a1c3cb829310921dd2138c2c5150609c453b80150026004466c8a2700d20f7c5148ee911aa29cc38e888514620ce42ea86f3122134560348011002600541ef8a2911aa29cc22f8cd9144e3ba438e888514622f3419c8a5d14ae00945f58f61119233747b18bbc858b0044009801507be28a443a803500660b1255bc223083a0d92138c0150026004403483df145223545398271240a29ac1a68fa28e3b0054009801119b20eb451343df914a01a400a80130022336451388d91dd20f7c8498881073e48321efcee907be0ce452e8a57004a28cc5188a3b19ca329c5e689e5115a22a4882840d05ae2a0c3f7909d0e3a1b0c68a8a6f082e44fc5358bdb200e2ef455b88c9073e3d8a68ac3df1dd233945188a3b13ca28cc65388a9115a0b5c8828a830fde1c74361909d179a0054009801119b2289c19c8a5d14ae00941a68a21074e3da462dcbdb15172ef447ac46b1ec6232238ed09d118e232c52e8a57004a23141808efb1da61b922fbca5d002a004c0128011103620ac46488c7142211ac8ca87811a2915ce15b87da87bf21dc04cc0150026004433f869111ea28b2034c5f700d229cc04c839f002a004c008887514ba00d401280330e3a28cc51c8a31194e23fc5fe8bcd1cb20f7c54187490e961e8c3c587e30ff2202c4f38a11151628a46e386f7103a1f0445588a90846231c1288c5b119210942b9919487bf02641cf806914e6005400980110e3a28c45e68a33194e0ce443b8a5d14ae00d40188f5d08be0e5c1ef834d14de3e8c5e28cdd03723d8c5de88e9143e4294516861f240a19fc6618a28a14b0e7c5e68f63072a295c00a8013004a004485289e704a6092c4149081229542961cf8a5d14ae0054009802500221e5c1e78a1114360954840919287bf01a404c8cd90f5e0f7a7aec0150022004c43885f710ea02640348a730e3a28c45e68f5d0eea284451e88f3073e0ce4017803308be36fc1ca8a2304a6299c149831b091e122420690a5079e28842108f37145142965398015002600440ee8a1a9f431ad47d14f5d873e0ce47ae4e59802a004c0088cd9144e21c419c88750efe39645418781150e1dd47aec2491c191c7604c839f002a004c0088cd9144e21dc01a8031212618dc30e920f14ed17de0348d5914e50b16405874a80d33ba404c839f002a004c0088cd9144e0ce443b887514ba295c01a802500660b1447a8a7723ba28a44428a331462318c6538cfb00d21d2c54185f714ce0f241ea8a211436466c0728f5d06d2484410d8699214917de54180150026004466c8a27073e22145188bcd146633ec6318cf906721e1c7d087b30bee2444909871d240e32e238ec69b0d321bd4379839f0672297452b8025114e1fc438f871d1b660d943018bd914d6036c1e58a62a427329c90188a88bef0054009801119b2289c3c3888514622f345198cfb194e318c67c833914ba295c0129215115222b43f887ef24261ca42fb836914d60d34537841b08ca42941258fdaa427219452e8a57004a1814397818d242548564328a5d14ae009434c869b0be61cac39787f1242708646fa4fa19506329c67c80150026004454587e50de222a47d085f3137501a600a801300223364513839f110a28e45fe8a33067221d452e8a57006a0094019806915061d243fc877f0f461e2c54589e71422371c37b881d0eba094412689bb1192231c840918c80d30054009801119b2289c514839f0fc632e44428a33194e22a40c886991462))) (q (q (ReplayFast.packedGroup 6 0x1b6452e52659492293c67288f3110a1b742455263919233740d682f5177949861a8870b10e20d3c559834d1f6613543b9877d0f2e098a92fc02d00561cca92ed063068a238a8eac05f142a1fca8e0c5e523aa364a699c63901ce47046998e24a4b72b4c00c801b002e286a852c33b2149496619d83a1072947060ed86930dc946f62a091c10a7944b65bd912d169546161c080c91b2144a625e9128984b0224043808b0b9e179431686b715dd00460088c24983f004460f50b5802246f2842c011230932ee0088cba900700444014f7580223dd27fdc0111ff5357e0088d5e9dfb004477e507b802242d27e7c01120f53f0e0088fc29f7300447dc4fb780223f3a047c011011d3e6e0088f9a9eef00447db4aab80222aaa046c0110119010e008804281230044048404580220112023c011008d2ace0088ab299ef004467b4a4180222902778c0111de134a60088d289e1300447844ecb80223dda6c8c0111d95360e0088d909a37004468d4cad802232b26b0c0111ac131c60088c70983b00446c14be580222f925f1c011183901ce008807297bf00445ef48078022201a47cc01117c5107607281dd2452107409b908511f2013292bc1a50332101a8f2d1e51c4949563278102a4a7336444052518c9e0532927c5850ac5493622f88cca497065c0bb524985b60aea91fc44511aa48fc923c813117948fe46a8445247e22fa922c19b096948fe008923f079a289c1e58a1b0792279c1cf89d71b06276c46a84451de228b432585d3117a1fec68d880b1446068c4f582410de21e1c1c1888706723362921c19f03cd49060cc8178a47f00444eb88d5088a0234047923f066a0ccc45e80111a36202c7ca81a3117d48fe00888d5088a290423c84b09de70e9c19d8ef311053b6e1e48edaa47b0dfc1c183d104813a762e88e9ca4770d3423c5239959e22020fcc3ed03f209625e9c4e909ce2f4a91bc69f0bca23044b5861e8a9f1c2c415877689973104283854f099548ce377922d245648c4919522b9846291c9155235822a1b443175233a0622ef413a82d117b548c612890510ebd48be413875e835f045431781af026148b610f922b84322f52914c21b067e0da2913c117026148966108602a4471eb44514d199a3230ba910c70b106e15ca90fc7f1243b108c455521b8f0e222a90ccd4f23b9485e3268f5e883b1074111836ca27b13ac070913ca42b3f74463521189662154257520f88ae455a905c5050b8614ea904c691002a21a46d4520388c62f728eec5d90d6e18ba8ecc6911c4545ee469889ca2d71744318510f8cea16fc3ec41ad835a06bc46551059156431e6538992a1270d044dd50738cfe22a2178c2fd05e107ee0fd81f106c90bc61788488a0cf1c148875063868e175c4dd459d8dd616742e2503388760e0a816c4e70bfd409631e8e2ca0071a244564f5f91a2341a715d00301d129ee2e986890c01004653d801123b1371620e90249b5710741b282cd859a122268ac40d0809338e3488e8498b71a446cd4a8f99ba3fda543c5a70eb92a0e4b6897911e60d941ca826f14df1084244445d86760e8422e811b072d29ae20f906694bb2214671848a8c330e8422c8dc4837f1bcc4714069837e0492019c79b114100c627388e2804b1adc7c2401588420394348836712da29246cd40138ba618f46d586c71c5500465378011002600540188a29086a009454788d3117e19fc0198f89144218648498a1b14f6190403446198026004400a80230c6e10d446988bf0cfe004c008801500663e245108f5f00d31af419d8069002a004c00883a5022e295c516920b13b6176431789cb13a625fc1cb899d23b900c60098011002a00945478619006228b2035c9cb00cf329c4ce8035915a10349024031914a19340338035006201ac30e917b0bca1ac230cc013002200540198a6f004a2a3c7c48a210c32286c348802314af1af45f44619804a431c547409991ae1eac451402594de01a40188033004a29ac2178382805f098c3ba402594de00540098011005e279c0128099150517e641089fe813300d4019809920c62a1a04cc3a70132220c51c8bfd006a005400980110066094c6e38a230e0a482204cc03500661dfc3c28d14804b0f8c00a8013002202645148435004a26241108787074e0cec23d8883146628e467c8cfb19820da41b2818d085a017416782d704f62edc83986f3133e23dc02580e509d500960088013002a28a41108787074e0cec52e8a57004a220c5198a3119f626745e68369037217e45db88650dea1bcc5ec80b101be02bc516918b241627fc4ed86b9118e169433245f98022004c00a8a290fc6030646a88bc813308843c383a706760f8c52e8025110628cc5188a3d19f2329c67d8bcd23360da41b284290bee36cc480892f134606e406080e501b2057c04c88650e5e130427541b988da0e5c0dc88ca8bef1fbc83983038afa22a2060c3a704420cec3c38883146633ec1b2842906d20f8c49780c106061326058815e86070e9c4418a33194e466c012833b19f60d942148a5d11521fbc480891b146228e45fe8015002600443f28a230bee1f8c2068369147627945e6847b00d2295c01a8031060628b407580b5015e26ec264839723161bb44ed845720661f642f284050c6e19bc30c430399f2191482a920281830e9c110833b0f0e) (ReplayFast.packedGroup 6 0x2baa250c7110e26275c579873515fe1c2c57b8dd71466318c9508df7194e38d4452887510e602ac0548089010e018c030808b00ca2b9c95c92c304820e0c206900315de19d47a987cd0fa21144250885ea5871cd457f8dd71466318c9508ca71c6a229443a8089010e018c030808b079227bc10a8383081a11447a9900315dd3d4e4398bf493df1cd457f8dd714722ff437680ab0152029470e87e313dd37de579873515fe1c2c57b8dd714722ff45198c6319f21c4438989d710ea1bb405580a9014a37dc7a992a10702085470e872f0fc613844f7c7af0a7627bc42e52a19c6a21cc04480870116035c06280f90cee2b9c53d8aee9ea738d443a88730112021c0458aa715462b9c06b80c514f64a826fbcaf30e6a2bfc3858af71bae28e45fe8cc1146633ec67c8a3d0e221c4c4eb80ad0f661bb4044808700c6022c87e824525861fbc3f88f5315ae0ef455782210e5e48c47b88907097a37da483ca5b0136240454b8907049a238a7b8ccfb194e10a47b8836c920f2a5c04d8a5b120236cc4718959067e0a9c4834f53815202947a952c38e6a2bfc3858af71bae28e45fe8a33194e33e4388871313ae02b471a88730dda2a5c05480a5013602240438a5b011622a470e872b1cc2088c10d84e10afa2b5c14782490ec212f45ec8db30d361a345738aef0c3e031433b4d81914a1dac57986370e6a2bfc3768afb01da1f9470e476b95e61cd457f80ab01520294031877f0f021e1c57b8ad70e161c3c8a18d8110ba1dac14b8293048a0f2446c47698e6a2bfc05580a9014a1dfc3c0885d0a7e1da457b52c18e6a4af657f84d115d5450e03180650e161c0c40c48dda286171239cc9b70b891cd639a8af30e061c143d280ab014a1c1c04585170a761ce446e52b7994e38f634488a891bb02ac054808901164afa39ac7350c9a237438b80ab014a019495c87ab1c7a136429d52b38fa219d246ec8dd15d5302e206836c91bb1c2c46e410b8ca61934085473590e619ac95b8ae70c2e02ac05480890116302c57987030e0a1cd439c92be98174acc4688b0311ae21cc33592b715ce186c43687ab11420e7c9608c0b1d824af2960d2b71c6e2b9a95fc83910b94af65818ae30112021c04580f301f22b4c87e81dd08422f0c22f92bba18e122a95bc0ab014a01942f792b723864ae626985029b4721cc6d152b78e0a1c0c05580a9014a0224045879f1072217439c91c2a56b05d433d52b390da33ba958c9bb12ee2fba953c0a9014a09241298ad707ae1eb414b4f459e8a098a067c0cf019a21e2950c67715dd444605380a5010e2f9a268c63f09a13ab63c78eac9d530cfc8884ba189c21d124e2c4e1138a22a23bdc86d0ef513462688af70f2a2e8435e8af301560294032853f0a82141426685031d5222145198a3119f6353c316863310d2043446592a11f8e2b4a950c0a7014a0224043808b029a054c06b80ff21fa0da4110845f15ae0f545714ea9814e0294043839f07662b4c5f3c15302aa030c0924ba189a22bdc05580a7014a1e3c756853f0a822b9c28284e10ba235ac4e5894518c628ec301888501ae0e7c1d98ea889a302ac05286bd174228c46a7863f09a22f9c57385d10c5a14143d0853e89a318fc57984d10cfe0a749518b0297cf1d3c3d08e5a974318fc440860d8e9e02ac052808b0efe4a6a268c6bd15e618fc6eb8a311a9e28cc6318cf90116021c36b878117422b4c26892a1014e02942e78c250c5e2f9c086860d24a14a8637791770e5e4a843a792a584422b5c3d78e5a97432bcc6eb8a311a9e28cc631808701161b5c26892a5254e45dc0938dd7147627945198cf919ca1e043778a97013602240438a5b01161cac39787e305aa4aac5778ba1160622bc77d87ef2182209c957c05f17b626e45de92ad835a43c25d0c06300ca23046c98ba1087631da955cdd71462353c51986ef152e026c52d85d91996477475789bb0c5a0c0408a811103ea46fa268c089010e022c0328ae70ba218b45f384e10a0636542ff84d10d024aa633a8aeea54f2bcc30d92a59bae28c46a78a97013602240438a5b0116173c2f485e50bce309431789d715de045408881ef19963abc18091bea5471af454b809b14b6375c5198a3b19ca329c4f28efb115222bc8608cd50fe21fbc4138ee917b94a8656d929f81fe186a94ec72f10ce0da294dc53f2366150294cc4e117cd3c1605480a71e094a5e19a885a9e4710ec791462990d218a294acee316a54a4e15c87dea5170e041be81a125154a461a6837d251f10dc21c8072a51b0d3c384838106fa1d1c3a481a10b264a2e1758072a5130c0435e908d0ba206dc31685a91b2d4a1e35e88c70c5a16a428652858d061ae433052838f363182940c871080a102c0d282dd00e549fe1e883d300a107de16a835f00be36cc4dd8a150e3e07dc3f986fd17b149f6028853aa4f71c243a552798b2a069403945e18bbe178293bc34d238d49d64ce865d22e2232c2d281b3016206041808903121a2ef449a88e3213e057c1a4c34913752f2635c8dcb0c8a28cc51d8eaf1d4e26744f284e922e2232c84e86e303660c045e44fe78cca19740d981851fcd49ce45f88bb087e346a938c807089a22fa937c61f0e860e0a936c79704be1dd2935c8d724d612cc0f08072a4d7235c19984b0a4d3235419a8862a4cb499445692678db6)) (q (ReplayFast.packedGroup 6 0x1c5414e87e311821034579873515fe1e042658ef2944b0b4424444cb8e2a2bcc39a8aff0f0206bc573863b110228c46a78a3917fa28cc6318a3b0ba21bb454b809b14b603b439482d504361ecc71186030b02039c06f89011b66238c4d786810995181e38a8af30e6a2bfc3c081af15ce2bac31d8881146633ec6318cf90dda2a5c04d8089010e296c045872b184613a427380ed0e261c444eb80ad144a181c87e4a258e2a2bcc07687130e22275c05682150e6a2bfc3c081af15ce2bac31d8881147a23cc5198c63152e026c52d8a2515c6310456b922d08be061a620c6ed0e2a2bcc39a8aff0f0206bc5738aeb0c76220451c8bfd0ba228c46a78c41179a02a4052809b14b60a3c1e78ad31c5a045c3688bfb1b8528960fb8b030e2a236e14e88d51a4d181e8f28bd30bfa0644132c33b06cd08363a78089041a1ebc13241af95d606bc39a84d115fd06be38a81af09c21cd457f8af30dda18dc297864f15d62b4c30380ed076622145198cf90e621f8c05580a91bbd1f364408c050e5d181e39a8aff0e2a06bc575864f15a614bc31b84e115e607dc581829d10e61bb405580a90112021c045870b15ee375c3c08a3319f21cac39787e30dae1af49558aef256621720d7c1f716061c5414e8af310e602ac052808b0c3e185c303870b0e2206bc362c5170a7506be043808901161f3457781f716061c5414e88730c3e2bcc30b86070e261c444eb80f921fa03cc569873515fe0efc06b86370e162bdc6eb8a3319f648a451d8cf11462353c51c8bfd015a1e0454b809b14b62bac2ec81af0d6e18b48df88270d891f360fb8b030e2a0a74439861f15e6185c30387130e22275c0798ad30e6a2bfc0458089010e03e487e83bf0c6e1c2c57b8dd7147a23cc5198cfb018a21d433d87cd0fae48dc460833d081a2b7c21a840b15c6115c7c147698156029427f853a8e2b1c0c38281f716061e8405580a90112022c40592be83ef07dc3b4871500ca018445286b28ed31d3c38188da8e2b022c57b871515e61c1c28b80ab014a13fc3d0853a8e2b1cd457f81f709422bac33f92a28c1b05d420441f78e6a2bfc0fb84a18c7e2baa0fbc1f70e6a2bfc45284a115ce183457987150f022bdc8a187688e2b1cd457f8d6910e607dc2508ae70c2e183457984d309c21c543768089010e022c397872b0fca2bec385871313ae03e495290fc8c1b21cc5d644a18e2a035c0fb8e350e6a2bfc4398089010e022c03284a10e061c143838af70aca19d4577860d144a29ea250c1f70d2217bc38a80d70e6a2bfc03292b91c6612843008a2598c63572250c73515fe1c5471a81f70d2201942f792b915e638cc6ad8a4910e60224043808b0ba622a457787e50cee2bec2508f4e8e2b07dc39a8aff10ea21cc37680650c362b9c3228691144a2b4c38a839f077e0f1c56d8ad706fe0e04206821504762bcc95c8e33115a12845248afb13e21cde3f2872c8e2b28945698e3503ee21cc30d8ae70d221cd457f86450112021c045806515d617448a58c75146603946318ca715b617fc6c08dbd0e2a1c1439b856525511c560fb8ae71b7a138439a8aff015619140528e3309421c543ca85409b7b138405580a509b214e2512c0a703ee21cc30d8ae70d221cd457f8645014a05540a6839f021a28945754d818e121c4c7058af2944b1cd457f88851466318c2e88a772532388a0fbce3510e60224043808b00ca18dc0fb87050e0e1c242b289d70cea2bbc5758d8115a6289457380f320e928962ec87070e12275c056870515f61cd457f870315ee026c52d86891b7a221463a8a3318c6329c5128e23200622a42bf83df06ba1fb47154dbd81520294044826b07620eb41d38ad715c63b6c56d4d8183ee1cd457f80a9014a36040438089011621cc71a806503ee1c1438385650cea2bbc57585d90e6a2bfc3818af70e12275c57d8637110a1cdc5198ae7144a13fc30f80f9067643f26c0c39f077e0f1c56d8ad71adb08ec3b5c7a905311cde2e986890e6a2bfc3818af710ea1bb405580a9110a31d45198a3901ae03946318ca717fa2b6c2ff9003115215fc20682d70fc60e0c39b823b10ba2b5c40d878522561d7425e8de083ef18dc39a8aff114a0224043806301162bcc3b58d810e161c4c3888af713ae375c0568a33194e37dc1cf8f5321fa09146de92a115ce35b4575873515fe375c5198ca7233633ec63191db01ca07da4f7c7ef115107de39a8aff1bae28cc6318cfb194e466c8ed80e70ba228e46608a970136296c0fb84e717a627bc7f98ad683ef039c67c86ed152e026c52d872b03ee1cba8edc5d1152e026c52d92291c4a180c34d869923b54a860458089010e3d4c87e80631b021c4c1228dbd0e6a2bfc57986370e162bdc6eb8a33194e22943b58df7073e466c5188d4f19f61c444eb80ad1c6a21cc30f80d7018a48a46c98aef15d64a843f792c38d1622a2950cca70c6e176495086c70c594a8654b809b14b6141c5ec8f691b651b163768a970136296c3ae875f15d617643628507035e1ebc8188ad69b7b2bcc39a8aff0c6e36043858af71bae28e45fe8a3319f222943b586ed015602a405284e10e561cbc29787e304422b5c6de885c9ea72bcc39a8aff0c6e36043858af71bae28cc6318cf90e221c4c4eb88a50ed621cc37680ab01524a84250861f09c21cac29787e31bbe) (ReplayFast.packedGroup 6 0x2a4053843512764b2c38b829d1e9e2b8c24b88be9277022c044808721fa10d419d80a9014e12bc22b8e12923f3d3c571808b0112021c07690fd1cfa391c746833b15ce049c7268a3b13ca28c45e68a3319f633e46158aff152e026c52d83a71ec225ac1ea8ad704420da407380df20aa26ec84f891f127604740ef918b1a062ef24b5cc2b15fe022c044808701da43f41d38f4f15c60cec7268a31179a28cc67d80a9014e0294743821504422b5c1478249072a0e6422b810d095e25ac0a54e8d95ce39345188d4f18562bfc35e916919aa0e3c2e886bd1c9a28c46a78a33152e026c66a88c713761bbc37892889c8f193c7234e87867602a405380a51de60da420680d7095e3a340a54e7d9856128457f4e4d8116022404380ed21fa30ac57f90ef15a637dc25088809bef03b46158aff1e9e2b8c38b80630efe1e1c56b83d52556385a076cc2b15fe3d3c57180a7014a3aac5738e8701da28cc442839f07662b4c07f8db98c9e055246dc419233103b67558ae7010e022404588db160637dc3418aef0bca329c6158aff1e9e2b8c38b8187015602a405380a500c601946dc8afb1032379420680ed0efe1e1c3c08ad715ee0f2414b8d3910ba1db48ed887881db236c5818afb0fca1bc47558ae7010e02240458df70d062bbc2f2867f19f23d3c5718c2b15fe3a1c70e872b01da45da6dcceab15ce021c044808b11b62c0c6fb868315de17946538c2b15fe3d3c5718187015602a40528db90efe1e1c3c08ad715ee0f2414b8ec1105622ac206926115d621e41bf84d10ee2184c29d4db99e9e2b8c6158aff1d562b9c743888114722ff46dc881b1c9a23245e28ad708ae2b7c1e48f049b733d3c5718eab15ce021c044808b11b62c0c6fb868315de179433f899d1cfa36e471ace350ce936e665388db16061f8c455840d010e02240458df70d062bbc2b087cf1be248ec22b84651b7139f60c387d90fb63fcc96488cb1d22115c73e4df7933a329c7a78ae318562bfc7558ae71d0e236c5818187115222b46d687e30fde1fc42068afb250a28e45188a3b1bee2ff45e689e5213a4a8c1cf849707922b5c3c392a715be2f1c726834d08063fcc3ec52a79ec22a5c04d8a5b227e2f141a18db31ec627fa951cf4f15c602a405392a69d0f029c05286370c963a1a942cc2b15fe22046eb877f1d822bda755cc2b15fe191446d8b030d223d3c57181870152029c755842f069a4a8c2578d39073e2b5c4428787146628e4653899d17fa22a46d687e315f6100c5e38ff30fb2393640d882b1c9a2bda7f9c1570112021c0458543250a3fcc57752cb91aa12d2953c4af2547115c91dccd515d5476e04480872475236e7a78ae30e2e236a7f4d0ed1a79391e61592bc9c6f33e43954dfd8e2e0a746fe4de392d20d9269ac33b1a69373600f8102985730ac5738e3718562b9c3268f4f1dd62b8a615cf4f152e026c6158af71b9a2c0c95186911152292452689c113ca2bac35e863919aa22bc71286e5213a3ba41808e471fd137366158af71e9e2b8c469810715ae022c04480871d3243f46e680a9014e378c25c8435224a2b7a6f1c221073e0f64569833b1c9e25a45e68de315d5379e25c84351bcd30ae8ed8f4f15c60224043808b11ae4b2c1cf83cd07ae0f6487e8ad715a60cec11092a70f06393c61592a8a59702a40538db1096d476e7a78ae3015602a440d88d723b5378635e85d10d22378431652c98112021c04586b50d722bbc7f98676a58f0b4416b8490a58b16042bd86eaa5830b3c19052bf8d864ade23188caa5671bc470e52aba28609127f9c5611fe54aa6377875ea4130edc90452a58bca2bba951c7931d81423631c908ca5431f943788de50e5a4a66206821506f948de3418daca3cb0f0c8c351db8f5621828a1c0a9014a0a641008296a1870a6414b820104893fce04380611fe6007415c81769fe7022403189d702ea0aea7a9c7fb11753d3e6708aea9db7062c2454eb781ae0d9c07f8ada84cb10841324e3382ea364a715c1b70c5d382e206839f197137de05580a9014e28cc65388a9115a1f8c206885f1a1a12d26f0ceb71395377e2e88ea69bb310946dec69b1159368e1d6839a9b03197445485430fc61f626aec78d1139343622b8c8a989b17ac43c4c418b56430a618cd4f18992fd62f68bf48e6b08d41c1471588c23432303cd1714f514e695b8a3289971044455420d820a0e0a0fbc45f17dd06be2b08674830f4b04032808b030e2bdc385870d0aca07dc5818715053a368c39a8aff0e2a061c57b820d0c6e22145188d4f00ca06bc95c8ae70156029457585d10f2a37621a5c6c31219061e045874f06921c540d78065257202ac052853b030e14e21a4c4d90a2d061e0c3820d8e6a2bfc0fb8c311605061e38a8af30e6a2bfc3c081af15ce2bac31d8881147a23cc5198c6303ee2c0c14e86ed0136296c10686070fc6230420684cb15b610ec2228adf15c611640c3848905a20d2471187cd0b0203b402f87b3142a1fd21a4c60703ee2c0c38a829d0fc623042228ae3081a2bcc39a8aff0f0206bc5738aeb0c76220451e88f308762b7c22c848905a228cc63181870dda17441a4834b13750d260d78ae70e2a2bcc27384e903ee2c0c14e87e3118210ec56f873515fe1e04575863b110228cc2e886ed152e026c52d89010692238a265c1f71606))))) (q (q (q (ReplayFast.packedGroup 6 0x2b9c57586390d2200e457980ab014a22a46f08a490a0a27043d0913b0a7534963cf8c3c984b0ec456b4af78c722baa54bc757115d2a2e0a5810d21190b1632286910589299e1d390fc94b7105c55f476b81ca0e941b3406180c2042405380a5010e1daa483c3a51c9d1dae092814a80cb00e4579806514b5026e35a8cd080cb019404d8af701160224043890721fa2b4c3258da51466329c5188bcd1156109c6598a8a80cb0194612803915e62a5c032876b045e275c0798a668ed7022c0448087120e43f4032803915e602a40528d250ed600e4579839f02920f5475a8ae31106108419d8a3319f63ada692c06514ce30961ea8ae301160224043890721fa30945248ce51ae22baa612c08b0112021c4838e8c94cf029c0528db8920f2a5c032803915e608ec6f8890701fe0f3c1c0490780722bcc569864b14ce3ad448388811466329c61290730c2d309601c8e7694cf2b4c3258a971be200e457980650476299c30983811c160e0a533c03915e6019411d818714cd2a5e01c8af309f201940c38a970476299a54bc03915e613e42f38a970c3e185c00f806124a92a5e01c8af309f2026c03281870f521d2472d864f15a63ac48398a4919ca43ba3b4c4171155026e032803915e61e44044808701163ae475684ff0ed22bfc31b864f1d3e14145758ad321fa43bc5188d4f0d7a3f1a032c03915e60224043808b00ca2b5c04d877f152e2bdc7608aff1cf21da469286370c9e14142888aeb15a615948e68a331462329c6a788a9184a19fc3418e3515dd2b6e22f9258952f00e4579878514b73ae457f409b95ae026c52d8ec115fe2b6c57b82530762220c5198a391462329c6608bfd179a2a5c3b08763115622a44338d5b0d2a1a5c1cc839517b606dc6ea4a978762220c51c8cc11466329c1298a970136296c4548f6111561a5434b8d5b17b6375446388c908d646326eaca970136209c4128bbc9ab70b4c1678274920f241c4548aeb149218fc6ad4afb8416098a56dcec115fe2b5c1d888831466329c45488ab081a1a5c34a8aff15ae0ec44418a311ec2353c51c8cc11466329c01c8af3030e2a5c04d8a5b0f16349457d8dfb1046208456d8bbd15a62f6c32582d3059e09d46ea82491e9a2baa56dc8a500722bcc54b80ab0152026c52d881b104612b4430885d15b6236407f8dfd07961d0c1c24ec180723ae45794eab8c5238b2746cbc321f93a1e46b90129cfb080c1204e4d88762302723c8f7009609e270bc64f0c3537f633f8691120e2b9c07f861e9bef0ae43ed4dcf81fe0e0a6e1c421234a46d26bbcbf11aed37061e7864f01fe28d2615ccf919f6468248fc64b1bad241e044808701161a4434192a515cd237e245849105e60c8214ec33b073107e637a81f10e5903b606b920680731c5c05480a50112021c031808b18562bfc07690fd1c9a28cc5188cfb179a00e43bf87871bee2b5c56983b3067607e41b2840d1baa0e5c1cc845708ca092456f8293048a28bc1a9840283f300e46fb8ad318562bfc3c38ad70efe39345188bcd0152029410a8e17052609246ea8dc2807339345198cfb0116022404380ed21fa30ac57f809b14b6247c569864b077e07e456b8221007221944348bb70f9a0d941b48e4f05ae15fc260913c837f26942754039853a2bdc0458089010e03b487e81f915ae30ac57f891f15a60efc01c8b03037e219c46f8bb6837f296c04d8c2b15fe022c044808701da43f448f8ad3077e39345198ca700722c0c8cd8f6919f207e456b85f71202465c1108cfb152e0da44dd80d9037d00e614e8c2b15fe022c044808701da43f40fc803915be2b5c110891f15a60efc3258e4d1462353c5198cfb1e9e2b8c54b8a5b086a241c1b480d91bfa2edc379909f13524a1c57549079e9e2b8c6158aff0116022404380ed21fa07e401c8adf086a2b5c48f8ad3077e219c6fe8bb6853b022c044808701da43f40fc803915be2b5c7268a3319f23d3c57187171cc21f8c4838b03053a25ae21a88c0920f241c7268a3319f2022c044808701da43f40fc8ad71cc208846158aff0bc615fc377891f15a6192c51d89e514722ff46538a970136296c7b4919b232e26ec6d9805f06822f644dc84bd0eba20947239044920f39345198cf90116022404380ed21fa07e456b8e61044230ac57f85e30afe28e46608bfd123e2b4c1df86ef246200e467d8a3d10d213041b28369081a0b5c07080d9120e37f43f28b029277384c4ff41f998562bfc49d8e4d1466022c044808701da43f419e81f90dde26ec518896b123e2b4c67d83bf1b9e1c743258bcd13062a5c04d84651d222f141cb8fdb0d723d8c40e8dc1177a1304498895b0f9a06c416383ec83f330ac57f8e4d146224ec4b5891f15a628cc67d808b0112021c07690fd077e373c38e833d04da2f344c18a97013611947488bc5072e3f6c35c8f63177a2434498894f036207e24b5c6c11d2124ee6158aff123e2b4c3258e4d1462353c56f893b0d82231c2d48fc715d524ee6158aff0116022404380ed21fa247c5698e4d1466329c49d8b0323363da45188bcd0136296c54587ef17b625aa723c1d50d8643c2709c82711920bf4954496b877e2a5c04d896a95173da41df8a970136296c454869517b625ae19d8acb151524ee0458089010e03b487e8c2b15fe247c56983bf1c9a28c45e68f4f15c6) (q (ReplayFast.packedGroup 6 0x9d41b283690b5206dc167847f031a27fc67f51db90e221d43bc8f97062a098a8e7c7cd11022194377909f0de628c44d48d4f250d473634e867aa37f1f7c3ec8311057546ce09081d0a34b00e400c8017003627728d0c7d90fba1c4c8ccc30f0575463e01c9271117546360d1837ea2ef278c35e88af0d223d8486088270dc63bec45688a9177a15e416b8bdaa2eb00e44058f0b1abd2eb601c84ff175a1d143a48f350b2a0ba4039403390f600ca8a9c3d711ae488a88ac87510e6073488a51438b6a13542b1513d8042157415e513b90f61e6c3ba513986aa0d4c5104bc98f021a042e98bc88197071406551118f1e1dd26f8c16d081125363d78df0928f25344a35109984a26ea264c6630cba06d4264508583960352839c86110b6170c3f19138851b00e41468050a0ab0f6c51a4e9b88ca0d0c74d504f88ca0d0c1ce503d823e0232818d125166515be2b785c4a0470a6c3e1502184ba0a5280fc465119d404e31c8de09ff320745a04ff385ce100a7e7cca709953ef64cd88cb118e197418085a51b2d3e963788fa49f6b0d0c5994fa78b0e15927a7c6390d6e1b8a7a6c5d11e33477c4544f05969e088458f4ec180da1aca065c0cb02ed3ae659a8b0716663ade1d591069d6b00e400b90849d63147c29185969d5b365433e8675033216443594ea18c8e07748f68da89c2b03941db8e149d33068422a4e958ba218e447e886b0a12141c4bf8e949d2f00e400c801b002e28a2746c5171cf314f429f858b0a0538d6270853c9be7013c14c4df1809e0a5a6f3c315010d005600a8b0e810f00e40434dc590ca3fe26b8c26d224935b623d91ce83ef0eac0fb48eb867623aa685c7b31f4d1dee3f48e968eef00e40ca80728d5f1dec3bb46ab8d5601bc3574c2590ce4972610c02b24592f4e0158bd2976f00fc8df4b0386b2449257fc03d20612bde1de8bb691d70e94475493f813e24fa579ca85207900561db801495d70ed46e24ae7901a45d2571c6432399291e3c18a468b4313142d04adf8b7e3ed256bc78322112b4e419926c94cf00fc8c648ef8e1e3ef2335c7132525134625f902083fb0b2c0fe44a1861a408a0c3c2032491041e385918e815714f42d78540815300e400c801700362842053c0390032005c00d8a2a814b23bc045c039002e006c00c8ab2811300e4685408780323f3a032c6450d2232ac445406196ea42345c0403980722bcc3d08065160601840458089010e128487e803915e6061c1d0833b014a2bfc0538637110a28cc6318cfb14ce2b9c5758e8d09c23bbc33f80a91ae21d1a054c08b0112021c25090fd00722bcc10a87431c69029e95e80a580ca2c0c01c8ea115e50196030808b0112021c25090fd00722bcc0c3806508421f8c56f874715ce08543488d211ced01860458089010e128487e8061014a0e9456940a580c20e7c0558aff0ca64442030c08b0112021c25090fd00722bcc0558aff1d722b9c3d28ae3030e01841ec8ad30676191c07280a51606019434887e30e8e1d1410a84e1209e393a052c0ab15fe2b8c052866b11a61344031c435117d018605280ab15fe2b8c05480a700c22c0c4698de680c3022c0448087094243f419d803915e62bac75c8ae70f4a061c031806515ee1f8c4e387471902085411f8e4f003a018456940a580722bcc0558aff1d722b9c57183d715d6174405487a5014a0a6410a808b0112021c25090fd184a0cec083887b11a6085c5818ad313af1a4463340ab80722bcc4eb8ad70f5202ac5738a679ae22b7a055cae313ae2b5c5338b0300722bcc3d480aa94cf191401c8af30f52022c0448087094243f405480a7014a019434887e3184228cc5188c6319f62f34533833b1ada2b4c1ea8299052e0854124836901ae3c647a34d6d8116022404384a121fa00e457980e51c9e181410a84e10e99309601c8af30f5202a40528089052e450c1354a678116022404384a114cd3086322808b0112021c25090fd15170e9c44249d793ae2a2c58180650fc62b7c5738645184228cc6318af715d530860458089010e128480f90fc95bf00e457981871a3d2a2e4eb80ab15c5134656f84a1224902ae05580a91ae2235443144a189422bfc2688c2509a20e7c01c8af3015202946b644a180722bcc3d28aeb1e9e2b8c74c8b0315ee26f46a786bd00722bcc75c8ae715d617443d284a101560294316850515151346250803915e6061c7a78ae309a23ae474c87a515ce2c0c5758af70ba226f46a78df30c5a3084282887b124e1dca610c03915e613447a78ae315d63a6458187a515ee26f46a78eb915ce12846f9818700ca1f8c3a285d10156029404591b3151714fc3298e2d15a5134626889d780721e8457944d195fe3d3c57184a100722bcc57584d11d1a13fc2798ae7151619546f885d113ae0f2c4428235184239e2746c03915e6061c6b8874495172bfc5738aeb1e9e2b8c25080a7014a1344442865514620f2c0788d4f15152e863488eee95ef01943f1803915e6061c3a28ba109fe2b9a250c03915e6128457f8eb915ee2b9a73cc03915e6061c3a4915307012e8601c8af3030e019434887e317423bba73bc3a11cd9396e06b86049c6b22641b24e0b86a621e26e8c1d71ba137f689f90069bf71ae434186e29bab0d941b68db9868203aa6d2c01d020535c601c8af30fc6202c581806580ca) (ReplayFast.packedGroup 6 0x191c587535786762f429aacbc326a722a43488b58a6a319d42f285030b1614742e0534f97de4c2a9a6c4572697232c9a4c6bd26154d1e3f782d717b94d162ca87d8a68701cc2ac8f76a6830d343ed87fd1d9637c692a8df0a67f2e643448b84a67b1e049548c59110506be2f581aea67708ec1e48384903f094440f875ea6730cd43cb8296a48f112c9235033869a40ca755c9cb12ee3aaa99bc5e5238226ac33d53359c4617fc2e98b76a66713bc29d858309bd4cc603990ad25f140861169020a65f161c335532d8bb21adc31f862ca65721d41c053298e061dcc3be879104c54c9e11b8384a64b1c0c3c88774a6470c4c13152dd8e064b72990c7030f1e2eb298fc92f02bd4c7630e8f3502054c6e194828ea633108424553179bce1de2731ce6314654c56184885ea62720c44198eb4a623218442c82e5066d4c3e4a48900a61b15848df5023a046100a985c01b002e006401150a999860fa433f90a8a613068c08253078e1e1c3402153059b2204140368240a607082c1028292a60319ec33a81c90dad4bfe5f481171c9e23ac34886930d1e38541119192a5fb165446992fd096a12c40cf83d900e60b7c78a8406a5fb165417280730332495c202830506a61fec15e52fb87ae12c4259832f033e01ca2fcc8230bf1298e31d85d114c64a2297cc0fb06fd399e21d8e4d06fe03ec68d447d8c7e1af434892f9115a11f48a58a3b13ca399c66a447d88fa335297cc6910d7a29245268ce513ca452c66a84830dc94bde344866290ab215442582eca15b110c2208072928f251c33b4dab8bca364c4a3c67502da156403942f188420bc424483651b5609bc12c8947044d29be2108995149229bc2458bc31b360b44931818b21594bd621e8f72a5e70ecc1d68b0aa5cb360c97292f1917a22ec35390b4845f08bc3a452ef9a7a1f6a976c8d31ff54bae116837ca5d322fc45d92e5902242d2758c2350e950ad615a80188ad717947ee856b1d222d2a608c8770462112c1c1493b9ae22c92304c60908961134608460990ee0e0c971860b197623022b5c56b1466267449d8b790c1210342f28b77194e3ac462a8b80a4ef10240e381788c1349dc2f28b770bd2179c01188770806080c30492e5170118264058608a5cf1ad42dd88c70efa20745bd52e590ee173c3419204a5c721dc0808382a5bf10cc2188072a5bb1e3c052460990e61d2c280860911824b6e21f8fc1887a01ca608c87300e632ec7e0493b8bca2ddc608856b14722ff45198ca710ee21cc7588b8112761034201927788ae402e87688ca92772ba455a8a791bca22ac4568b7d0fc61fc43f7868d0fb636cc40d882b1192231c5bd81bb0d961e0449d4eb18bca32b46f1cb5b1af33f746a44ced86fa39941c14c11982221cc40d85e90bce008c104886f05722df440e8d7916f5304687688c68ad749dc43f85e90bce008c2f2887710de173c43992db0efe4b745bd88850c6e33b43ba877925be16f48058b79230e2c94569882b00322df42b586f11bc6084c14d82ad182210140b2807309f617342a0804f158d304640d840d18222e0421f8d1b1de222ec0398eb1108e13ec2a04c118de237943f28c109bc70854101822d08062ce4206833b1222378a805d2db0efe4b745bd887319da179c96f85e9004621dc27f900b0e92080c201840b25c3065c6944ceda5ba2dec3bf85e90bce008c439820104ba2c943c38ceca5bf115c96d92dd16f61dfc4378873191933b66768b78a5bb1dfc2f485e7004621cc3c28781164a2de41178ceca5b7220c93bc3a716720e7c1d683b316b62c3c2179276a5b3232466e8d96944b0b5c51242cd85a60b3296bc3a9068a092c70652d582f201cc0e3843d055a100a969c39f07023f7a968c82d105e005a967d2cf0e221c4c4f352cf8fb21f7c188882d21e54b369668b290f0a2e32966c7810f0e2caa935cb930f0e2cc201cc03924d549e601c9278a4ff00e493f528180724a02945c03925154a4601c9290a4fb00e493e5273807249ca946c0392519004601c8010a16b00e485a4cbb807232ea401c03910053dd601c8f749ff700e47fd4d5f8072357a77ec0391df941ee01c907a9f8700e47e14fb980723ee27dbc0391f6d3dde01c8f76803300e400c40178072005a00dc0390035290601c8a409de300e47784d29807234a2784c0391e113b2e01c8eca927b00e449e4d838072360a68dc0391a3532b601c8cac9ac300e46b04c71807231c260ec03918392f9601c8be497c700e45f1405180720142606c039181901ce01c807297bf00e45ef48078072201a47cc03911f14b2e16b8e58a483102420181c7248133662e88cd922954b262ea85d717f54af63c0822318460b5c1b252ab8f2a20c428986aea54f332c5c552a58072021c00b801b0032011c35752a38dde1e04395529380721a8434e8072a51f21dc2f385e9070208b402152898c76220239bc6f10e6d4a161738244a4e300e485a88bd24db0ba41c1495d8072006c4ae5261807208ec8d387490b264a2a92ec86d10de2eb292ac039251d307e01c91c70702307c1739249834a114291dc2eb05d20e12916d0c70995488e07d83cb1f2942fe37190bf11b947b601c88070fb543ce01c801b21e53dee0cc80ca99ff073c7bd447f8746094c3c186ef04421cbc4f689f718522f344ab8c8125521d841ca83992462))) (q (q (ReplayFast.packedGroup 6 0x11e29fbd12516924e74753536196922c0c59b53298c9218ec58744938b7e006a23cc493140e4fdc2498a0709c214bc299852b265218542788478986f22bc5a5449b855e00643898c3688f3179422b877f0f561e543d7887d093620bc23c81c70cfa1f44a0091cfa24a45b666a8b4a893711cc94985e5210645b49c7849b02aa2b1c9b0808d015a2a9c8928a6d15522d3c5a58b5527ba473a9b0c47927624d84047812310ea19bc06a54019c321b5404653ff882e104459a53fd81aa02329fdcfe11f262d927adcb5717322e7c7ad8b30a7f32d3c6618b5ea7ef073c333936108f14c56856837e8927026c2494c93862e4c52249cc930bca124c9f48478a7732b0c959d12516a62d3c5ab8b5527ba1f949594493940e324c295860f2526138429987ab061e0c5c049847309261e5460044938efe115c3ca916d271e4e349c5849309362f9c42a8ac7277135a600d8019002e288c4f58acf0fca35a47cf53e9812a071c4d5867c9bbf2db46ef8b90a77f27d45f88c6d147222045b98e2316fd324e22b8c93140e4ca66ca8d89003e4ca42f5867ca65306640e38176940f1e845035131a4aa0e0a503c09b140d2b7e6a48b64940f4fa49dd85e515be4ca4503845709c206bc5fa8dab1b26023c4f5809100e20ac41f9852f0a56008c68687db0dda186c3d587af12ba279c89893f710aa2fc41218a39277e2b8c50d53f78efe1cbc10a8854a7d32b7c99484571b2a322c3ec87dd10e60ff433d4adf8f422b7a9f1c1c7011a17b433b51318036005c3bf8acf0f9a220451e88f310be1ebc18d89e7044243f494f8101143601cc898916d014d4f5e2f293d70ced2b7e503932915be4eec2f2852f0c364f2404d8d92a79b0ecc58953978f9a46867488b4e95bf36549d5936115764f3433a8adf0b7e4ae403891a09577365455d801b0cf6140c4398071237d4d8618b8fd923414ca650393970e824d849f493e308ae324c5fa93f510de17ac9e68a23008e23248ab881b265202a29facbf527be19d29f4c097061e0c249e289ab05e219ec04783f302da13dc9f452b5802e16dc178c5ed256907ee0fd82f0a7e742b4734c3511cd11ede8ab8b51067a105c3db8768a7e32e745cc8ee316614d869f18479012e26ac50393c526c14a565a89295163d44b68968b24a7df42b41c153ed9fc2220a9f5cb5516860cf41f453e985da01ca49dc93b16954f9e07a80d4a7cb34bc53053e3812a26ac9d553e1867a103c1f44c4b989629b29eccb6322ae2d829cbd3970bca4f64503933702ea4d849efc9ab099e02429ecd39727764f6423c53dd9e0a2cca9edc5e527b619e27fccff9167d4f6e9e4861aa7b3026c9ec4da79b4e186a9ecd3970bca025c04989ab0cf24f5e9e493d58a5e186a9e9cb9d103a2e629e3c3cf06fd4e5e6ca939711764f1c9d588d508ed4f4612182eca72f281c9cb93c70f5636549d5845719263654270877f17ea19d42f593cd145a28a45138a2313d64c2c3ca9289180a342a9e7cba907422d929e6c5eb0bda02429cbd3c7272e071c23c4abb8036005c55d8502a797492c46053c7940e4f1a9e4c0c527514f1e9e28d9526c14f162f585ed011d4ef65ba928917014ee610a87cca6a301bc0388450940f281c9a893bb00324ee49de53c396be108459e53c184620bb29dfc52f253d4ef650393510bca26ac9b053bb839e071c6c953b98e264ec29a8c7a126a14e261598212a6a34d4450384e11b2a147404d9388a76f4bcc44153898cd60d4c22b86790cea05cc1fe887310de00640448317042623bc10a87ab18021dfc9c69389276b2e8c3e653b3964a47945ad53518f424d429d8c317061e1f6a9d7d047275b2cbc6b88b54a6a300842818d95275601bc00e817726a14e265b68b79271218ec9c653ab839e071c33c512f96062d5c58f8b4f225e2d4a9d4c19502ed4e9e8928b569a6f0cf469b5225a44a22029d2c6f70ebd4e8e5b886f716dd281e50393a1812a025c23c539f98e223029cecb4b0ba22d229cdc88117354e663488b6ca72f36549a8c457192619e2503c09706a64d448e083fd140e1c243a087a30f164db2503c7ab140d4e5660093938e5e342c5a0939184422cb2503c09b140d4e3e24b849510bd4e161e591c6940f4d448e083f302da0ff42f2877f0cea15442af85b90b5a14bc3ca87af140d44be3f28af6940f01cc27088c106a6115c30d912f066621f450382eca25f236442f831b05c230049c6912f1fc24e145618ba7110628cc6728cf90e5e00ac1108aa115aa2c845378b30a70b4e347f093851466339467c938f173a455c5cc538f91924e249c3802b1a162be45628b6314de2d02897c0ff25222b1c1cf888b147a23cc897915726ea232a897cb63225e2c5a9c6cb9b22ae2e5a9c5d38711914e2660088c9270e1f34871d0e317354e1e5c7881d17194d463d09350a70b3f84445535181364d429c1cb9b27033cac5cb5351804236546869350a6ff2e5c5958b8d04421f329bec33711b2217a9bdc3d106f94de65c98acd16022e645988b4508ff0cec23f53778d7a2de29bac6bd16f54dce3878c14a6e320744664c0198022e3c37b8b8ca6df2e3c5c68ee316514db61348212a6d72e749b4cf2b17314d9e3488ea6a6cb0cbc1765363974e2e429b0c09b0ce94d7e43e8878a6bb1a442ff535b8de21f329acd3590c721904586535996d2) (ReplayFast.packedGroup 6 0x13843bf861b1cca040407c81029ccb44945aa8b4f163e4f745998b51077a51025e8c41707d52aee9cb8fba864f01a4193881b105e20b400c8abb195e4f5a193c0690a5e0c9c9eb861b275e157c36b4aaf88ca2f42193c5031b2a01c433a82bb8fb21f7438982bb012e1b5a065c06909c21dfc06585911b12185494987af0a561e541938093155e206c732866f0fa21f54a21940b1f6a21c404680d51546047c1f04fb5869e08c49b64e659cca02340b88caf0cf9399638982af0fbd2abe19388d9057e217c16c82e105c61f6c43a93fd070604348928f5b155e2d52193c8d9064e20bc968882d003228a451589e713ba289ca1b84110786116c9324327a106217c16c82e1064e0b8c3ed87dd10ea157c1c1942481971ebc065431d8be2156404982bf1b26073406a831d26f90afe0b3817102070c7403940cb80d21e54299852f057e3ed440d85f11b2a1f4430d8e65195e19dc0ca80c5019606f40a9887d2816040a7dac2bf00d21e54295852f27f613ec7da861aa7f7024c281807126f90afe0348795057e206c41792d1105a006487980a912ba029c4f583c3225b094c99e42bf80d21e547ad852f08f2511c27d861b27ae4ebc35a855f27f6501438987d7057e44b41338073064e0c62a23cd951f4219d2a22c8af16b53ed6270877f1f6a1ad49fd9443a24a2d545a78b1f27ba2d447f09441910650fe60285e2a86f20bc8d28e49014d50163ed93fb056a50141559425a25a3a5aa02c073057603dc04753fb820203e40399083145639244ee53af8cea4ebc33d512d802e43cc8d2895d21fa27ac9ff8972955f03447ef9047146628c467c8cfb179a2abc5a78b1f27ba178c5a84aaf872e11645af8b21155e2cd27dac67727ae1ddc062831da106023215fc06f0a06186c07e810101ee4fec0688a111456279c4ee8a2708b22f42068c33b1f6901a6270877f00d221cc43b85e50bda3624281852b1b2a01bc038852f0a661e543d780d1183a0afc7d08678857f2e8c0bb8093011a0afc134912d04260854a02831d165d501660094050f9a48e2896d12d26bf2e6c5cb8b7f25671af4795512d9746220451c8bfd02aa371c720cb5126ea39245b0415596fa50e466a40d180e201bc06886b5174650dc0aa888081a319e40bb80cb012a024c0de883917464df4959912d0796054a034c06928665094297943f0a06365433d806f1f521e5472080d126bd50fe99b8f07275f07249e453698c521d8260fcc1f073e0e147f04c1f9196220ca1c9239146633e4685936880d301a435a84e10efe14bc29987950f5e50bca1f84fb286e05549d78883253e03fc1cf8c1f154e05441a78042a87f138435a942f1b12140c6ca806f0cf650dc0aa8fa90196220c062839f02a150bea1b815527733f14441512f9102489451985d119f22de45c08d0b16f93e9658c864716e505565198cf9277205544654ba788ca2d5a0aac4651f4901a65d387950f5e3004299852f0efe3ab4a178615225e44b41e58155154e01a40a8512da86e30045638fc5110228cc51c8a3117fa2f3494a834308ca3a4476c89bb0c4e44b29dccb57173240dc5ce4fa59f4a2d3a858d0b116a93e967d28b52a25f4ee4892912f16a9509633a942f1b2948e6a128b4e974f13843bf8ead0a5e1e543d78c011eb621f4a1d912f287e4ee494f80ff0cfe39745d38a4910ea339491c543f9f8a4edc51c8a3117fa2f3494a846519aa44b26b6cb671ada2e02a1ecb5708b62d9aa1dcb5516ca4e3622d938ca8732d4c22d8b62a86f2d54232938ca86b08845a254338d3e3622a18c01702ed48e670c834f2472289a7adcb57173e2cc45b383b108b23d6a5d3cc011cba29244f88ce528622e445d38880a863342c3978b9b165a08549699186a85f19d49eb809513554e6e4f88ce51a164e6aa15c06516e14d6e110935aa84b11645af4e5da7f222b46d68e5ca83f0f341bf43ef89360fba23cc7ab08f1126e1a6941e88f3126c279847889270c3c18482ec87fb134c26785eb0fbe4ec45da83fd0cfa073c2494479893613c423c4a07874e2cf223cc49b09a6133c23c8a07284a2f94a15942d85621f7aa15d42508f2281c5f28795093617ac27093e9183a10f43bf847708ae0c3c18482ed042a5014a14cb9b172e509e6df8b64a80b30049c587cd0c8a5012a12c49b0bd6026c75654238b82006a24dc7af0935508635e8b7ca83311dc9f4c1cf27d142468488b7899272e549ab8b2c8937506427f8a0728321a7c94986150bca11e42c8845709c21dfc3ca8c9308de11c4218833309360d348989385042a0b6c118887d158e102443c81750dda50764f587cd144d126e1f19379283a0ac424d93d0a83b4e34823938b1466506e67c93949927281c2c887950a565064949869f0c2a179423c88d91926506c43e8477039605cc0e793e927fa21e4a0e941f86a6090a9fec8750e264ff2a0ec2b110f21f6c42283eea8374a4c1a6925522620b6c204817308ed44c61a69130a833281ca0bc7a11b110fee0e58eb487df0fec1f782eca82b44948d2541390fa502aa08cb551d0a2d0aa07c37d070a0d44082540d87622f42a05c8790daa0d440464d6191a63582a04cb750ba22e02a02d40516e1501e5b98b5517362dfc5cb8b430ba2388c37b833d22bd50168ab8b6ea807068c0d28382a8032d2c08b8b08a67742b499d44798f42)) (q (ReplayFast.packedGroup 6 0x100c156807309f6207ea288ba328524764a1a939b110229245cd8e0516e5019635a84e1081a01948bf92d31736207c5cf4065a0d619ec206816d0d6a0074218824700e613ec0848065270214ca662c79500d227d41a987a1038a0f8c106847909c21dfc66287af055a100c206843d08623f62969d3ed146633e4600917f27264746a1a872e9fb34e2c9bc881f0a653cc65cd8b9f103e2e42032c40d0d6a0d4c9698065118d331633a86770b0a05b40394bd588be2d8a4fac795038a01a49fa86b520d60bc45088f2b144519c60b9840a8a672e6c5c78b4128aa2cb2297c3530e1e4e241308018864f0ab410941c58f5617b42f285cf00d2083423c84e10efe1e84281852b1b2a147403780710ada14bc29981090f2a27d445d88c1081a10d419387af108630041238ba3248607bc9af8fe1110228cc5188a3b19f2353c67889e50ce205cc0e286790d6a4744800814d27ca232c9c5912f25ce513c3e6872b1fb248948a4862d0c5e0b54057850717a919c62f2935f0bda04240f485e5174619c459c8ff9115d19c62f2888114722ff45198c631462300443b886f0b9e21cc9bf935b0b8219c420582091e6204340a6938b225e3bcca278cc504422c129adc87710e64e24124938b1de6371c9c85243944e28844f589e726b6288a4fac7950bca1e84281856d1b2a17b403484e10efe1ebc4fa866b248527d63d087950bca08343d785cf09c21dfc6008ba328525144a1a939513da27d44888c6d28564d9c1ad881ea86b50d4598545793d651561108ef2a5cf117c5b04f318d6a353c31792e716f9384615c840a841b01a423c834d041a38442c88615252649547989130a7172d7c22f938a9c2314bc7085453869a10bc9c2541796be1f945b152898a0244c2708c20d00d211e43ca85e50c3603e4080834d09f64954039840305620ab451193f514221ad4795420da82e1eac10647418d222dc2106c7950f4201a429584790e821dfc3d7820c903f3844685420d9c9a138417885030ada490c335807100de207c106866b1c9a514c94488730cea1b5c2df809726f94a26726866b28a623642709429069a515404b937d0b7e4a24756545580324e247df830710bd514e04a809310724df2a28d42917461cbc3e693bf16e61a445cf542997462e4c5bc93991bbd490e5138a2d13ce284404789eb006e27545148091011a1bbc6e586450d22490c51987cd0baa175c6318ca7184218140c688ac903f3004178834d042a09041018403081a10bc40f872f17e228e452592890cea1ad44639429103a37945cc542997362d8c8f28b2ca513173c6009429225e513c944863b146628e451887cd1fb233e45fe8d4f18624fc40158d0b0e56452457c8b950fe23be47098bdca89f2dec5ad8dbf16f944be5b78b591b7e2dc240fcc0115022bc45c88b8d16da2ca44f58b7916be2e3c897938703de4a241e18a39118e33645fe86d10166207c5db8c5ca25f2e445b68b790c7644ba9c4d389003108361a6842f232208323a0c34d0b0a365492a8741080639ec89881750eee0ac415693de80d31eac0344f9d812e3e7254dcb8d16562d8454d8b3ea89b51245b7544ba2262e02a24c6911731511e1c1837d07a6041271fc2531c7d511645693ff1666366c5a35443a7fe4d44599544195fe1d82034c7a100d150e608b8ed8955f2d4c5578b2ca3b328cc63188c7285620745cc8b7b23b22dbaa15cb9d16fa47645b84065a85620745cc806516dd50aea158b9ca86f232ca1c881d281550961c0849d070550769ba8abaa8272d5c3488b48a8172d4422d8b60838b07340e28678986f511470f8c36a80b117c932510f8abe443a9fec32505d92abe1a183b1155d4fee35e8b4aa7e72d645b391d916b54f5e5bd8e2d16294f065be8e2d162d3e967d2932916d2190c586539787d60fa417c82a4a6cf2ce48ec8b36a6a310845a35245989229a2921c95d00323a5c9b38a2ca39f068492251138d222da2112d30f04493f66912818f1d4d23be04588ef15653ed608c8bb69807300c44140c38186010a22cc45916b13ece1f08aa298671f6418887de95773a445a84aa7874e0d9a081c22b0425032e11b837c80d301a40659433064e1ebc081432790e617947a98d951f31040e03480cb28663d4c60e88c11086040c27d90b5057744948e782b588be2d1a081d4330a06365403886750be20aea065c06908f213843bf80cb10e6173c43b85e50bda140c6ca80710f2a1ebc3ec87df1f3246fc422882d04060ad440d8ba31cca040c19384b703c63642193c81b073e42dc5aa8b4f163e44b45a84103a6a20e0c06b8bc516aa48945a440cb80d211e4270877f0196040c2c88d890c2a4a4c3d783330f2a39948568327154e210c25a8c33037a4ff4a094aa79cca42b4841808d06a22a9c9f99385073e085416d8ac70fb61bb455d9375214e1f345a787cd22262ca2193c591215a1e546c4929306661ebc0348479064e210c25a84b10796490a193c591215a3624949861509c21dfc84183270abe19bc7d987db05da1bb443a8215270a2b1c09180d528393ece85682ab05b6005c05491a527de0e1451389e706720e7c55743279fb21f747d9818727dd040e065806909c21dfc19385f10ab236543d7852f0f2a040c42287d51cca186c08080f9215a01cc9e0808c820701a419385f10f2a14bc2ac87af1b2a) (ReplayFast.packedGroup 6 0x4d5c6f287e5182610343e1887725a54d5e7078b289813299c39787e712b626c425e82f70a963022609c8ff194e36b49ab8c12a8af0f0c1e28b04a8ab2d4440e8b52a8a303e490351bfa37e08f45f29094a37f0b9c4008705046a42d42ac91bea87f2d2470f8b58a8771af45ad54378cfa0664401542f8c9e2ecaa14c0fb07092ece2f28bb2a8470e9c59b53898bca04049c4541b882e0cf41f351cb8df6472a808c2512021397e1d88b1e8f6f411c5198a3919ca329c5fe92950f6e2d0459f8aaf9dc62c723dbcaaf0f6e2e52557d037155d1ede23287b68a574b7ca0d86b51cbe1f3c2b08fd90812183422b83530a55397e33d88771cbd506e4a3867910ee501e3e78408a7fb41bc9b553f791fe1f029e5d2931b254efe4659375276b455ca10460d86aa18329cace4d047a2f929c8d25508094e26949861e9b2b0d340ba8d9517e94de62f586770cea05b42aa8072a6af19fc2a18674a66305d45fa91ab080a19f494981a50b0e1aca969c29b0805147652a851d047d4ae61e5933092bb005c4ae4573905e15ca404d3b11011490e7f9823ea423157c41687d89b3311bc6cc51d9884e44d28e8c42711593ea68d592929f3327fc4b183229e630b9c9494ec180e23b026efc7070e12023c7a14d958cfa161c92a8c1f9cf6102418782bc942330c4579485597322cc45cf8b67168a0f0c9ab452b9442284451389e707624d5a28ec2e7080d11e61e68aa2841b17ac00d81730cf901a63ca801080cb4ddc60740118f5601a43d08d9500ca164428185eb183e3cc433e801f0d4a08340bb809317ca4ae433f801117ae0b747cc40118f5e2e8c281802109c21dfc60082c1277e11e400890b510aa08543978dde88f32e8c9fb9406841b01a43d08d9500ca164428185eb183e3cc433e817317ca10f4295851d08f21ebc10688bc88ff2b2457e8b97165e11fc5c8420d908608348ec4f3180ca164403487a10a0617ac60f8eac9bbf377c5bc4d6996ca10845a14cc584a62c8a24dcb411b362d8a034c7ab00d1093e3f28b5e841b0aa4a11406989e2126c032869f09fe4a4c2f28c1f08f213843bf8069041a1ebc1278c011ad205d46628353055a100c2068f3125a64fb49bb8a3319f24e548e84d698cfa48448d5835527bd093e94982b1049e21d438991ab02ea331224dc4f109fe019434f92930d42164423c84e10efe01a410687af25be4d6c24d8405080605d41569243159e289a24dc3e309360d4c1aa8fa901224de40468d69144d4d6e96f82b11e4e090c9b3424fa5261f7c33792112356101c1aa824f26b54d9e19992df05d9492e1298b2c9fb34b7c2034e65896a22542574c1f8f56019460f8be52722492c33484790d6a13843bf84f30f2a1ebc7328c1d2711399645283e3087a39ec60e8fd927162b2457e8b97165e11fc5a14c1f80ca16449b386b3034a067c0d1806d2722492c01086690d6a11e4270877f276a1e543d782412796399460f53cb87c639ec9bc9383208e231c519941b270d4ed6279924aa75f3fe4463539b97721cda9c9ccab11014e469258d7b17693e667cc88bca6cf13c4925c06508f201a42c8924b0f42140a925c669252648449b391aaa4230d4c156840aa29b194494f510f869a10bc1e68403060a12c27d4d2df221e01ca6ccc32d09690fde78a84b280cb1eac032419387ee231a032c065099e17ac0c98674903f2d54853914c8327019426785eb003e207c0c9867b0be24f2a269cd991619064e23c8065103e133c26981c509e617ac33d801f1f52064c03685f124964ebc35a802109c21dfc73287950f5e090460fcc1f2875399635a877f24221e543d78e65079650ba9c4d437118d207e03284ef103d4e0622f8b34a6ff2cdc1108b229f83230427a8fc0903f019426785eb0cf605b440f8fc111814b3e08b829ca3b3215424d8402a21f0aa49fe481f80ca133c26981c50f2a207a76ec45f16c9303e6a48b5e903f207c60784ef25bd303e35a8672903f11e440f834d08060a6c2798c0109c21dfc76e8b9f17362e5c5c88d0b0fca20744f68c0f0f853b7635a84e10efe13c45d191d91101207e3d784f318021ad4270877f09e2207a72bc3ad07622c82339c8cb118e4b9c1fbc81d063b35245b141c58bd617c48878c33003501963d587af1cae11e4034806507ee19cc3d08795038a08343bf852b063919ce33586731c210c76206831d0b0a0bc45138a2128ae279a2c2c8750ce63b7218ec4e11f7e16146ca92db1f7e19cc35a935b08160ac415b87d500e610cc0d08cc5063a4ad272bc06500d211e479387af1cad3c9e1a98f269caf1e841fb806500d2083423c84e10efe395c37688750806101467f82b10fae05d40b692cf144e28844f58073044213ec9da4e5787ee019403484790d6a395c339840526cf0d547cd535b87ea4bba7dfc67b07f21f7a708c3531c2121167cd86d7039a03521fbc7af0f4208340328069038a251c158867702e619d42af879508f213843bf83f70806327c24d884487ef2fd41fb843105ce33143898fb71f7e0062662ca27144227ac50889e727da0884a1f4845908a0bb2032c7af00ca01a466287950f4208343bf88c10d6a138421a93831fb34fb45198cf91802231c8bf8ff90e5e08844facb2b103a2cb2032c7af0f42083403481c5198a41ac33d816d0d6a1e544fa8353180211e4270877f00ca)))) (q (q (q (ReplayFast.packedGroup 6 0x28cc67c8c530f66340446580dd04f7518c20f8b4481bb329c181905880b314cc97280dd26ea421c3bf83b1110601644ba426f983a2d62098ca3b13ca28cc67c81dd0c964b143758577254501763618a3917fa094437789a90d822ef44e889a1146633e46298a3d11e61fd45ed92a31846076c27584bd0eba1d84462826f091d016651e88f3147627943fd80590146027c0508645183a1bac570867f1132124202cc77f14722ff412886ef135228cc67c8c53147633c46608c631816016402e8a47043e0b442f1827b09ce1b043618645246627fc2eb88f70096036c30086db137602e409840dda5ca1dfc06e8af515822a145958b6f173229ac5198a391476318c6538cc113ca512470186c10d86191445687ef0fe21edc8e983b105e7414446482f305fa09d28e9c2190e521814753818d1be91ede5608af513fe1edc57940dda5ca1dfc06e8a6515422b545918b310d821b0c6e586450d2228cc51c8a3b194e0c0c5fe89e51c06384c3f88bbd13fe519c8fa8bdb136a474a06ec77f14d64b941d880dca3eb1b0436186450d2227fc87088ad0f6f26d490640dd8efe28e45198cf919820374a348b0116ea1edc523821f05a247d2a34ca3b13ca51ac5198cf915ae0c0c3bf8a3917fa094437789a918a628ec4f28cc1194e51a436086c3177a27fc5ed88f712c626d434b83230b8a22b40c486eb0c96012c6628278a8d328cc67c8ad718171dfc3db4a998e222a623dbca3917fa094437789a9146633e46298c630d7a1b043618c0b0f6e243206ec77f14722ff437789a9146633e46298a3d11e633046319469160203745ba546994762794a34946b8146027c57286450d221baaa34ca3319f22b5c181877f14722ff412886ef1352314c65394678d821b0c5de8bdb0d2e109445654659036383a128c251104e4aa2a31c457287a0d3492a84031e4e101415882410eee0e0a804ca3d11e628cc67c9008a8c31604395545f84a609e2a2ec2b100e5424e158908317ae008a76dca3d11e628cc65384251db622b2181cca719f21fbc18192a2935300fc01e8760849b1bbc5198cf913162b5c6298a3917fa329c1108d9f0e5e2f6c6d9890109ce26a4126904b2126238aa2dcad9077a453a972c7a126ed4a864138a449cab15642cb4dbd8afe22a26cfc4291b791ede61c824c8a671e843bf8c010a661edc5c78b2d1b3e4a84a2d8e550d3e32b49728b63109639247268b529cab39545ce545b965a1dfc5354e55972a231c4138d0115122b1457c8a331476339467c8ca713ca2b5c008942f162e192c77d92af13df1a544f740118efe138472a8010a6af2f6c2e2869703b61b9a950cb2d172a2e3c60092a1183a0c7273ec2db1cf94a865358b71173a232c46388271a022a245628af906b228cc51d8ce519f2329c4f28ad7131641648ca5203a2d20e3c66c51958c8a380c3488efb22064b2c45650599bb2480a6cfc7b7284103761e186c30d821af46cf88c9104e243461c824d01ba40265128a469b3f0f0c36186c1118a11848958c0b121a291c10f82d105ae23ec13d8a590095324e4628e0e849b0034126850b0ec1262e27487ef0e551ede29987a10efe1edc5958b8d26ea324c4c58b99181330244654c938efe28cc535498b950a2b0457a835919f2329c39b8d0b1b5a379410f857d0322239c4c58db3118e232c41085f9200e118c2154c0b8d860372604cc1d25cd29ae1d888829427168c7ae47b78a661dfc40e87b71426231c5358c1d1b7e2c82535c6b515aa299440e8b3114d6220c1cf8c0913f6371c1c491569813299c43b8c1294d728cc51c8cf9194e2ff439b8d0b1b5a379462e8e1322ae0b4c2be81912329284e1d88a1294cf33e465392a09427207489647b78f422ca440e8c010efe0ec44418a3917fa4d5a299c7a118021dfc29988a50f6e2be45628a89171e2e545a08b2d15ee08841de87e3110601a45198cf919f61cbc604857f16e2139c20f8b6311aa284c161905917ca2d4c21a88c294270ef43fa8a0f142624140738ea91b3e0da220fc221077a220c5198cf90e5e139c57b857f14722ff46609231147a23cc67d8a67104a29ac231841e94d70ef44ff8a0f0fea016495e83412465107e51287f5141e284c4ff8905035a107c2454a6784420ef44418a3319f21cbc2738a3917fa330491883bd110628e45fe912b0eba1d7c51988c71192169c0dd8a6715fe420484947b78f4214cc600877f0f6e2cac59f8b8d15ee08841de87e30fd21f9c4418069146633ec6048b6f183a2cfc59583bd171a08845354c098d3e481c46080d7181529ae5b08883146633ec67c8a8515822bd4604882114d6232c231900901ce107c1b64a6b9042208c4418a3319f6318c3618a6a98132d844418a3319f6318c46388c9037611843608a6b950a2b0457a8af301ba0cfc53547b78a6630743db4aaf867626ea3dbc7a10efe4fb451c8bfd1b8e455c40e88c718ba330451988ff19f23f84600865727162abc3db845f16411ede3bd82fd0b4e453c2328af704423022299c7a10a662e645c98b3127a62d141de912c8a671e843bf87b7165a2d041de888314722ff45198cf9171e300457b87f1172a2a245628af90a66324c2148e0f25a711b4822c82520891ede82387b7146633e49698b2b167e2e34a2cc2210e6d4b4e8238a3917fa28cc47f8ca7180220744638db10d6a) (ReplayFast.packedGroup 6 0x2d82008c7a104f6449494987e30efe1bbc44c852b148e4fb4602801091332ccc57b8b1e8a5705b4295427ba52617949c4810127a903b602e87a10a660164098877f00d209ec5958b991132449459f8b5104420ef444188c71466206c6538cfb1196037422b8b6114421084076836c9133232c22b83ef157509ee3bf87a10a660164098805d00d2291c13d8b311132449458f80dd918e232c40d845701b9226656a8aa114ca50bc582891f0c9628cc51c8a3b19ca3bec1818bfd13ca384c68092af05864e24039427b8efe1e84299805902620174034827b208e44940988a4708f628e4660945b118e232c40d845701ba4f7459993a7077a28e45fe82510dde26a45198cf918a63304653830315ae22647b48127120a324c48040dd82624b7c17e80dd26b63c9c43a83551b561f642b08f9a84f71dfc0348a47285e4ee4377877f146628e467c8bfd18a626a412888cb08ae09ec5d388cb08ae09ec51d89e5113240043258ad0913328cc67c8ad70606340451d89e519ca2264584864b1df64aba523ca6b14ca2a8456a8b311642291c582942f27da3f844638b1d14663394412882714de329c1818463243e3da45ee4a6b8dde29ac9f68fe1118e28cc51c8a3b104a209c67c8ca719822ff44f28c5328b626a46a48b3516ce08847b485f723364abc48289010c96324e4b388fb009640ea535d42f14d647944408c098c962c2a535c6ef146628e467c8ca717fa314c4d48d011196115ca3183ef06062b5c5358ae11bfa2d1a535ce4915ba2c24523c91f1c76192c5198a3b118e1a5c34a8ca713ca2094413921f255d288633f9293115a0ac42068c9e87df0d3492a82fc80bb14cc02c813100ba4dd2098c7fd0ab2173427d869d0b2d017629980590d6a17943bf805d0ffe4a4c9e5877702622fc451c8da682631bbc008920680bb421c3bf8a6b00d21bbc3d0853300b21dfc51c8bfd00ba0fbc64986ef14722ff44d48a3319f2314c6608ca7119204c489293a728b62ccc56b8f690d864112098c8c9103628e45fe82510dde26a45198cf918a628ec4f286b5285e04c433f9293058641bc52380a3013e28845684a4799ba329c18188ad0d862ef44ff8bdb136a44fc0c485c514422c221f7d46504df4b7c35a826f01ba36ac19982b121064f4206ed2df252603749ad833307dd01763bf8a3917fa094437789a9146633e46298a3b13ca329c034805900ba2d9c5708ad706061b043618bbd13fe2f6c4da8f690d2e171459a88ad285e06245858a218c961baa02ec0690a6601643bf8a2108be0f0c3778a3917fa26a45198cf918a628f44798ce51192402440d82bf00ba44949d38a6f1665017635a85ef0f6650bc098867f00b90afe04f80a1091d04c66c981af28a2481c15f93a880bb0f0c51c8bfd04a21bbc4d48a3319f2314c5238b1b02620172523cca70606519a510c3c3147a23cc51c8cc10a661e843bf8a21013e0284a2d848f24aa0d3422b82fc94430f0c3bf8a3917fa1bbc4d48a3319f2314c6538ce508be23de29980590d6a232440d826f11ee06bc7198dab210628845378a2891ef19fc94982b10fb621d406e840d115a2152137c6b524aa0d3406e8e331b561af484940dda5260ac447b87dc80b31e8402c80dd16562e346048b9916de2a145608af50efe29aca248a33147633943228ca713ca3bec70188c7119642743f787f106024aba06ec0590f4214cc06e826f148d308e96d8c0b8ff62302523cc1d181d107e8928b4e84df1fec03489750efe09bc5918dcb0c8a28cc51d8cf913ca107a4d0c01721e5107e56a8aa114ca1bbc4638d01104e217c33f868f0d260934957912505862c7c039843f118109be3fd80690efe107c6a4826e91ef19bc204441f92ea35245358a3b13ca107c37788c7104e372c5198a39147633e467d8bfd13ca26a447b49758ff615642e686a30b2d23de6808c530dde1fec322885f0cfe1a3c349824d255e291c10f82d70bc617f49cf8fe106da2cd242fc6e50dc606b44ff89b50b8a13a42bd872a849b42d446040dd80b21e843bf80dd15022bc455e8b6d17264e646e58645146628ec6728efb194e279470188ad118e340437182d7104e15ec95740dd80b21dfc06e8a6515422b545918b311b9619145198a391476339477d8ca706062ff44f28e031c2634043f892ae81bb01643bf80dd15ca107c6848dca81bb037402c8533049a2dd45ac83b110bd22665198cf9194e0c0c56b913f1a02401c465485f94ea2ac4377877f1106231c519881b104a33e4653830300222b5c46584571bfa2d2442f806f00e21ff42ac85cd2686165c33588750e2219fc51688ad02ea345242fcab114ea231c41288831466329c1818cf915ae232c6fe8b4908ae09ec59b8f6925a509361d8824c8feb1ba43dbc9b50b8909363bf805901ba1bbc4418a311a9e231c41288cb24062e043778a3917fa26a45198cf918a628ec4f28ca719ca0c0c126919481bb1bbc02c87a10a661dfc8f28a33147228ec67c8ca717fa279462989a904a2107c06e8b75243e0c0c68088cb08c62ef44ff89b526ad107e800864515c9037623d88d923ca231c06e881b00e21ff42ac85cd05a34df442f83050fb909ee856834d05a22f1a06ec47b0dde28e45fe89a9146633e462987b31196037456b827a85fb1014168c40302da517206ec47b14722ff412886ef1352)) (q (ReplayFast.packedGroup 6 0x42b46f884b29f53005c7d45431a6ee3a42a17c7ab0021509e5928b5b161e0f046738e3ea81f25144a153ff840201128add15b16494fb60aa881d186d2ee67028bb91f3d4f562328b48a7a320745be53b9903a2dc2823c815208d4ea61d18b429ef719d47bd867ca71b045c1d78398a1e7039c8794f4d8d223d329c4c81704661d2a9c1cb59166a393c585537d96922ccc5a38e1516112fbe5be8bef162d4d7e1d68b62a6b715f4a305345835e3b049a2535785b62f5a9a2c561035e50dc4214a5f8abe297a228cbdf05ba1142998c1c10396054a98ac3c926294c6e2ac9344a61b0cbc257491f8bda247a972c70524214b4e2c3867ca55f2d246628fdaa5472dbc66284d2a34b43f420b91a4a4773b2c908523396d238145c04fa98032006c4f546698cd23ea21c8c76107222442915c741173948365af8b79241a2c4a6f5d431003637aa72ece5d28264e643a087e5099638145ac520d83ba489a901c3d5096d47d69ff88aa838b1c442b081c49dcf21cc0ba8ee70c19474e0369388a34321c41bf4a998bd62a628cacb8128962d6c8a0ccc3169543ce06f8bd2871b0e344dd50bf9b7e2c5a849c68f0c0942163258b06a0b30ac43065057861a0824135505182ea0242824c64f0c2d411e35188ba9c2f179470b407d99ba01f281dc55925b5402640388c0a00f0f24222869f17ca1a9411b940e9fc348ec9494fb78c962c6a719c64b1629388612d931a9bfb28bc1474df58572084a6f8c19b033a0dfa6dcc0b501d536ae2eb80e89b4f235446184b903ca346a6b4c64f253d14ce3fe8532909722fc42588c0864f0d4c1934d1586a61022685c33b0dde08841d18ee3180a27ea649c30f0809314e19e891098471a7c6c18f531176346c49e8197266e481a223c813088e230a609d2df08de12d2602ccf919f6415c4dd40118f5e00421afc35f244929ae0ab93e094b32d2c19e8b3891bf028c04f86ea8317062c46f4a47a0922cca513c21b272d27461af86028ef71dec5dc919a935318142ff80e71be903763ff80dc92fb10dc11b834d06f925d64548769282522668cd8db290870084388930c8bfb08ac15782ec8bf71c442b08a5e8a671564335452b8d2228b2274c3552662421400b447fa31a01ca13dc16d0cf904c61a68df100e5037621b8331056208dc1764011826203744098be50ff6212c008927308fd04c600890b100222e7c3d08b2f17221dfc09888990bca2742098c011173e03743f18b2f0f422e445cb87ff1d961ff4274929304f62d0c2958e6102622d92274c7a1172e2e445978b9f09d205f43f186ef15fa2b24546877f16e6380c34880ed00ba29245268bdb13fa27944db82511a0226a2274c16d02fa1f8c3778afd15922a343bf86b527962dcc36086c31c0603b402e8a4917b627f41288bbc88ff2d549c68c1d16c90c7e85388c684df26dc18f40dd81ba30740088b9704de509c5cd426f81ba01a40088975214e09bc34f8cad11822d9490381a11c9201cc21e8b5484df037460e8011214e2d94299801101ba1e84034897504de2d0c1f190a7114a2cbc8a08b9104422d945b98b9715fa2a3476e847f04a60cec6aa925909d220944bb897d19f627941b48aeb0bfa17ec85f426fa16a093445e8be510860ac48418bd704dd037600880dd26bd27469c186b5172e2e6c40e8c1313f63b8a44ccb730f422e445cf8b2f0efe2a345648afd172e2e6c3f286ef1dc627ec67c8ca720c6342c4c58dad09ce1a6c915413197722f0a06ec01102624eb444c87a1002204c44e890a701b922663d08011026222624e8c01102622d0c5cf87a117222e5c3778b2f15fa2b24546877f16e6429c34880ed00ba27444e08c2713fa09445bf8ba30ba2423431690c5233a232c0db8bb694431c4c1a98fb693a3278c5248f691a02231c02f8bdb104e26e44d4cbbd0b8a06b43734899965e22645c8491f86aa4cc244ccb4304422e7c6b49141113123de230905891332d9457e8ac9151a3b7473b896d14dd0b4602f8bdb13720b423aec8250a121d72168cbbd0b8a3882098c01105a204c45aa8e910022429a02ecad70fe20172098c34d085e429c66883ef178e100c2ac813102e60adc388921100350b465b290a705a214ce7248b5485a333441f780710ab2173469e88d905a10c7e5de85c503ae1b9a137c60d144d04c63358175144d03b63f7898b00bb2ee4701405995ae2ee490f40118f421dfc299805902620044594805d0fc61fec3ff8ecb17264a4c13d8b3d077a220c5198ca717861da45af852b169d017600887a10a660164098805d0d3e0934611841e80bb1e840088b29171a2af457880590bde14cc3d9877f1726017459e9125077a2d3c4418a33147a329c67d88f31ed203b446380dd1a02232c4138b5f08c62ef45e184211b3624644e886950fe6087418f8aeb06da29646dc40ed8f42004402e853300b244945a781310d6a03b4137881b1192115c9ad82bba52636aa076c7a10efe0044594805d167a0ef44418a3d11e628cc6538ce50a6601648928b4f17262af45788a8102622d7c47b8bc31b36118436d8695258e519a02ec0110f4214cc02c813126ee232c22b83ef2341004629980590262004434f8cad0ff601a4460824d240e0684039843d05750046299805902621dfc02e80ed0fc61ffc765929304f644940088b2b17322cfc5a88dc30a56) (ReplayFast.packedGroup 6 0x2b9e3818ae6a2730d3489c524f899e493a8f9c2eb24f1441e19e869123be3a126f9c3d51be541062e88da90dc61bac35f81de8923027c05084908dbf2004820417783ae1b7c0bb4ca588c2329283dc8c70eae3362246c3210919411e3fc92e49dfb02c49cb428d960e045c846413f96c62d6c35e8f2b16c1005600a942f11a20a3409f8705208d04fe3fd88d1117a3d4c5f282dd17ae0b8c2d9851710b620bc17394331dfa354c32982691136228c29e886d10de21c409f81470fbe084c33780d500813bf64688f530ff622f45f2924701a20b8c60e910708ca47ca146c015183a491c468942f051a194c44d886d208e300432988a3073e034477e8a6d15ba2d445a48aa916962d1c35e845f1d293bf66a99124851b005492380d1183a2344a17910708ca0a34444d07b1016411c45d886d17ca226c17182e710c614a4688428da48e2344146928d22490a3646888bb1dfa22fc68d881110de17ac0cb889d0a0619e426d88890b6a16b4146853aa51b1a945f28d1b066247ce645885aa20f2d245a5939d168e2c2435e91f2a08f411c4058d5e9227244c5b450c79986431c8834e0782a608ec14c8295065209aa633c2a10f8d27262ee8e0682a708d49464015a85e054c00a8c67079a30f49e4886d28d234a44e4546ba5662c5a82ac65320a94b869dc88ae98cf00540a9942f18ce4b84a0e4c6781a21c143fc87450e8e08549a293ed224a2c245a49413273a2ccc1d28c66a7db235c8a9833526c314a443152e1a5c22d2c9598b52a5c350bc0a9801525c24d163298e86a5c344947bdc8d7196e0cd41eb886d10de1b1433a867711123c544d584b925c21d12720d04d07562c1a00acd6d002a3902619cc33030e1f7a4c3c3db11390056a3b942f002a509c9a2865307a6228443788711ef6055ca3d8691130d3dee7bd8676a68b509c666869128f63bb66618a4f11e63ada00ad47702a650bc89280150ca60f6c0278d53114221b443793ed0ff24d1497287470a2e08e429f884710ae1f6c250894c802b4d64a38869126c2005438287f910ca1d142708eeca6c31a4400a86f702a933365858ccd161d44061e982169ddb3bb4a224e09834e07040f5445988b22d6458683ab16d22d64586910119ce0d0c1d58e08a49314142e18536a31b25e4537504d87420e945854f7b8cfa3b042c39249231a1aca61dc65316290f0619e8f4c82a7054c61d83c11c813ab648a8a6e878335b41e094270d223ab48928f7b20613ab61ed8eac87830e7c1e883d31d5a504c34883c09b7736ec5374153987635b461d81532826512c348946e82a730ec0a9942f209a22843298eaca09b21bc33b815728ee51ec4c3c4111986261c7804c3b82a64f2461d839f07ae0f64a31936128d61a44a364c3b82a650bc46b88a30c6e4f2461d8b99289a518c5bd9375066a249c8394c3ba85e235c4518153279230ec43786770cea0344826944b0ca63c54a3c8a91159a2c045ba8b9320de2d1458d8ba70dde0e9474a504d91ae228c8268653066a3c5444484b9096e065c0e3845301120b9c1484c3ba85e30eaa3cc69126c20cd466b84b6a793235ca178c3d079a21bc45186770cea51f4a3c93c8a8fb04148d09479a15a15642c485cd0aa22164431830b10710416062819502094f268d081452792071c259512387b622825fcc33910d22fe41bf4f7ba84e29b456e8b4b16ae4e745a78b470c721af4a2288c719aa292441384631382309c8ce90c502ef2edc316415382ee235c33f81531d5b51dc9ac947d284d054e0bb88d7224651dc0a983d307b644920a9c17711ae3b04a1788a110de3ab40a99125009e470c29e85cb10ae145c14c80210489054e438886f10da3b04924942f23420df40d186b30b2a161c2c68f7b0cfa4f2404a8093037a061c0a987df107221741448336a24751dc33f9480802b448c19e8014a84f51c45a452afa88a47c668b9208802b00545c0906f16ce47c458d4015a88a292448a85d1002a2d6a0bbd42f02ee19fca13947887832dd422c8b23161a2d649578ce70781509ea3b8e41284e0f6c9ac947ea84f44941e99426a90351c431b865328f951e6451863728f251dca3fd4711aa651f6a3e8b811d3b41bc58d8b6706863a72a3ec46528f6392466186bd149e2c3c47983ab220151ee6b28b5aa8f33904329942728ef2d2ca3acce1168d509ea38942715222b345808b9316622e048378b670dde2e9c1a183a91d29509e2328cd5284d51c65b4946f999a2d620bbc67f02ee0e7c1e683d728dd342e3c18d0a82ef50bc0bb83350d8b11e4a3a86b288f31654a384177a85e19fc826942f113a21c443786c528d21acc2ca85870b1a19f442c8863061620e404a93c902ee007423c46c5a85e1b1419a83d728e651d60d2819f097151ce76586b328e3163443146c5a85e1b1433f904d073e51be1ec946d81a24d84892939d16664f746338b08a8d751ac5c0504d9146194c0689361224a4e7458f8b3327ba4134584546b974e03445488acd16022e4c598906f168a1bbc1d18e948d8b50bc7608c3d079a21b443788a31d5a194c02894691d961acc91d88430b9a1b12a34c44303464682a32d07b208e42d244fcb5f169e2cf45b68b1308b6227aa31d12516a151868af85fea8b72dc48468b7ca48f23449238be525d15146189826aa87b2d5c5ba8b1b16ce2d14a1e889ea86f))) (q (q (ReplayFast.packedGroup 6 0x23c84bc08d286d0dde0ba834d24aa0ddc2ac80d51f5e19f250dce7d04820b9c306447f8ab249521f8c1750bda0d344a3891f0cfa0fc42ac847e828303c40a080d4902b1c141a682351be9124e43f8015015a20541a690b10f3e425c9ac9395275621cc3838709143605d46ca91ab101e08f4760843725ca124c95a4a1b8e121c1c50d8a2914561af451685d10d223a226cac34d1b2a05d47d78c1f06ee03529d5c34d28f251ec010823517c601bca01843902da04c473d82b308ee02542b293aaa8f751e4a0c9464a8f301b411e8be2a8cb4954039816d183d4e5684b80ad21621e7c43f801502a65194038941910e61c1c9ca84fd0b9a08ec93e8fab1b2a011aa32c34d24aa4a441bf823d020a307aa0cc80d1e15425e43f8015015a425c406879f1e1621b48805395a522203427e8d10a16321fc00a80ad102a0d34382879f208e51bc3fc85730e8e08d411e84fd07de495403983fd08ee33fc04685ed01ea13a284bc3d3112939de3d383d124c122561a6925525220dfc11e80fb00e520561a694650876222440a88b30d461a945f29395288e4a442f681750c1a225466782a928321d3240ac43b1c9a32ec40a881702da04c466791a9056611dc0e7809509b522263828801272a05de3a580690e8d02b60568b3916b62dec0bb888928962e046cd8421149225b46aa93d10e0a1e7c3fc8747042a39da444c88902ed02b60568ce116c102b643f801502ee22bc4448fb519c22d9c59a8ae114e218e440d85d10e2e1af4413881d212e2d8c38287f9208e51bc2b987d90fb6271405384e1139606a48588ba10c5a02b44de8757176e0cfc4885471a3560af2926d06f249951be3cf881ea2c70f6c53f4e158c7238548b1907ea8db194c891c7b1224551a62b0820ca1e715843f050a5a1e639da0bbc87f002a05dc756c8d124e61a8c35292db1a3622f274ac55f105a313460d809099930d5467f91ab1d320352652cd4916b505de0bb826f9672338459a417782ee2e4c5cc86ef1d2905de820817714f22ba455a944b16f62d6c5bc8d9b0dde29244e0897924120cec22f83a10ea63d841cb88c919ba02ec7fb4177a08217440bb8b5f26ee4e6431c8ea11b362c4c5248a4d1382309c4f28ba10c5a1b8c27087ab0ca649220bbc5d102ee2d84a2686391b36292452189c1233a30c48628cd508c209ba42fc8cb118e115c40d8a208ea70cec22f83a11d5905de3488177155a2b844578cd50d7a174431c90c10dde0cec852891512221d4c23589e313da217a0bbc6bd0c721a442e88d9b149229344e08c27233a279465a90c5194a1b8c0bb86e4989b1c4462649f38f5627ca13dc55f04f648ea470c33b1e3109be35e86390d2217446cd8a49149a270461389e51fe22e846649149200223841374e9597022e645ba8b6715222b34580906f08be0e8419d8e94a86f029c670930aa85f024c0b986770cfa161c7be8ec10d6610240d184e92162159401082bca163158415c808ca0832da47dacce116b13e8608d8fb49e4318dc64d4015802a42c24e2c69118c6329c4e28ba09d9b08ec0a98d4d85320a54183826a903f1c146a64015802a1ad455d881f1f423b3479086ef002a1ad48208b4b285e2d3a766c0150d6a2aec79080150d6a41045a58ecd285f235c1e6879f1a4a228c43692b3115e232c5a9881b08ae1fe4a1791098a521d12766cb4b169218e49ce90c115ba29b455486b5169e1eac7ea88af1df23c345848827121a2c7c08b8e2d04a61e0c76689cb0a0e4422a17c79f11ae0f3461e885910e22034a1b8d28a7c73f5458d4f21802a3c8459953cf9c72272a7d0cfa1002938e66318ca7137638e45fc51079d6e2c3a820d2010029207e40f8b55172e2dfc5b98ba3220e4f3c23d8c1d2081441e40f8b5516e6441c9e74f218f564494786c8d707ae0cd478686d7039e3c8240fc81f279e307435a920116962d24a098be916123f561ec865301313cee329804f0f623f5436b81cd03863cea850c8eb21422fa29e7cfa1103d2226468879f1111261e46887ad130d4f262ed850711f94e7e19782391be54bfe506890e903f00545b98b55172e2dfca17835917464bfc37686ef0dee2e445cd881f08f6410440086df224a1d1427e823917ca4e7a820cac9151a2e7c34884170df61be437785d1115a292452689c113ca2e8497e90c517b224e44cf90410aee13b297fc01516e62d54883881e9a3b173468e52fd81ce1a4c300510796fe17448838c1d173d207e00a881ea4eb174c93a52d58c724b52822c783208945de31c9176895b208c256417b803a05ea45cc8b91f1545d63d09174a447110c91152f78ba64bda881d001220510761db841ca4eb00a493a42d1a0020b4296ac3a525fd05de04f8176a2ef32d48bb52878c7e4a1a274c17509d1370e3c38dc2a4c702849314dc5807e3712781d25f1e0505ee96a817a9f3302847cc4c1f869a307a733c34d1ccd22e645c92fca4e301c4938522380da488a9c4c7811c2534ce3498d32a3530d348d44d7186b235c2887c46f221d09463c18250a6cf01c49b352e5839e4f8a70ac6471c29476e01091da9e9f1a047a74a5b867a296a5e8c33d17a14ad695a8bf4a2231c0c88851cd8bca4732754c3bd1d513ee63898fb89c8311ec720444791aa111a946c7092711284e2b88a12a4f30d649e7513d812e44f27aec5711eb9) (ReplayFast.packedGroup 6 0x1f0c4648b0f05f203941d28da9177a48a484043f1851a02b460e8b8116f6085c5bc86ef16d22ad423d887f002a0cec13d8b2504421e0c02e83a304a630144a889fb04ea4aa41288f61104a3e6213dcc1d11ae0cd43d683d71e1a1b145fa81af00461c4c13d886f1139085e14680ad10fe00546b082171f1210bc1e68235047a1e7c46b8d25221e21b41f88c1f28ca05d4406802309ee1d121f8c23d046a411ca3787f926160ff41f8808c842f0a340568d6117022da4a258b7b10fe005459c879f11ae0cec10b93d109d22c941d18fd5161e0394299840d1192115c446887506a60d5481584f300452236201840514aa05b40ba8f1517c612d41998dde8a6723b4456439da2be36a210bc79f0e0a411ca3787f9042e15cc3a3930b14aa506423881731fb10a3614680ad079a21fc00a834d085e0dfc46b910f1f120e7429985858b0a10247ea81048b0b3e1c73e4533879a0d34217837f1f123f543d58105187a1024436886f04f639f2146c39d015a30742998c01051a2dbc59f8b8d172a2e643f2833b1e9914ce1ce80ad183a1ecc146853284f7307446b83350f5a0f5c78686c504f6251c33b806d0ffe10c40b985730972021c4a681e68a672b0457a8b6f167e2e345cc944d0ba218e419d921312ee272c4f0908d213a22bc7b08cd507163d8c6cb428d873a02b460e887f002a0a3453a8ae51562012459b8b6d16ea2c8c377878307461af419d8fd526b24a8c4bb897b12f233e45fe8efb15ae383c7b09044851b0e740568c1d10fe00541f185330b0a1af434886ef0ba23f54146833b17d2244448a8ad1153a26f45219176851b2b64552828d0b63272c6138c63194e45da2c2c691167a1af45f48fd5162514ce5a28b93152241bc7ea8b011636123619d85d1204a272c4e98cfb125a4b521cec0ad10fe00541ce8f89085e0f3411a823d0f3e349446b886d221e123460f946502ea20346c6874510b213dc0488838891b1e7c451946f0ff214a44938858873b02b46b0839d08fe174431c848d0d2214cc5428ac115ea2cfc5ca833b115e3be44108823095a243452489c1122a422486291548a6712343cf8fd50a664acc5a045338d22174419d85330dda24444de91ad28d514ce31c85d1138a272c35e92b3278113a6056879f1ac23c349a28f7a891b17445cc8b4520de2e7419d86f71286251481293e2873b1e7ca3787f9042e1c143fc874714aa249c3ed42178f3e4fb2098c3d9042d02b6098944f02622d6c5bd8b69156a2ba453c80ad10fe0054923944b170242c45bc86ef02820e74592878300b235541d480ed104a209c22f8f611a922ef4a338bdb149e076c2128998873b117c5bd8b790dde2da455a8ae914f209b41e887ad091a380c6a48a490d861b044f889791192209c4868921073a24540188347068a4d64471804f09ce353410a8730873b117c43485d725920e7470683ab023900c64e089150bfe0d1c1a28030891b1fbc3f8845f119233747b08d49104e519c5de8085149e2f6c4b388f303b6109424643fd89ee0ff41f741318262124e1bb86bd25660c7223fd2e116dd0dde5b093751a910bc635e831c851333845b341a9868e238a098c87f002a02b40988141869a1c4c15c931b268220b400c8173081214cc92a4131815a21fc00a834d06ee21b474a81411f3a21fc00a80ad069a491c1bb886d02623a540d492d1028205d423b8017256a46ac20285b123e60cdc3d5885c8353050435a817510e60d340d493ab19fe073c88a9359081a49542c280d70ada0bc433f888e828305d44398ee708fe19f2098c37710e621b4056887f002a0d3406e8e9502ea05047ce82b70cfa1564098414190fe0054056834d0926491c1bb886d1d2a05d41e887ad114218dc388887309d24b4423b8017256a0fbc48f84050cfe36248f9856d0b921ad47d5840d10ba3ed41448d4d2656050406b8e25111a26f46a7811b20fd0a26144853a89d321fc00a80ad069a491c1bb886d1d2a05d41e887ad114218dc06e8873012a06a49d583f109d24dec6a6929101ae1734298840d0ada1ff42ac8e550cfa19fc35a888f911a35245ac488d8ba249346a88e25007e16a44de8c631a9e278480093d7104e27fc4da85c51c4d0dde0569247092621fc00a834d26363cec7df801f0bda05d49088a1b10f202549d584e901ea425c4468377111e416473d833728e64b9284bc34d2636484404a85ed02ea4eac27480f501ae4d64948837d00e21564206934328f60bc27dfcf3b10fe0054056931b069a491c2498e95212e21bc2b093950be2025433f8ec1041a090419b86b519fe500c92a93430b22206c54c85050f5651cc4468aa301ae3efc6aa8b589f7f18e46a8c5d11aa13cee43f8015015a4c6c1a6924707a2037479d85ed02ea484404a93ab07e24d64274937b2522035c0d0840d0ffa15649a18fbf28f7206c33f8fb5249b38944e08a49249948460ba8477002e4ad420291f324210fc60ba85ed069a02549d584e906f6183467f83f089d305d42f680d51f5e13a29d5c0f1023e035279dc87f002a02b498d834d1d2a425c4378f3b0ba23ed298dc82f056e4d0279dc561015a491c43f8015069a4e5404a85f1041a19fc35a8cff081a495498d859110362a642828f3b26b218b44e58ca7249b22b49268b66a72b006c23b923b00de0fba84bc08f0122425a74acc4d1d2a)) (q (ReplayFast.packedGroup 6 0x3fc1c25155879e498288bcb93168a2bdc59850b182e20ff27f0d2f311093e9e19784af04fe0bb239fc70d0e1e0232034c73f00d12f063868bc100353df638184f9128e21e41aa910e9da3078c7684f6597362e443f28b9e980710846014f0d84be1aba5f3c34d226210dc16d840883d307a45f34ddf8842377a760c0d70cfe186a756c017003601020f4c1e90336067c30d4eab8e0a2eb25d9c6510bca4a7c07f83d31fc219441e98bb300d22282705ca49194e309c7558fc69937193464d4d918ca20f726bec3d112f934d61cb8ce726312a6e54d8b50815b19340564d2b8f4a310a60ac3511829325e7da84d51f7d28ae9828aa2906f2d2c5a4939d204a2c222dfcfa716b116ee41b87e081170f4c87a402f802a022c017870d0e1e1c2c2dd8173039e33222ddc015005e1c3c045887b0b7627e436b8f9d04c64aaa2ddc015005e1c2c387887501161ad42dd81751f3a09822ddc70f0e1a3524515426188ee321a017c08b0d6a005443d87930b7616fc0e7802f10ee0984606402f811616fc00a8793123e3c340e78173012621ec64b882b1c2200ba64bc015123e16fc049808b02e6073c3c98f0d192e21ec7058cc9812602341aa8c86992f1e4c43d802104c632562888778991b39f420445bf802a1e6400a887b0b7e022a48fc08b0d6a005443d87930b76247c1a98d8b0032073c130cd3d04c1247e00a887b01161e4c2dd8ead181a425c64a882b20c20fcc9a1816d123e3234288910e92f7117c5b3491f923e25ec9524c95802a21ec3c98c0d212e3ab40458c95012605cc646910f192e13542f88ec11efa0af48ff4c97802a022c43d87931af9325643d87930b7f1b5c2ddc5bb0b7e1dca646c1cd039e3322643d471081525ee41b82b70fc234ac2b0804686170c2c18387748aa30c34188877489b72de469a8b1289a7134c5b443f385621ffc3ed408b802a1e4c756808b10e61c3c385820d02ea2fd413d867d1d82025c2a8911684f705d464b8bf4811700543c9887b190e362c045809512f5022e13d801510f61e4c6438d8b06a6022c22b891f08e205cc6468c951b22136c92a843707e6173419b8f651c8b1dbc42e44db86a600742048203288e01bca0184da9b2300741e8822d1b2132563c9887b19293236643808b1d5a0d4c00a887b0f26247c238817304f6115c722840904123232828d0a516e93d9643d8c8c9c8b3df426d806f1ec909ee64383531d5a00543c9808b08ae21ec0a0882b20c20ae47dc90b10eea14143ed816d123e092412e87e30ff21024238827b081a173c82890411c8a18dc762839f214a22a44658a4f11e61af436e848b16b5429631c8b809c8b391445488cb14924ddc4e0896d0c0217fc35e8ae9156a2ce48528b5a9c8b39145c0505199aa512a722d06f168a2d9c3168e4524b1321e00a879310f6303464388311f6a1dcc33e851520a1321e756808b002a21ec3c9891f08e205cc22b8c870cfa0d5404684d51929445e35982bd034a1832858c55f106a306a747c2ad0811325e9698e8e84f70d4c00a9097190e0064297827b2441321e00a9097285d30362f585ed221d247e7df8089181a1dd2045cead123e00543c9887b041a325c045497b9062029224fc28917010836386870f008a008c02386bd1a7a1aba045cead123e00543c9887b041a235c04583531b1600640b98405113a0f6424f91b281173ab448f80150f2621ec045910f0bd6321c760897b0a223efa106cead123e00543c9887b041a0d4c6c58261003220ac0b991ab080a102c10190b100de069426d50b188aa36441e9812103da07426c8c9f31b210836756891f002a1e4c43d808b221e17ac64390b109aa083433e883302da1dd435983070b2a163442e510f808a011c3bc4c878cea19dc0b98fbf11df1354023408b923e365c477882b1d96022c559816d278a321a858cead1d8200543c9887b0ef21dcc02288331bce17ac15e8173212e3df42034bc18a2a2f0284bc34d182941fe4698062a0b30d4c9b9504786762cf2477c91f1b2e488400d8019008e4c5c47746718a22476a130c77504c2082433892a491d72d645ad8b3516161af4475504596da2de49bb910a9f7f1de46f387729f6b16e42da87729f571bdc3e14fa796b62c2c7c3c5d1204934ae1aa8d2a87e749541f991f30b1219e27bdc87110da0adc784424f97aa117c1274f3b866e0b6417184029dcf045c58542b397ea0acc1549379011d0c961928c129d2b1c1415888030fbd1dae19d876a9cab06b42454e058e920ba43a24ddf86760e842994d979ac205cc48f8e1101193586049809528d1324e9dc8b6e99072a245628af917b92bd65408abd15e22f724fcc3d711ae320a4ccc26b052d25ee04a809302e6023410682bd0b0e3f6245cc8d31172018a4a3c7091c1523b66498408919b218c42c830b066d13a634884e8911f1f945a0488d915a22ac91587e527311b1619582968b0b0d4c88b44f7848a3532274d1f11b35107674882b511990ff633e8fa70ced0fc6323841c851b0e844fc427b85d2091a10bc2eb08a902b63d8889a802b0a34056887f002a085c46b83f116720d347c4842f079a443c1bf85851f12050413d8a1b004639f412087ff17ad0fc614680ad183a2e04a258b7b042e2de43778b69156a2ba453c83f116fa4f443f28e05118e292452586c30d8227044b68a0d1faa) (ReplayFast.packedGroup 6 0xf5419480d7008a0d443d78335129a129c1bf40458f5e011226bcb7517022e2c3408d66808b0f5419480d7009e3164116804518f909f63778e1c808b01142c5865300860f5419480d71e8e316413e81d31c424c9c02790550c9e18dc6a683151f3a163c2e6885d09ae13543f185950cea3f749058f2f21ca22a2253c32901ae316413e804307aa3d1c7109327094e52846a64c5980860f547a38385094637ca194c58b0c9e194c31b83d5009e0ca42829055066a25341248de716fe2dec62c8b789bcf379c5b98b9f214e1a446a84de79bce2db45b78c598f02375c62c8d129bcf17446f385d11ad6272c6318601289a1a443c08b929bcf22045198a391462318c5fe8d4f0c024114689944c865338847038329012e379a710c04307aa03ec0f28f469c0f024c6f3c7af066a35361ea804f28ca0a5a194c3d5009e35340788017264e0ca43d782971bce173442e85930a7535363d7804f07aa381c2c7c3d5009e45dc03983d5009e0cd42e6894d0a7613bc022458b87aa013c2c78e211a9a162c6a68e210086188c0f1804f07aa054407f879d1f7e4c1c00d8e788b171ebc94d853d0b1645dc0394d4d8f5e010c311804f07aa0544078858f1c42078c70380470a224a6c6a682371d1b17340394e218086013c1ea815101e21ebc1ea804f066a172c14b8df30a7e080428780449c0f08b471080189b83143c36b4999846e0cbc3d78df28edb1654356458f87aa03ec0f28a3480871ebc021413d9c5e220209dc11f2946180208fc5d30ba22dda021c11f00860f54027813b012a078c7038dc1027a0084746413d80860f5409d81e3146a047c02781cb1a9a0dec69c413b823e0f54027813b027a049400e826b18f904f6021949d023e0f5402783291be60a5c116876c823f010c1ea804f0f3a4c1c08f8eb50a26527409dc0f10249047e3ce83d5009e4084021811f0396078c0468a350a2203ec29f853d0b1642b4986807280870f5402789990f3a408409d8095027a42b4021858e8277013c1ea89990f3a4c1c09d864f1d6a52943ce93071d6a144c99d8125003e140c2e5853aa94b26643ce804f0086171a983c25f06520a5a2c7c11f011a14442e6853a827b04ec4cc879d0b1e0f540279021027a0e14a4f8eb5023e072c0469307095e1444989c27d0ef1171e28985c70a75010e09d89990f3a0f54027902109de164c021949b066a4c4c7e6533ba67613f474f533593824cd2905cb9917262e7c5ba8b811716375c34086b7241541563d48e06933304f41ea804f066a1ebc4a68df30402266485683d5009e1ebc2e69055045a14ec2c9833510ba0a5c18a826aa9473cbc3408b8a93332664a4fc09701260ca414b8089095d52761ea804f146a14fc29e81e50b164c9e856932700e541561ea804f066a0a5c6f982010edb09ac04b8093293d163e1ea804f18fa0f544388381045a468498a886d10de013c13e858f146a415412f876d0ee24ccca4e949b010e171c29d85931f99163e1ea91a1094e354c43e83d510e24c541c0827d2342129c3b6858ea9430c542c7549f8a2e007c0925055a0aa21f2a4ec3d5009e010c9ff8f4709460a5aa4dc11f03c63d1aa4cc3bf068203641b44e938e063a4a905c63b146628c451d8c631a9e2794777932d0dc6138490554978f4a193492e5495866e0c141848402a6c34d843a25493888a234c45e549190d20d1c1a286310d7e2eda6f7c87b1bdd4a461a6837f252204041748072a91f1a047444d839b0620f44604a838842117c6cd8a6f1506293a012c5d9004952365aa8a5b16854d5e34f86b91699210e9ab8842a91709243574fbf8e061e441e7926110e23efaa44cb5b0c762d621d5c3ab1631315e3ff8c5710b5521e11e8746a90b05849cb54838f22469aa40c29b1f5551fe584876b166551f611c8be29447006c00b8019144551ee59083c71615355e4dd8d570729480e0f19202a88f500ca235473928a18c2a38c17307f951ae381878b0ee551a61048262a8cb37cc9e2c20104d54ee61d393c4a31724046d988e3277204648c5542f8e1e2a8a9f6c23b0e994f2616d82bca78b0cec66c516b807e00ec8b58ab4a77327fc5ec81190d9d298e01f803b14c62ad2819c0d7206532865b78b5916da1e0465053ab8c8a2d22854c41121514e560278ecca6f70d0c9094ed397c608e403946bf8d7e3b4a9bcc20704894d1637888fc9f431e343818fbe896f1a442e88a33146228ec6728c631a9e279477d8e25221645a48a486e30dca166c9a244538ba228cc51889bb1a9e1bec8858fa122d1067625884b725be42b4175819d08a54d160d58129127d4d063489444a6372d1c6298b34a62f2d2422cc45916e925ce20789729e1b1e747864deb803e37aa982d2cd11054b86170885ca4a3013c9284deba16237aa8edd1db0cf946263279188a5ab013c14952d38f2a00428a7cad9229e2b5226dc4db167949b68f9926ca59f2e0458d8b45077e4b3a93cc5170a6d2ea693c8ba9168508be3d4822ea5a30e9c1d98b06a56b1e3c3818e04a3b716d426a83fc8c470f5431150498bca41248ed527b846a49ea637cc6f11054aa62be85770dc54a8e5ce86f11725493628884de89b748e426d52118e1a1c3c047520787e60aea8f8c7051c09476e2f2867718ee481a8d9c6f9279145de1988237053138a62e18e2884671c241198746a2bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b3e1e8808a90af27e424f41e98ca2013c8918d5307b621bc0f4809501264a6c42b894d278a0a6275fc3ad21313a761a18b569ce349d44634e69a45a3f4a6f7c87110de040493740c1888a202c0604d9590e24e426b3c5bd0a7d32ae2b5861a98fb32ac441497d8bce13e430f91f30e950d761e4897c8167329c63185d3200622a42ff82d7031a15fc6d988e700be24744d28a15016603a41ae8c7d1ace26ea059c00b0166484c2764c7d98c617fc2bf90c518fa2f62559c00b01624bdc8b885a38b46153250dc5910d6104ee8d191b48047022c1e8837101921e4c43d8c3d08b2008c50d806480470f4c1e8839f21da1ae435e8b5b16ee2c3c8638b4b069a425c9b9870b0e1a008c09d84371b29286e04583d108b2193493f83d306e21e4c43d8c3d143636b45594ccd80da1ac2559c8cb118e3e8c18e845710360d343858a21183238645594a1b9492293461389e51a922c2c5ad86411c4e3b3c7e3413b943639a2045c08b02761af46f7813b20de1e4c43d8c3d06e233345ad8b4b1dda2c3a666c13b153e23be0178fdc841b1ae45c5413b953e33345b4879310f630f46f78a9f199a04ec4e08a49232a1e4c43d8c3d01920dc47628def153e33345c089c1149222b42068637069a0dfc4e08a4918c627845bc8d87246603ec0788b7d041a23ba09dc79310f630f41b88ec51bde2a7c6668b810c6e3a741a6802f0276035c1bf808b081a39c46c34e9d96b639245a54ccd81163332477d06110563ee44778f76999b37bc54f879310f63b1431b8c3d06b235246668b5d005e3e8a74cc9d91492197432f91031c0d33362ec8b67161633347164e218e1e1cfc9088091254931865c0868316ed0dc6045837107a237bc6308e211d1f00bc6d34e2190f6326a630c79310f630f41b883d11bde318431b8c9b28964c5ca0986911d390dc622c92170f2621ec61e849f0f2621ec61e868306e216fe7ee8e2086e319fc22c8e8f1d8a179430d861701f20dc427885bf26e617949ef8f9b011a4fd49ed4c8d8e1a3232747c64d08b138860f588ca991b13348fd4c159d922c422dfc79310f6418438586d5182a011a22cc4590b7e022c58745bf8f2621ec61e845919c2022c585445988b200bc0648c8d0f2621ec61e8fdd06b2049c6a48b6716b62d742df8ccd984e3882646c34d11a249cc21d88bd1a36500c0cc8c8c88b31e4c43d8c3d08b2022c66692471d1e3f749ac8feb16962d245a3948f16993a3e5858e7799c22c3a666c79310f630f40458e77199a2c2273bc2b519aa2e048898b5b16963e4c8634459856a456c08f939d248e502473b8127075e11642e88691218e2d6a73bd041273a21a42e885d715d22ad45ad91951c3e39241d48a490d821b0c4bc8ff69c8b1b1c8854d8b88ae100c15a411f9c8a047c5b44d6d903630da15ac4650569247e7ed94010735225e5c18b8b0fca2e1a194cf8d16ed07ae22f8b5c819321ec0f5946b0f2603240a98703004208d4838883d11361fe440d880d06522f8c1e9834f28061d2461e891f112e041446386b50cf23f7248fc613112f44c461b41eb8a0a07ac3818793019208d43a4887b0a36226a0f5c0c9046a41c4406880b0fc61e4c0a983d3073e1c0c5f1834f10f6362c61e8897107a44441248209280607ac080861b226210068768fa283d71c0c43d92dd03d6247c0b28fdd19a210020f5d359262e3c2c2328fdb12ee329c7018d6c8193032443d879303d5391608f8f0e83d713cc2888e9f03d5361e5878e5116b5032643d87930e06443c1a88e77019207ac44e889b28f230f4a0c80730a36144c290946f1b0a0dd46c380172622058c40d8e8f1c8a072c75f8c369d1f17b460f8f2e9b0f0c2c6c341eb8e0607aa064c7030f2651e474787930e0621ec88783511cee03240f5d1f928d5032646887930e0621ec8878e1906a221e42f686ab01a6032461e8e99011607ac0d384391e5f3f747d14e998f261c0c43d910f1c320d4443c85ed01a6032473b809304c63a62785cb4b169237845ab4e9990f644049ac88d11b4e1aac7ee87030f2651e461e8775105620f4838874509c2146c7628375034e307c0e993170dca4cd44f14e8f9a523c2c0394e7990f651ac4188fa0880310e42004e4586a2058c9f34a5b94b64d4455f4e35a3563a642024e21949227647488a7115c21a0c2ec865f0cba381e45488ad0aea060c9654de786a63a3a6ddc0cb00e527de08b864123b927b6124829c92af08541b6412b867627b44fb8bcd12ae320414e827702560da2677c8d719dd369e7978b8b0d022dd26b3d1f70dfa1fca63ed197067e1fcc62cc6ff137526662108dba8d6747cc978458f8a0a38d22c5c4d506533ed42b241099fba233a077c07319763c2a022c04f07aa4c1c0218335267237cc12e808703c60114077806d05d20b6c1738fa709724cc40e588d50c9e052c084801f0d66115c9728ffc81df013c021833507aa4ce46f9825d008a078c039824501de4ffc28884f30a760ca490184b9039606840a54329909e3a4a077c3d501de526a022c06f00e2173412284fd1a52391429d404387aa013c0218e21008a1e749839021133201cc19a93391be60ca404381e3029603c42c7851127fd0ca62e685c71062164c42e404586520112253c87510ee137a194c4451c42162c32783d5066a1ebc60e8d1b1b4e49a42c686ac808b) (q (ReplayFast.packedGroup 6 0x5c0208a2d159e022c4ae810713421e144408a31179a28e45fe8a3318c6263c01b80af11960ec4129940d073608644338c25072212f49ae40af81162574567810713421e14440834b118e209c00c801b002e010451689d5131e0ec40578985071e114a057c08b12ba2b3c08389a10f0a2204518834b1a02006c00c801704a60ec40898c39008228b45e68a3917fa02bc3b085070baa142a283cacf0116257408389a10f0a220451980190036005c516825314722ff43b08c63131e00dc4dd8c25097a14ac2ff40af945a263c01b886510ce1bec37c839911c602bc2958c748697044c00c801b002e01045168acf0116257408389a10f0a22045188bcd14722ff44c78037118a44ac1d882530432383c43386f90732238c057869118e9044e567808b12ba041c4d08785110228e45fe8113020e2684045895d0f0a006c00c801713aa00dc129846b08da169c48641138036006400b89d5006e23244658cdd104e0d2a020cacf0116257408389a10f0a22045188bcd14722ff400d8019002e27544c780370762094c2d3804110ce0cec1a18347068a383c87e89dd104e514c92d850711c6243423681130735141e020808b12ba041c4d082530f0a2b3c4408a3917fa219c3b0850726150106045895d020e26843c28acf110228c41d88041179a28cc00d8019002e27544c780371376503423589db2615169e68088250b4e1d8a4edc1b923964304486462590ce0cfc1a088e315fe48bc486421990d221943c28e0f118a5032020c865159e022c4ae810713421e144408a3917fa006c00c801713aa263c98590c10bba176c02086d10c4a5102020cf610036006400b874f01164c2c2ec89db00222b3c4ae898f13aa041c4d08785110228e45fe8865146243042ee85db118e209c4f38a230b9e2f345198cf9006e243457f88e30082193c92d83c726d1010602380410a7a3aac27089eb0432178a4f3c1071342022c4ae88938f0a3b8a2a7c8010e0a446a27bca31179a094c1d88a3917fa1e143af886707320e540db86f90ec644ac660811702322edc5ec91472021128e3c887030ef10fe63778892851f0ee45374107820e50da0a5c2d90525041e9a4801b0032005c083814b13ba3c744f58359227210bc147808b12ba48fc74b83c91196279c22b8fc903ce34e2147c043020f022c4ae90fd074e43f4045895d159e006c00c801713aa263c01b8885146628c46538cfb179a3ed44ed833b020e2b2c0a589dd051e10c421a92df081a3a5c2b683650ed622ac7b48a2d0fc60b546d983f9144612b446488c708d61b044ff43f9a52617942ac82bb0cf61ad41fc88c710361f72147d0fd020e3ab400c801b002e011c043881b051e288c40e80a90f2e1aba147c08b12ba2b3c4428a31179a0cec7b1801b002e00647da814b13ba28cc65389db159633ec02389d50082263c01b8087051e115c19a854f183a02a40088e97104a0a4c7278f6913fe08545168365084e36cc2b6830305fa3ea443a87f91a3d0a3e045895d159e22145188bcd269d052e6b2930a820f43f4045895d159e221419d80170032006c5198cfb00823ad4043925b020e0f54206836506ce085406b828f0946052a083c0190036005c08384f714512a3e3ce801089ef496c1ea934d1ae9041e9a6808b12ba2b3c4428a31179a28cc4c18cfb21fa006c00c801713aa00dc19d81b9020e27748d284f7178a11946b2836701622a3a083cfeb24b60f5400d8019002e01040438403020e0af419782db051d13de00d8019002e27748d28f00820f1ecc00c801b002e3fac92d83d521fa3ed44ed847b0116010420182fd056215b42ac90250e0a041c00884f6a04b0ac4045895d159e006c00c8017204a1b5c15d5025867622145188bcd037228cc6538f69147627944ea898f006e28b429582c5115a1f8c21387d921c2206c5224feb802e006400d90fd1f6a276c045895d159e22145188bcd1466329c23d89d5131e00dc43a833906ae3fac9a581b908d61b5c98586bd115e12dc40d84ad145a481c5114feb8036006400b8c1d14513ed6045895d159e22145188bcd08f6006c00c8017006e1ae464c88c708ae0c0419d81b91d2227747da925b07aa3fac51484351ae93fae35c8a3b13ca28cc65386831ed23f4e84e8fbf927e1b927dac08b12ba2b3c4428a311a9e00949854fa1928a28ec6eb454f8f2e153a727c01b0032005c0208087052e0a4c1cf83c907aa085487e925b0676393a515c9c12375022e045943682571eaca36887b03d1022e3d580870036006400b804118fe04ac87e8c3d261621c443683cd11ae228c91f8e9701163f54326925b145a28ac00a811f1fba40944e289ca98ff1eb463f412b9f4204ac0178aef0032006c00b8a2d1faa496c3408013261504ae4d083a30032006c00b804700823e9c43d80a904a61eac7ea864d0a7a525c92d84e113d608843c1812b0bc53e9e3268cee9f430d64a0a4acfa86e3e8492d8fd5159d3e86320930a9f37117c1d0833b13312a4ea4b8a92959f257400c801b002e2b3a7c6c81b0d5d3cde3c786ae9e1f01b415891ec9e171e543574eed91aa3cda756c8af26151bf62ed86fd1375279e00b8019003627544c780371d5a021c516852b0c8a35244658f61014e11ac77690991bae0e7c1d880a92672279a776ca331476339465389e51df6380c456909d268d) (ReplayFast.packedGroup 6 0x4f54a30916b005a139c3b38b39164a2ba45a583a320fa431486847678c6e442c2828fd524f90d5e0d288cd11a6113a105c10b11a222ec45e81a500e631c496d82e311a2216c40d82b5021221ec4688c230029042e08588d1117622f40d2889d1136357c03990b518e24b6c171886310b616cc40d86530c9a14843b3801520c220cc3bc891f041621e46068a3707b9082e1058356923f17b46f582b518f51cfe4bc891e8217234445d88bd034a21b4439889b1abe01cc85a92db05c6218c42d85b30c9a042c2908767002a418474b88330e7e44546f54d5f91a222740d2807108f21a9c2c6849d119a234c6ed844e902f23443cf880b1abe205c436889d117622f40d282e3093a01cc2c8858d1a220a1c466481790161e7c46888168c5718ac45d521796922da49d18a169b1b2c3458b8b150dee51826afc80b0f3e234443192171b1a357a90bc80b0f3e2344431886d113622ec45e8479034a01cc29482e71a2148463d09418894b21742528858a4172cb43f28b28a40713e43a5515da2ba2cb2787d42d1e1e16e4927476d917e1db445e4e9b822e0ebc74d8e2c952b03ec54a50198e0608eca418cbb116a50a23b3c8bb203222f2145c79f10f61c0c8388e931a0e14a428d936110b21de414582e10ece08fa8fcc709047d0d461a78351011903d607a808ca3db04141bf501587a64be2603c7050ff240522a7cc070b22153a1aac3550119472ea3989429d57193475551b5a49e16e43ed51a58e0a16146a1902b06aa13e40464767804200749ff87670e8d468e416882f002d141e04a8506a00b21ec80244e597d613945ed4531869a1022293c2930a4e14c42534fdb868646c47ed51998fb616e43ef51958fb61f842c48562a327164430e518581fa069430d5181967642867648b349d4307ac4644e899d922d62469c02f0d5623444694c158812100c0e3847691df2d6c59a8be91615234e6a9918111de234c01786ab014e19fc08f93591d1230545854e899d122ce47508b5a9d1342847448b34a30323bc469802f16b219fc6a98b0d26b22da408f8e8891a700bc35580a70cfe0124469918116763f746a98b7717d22c428c0c6b9005e1aac4698f8b0b2a10d466892faa2c31a8400a40f781ee02328aac6170c3613ec63b92df0809004e00a8b6f170a004c33f907f267d241e19d890697eb06bc5fa808ca28f2c8c5b68b6f0dde1e0c39646078c0e38f22c9c7031b0a1d1c2c9928aa27337c40f34d1585723452895c82708ce232281ac68322c23ce2117c6f9206908ae2f485e7011a21cc0a5c4ff045d040e115814b0205448e28884f10a6d3e963c78fa50c6e43ec990511b8e8e1d1411e850100e543ee2f485e7011a08d487d510f85d20902048c791012143f643b91849f531c2c2c491431f51439e35c8b82a1cb497c540509790e20df2145c28b262541562388402861f4664187902588e2005a803c6c71701349e02184450792235481288d5088a0f2482a8d270b2a401c993819f1ffe12ca82ac8d5011e4c24693502586a225541be80f505d201cc2ca8d26a02317b42f5808c9b773e449e6888481231c0c930408f812206742c985951b760f240478f0b84ba08b43cb8335052136ee07c85e90c3d023e048819d0b261624046870d0bce4932046c08d011d06761e48fc9215a36ea048c87510e20d3c1a8879d221e13c43ce887106a20d3c43a910f10ee3c2c656879d066a21c41a8834f10ea443c43b83c9215a14449268773192e20f40ce408f8122023c00b419d897207040ce4feb97122d545bf86c71d213ed65198ca711524a9c5c04fa98f921dca785c58924993b36415870b0ffa21742c187d882cf059c33d4eb5945e0a4a756d2df08e212d274bc8331062005a727cb47169e479458f4d798e1646026bac70b1eed32fe1a18b4a984b04040394c1196c21e145904627979a3a443138ed897ff174c78c4acfa52635a2516cee317fe02ba514c21b001248a41b2818d21cd12f65f59081097a180a511c3cf009e1ea411d915502a63b346c2887106a213cc88749eb8d062194653899d11521ee63dc865c93cf00ec01e829c93bb231c18088ca93b70f2c22284b293ab18fc37249a18f52347a4c7c643110925763828801102f22ec3a2862b8b22357a305c35916be2d6411085d1197e4e0a295cef10c163042283c09708ed0e6e1a6843b0812307c036807105be1ab4726434b805e35e2089c101100d029e468843b117e029c089869f005d029e21d88bd117e1654053834d003a08647ba807323520314938421980da068c91e4113887622f445f8595014e0d3492082df1de201cca2381a3040648f2083c34d087649dc79140a993364812053c34d087622f445f8c451976205c0cc9403046a307a043c6b90dc5011e3c39458806f1a6400dc7eb115100661b48365031a0b5c8c940179d5a005c00d8019006e02a4023808710363c2a020d2a90bfd00de045895d020e268401b80a707861e14567888b14622f3451c8bfd04a6117c1cd8e0d10ce35243b0862b261500de10c80190036005c0208a290226277421a808b12ba275401b88d5183a32b46228aef145a2f244f542198036005c00c808b12ba041c4d08785159e0104514923f21fa0ef44438a3917fa3b8c5114113820e005c00d8019008228a491f8b0321f902be1d882532035010608980190036))) (q (q (ReplayFast.packedGroup 6 0x448c74b881b0bca1ad40e781c9083a416466440c7878200cc1eb839f11721e6c43d890b04f6136c0b887750ee6092412e82830a220234084849f018e146442e87e3238a085c7b6860d056a1cfc8fa916c8e7f0ad439f8a48818f02342f2861d018e21e226dc5130d5e0a1418cc5cb0a7d05c60b8801684f70f043cd803307ae0e7c45c890b0bca042404b825f1e1a44ec43a8891093e3e74195827b08e6136c18c851f1d69136e30b861d0cfe035c63b8e35288a03445248a4f12f223cc26d81551d721f9452d417191221c3c43a803307ae05c42f686b5039e321c7d1490b8ca223461ed8032878300541e083db21e90f0600a887b13f20424468802f0781227e3ba828310c10f0644f943d1cba292452181550de21f941e0942712162d6c2748b38921727042e8931b24121af452343c1961a2c2458383c1161d17b62f6801f012a42c2475cbc30842390473f48d19d9e005245cc87b25052246386870f0119218e6708b7c889f0684173837b089d214e1ed890a902f1ba47418e2c9023102447682bc86270c4c13447678676182e1da8a828b832c6c6d48b748ad30594205441f883e2dc2223ce41209a2cd220fcb17170e46ec5a0430f962a2e148dc8b3e86172d9c9a08b5882131eac0844307925204d2092cb270ba62c8a08ac07100da1ab42234111939627da085d03f1665042640b88d102161fec68d810924e64ba445f840d08920494183889d11360e7c31b830b0ca6107c187893b0ad24494599939d16923c1456e8aa914da2c2435e8e1501ca044408a836d12d225c46a78911186231b44ee910b067e12f45de4569966a2c845ad8b47067a182a28bc095012620e2187c8cf0de22c0c5a9430b91a20c1c621430996ba116c5a643078216346c4688109117e24f422492730ff60c1a092c10b1a36234408488bf127a112493987fb024a0c1e43d82b5041600543b3420b90de4192092c8d1015a04942e7810b1a36234408488bf089249cc3fd92e9032e20441058f2e81ab0354046420b802a19ec33b85b70aca1c3462f41258216346c4688109117e112493982b50ff622741cf898711364ba420688170c9a23ac105899112d204946fc82199d221af4587420b81a22f34488821909b50496a3f8b488213042408588131de22f9409288d3066a3cba092c81702161fec4098be51de2042442988411a36068c0cc91f310221f8c4688307024a3e5493f83cd0416224419b8097253504967ee811f0cfe0c24185889b024a0c3a185c30b1802047c4dd89fb0a2e2cf45a08b1d167e1e0c77145178a2e2db41ce8dc88a2f243c5f8851726fe451a28bc94318da243c5f891ad0a2e398461d45178ca62c12185cb3916d22c945bc8b7b1a162df2092cc010da63f7408f867f10e24a04a4a88ed0812125423882bd1146005c01086370ad21704329850511fa0492184c33901a2411c1f19495080a115c24a889d1146218c329937115122be45a08b7d162e12345b84307902e042c3fd881317ca3f74778811f0212210468d81a3033219fc468887b200a3d7c22c905d0a2e0cdc1848307060a0c2c35792570dda21cc43a870d1c42141406a8e43021a22e452c862d13a624b4892937c9173472c0924517873e21ec7ee811f092a0f6445c80d1024a034428b8e2d1396274c63189bb12fe233c8d693d51aad233e85d8b3c8a2f2c245898b1708ca1bc49a28fdb09731414a45412596722da458790910739042608588131de22f94092810911a627e479743578332495c202820f057904260858109024a082c3fd881711a2226c44e88131de2346c0cf8be523e62044329811f1fba0f7418784b518263ab422b80170b9630fa084c1250416234444e889b0216346c0cf881317ca47cc84783dd096a042443085211f621abc38793228213115c40d810884331bc45f7420b8216204c5f28c3d014e3cba092c10b1a36068c4098ef1102e47cc4088871024a0d5c10c901506fe082c01080511122140c8e1435791a20494430810b10263bc45f2811f102e1fec7ee887b10e2346c0cf819923e62044467830f012e16f420284090a0e0af425c80211122140c29b41258216204c7788be5102e1fec68d881111a204941ab401380262c521abc10b10263bc45f2811f102e1fec7ee887b180221c468d81a3033247cc46885cb06ae233c10c901506fe008402888910a2e14f2467c11f1fba21ec438830f080a23b422b801708e21d9a431c87b06762cfa3b3cfdd10f6233c296881d16c23b245c2452d96c63b245c3430f980203444a18945061e11e67ea8fa2861f4d64187435791a6354c9ac820b01a2250c4a2830f906e4f5c23293712781082e1e8837e824b047c7ee887b180221c40d1819f033247cc33f84e11b1214a42e5852d003e00844518219041604944698f2e841712d47ea830f26b210240688d8d28c2485a092cc0107ba0534086812503964a0406882b5128624444a28969119e516c40e8a9a8217234445d88bd034a042c43d820b0b2201cc63892db05c60ad442d881b06ae308c08443578b220054356420b8216234445d88bd041601c42b684790d461a9c2c6885906ae524c05382b51036234445d86a302110d5e46888591036047c7ee840d0cfe205c1ab8f8b093a0cd4451887b0ece407c5a847678ece407c5a747678c6e03443778943122231b44a28969119e) (ReplayFast.packedGroup 6 0x3cc619a885c9e5f3b945c787f119053b963f687e515e93ae67728eb924153c165be87e516f13bde5b887e516d93b965988eb99dca3ae41d88fd51ec93b967728b3107522d9a772d20b1dca0ea45af4ee5a4161f941d48b62911f223c59e4eb99d722cc41d78b1a9d73482c1d78e99962e1f945894e4f8f2a172c42c4dc3963e2d3c1458b5516ae2d1c7278dc314662ccc65380ff115222ac33f840d0c3621dc07c82310705374637186e50af63742543cd01104a2a1a72fc4271ed622aa6d4c79100212aa66538d9e92eb22046548d9e92e30e9c19d81b891a335e462b84a0851f117c14746cd8d9a4ada23cc28b16aa0eb423c8b46854f0a9c0ff447985162d541d383b31cbe2ccc0218b0886e3388c63189e11c4d0a2e1b8847910f629b456e8aa902122d5c1458971168e23440648b331dca2c248b18767163d23460848b5708f223440118b3291a325c423c897516122d3c5a3828b02122d5c1b888b911a22c7a4bac9711dca2d1a4b8c28b08f21e4c75c8b4906e221ec61e88d722a62ccc4518c4727ba0f64584890712e231b48d68b4a85170a2c75c939d06e2194c5848b4908f21e4c43d8ee5168e30f45998da9138e32044fc8e9885173ae49ce83710ca62c245a484790f2621ec7728b47187a2ccc6d489c11492235c0848b5705161f8c4ba4ee582122d5c75c8b4906e211e423d8023255e2cca75cceb928ed3b7e40d8a089d7311e475ac87b1f4d16c636a808c86e316c45a4864d02122d5c3418b4d0b622d242f2847906e22ccc3c9867f10f629b456e8aa91136186c46b80d71f362d1a756c6511b993aae3268d069d4b0f5c54f4e7f840208fa2d8c5ef0212504a23cce7f002a2d3435c84791cfe2d2400a8b4d02122d5c35c8b5115ba2aa45a585b1106d39fe73f88d728ed39fe73f8d2ba92e34aa745c6511d0d22fe383808c8d6722fc359918e9cff2d2c5a78e7f0d7a3a2c58f8eab1d4a190423c8b089d5739fc7458b1f0c9a2d2c35e810916ae2d445a78aa9149233847d18fa7013221bc1cf83cd166603449ee8a372336169a752cb5116961af44bc8c2713fa094423c8253169629b456e8b0928020ebca4883989d1719345a5915328e939fe7458b09002a2d245a68e7f169d3a669ee89069cff1a0435c86471f4611ec5a885d30dde29b456e8aa91ec2460c4ee890d021200c45ab89e314923bec73f8e9901a20e72745c015169a3f54741cec9168d228632888a09c2b086c70a919685eb16ac17a89fe9d030d441c14485831a12141b092ca9567174c32f865d1566057c041854c9cff11ec34485d306b229b456e88ad11521fbc965818d030618044de899b0d7245c2304c609046a03e2730c69b01c631d272ec0d701a936f68a58a33194e1a646de8be49c87376401b8db311ee17e44644bdd86064e245ee4e4188c63bda710c4611191386636181ad0dc902ce63180b314f5385643288691809139684f872d0e56086c2724df989e2185a6f5c803223537860da81bb27d5372607c887888a718ec229407da0fa01f24c3c3a1130d23ae1ac88ea83d33f540f44c5f914a317a69ac33b1a6937164528e5c902f190440b4d758bde4d62646c021191928b63c28a2c999305bc6644bc1a0224fd252cc5e514b12b3e4158d748bd7179456744599d9e11622f4c5eb178105e6745835481f3179c0bc408d81f202320b4c1690119058e0b1808c82df05bc04640f381e60232078c0f1011905d60ba808c81a7034c04640cd819a02320bcc5e901190316062808c803f007c0bc4121803e048200ec01d02f11b26364811b22d136366a48b669b1335545ae8a0916b5357e5bb8b0f0c0e039459c4d5d86aa350a6abc7a704563aaa187c30f16dd033e06781209aa73e4c58583af1641352e70c8c19011934865ab8b8116623a6c58d4c5f98be504a63dc4570965317e2659352987f010c56a4c3b8d2236a2611cde11c4e37147a64c13a0da2d5a0b5c16b0119054e0a980f506fd30362e8863b1a96452a5f8c19f09692fbe2e8863b18612f9631d85d11d4a452a1aac35306a92ece327925c92af23043a6840d12ad029600b88350149041e0d18ef10d3e03e416d8106953721a4322860085cb10d403182e5117917ce43288a90be61caa172c595096612c40cf82e500e512de31f89dd096d2a2616b8ff4950706240c889d494b7023ca414a5981fa1a8430d4a3786761bbc1d187832071169e3c1825312a225dc4fd8275037209442d38f989323094c1d1878322a122e61d488b8930f463492c493d812630523b7c3a906761dba47cc8bf087a23e477888ba917f22fc3548f74925b020404188288edf08843b749298d7a26f463189c11862278477d8ef913ba3efa48fc87b1ab922e6210833b1d01224669083648edf29bc2108a048e7f179494986170c364cdc27d87768c1b03fc8f445ed8c9a3b9228fc86316c50bc69e8874f002a136c1788377850a20741e0837709b719348a9441d87a217945d9865101fe4a7c43893c71e620e02142c3c10c9a031a0e4c8751dbe22420b8ce970d5d031e06381c9106620c40b8427b8c82382a10bc5e50bda19f49ef931c8393031c3cd887b113600cc42381c9050a1dbc29f41c98f360f04063887b1136211c89188491d2e242c45c87790392179443c85ed011a4c7428f930283931e6c1e080c710f6226c01983d7108e)) (q (ReplayFast.packedGroup 6 0x1c0c3a382151d8e0e7c46b891e9d0b0e94075430b830a329c452835907c60c2a624cca7114a369c74241859306329c19e8bc308b6366c3f1941b1a6e0a6c0c28717095642ac6178c4916de005437791e916d5312665390bd1b3619fc67d85e5082e0cf4326861b01ae0e841b34c2f8e163e4a0c2cca717860cf44c1845b221a366c2c08aa71a6e061467d83a118922414617941b129607cc6b88226954f2a9c5708e1788b633545744aa7a1562b945538afd19f6235c70b8c2f09b62b541108d2b15e1385e7ea83a515a12a9e67d8417067a385c06b8aa69eab3d544ca51e98cb626ea70bcca7082e385c62a8aeca3971e5c94b4e17a1562b9465384170bca22b433f861b1c2e18dc4428a3b238b27948b2d0010d7a2ba270bc3bf1c2e2b42855cca719c51c7e38f91648983130485551c389e2373430e4925924a0a728dccc19011946d62088c7ca31b05d4204517da5261a84a3e517386aa10225e0d011178241ac33d4bf382e62fca8b6c35110f145ae1258398a2c71e3c0084167a02206940d081670ac203528a8c0f30c39451e01087130b7144ee17381a100e540ee80881750cf640ec5fb5115905e1f6c1559342a1cf439c5898f8716f143464658465051542c63fc8705216142ee8f58b6699cf339c71850b18e8e29543a291b50fbd3bbe777863909c21b8c924910aa11f1c1436f880118661d1492784fd09e6025c0c385b8a0fb0d5443c46718ce20d42696c3d3002a17ac07f8d2d238d3f062f3861b0c2e03f44038fc09fc7094c1d18221146e3f8a0e3c0f30c3500760e3801c8b731f6c3ef85b90ac541b65048b80919b01c42ca88cca0bf0cec488505d90f64444326932109fe03e41008d84a09b02341bf503987b22282806d21913794016386870f01193efe5ae868316cd3e563c6900c9f2720ac3ed4f6b81ea03525fbcbf711da19dc33d85b7002d2fde0b98bf69ecf118482f4f458d9a27fc2fc917292fb0e044be83849dfb03ac0048efc9e5f00bc43d85e510f13c16797801487df17941f781411e093cbe2f286731f46232c42f845707de3c162ac87fd0d3a19ec0e281749d7740ac3a48745040220f475d497d90ea25f41a84ef79de2112c77b48bf8e1222fa77bc6a91de232ec11e8ef7070621d490183509def3bc411e86a9197618543a5928d117d3a6634191d09cab1c3c43c4d759a9e0092408d125005e0a2a407c7490e9a1c243838d29101e10cc0b488109ac74c0c12e81029a6706842034d0785be101a67ec68d12010fee18b83fa95f30e8c1d78b06950729247b084ac94af1a0c2ec90350f7a3c6246ec6b90ce512ae782845d095502ce34480b28c1b0f3c306488f884a1a5c63e46d788c63952323d2bb1159093e22e824f1995117646e888f114a0f947b2864708ba1b5c1598fd51f4e193474c886f22a63c149058eb9022e094c14e8977146e45fa46ec647114a0f947b288b9879a225e32680988c8f22941f28f650c8e0f3477b82b3002a225c2e9868908ba30047ea8e991aea3c1471c91ee8c8f223c45283e51eca1eac36b88a507ca3d941598015112e3bdc22e88d71ac61f8c463881b103a21645628af90b8622e431b864711460f6474c48b98d1237ec4f189e1138246ec059475d867608842d389bb0b9e28da1f2cf050dae0acc6008d631f2a18fc35e83e5110228e451d8ce517fa279477d875d13ba22bc8008f2f270e06b43f888dd0dd10f9635e86d70f0245f20d5c6b70d0628cc5188a3b194e353c4f288ad05ae267431f85d90c5e2a0c4ea88df1376197c0d580b91b660f9498f48538d1a3d9a36bc2b31a65117635e8f04856722941598f6508ba235c36b445d914a0acc7b28a571e620f046d388a505663d947988ef710f61e4c67e888f200a341c42983d92416505c45c845c9e6319446834a57914a0acc7b28f311d3222941598f651d563c1477b83c11b4e295a798c023111d0ace15986d79e0a12ae6709416856722942558897209a0acc23d86d71e8a11c480a8f308daf0acc04a8795114a1b5a255d04d056602543ca88a50956221436bceb90766011474c44ab8d721a0c51d8ce513ca3bec84e8f9285671e5423d87e31d2e3efc81c82b3002e3c1436b888f0b96393c955885d1ed612ac8298d3a85673a5c3f18795209a22941598897065a21742e18dfb13c63394442839f1d720ecc12f894d1d31413631f8f049f7f2294159903f112d3d1681c834308ca1d3c4428a331462329c5e688f51f7d0ace15990391aca3c1224cc5cb002d0ace3f187951d2e0acc23780170b96126472742b388f60acc798c88f1e0a1b5e1d38f950d7a18fc4578c79110a28cc5188a3b19ca329c5e68d4f1df2279477d89dd13ce400479784ad0b522e3c7e387f121c10ace3f187951d2e0d342178bc7080605b415980972556172c7988f448567005c36b832d05520acc42e858d00e540560b98bc69f273e547b08f929f7f33744658f950d863cbc029913f202a3efa81ccb53202b1f945a74fbf958a4b627cac7ef0fd62e3a7c9c9dd1e5d3e2e74b80890d5d3db601785e507f9126624c885c9ed70cd43f187af10b920e642d85b3107134ce5c687e51729117631b8b8f0fd61fb45788a81157a0cec78286bd0ba20e846cd8d33149225e46139089122a117437f918a8783005422c802f078244941454c59868a31627afce9710b9) (ReplayFast.packedGroup 6 0x1dfc3c38af10e063e942c9874724220f2c3f1880b22622b845808e6915b906be09a81af16020e0c206844515c23d5424841af80aa01e402b807700a601d464188831466329c1c1840d1bca22ac57887e320e104d6050809d0f2a226458082130f7604d40118afd035e21c457483b1125e220c10a8a39146228ec6608d4f19e220ac13c82490c7e1abc2828a8f0e3e35ac5724a8fa7de509476641af91322c04109813500462bf438581af143718fc57441af910228ec4f2900111be1ad433f86830d222bb457285e5035e45b2243c63722c904d609a848715f904d63dd879504261c2c136809d013e21fc3c38af10ff219c4908865b25722ba45688fa5078e2b8c51d8cf1022e04d23ddc70b15c2121c57e83c30f762bc43fc8ea315d22b948a58997947a252647982be8f772b842438afd0f0e1eea332c0231601121e44c8b010046084a15fc45f057d0eee6538f3884272524109907715e1084e1098ad904da1c5c243887b15fa1e1c1de83bb18a2453a243c7950e1609b46bc855128d10eee1de9186842720ac56c889916021e54385807900ee01d402b805300aa257457a82210cca084c2068487077609246bc887b15fa1e1c7794487881a028404f895119822a9c4cb8add1e122f7c22b843315c20ed4243466580aa015c03a807700f2014c3ca895d15ea2264580887120c235e460b84d504920d541dd8add01022542109c05500ae01d403b807900a6257457a882b15b22264580870b042609241dd8951133a2a9c56e8409182e055c2a187db1d9605b45768ae90bb21b1c33243bb8442028404e8273076a0ef41dd8ae115fa3f54568421380aa015c03a807700f2014c3ca895d15ea20ac4a4889916022b64385826d1af21abc109886f10f61f6c60b8afd1fbe1f8c3fe8ecb228613543c38e7502d617d433f8bf715b92526385826d14aa252412382e91f2525763fc8c2e929309b452a8795103e1d0c61748eb96062b7244cc79511322bc44ae88eb11aa2b82497c88318a242ca475c89915e21c2c3ca88010e8a13840848afd078623ac4448e4d0cfe3bdc5728be515d1222636f908f111246fa475c26d0f2a2264578870b10021b7c52a8f9291331e54136810915fa1e1c2c188d515c21eee1e180a1013e220c51e88f308be123a2c1c70b10561fec3ed87d910b6216462b83050b060cdc6388eec8f1b13c430e476995d2190c31d8ae501fe2b4238fc09f01ae03fc9138ad08cb71c14a4345f581020ef48b7459d86a2067220ec59d0dc90fae1e48d3a85974a4c980422787b603fc8e3929f083a07f630e9185143502fe2b08354816b21ec3818f7d1f2a1d243f1821511d502061658cfb194e105c4568081074e3bfa040cca70ed2105c4568581016a0b540158aa713060cf44738901120a24d44a4895f160609b438f89bb0bea07f4040800903e60f9c1f5846902c1020605a8ca70ed20b5420b88ad0b022a9c015890512be24044a488e7126a260c19e82271bca4e5c05f8161010206cc68845f5800601ec002822718aa3794a4242cb994e0c2c3b48417115a160405a802b154e0cf47eb86571ed235c438f89bb016a00ac6538769082e22b42c082d5154e239c49a830b13060d641f18f01017e05846f08e9083fb02d4653876905aa105c456858100562a9c57c8cfc816b2a9c6538417115a1da42c08cfb067a0dac01481fd0e2e063c16591d5016a260c4dd84650f76506a165c33d194e260c62440b583fa33ec19e841706d6329c456818f0ed21f8c763830b154e260c2fa80b50f1a1fb4165910d07d606cc32d81611266246c07583bf07762e6c5b98b89165e1c145478d1e8f1b02d42fa85cf031e19fc2c080d70052239c48e80eb077e41d45b941fd99f60cf420b836b194e22b40c780291d8e07f42fa80b51d0a329c20b88ad0ed216045538983067a245c48e892f11ce0b2c88683eb08d2196c0b041fd99f60cf420b836b194e22b40c787690b0200a4763830b154e26ec0fe83bf01b22b245c891f7113107f619e8ca70ed212ac3d98cfb082e0dac763830b06b207f45038b9083fb329c20b88ad031e1da42c08029154e260c19e919b232e239c4828935123a257c77e93970d12329c6cf8417115a1da44c1833d0bea037c4dd81610366506c69b878d03f92be66538417115a1a343b48581154e260c19e8af919e53446163941a99e71c7c4dd4ce38dde2de25dfcac9151a2efa57cc65b0bc207cc5e8471f85aa4c3c38f48d186b22be41d28b0486170c2c0c28aa71306329c20b88a5067a3da43b488ad0fc6160433f88d10e2e338c10a802b05aa3444603890512962c0c13684db044e3efc0f990c9266d338e4688417061633ec763839f152523466538417115a1da42c08f69154e260c19e84ab0f66234454091d51893119488648d1994e1da425587b3082e22b42c08f6918aa0c2c0c28aa72336234453e8b5d120a239c4af891d1892088426d8b26989317bc4c18cfb082e0cf4763836b074a3bf2468cca70ed212ac20b88ad0cfe0c2c67d833d0bca2344679836a91a3329c3b48417115a19fc18585e523361ecc2c08f69154e260c19e802b043624144af939702ae480433b478d81020582185cca719c60c2c624801510f6329c20b88a507c61da43f1878d0e2e2234385882b11ae1e4c46887da8f1b329c20b87690fc6005467d8b6d0f1a)))) (q (q (q (ReplayFast.packedGroup 6 0x1542e9843516aa0cf4206891112d20e8c1b240a3888a22f2050c7af252d027e46a81091b1e1bbc3788b9717361e543fd92970b0502768628119201901560848b8880a7190478d404d8d323fba013c033004e43ac026403380aa2bf4019809d15da0054574805315aa136c050409d813a2ba404f80a30bb21af440b409d95d2015457e803315a204dc00a8aed0d8e2b9404e8b0100a62b5405186391e9e278c4e08c270f62194c0278ba10b1e442a09bc05515fa19440298ad507b602743d6915311422b844378871044e2b6404e8b010842027c1d0845f026e06167608646826f0274580842107421244682826481433384570409d80aa04da019c05315aa015457e80331d9e2b62019cae900a62b5402a8afd013a027c0508ae107ae0614485803315a218dc2438117074a0c1c4f1418595d2015457e8ae5030a2bb40178d6515b9061657485d10676014c56a805515fa1e6c43d80a30d8e18e47a788c713c6206c61389151eb21bb479f40a195d20284580805515fa014c56a809f08be0e8498c81af1326045c0c28ad115ba332c48583b4835f0e8469a40a180a62b5402a8afd0f3621ec050917b15c206bc56c80a71c2e2b720d7c05515fa02840298ad50f3621ec8bd8ae1035e0edca368ad0835f014c56a805515fa028401986370f3621ec8bd8ae1013e028c57486bd0dd225244f440a180a62b5402a8afd0142027c1cf83d107b60f5c56c8ad115c2117c19d848f132a25e40fb8ae8826b49a409a858d117504d663888bc81df1c3c8a840799dee187c28084f9216a3a0203ac33500e901de3d4823b06fa21d46b9835080eb0f544a640559436471451d805480af05a40394055910a0e9c1d983ad15b22b445708c3f00a71d1c09a8ae1035e2b64109807500ee015403c805300ae03bc579809d013e3f5456883a315d2045c129892484272b6446b807500ee015403c805300ae03bc57986370746094c7ea8cef15a22ba4437863d022e2b9414e8d2b12ee28dc57a41af826a2b8407783cd013e028c7ea809915a22ba432686bd002a047c40b413587520afc03a807700aa01e4029805701de2bcc050809d132a254c09a878315e206bc10a825304e506be03a807700aa01e4029805701de2bcc6038dbf190504d64a9807500ee015403c805300ae03bc57980a1013a517a077c07900ee01d402b805300aa04d464180ef06720bfc1c98ad904862b842258afd02122c042108213092206bc4ca82151409112e17f866515d1090e1c98ad901de015403c805700ee014c03a8135190609b42258afd0b262bd43dd8b010e3e0814121459387262b642258afd01de21d4136878b0b26081481584f306aa23aa2c9c39315b203bc38f8d85160213cc27f835515ca2b744458aa71465112e17f839315b20424580911d15a203bc43883391f4e2ba42c98ae50ba208544eb439381de09b43ca867085ff0e4c1d88afd073e43d2077c2ff08962bf4077821500aa015c03a807700f2014c57a8787076224ba225c13500aa015c03a807700f2014c17f8c8302122c04772844b02122c0446b802315c2084c56c444b9d562ba42258ae487270ebc56842ff81de09b417f83930e8f2bf457483b10ccb027c051863f0d7a199437443938f1e1c0c43d8e790ef2024c82942ff95d214143c7839310f62bf41d886bd181a2b945d98ac705fd1996684888487272ba43c780ef0e0609b41c98afd0192249c3ba902904021d0c28c92e1047d0e4e1c98ae901de199431b864f15a21af480083c71a12263a332d3210bca03e457682011dbe44421c9cae515d2174431d870301de48442888505042a028404e839315b208f411a807301ea1d1c8a58a39146233046a782730c62092408686648e8f0e7c1e1837f08862b82332cae90a22444440d8e9702c6282406a901115d90e4e57485d10c7614140778215014202741de888b147228c46608d4f04e618c4124911110360e4a077c05500f2015c03b805300ea04d464180ef15b2199457e874716021eec3b48af091170ef484c47bb877a08843c380471a1e42ca3b4c66515fa03bc56c83bd0e8e2c043c590711b0a1f8c27f82c515c91d1e0778ad90cca2bf438fc3bd00aa01e402b807700a601d43428af504421e1c49746658cca0424580466581de164e09a8ad900aa01e402b807700a601d464181af04262b84574844b1d6a2b92225c6390d2239bc46f43b5805e2bb2109c421076a441424841af80f201dc03a805700a61f8c7728703226504de0848afc81df03bc57e81090cc903be02a805700ea01dc03c8053026e2bd43c3813508962c0407781af19060dbc1098a3d081a23cc1be80d7073e1c7c3b4413781de035c0d7809d013e1c0c3c58593073e221451d8cf117c604dc07d8ad08e3f027404f839f0796221467a8ad088971c7c07780d7035e015403c805700ee014c03a809d013e112c57a836f147628f467888f3026e2b443a3837d07961da615f8ae08e8f1034222849115c11c7e1cf83c306fa1114570444b8e06035c04e809f110a28ec678813715a203ec65d906881df06bc38f8ad1078e1d1c5808bbb07062b84206844b089a12444ca8ce5230e222c578877f0e0603ba3a3c71f15a20f1c0d781350706103465c87e320e212aa38fc1af0e3e2b841e1899711091c7e1e5838084273f2c44041af87621da443f80a1035e) (ReplayFast.packedGroup 6 0x180c270857d076e0ce41a1941317e60bbc1ef9163103d0bbe177846b13ba005c46486b50abe206c60d8bf487bf00cc0018347068a24345de81a9097a139c82243b78066000c4428a3117de3be45198c631ade17446a78bcd11ea336426089ff11d22ef44cf89ad09da427c37783b58232459a1c9c87f1746221451d89e519ca19fc17f8361910a28cc6318bf9060f00cc001888514622f3447a81b914762794519909d13fe24345de899f12420c1c53c8b2517020b141b085d7210204748b5436198c617fc90984c10afe13b2183c033000622145188bcd11ea06e451d89e5213a27fc4cf8a3318c6336471385d11ade388c35e84c30af2084c27642ff96d22dd477c86bd049d0b9660e815284e7111480490952445054e01d8fdd02a621fc5d18fdd024e11ec13988d5079622147488a3b13ca232c22b82e513b62d348eb8b4884e7000c43f8ba3023e3f746d38885146628c451d8ce5133a279446589dd08da093c5c58b8116ea45c4618807b09ae060449f424f8006277477d8fd282a700ec1e5864f01fe514c029807f0702255420690ad09f6187431088730ad616542c3921118663a445a68b570c7e093c65c4125806618ec6b78124827b32fc0dc412587be4b2a03fc053270901ee2e986810c8a31d201dc3b1007500fe1a888770c9e00fa01dc03b00860d348668b1e80a70d4443b803f81fe1e3201dc04300762c8c322804300a600fc59880030796010c4aa80d7165200ec5918a65164a456c60e807b1fba26f477c8212807f00fc0218053007601fc4e58a331102049409e8b26824b010c5918691024904f60218b25026f47741c58cca824b010c59481251152290c0018b2314ca2c948ad86bf0d7a084a092cb2916460f9439187190282456c58f834328c101fe0218b291646049c653807f024a22a41f2814122b64dec58f41258d222c8a03fc03300062c8c53280b3164d00fe01f83cb06fe03c406b804300a62ca401f803b16460f2c1be8e7d221e01fc5eb8b2d0de230745928b311d723d341c38cd480ff000c5948b2314ca2c9c092807b137a353c5928fdd0d92084a03dcb23164e049480b4053807e0f2c1be837f046a08f407892b90e0e484201fc043007610bc58f8343007e42b40218445166210bc58f8443081a014c5248d2919ca22043bf85cd216e1292029d1e1164500fe0218445166242b42068b23007e2cb402988811466329c8f040538efe4b3441585cd0ffa129201fcb291bca1bc4524915b122900ee02183cb0c9e03fca299385164a25541c08b1f081a0b9c8568b31068617ac27d8b270c3a18842ec887301f219fc2ca8587046a22b46198b2922ba2922001c003159209cc556803f00760ec41d9807e807700fc001803b159100fe55a803f1462353c0018ac90c7e04f201fc0031592403c55a403d86a2054a01dc3a71549000e01d8ab500a6353c001908d1561000e0018ac1153e0e7c0298d4f179a2ad401e803b007e1af47a8863480a709cc556800315821e6443d8053154a0bfc6514053956a1af41398aad00062b043cc887b007e014c55886392216274c4bf807b026e45ea03dc033156226f455a85d10c724bf435e827313be290c03d8a53007e2b343488ba1202630ec71388ad0dca15dc54442ff84e6235c5564053956a1af40018ac10f3221ec01e803f2072014c54e427399c22ad209ec03b007e0bfa09bc39f13cd01fe55080431539003e3a4874d10ea1c243838d2901ea0e0a003c3c900ee1e8c11d90ad101a3e02001c0031569001686e82391de1000e09e830715721764139803d007600fc36386351396273c4a28c63194e2ff451d8ceb158a000c56487850f022a8455e87050ff2469c7518aa515620014566813711aa452c1dc8aac800b18ec2ec803b007e1a2453b8a7b06c222b2001c03f007a0c1c55c85d900761b1c31a89cf17fa33ac4e5899d194e01fc00380050006294c0848acd0d06197432f83931e7222b43f887ef0306003a1c9c3071572176401d803f0d8e18d44e78bfd02122b3401e8ceb139626746538a53057d04f61838ab90bb200f401d8a53007e04f456686c70c6a272c4e78ca7133a2ff468987610dee0afe01986831e7222b432e865f05ae15d40c191d4827b04f40848ac8844f138440f413d860e2ae42ec803b007e298c558813d057e18dc139803d007e344c3b08abd0dda13fc1138bac827b0c1c55c85d902790c1e01d803f060e2b2431f86bd0c66251451d8881060e2b2431f803f00761af431989451476375c55e803d139e2ff46758ac50ff21c1413987851542469c5458aa4860f1d3c00a8273007a00fc35e8307139e274c5fe897f19d62b141c98a9d19aa190422b803d007600fc78d904f154a0fbc14543938ca23a1c6708aac860f1af401d803f0c66190454e8fd51a922ab2139c2730f562b2217fc6bd0c650afe50089451d8509ce31f874f10fe004455c85d90efe04f609e914884cb21cc121c7090e0e4542113c873157a1d143a4822701f218e4558422790de173c31b8abd046a2a9431f8ac914fe1fe41cf8ac513ce1bdc19d91b083530d140d442138066353c8b4811917de232c4ee838f22b106be15c82b102de05942ab8072813f1fec08488d501462d0c45e8c7111aa1fec08485cd026e2e4404f8b2f0f5e49a209bc70522e9027e110809f021223547fd8b73183a)) (q (ReplayFast.packedGroup 6 0x2764524865f0cba3a443c6490188820a7a47bc3e9053d191e0848b7917022ce458783a511ee2d6c22f81a91dc21084094864691ef0e94377847b22a61d7459241a994f22e043fa8b388007000c0d442138006084a019c033177d23ae01991d491d300cc7fa428f800600cc14740b3800600cc05948e7800600cc6e848e5800600cc7a2475d80061d72471c00300662a0a242c03309091396019800309c90bd6019800305e9169e00185a691bf00cc0018bdc8edf00cc001876e9173000c01989868ecf000c01987669147000c4944899800600cc721488b806628a227bc003006613da421c003006639c2312c0330006189240bc0030066478a3fac00300663e6a3ddc003006626623c6c0331c0d0066019801888a700cc2294225806608923b4c0030066462a246c03309191d4e00189c88e8f00cc8214031800600c239fc03300061d4a391c0331cb10fc6001803307e11c7e0018f9885a3000c16846c9800600cc47b46798066000ca3346658066000c4d4460b8066000c96c45f98066000c53745eb800647da2f0c003006617e22dec0332595164e01992c88b1f000c0198fbc8b0700cc0018bc88af3000c0198fe68aef000c2f045698006498a29bc00300663082283c00300662f4a277c033176d13b6001908089c7000c82544d78066416a03ec033000601f2261c0330006426a25ec00300664382256c003127d1296001803309c5124e00191028923000c0198ff6890f000c472445180062faa225c03300064072221c00311c511060018bd887fb000c0198bbc87df000c019890c87d300cc00189fe87cb000c01988e887bf000c0198902810b000c0198084864f00cc47342fd8066241202fc03300bd0bc6019890085bb00cc5ed429f806636ca105c03315fd079e0198003095906160018033053d044e0198bfa819721ec00a887110de21b432681e7064e061406581130cfe185c30d84f1020202340398ecb055e08c488a936c822721ec178818503d200544388d2d0c9a079c19381130196354c24f82dd161e431c1058d5485bb21ec178818503d2079c35e8d551c92082e40d820b051507a6a1d8f04819721ec00a864d03ce0c9c0c2811305e221c443687b107a2228c0f49161252648ec7658d7d019608dc22882dd0702211c5eb861524f107a643d80150c9a06140f3832710de185c30d84f1020202340398ecb0282420c85b828a82271a7c12681131e0d0616084887b002a0bc417e826f0f62079c0f4849f088e06145ad943b1d220a2c493820a830b00cc001842108be19344378ce114f22c3c7cd81dd03090bf643d801505fa4a4c0f3869f224a0a2c158886d07e60f7c40d91a30cce36c46cb42fd90de21ec00a864d0c360bc40f3887102124494145820b234605cc9dd8e3485e321ec00a864d064e21c443782f107ca449414592df05fa186c5fb8c770f563a2a17ec1e710f60054326832705e20f94892828b25be21c45f982fd08de005c22b886d2526322c52f43e590f6136c00a432790de1a7467442f190f622e400a41e790f6005432681e707de21ec339943b19c2513a0f3c87b002a525c22084ab0f56193439f810910de079c0f48fd5224a370c17883250cfe0fa430b432589260ed2178c7ab10f60054326887110da025c2e5850704d23cec8d582f10a6e13c40ba82ad1fe60c9a178c5cb0a1e16f40ba885d05d20c9a0f3c7ab10f60054326873f00da01c443882f10666235c8a98051224a0a2c96f8bf303ce0c9400b85cb1ace2182178c87b002a525c22084ab0f563004326886f07ca29244f886730d6a4dd49bb83fd0c3a138439587832876117c46482f121d10ff639f806d10de470c63b8d930cfa0ff48ed86150b5a14da1f2c87110de22a4455867f081a510c1f2861a8883042443d93fc87df0f3404c43e993564c02105c87b002a21c4437886d240e0fcc555934302da2fdc0d0820a87cb31dc5fb43df90e221b43ef87e11d9634342b491a2876f235c3d583cd10e221b49089479215a01cc465941f033631ea1dac033000629e459c8b2516b61d9c5c043938066000c59e904715022d7c594860b17250d86217905485ff317c45442ef8cd6161c8a342e5887646bc3b6420786862d5205dc7af0a6d02de019800313060d0c5e28e9108ca3b6447a81b90b563fdc04280bb016e257c4dd8f0107da0b248654153840e03c4383824080ff21fc442918726c500ee0a9803b0c9e17ac220807e807700cc00181530076010c1e5812708f621fc5d182e5110a28cc5188a3b18c62f344f282ef05fe512c9158ef906c223d437e839316ea1af445786970d2a20842fc893f0fe90e4e0198003179a23d477c8d4f19b22fbc2e88d6f0dfe1bdc474890d135a0ed44714361a896353c43f8ba3060f21a435e8cd5071e18ba17fc87f1746221451d89e51466329c672847b05fe0c1c1a18361081a10bc4568b5685df21fc5d18885147627945198ca719ca11ec177840d215a10bc2ac839305fe22b474e83068727221451989830cfe504c1a184651d220fa435a81570cf10bbe43f8ba3110a28ec4f28ce508f60e4c1778b6905fe1af46b288cb2826115c1a68bf310be0bf42028bf502ea37042778a9885df21fc5d1847b07260d8417780d706fe0e141a6834f06a2210c3fc910e85df21fca258ba3110a28c45f78ef91466318c6b785d11a9e) (ReplayFast.packedGroup 6 0xace3f38018839b070c25781cd0d6a0acc3ca8c9485670e7c2f282b307b2470a159cc0108f617948e1862326d611741278b91172e2d0c3ae8b2e849f4b3473a421188e200440b985e50ac217c48e6929305623f620b3c4ab11510046108817302ce4f2c1588d9306aa46ac238893d23e600444368d0d0fb500460b981671b261a7c1aa93cb235611c412788d904220ac449e82e323e6179433e88790e161f44008885a849f05cc0b38d930d3e4f2c1aa91ab08e20844158893d086e072c22b85e50196161406a80d7119608cea1d8ce10351059e10883550bca073c0e6866902ce17c2108c35502e602542f29471039e102c66482110466032c43c42338bca0d5404a9471039e19a42f8856500de05cc2058cc904224cdc67f86b50c3e185c43c8637046610340348173202a333c07f887d093e0acc4558a4919ca3f8456f42338c9e36920bbcb9f1bca2e42034c173012a17941198069049e0d541c891ab081621b494993cb0be207340b3856519921624101817682cf05cc20291ab0ab238440b38072849f093c3fc8bd7038a0ac4949424f89f21c1c010823300d205cc0498c87069a093c16793ca849f38146d4824e859f008404985e525260af42f8861f23fe155496d81a125be1152119c17301261794065894704664a4c9e585f1039e0b3c30f83910aaa158403982bd034247fa1c8c9471aba3322167c5e509f2357499b4233819605cc2f2823309f20d546ae93e9235508ce2f280cb128e05cc11991ab10ea0d3470287a7049f14743a582eb1a0d08ce2f281cf0f4a093a034c173039e4f2c2f282cf00d2093c00881cf02e64f2c16792b500d305cc0e793cb0396179403493e909f21fe41aa823301a90b3e0b981cf1b264f2c2f2861522c6093e04a8e0523e21c1ca3841fda02205d433d41418282495415881750a6104ae454913f02231fb43f5829e813b3f7c9d48b2e80cf17945fb4035872218c2009c1090026019c1448111024e019c084801301963f7443d81fd14e22d745b08fbf0bb200d45ac86391146027453d8b350f1a035c1e98c272342103445686530f5629344f28eee806b032c009810903fa3efc43d8b61022221bc3288035166a0ceca4b812b16be2c8411083a30f063f8c51b85a7059e22420fecce100cd00d608886510212032c438886f006904460098109093e019c0658fdd10f621fc0fe8099022233843418b61049e2cd20fec01300ce3384585411180ce032c009809906b23f74341806a813333845ae406b8bb2045c670864123ba29c448140678026032c6f14035a39203fc0fe914c80273f5400980cb1fba00d459c83cd11ae3a44465828b08ae10bc1fb8e7a806b004c58781091702032c630887b16f62ddc1ac83a5006a318c65391bb1d322da4a4b864d0c8d00d6065801316ee40fc145887b16f63f744658f2b118e115c5be881b10be3dec13588d70f5600d48a98c7f066a14d44304035802621ec5bd80cb02122e047ee88c716ee40fc145881b1196115c438886d1e562df4784833b06b2318423d8b2514aa301c5bc82211122109c2d340138212004c088809927c6042443d8b990bb20cec4fb89cb18c646ec5ba94971fda2e4a009c0cb00d6044400990c101320cec7ee91b308f621fc46880351386046c08c89dd07de110c37d856e802702640658fdd00d6225c0098637006a046c4ee8d0107de23ec26d804b292e21bc7ea8b051626264451b8950806b0264035811111a2176419d8871207e0a2c0338943122a2584524803480cf17640658fdd00ce272c54b863480cf1764438806691a31a0c088489780d6004c04c81110bb20cec1ac80cb1fba21c44378127022e0e94748889711a20a2c31b867f0f1245547c784570dde4ac2468c09900d6044423d80cb1fba21fc12748978bb218bc50489cb13a626ec4bf87590731093e19d85d91e560e94093864113ee15bc86b89cb0dde329c4ce82be80d704442ec80cb1fba21c4341903f0516093c320806b1c59093e43d8fd51629089e4f1824e813b02742ec90c1067646cc2b788a3196a1bec2218ef913ba0fba009c0cb0212369c04c81110bb20cec1ac847b1fba21ec3d58fd526b240fc14580131e5615bc377822717d22db45b880492161089e9ac80cb0212369c4518b0d162e2c4c1138e228adf176466589bb122a11b44e589e113ee093a088c099019604247ee81111b4e2dac5f483b79faa2c42088c0990212032c5c5887b170a11ec7ee864d292e2e0c3778fd522a623445888b270eba19041298e0b23350266065809916760f3444b80cb01322dac31c81091b4e047c59d83cd171621ec5c28fdd1faa0edc5888b831f0e1bbc9e740998ade032c7ee80990222231a04cc0cb02120f3404c864d1b4e3f542ec8871163627dc66589cb174e267421792048223032c7ee8111085e4342088c92f10360f3404c864d0c6e235c43d887110da507c1be80d7127e044430387e3014239f43ed4111879a02643268fd50bb22c344938110927f11743038c92925f0f343d588d710e221b49089479215a01cc6f88cd3096524a622183ee924f1a0c0658fdd10da2496653899d1b0115be06581091fba21ec5a28b3f0d0617647ea8b0713ee19044e58c271412332c860899d13c6209c23683e50cba37ec4dc856e890f121c49a490d9672176459d490599c62dea481cc270f1b))) (q (q (ReplayFast.packedGroup 6 0x13c433f929310ca0d5414b414d96f22dec48282530299040e17e896681df02ac08180d701dd040e3d784e1074e090c5bc812702062dec4828781110628cc67c872f042a03bc65583630cfe053412492d506623bc463e8b80829b0e9c3c0888314622f3451c8bfd06761d8499e8395053a3d8c2d481b720f224841f741038ad6186c33f84fb020601cc778819f170228d492883d5021a3b845ad41038f3a013c081829507aa2d6c198829305d2356442e85190d5d040e27883a70ad6097c12e82490f3a013c18c8045002e2d6c81e814d03a606f406a83551696339c30c40fd9cc6220a077c27716f60cec1d387af009e13c427d856b01de01cc19880fd0c3603cc981825d0e1e040a07ec4fb06760e9c077807304ee2dec12187af09e203f4409943316ee06a47648b5a8633144c18c41a9808a172c93440fd8cfe0cc419d835917020f640d4853316b6103420b80751be62d2c12e82db06aa4632077c0fd195619fc354819f170228d4299842101dd09de19d83a704861ebc27d8b790f0215bc03980fd19561aa40cf8b81146a300c077c3d516b502ae19d83a704862de42b5861d01ae145c13b87af009e462405584d901de0d2213bc33b074e090c5bc856b0c3a035c28b804f0c2e3cd413b91890a82163403983310ade1e045bd85111ac645422b7c331009e0e9c19d8883146628c467d8bcd06d208546f9829316b6092456d4517964a0b863c3822118dd09de2b5861d01ae0cec1d3824316f2049c3bf87af0f2a2c945bd890504a6088451b8fe3185a25444bb89fb125609dc5f6829d1c1e012c0db85a90a2d090e2b584ff04861e845d64297a40a2dda14ac29505c20a5a2b2c423258e32e229ec67f17c91476110833b07460d944df8cfb0fe2169a1e9c3d313e50ede34b88f68133004c7d3405580aa2dac0098fa70b7d015604c887f00a902665bb8fdd0bde2e2c6d38099164e29f428e8b3b0ece2fa41db8b5c8a3b3f740098d4916ba07ae3d58c3c813316fc04c801307ae321204cc0991b4e07aa28bc8fb07dd02665bb851d07ae02621e8c013015907ae00983d116d602b428b8b3b07a22dac08487ad11ae2e2c5ae84211b36293c47983db162207ac7c143db80260f6c450451d802621fc4a08d228a2f004c1e88c9b16d50f461e88b11002651b21e8c3d102122e2a1e8c51d16760f447678b8487a3147459d80131fba17bc08f853d07a2145c5c186ef1c7227844fc8e5316b914f60098f208a3b21fc28e80551715147628e91ad16ed147600989c1149227e46cd8b5c8a2f145c28e88d716b914d66b28b768a57295492145259e562e1a28bc5170b7d14766708b768a2f004c43f80550f3e30f459d80131a561c045b58da716222ddc7ee8be8889b0d3453941a3834611341bf403590d230a46a7803489bf197c4ce89ca89bb31c49b2447598720fba22ec4ff0a7a15042d78349237a2eb2167c2cf0a99051e27f8a930f121e948de86210456051a22ac1b30cbd00163d486a91976001221bc0f90c3d0fde29580f887b301c466643cd8e0a37aa1c8c34f1ca90c96046861a863f40f406a42e3812e21e457d847482a303fc1e7864f009e35a4947815085b31c3492642cf93620ff209cc5010271051e0a3805084671c0c0098eba843b4c842f28b8b20ba206c836421790e63ac407c42118f4243720f1cb131f2239420e6c64f0c410526383870901e1050e1159074827320343a640cb843a109c77940c7845a0faa034cdd71b7500462f2809302e601a4008802102860844063834d190e115c0e793e91b264f2c33e91db0cfe1a7c21b84dd0a6221e416d8013212e0e7c24f81e30291031e1088011004205cc2f280c70d3e17c46c98bc10aaa0b3c96d88131181031e10881430022008403481730126073406386b5039e321c43a80cb063a19cc463837704c61e4c64740c782e608440e680cb028601a40088021012a17946c9867d23b619fc35089ab09ba04e4063865103da074422b88c9277e206c3c98f96818f179430e80d70466032c33980c70f2647ea09cc1210ca204e46918ec5064907360e68211802217946b085610e2217c494982b1285a0bac8ff41cd828601a4008802102e6024c2f28ba9029207346438457039e4fa46c991db0cfe127c0f1c4ab02ce39d4524877f19ca221403f8ac7231243a20e6c069028605245d4801102e602542f28339039a1ad4837943b1b2619f433f89ab02ce29244b68ce5248a221431b8ac30c3a117c06b87ba839b231c339881b038721c443a85111f6105268538ade82870044010806902e6024c2f28471202a0844643887510e205246c993cb23b619fc34f869d1fb20b64517814303a6078c10b8637039a19340e192d3013a0a4482b877310364b4418f42df97360e9c5a041cd8c6e074c1cf864d0387070c0b38a49149a33944f28885214e1b920e1cb9f20de2e044428d0913a9050e23881730292364c34e8fd927960b6410880950bca19f44d58431002200840498c8710e221d40e884af019e04e60a181390c3905261088471202a004401081730bca070c0e685f11782155430f8617059e4b7c7ec806d05b237340a484ae839b0044010821108e205cc0498c8710e221d480a80690bca19fc34f92930d421a7433382c308623f6416f82d905c6073457d8ed123850b8e30784df249a1494290851710b9) (ReplayFast.packedGroup 6 0x5402a86b90ba6400c01c80131196303c973828907a64e0201cc5ef0412005402a9003081a034c348816700621ae4119826f1196217c1a684571b1610141588105247900c606985ef04120054369806b0f56015435c8691002630f446b8fd5224a4d6414588c71196206c22b907306660cb401888a920061f8c2068859019a17342e584a90072005a018c6b913ba17bc9ac85d3149229344e08c2713ca0c3c61a90e7213a1bbc7b0803107dd033645481670fc63c9c42c85cd0b9601cc00b816503a2101409080cc81a708243d585ef002a015445286ab0026034c13b8c3d11ae090c106828b0c6e1ae42e98691118e232c40d845720e60ccc19684a9093a3d0c9088073060e1f8c79c86071486035c4cd8e6b034d0c1e884885881a701ac10487ab0bde005402a86b9060e08cc13780d31f46231c4658673069a206c22b946f0ff21c1432d8f091f9a0adc19b40d38bde005402a86b9002629fc0098fa3119619cc42f834d08ae51bc6038d4309e60dd40698404860f1eac2f7801500aa1ae40099101216219ca14acec916bd0a263778421084e2c8419d83a3044226ec2d34209837a0a54144879900d617bc348801308b23f548929359051600bc02a820920c212ac0b38d5f14922704613841f118e0c1c52b42098a0a144c288830b0fc612ac9108d791056098c385820923290c2e8098d5e852b0a243cc806b0bde004c381827708b206f4463881b0ee61dd428d902885131e6403588a50bde1a4400982890e0611640de83b51f4618e44e2802f139601544638f411c890a263cc806b037a1d3c45285ef0d22004c43f8459076a0e4c7d186390ba200bc02a830b1c8a477428289c320c212ac0b390352302181c52480df233a1682035c06b0bde0a2401780550d721ec43489153066a235c31b8d3d20e501ae035801328da08ca035c5ef00d600bc144c28b037a3a42035c01313f2015435c801328da1a447648b0b00d62d6a119c3590d2206f447784e91ced01de03b8e9f09fa42b2106c01311ae422a0f6c19b03d903268378d8d052a083422c8b4516ea03245c98a911faa2c6c5c0940920de08cc598821d8c7a3a6c246420d8f56004c5c0820d168a30f4144420d852a2dd48528b81002a08346d380550ba603245c98b990dde0d6410e8b31286a1e0c72584e7061a2dd45488b1b0b8203941ce89bd1aa230a46a78509246a1892186c8cb1faa25ea185c9cb18c6388c30084e710850b860b78404852f1b344ee83fc852b004c7d3849e85273b7c3ba41478bc20a7a098c59f07d21eda064c13101922d140a3940916ea2e048379051043a127c7ea8b1b1a423a3c5f4421d8026215a0a3c1310f4a193410e41318026051c329813116ce3b245c5801514b234a40d441479702004c58d849f20de09dc326801516ea051c5f48d25168909de0098cee828f19fc6d3864d028d0996186946884bb1c1c267874484af0d3c39a424391ae004c65b9124837b06f40568fdd002a00bc1458459224a08ce00989f8837b0264056417992b60ff2056c0ad1fb902d606f80e7120102b6a1d8013015a0a2c05a87ad02f2008c85c830b12ee2b6c5e28249103635e49928377284105e605a87ad015a0a2ca1d801507b605e485c830b13261af48834179816a00540a0c013193502d6056828b068650ec8439125004600549ba8e3f12ee329c4c185e508b61ad485440ad802650ec01781410bca05e49ba8793004642e419d80ad07b602d414240ada17202b43c9943b0026421c0de8f7d046506f61d0833b0842117c9bb84ab0ede00a455f4179a876117c009802f276a05062f280110d6a0aec8d1858500e21ffc2fd8bf502f205040ba867f217246ac6cd8457149225e41468ddf021a3972056c0130f563f7405681bd051502b61f18d6d287602b4a10845b0f56004c43f83430486421c6ed90b907420c2c12e897713264dd476c8e31037233744e1825707de1fd449086bd1d6e41e2121c0ad284250ec20887ab00260ea412e937514a238fc18d89770486216a12ec3e30e1635e462b82490942406c617897704871f8c7e740ad9fba1eac00980ad2172226c011864d002902b6a1d845f015a1eac00983591022455c9ba889d1e620f72056d43b1fba02b4145845b00261ecc3d583d1002a0f043818c47123e232440d946b0a42227a056cfdd002602b401741bd988600ba0dbc78509ee221a05fc3cb22bd019e2f2869f201205b48db80bf00cd05ee3538ef10d3e4b6c0bd8de6835313fc1328ea2829b1a9c778869f055e451a07ec3bd05c1011e31f8046815721cc30d407f84d6415c41787da80a72abc519404790fe2b1c5d186370ad6011c561929f00a600ec07f861d0cfe2d6c27084ff09f613c45bc80ab170203bc59293b300fe28cc10a8ca722624502077c04f079e2a54306407f96f22d6c1d6826d0f0e01fc5198cf9194e1cbc3998cc30dda42443f18b4b24aa20248988e7d182902ae5bc856b01fe1874270929f216a3c1c7788383278e49b410a82db164a4ecc3c38a3319f21cbc37685b92121011e2b5835906760e9c1218b7901de2c9428b87870442035c0238b811e0e02ac65580fd1de21aa43769091100e3c3c49d4047824e0cec1d3824301de2c945bc8517029a01fc519899d19f21e1c1108ef3081a035c2b585f5008e2d2c5be870b105602ac65580fd07e6)) (q (ReplayFast.packedGroup 6 0x44fc46f42ef94420ae440d844d1d41083e02a8b890f020b2c4418cb314722ff45198ca714fa466c0408f69169a237c361885e80633f7401887130ff64bba018c535170a01545c4819717061e0414d8203041e0ae45a682af1de200c46568b5c806301545c4803116761fec460840d05de0e7c1e2838101fe2c42177c45b00aa2e244418a3313060d0c1f341978e26008402a8b8909262d3415c8f271c2210340cb880309d20bbc0388501086e3f0c40f8b3b042a1dfc779449389262e2c3fc8589029a08d4126850120cd16260a59124892701545c482cb0b1228cc24988828b130b2c02a8b890a6a2e1438980811676124c4418a31179a1fe46a280af164d15be653855391b6237a249c535170a01545c484930f022c9c0a58b828a6b2ddc66b85530a6a2d322a9c82b1441154602a8047171115161a18465059601545c48e91110a14863618a31179a145e47a860a8a1322642119134886f4954280874b046a0dec21b43c181f237e41e0432581f237e419241fb884222e419d81fa89ef17744dd44e9a8ba16e2260c33b11e912ce51c8bfd112512c61298b84835f0b2c02a88831711015e15b82b1035e005c2a9913d00ad12a602a897117111296237902489472ddc02a8b8916220ca47a88f84892701545c487850f0e2e1420fc1631705103e0b4840487b71fbc16e4077879201da1e9c007164d0e5e02a8b890596221467288a514fa369c1bb430f81f232f419242cb80aa0b2c5c443098dde2a1c46f4151808603be32780ef02a10bd611d830f144507e60fc8345072906d61e787a9272901f60c687228063103c19e83e300aa2e241dc847b0612387c7248cdd0062122c24481ad05ea245c0da8a3319f6260c1b3807d27c2076c0ee8c4e836b01545c483e308f60c2470f840f0772392466e803109160e5c4424031881e0cf44ca899312da260c1b383e727c20bec0da80b1030200c21cbc6dd1c922d32189cb85146633ec653833b072e397c02a8b8914622f3419d88f512e228cc6538d9f18c617bc53e83d304aa32cc1fe8313214612921e9ca7d00aa2e245188bcd067623d44b88a33194e367c631829d196617bc1f483fd07be0a7c18989231b7a22a4851857f1daa04721cbc0550c8a2e221a7c03b16210b2e1d383b3075a2cec588803b16b90a2608d839703762612121c3531be908165ba8b731b5e2d620e7c0150191058e3c787031a3e1fe410284ff1d3e1e3c38183d3175a193c32686371b0a085468f87e3101634a41a7816310e2073c1218fdd059610147488288859706640ca81428487073c3c787031a3e058c43882051a520d3c27f8e9f0296361495a917d2092050c35a8f9d01ee066c15e85111196362c1218335096a09fc41e86ae839f1e3c3818d1f02c621c46948ae7040a052c27f8e9f07a62eb432792b51b0a115c165814301ee144492683db1f16159c0e7904887b74e8489e841e85971a847fe41638f1e1c0c68f82051a520f4c5d6864d09fe3a7c4058ae70296193c31b92b50fc621e4569849307b6144c288858b019e03dc0b183550596050c33f819f093a115c7f58fb525a2221224ec6d303a1124e102878f09fe36143818d1f28d6128c41f8be087b73a5c96e434f834247cc0a142058f1e1c0c1e98bad0c9e193431b84ff1b0a085468f87e310162b9c69487f9069e08d4101820507b6107e20f861f23e646ba20fcc77227610221eec6b51fba4a4c82443dba24a4fec144434f8f1e1c0c68f87f91a522b9c40583d3175a193c32686370fc613fc81586710202474c30f867f23e606648d48feb069e29244548c1287b3154415e43d390de08ac27f92b50f1e361487d8e7f1fd24442144cb5516662d5c5a98b4b161229b4144414b8e12052a1e8c82b10b90f0607c86170c3613ec07b8072864b03e4192406791f21a7c033835520750efe6728267044d0e8619a882b1d9a06740e1859c87370cd42588c91252e070474b41c59466267465386831e721ee40d540678d3e019c45a81c486ef278c5248efb0dc622a445684930af616f21bacb9f1bda2c6a1a7cce5110a3f840ce8fc48353193c0d442e588760d343b682e528060664101839a8693515ca3d431386261a2c3448a7505b90c4e53e8b6b0d320b72187c14926550c361d6845f24ce3522185c33b09810c1e30f80d712ad0a2687783bf146628ec65c88af194e3dc44f284271046208400d82d084ef1514343865c84d30f5479242679476279470c40a391aa028a121c4af10a212ca119c781144a0b3413e420d837a35220d3c1a716b5006e34a801a834f00545ac864d16c21af4748828b002617b41cf820d0326217c07c81a6841b00545ac801328da2c2c32086bd14e234044ee88c703263d841f48d5716be08346538f6913de466c14f420d822e25dc4e5829d04131d6c7e341a796c22c0c1458b21002a2d641ac8209041a2d7c28e8427034d0836009879f234908260de9126834f0e8c377875c82c3117c45c415f8e1e1c34078942e81a7099c1348313062a2882066cf2b162d02f62708e5a807302c40c0815e8063058449883fc802b17bc104801500aa1ae4748803101a608242f7801500aa1ae42e98691051600e45248a43149a266c4f288c711962774607865d0cbe4b9c2d281b30dde0ff448a8931017a057c02d817f00d704c437340398062034c03582090bde) (ReplayFast.packedGroup 6 0x19c51080f920c9071e03983f300ce01cc43a92f50d6202aa033c0671ffd048e07c81230ca2464c0e3406788ae004c2f2858500ce03240de88ca8157193405541c781f219440e342438e26090a20fd25525210ee65248a4d184e27948ee8d86872f3dbc0394297a3060a5a145c28b16a90e0645f807886af01fca28887508050cc61dc8ab685db0cc417640798c3e01e4280874304990d3e16e873886531b8c316859b11cd0c5e21083b91b5e221465c86970d2a33943f685f905ba4afc230811486271c4c6fb42e589de0d0427b42cb8aca0fa41658efb19b60a7a165c679258a3c5a05bc64518ea2a6c2eb8490806300c42df400999ba0d0c05b80090921096622d92671c9107c620892651195065e45f873d2511059632790da824321943909224817f03fc9e34083a55213aa031c7072405015647c88b3193e0ac47784031817e2cec02a8b89059615444428a31179a130402a806317162e241658551110a28cc65380bf167600c47b48a7d170e006c8ec805f13720b7451d89e5022a020c36192ac822b08a436083fc806302fc59d8063171601545c482cb032e2e143698551110a28cc0408b4d14762794653847b14fa1ecc7b482e504b222ac206842705fa0b7450e80311d960bbc0f88c17056e0c4c1fe84bd0c161664681812708ae045400b81d302ca04840e841f180aa2e240cb806317160b2c2a888850f6602fc59d8a3305ca29f46538f6904b222ac21382fd143a0bbc18981f085df1b0c49688c683e300c43e78197017e2cec0318b8b00aa2e241658551110a28cc0408b4d0ffa29f41728ca71ed20964455842705ba0bbc6d381f10cfe1ecc51d89e508f60ff425e860b0b32049c22b924f223e3f62018ca7d05ca01540318b8b17120b2c0cb8b850da615444428a33194e02fc59d8081169a3da412c88ab084e0b7420682ef1b4e00c4415870b0f6628ec4f28a31179a48843ec87db00ae12a419d88f507fa182c2cc8d0308ae2bbc08a81d3080a074426a8871021a27b43be425980c60bbc6d380bf16762e2c02a8b890596065c5c28551110a28cc65382592336107a12cc0bf1676018c5c5805517120b2c0cb8b850da615444428a3301022d34385882b0fc61f645188bcd05de369c01887db0952015c91088a705ca329c7b487b31476279467d8a7d05e20b74475894f06260ff430585991a06115c57781d31cda0744110821b021a096414e43139fba2772177c2e5017e2cec0318b8b00aa2e241658551110a28cc6538f69147627945188bcd14fa099c45488ad213a0b5c16e84c107f90b960318b8b00aa2e241658551110a28cc51d89e5194e1a54454857b1fba1b8a114ca33194e079c463416f9ec20ff2031cb7719ae3f747488b4d195a018a08acf2706aa1014201816f056e2bba031c11511aa10d43b680631dda33dc6cc8356832f065c5c582291fba10d4776852485431d7c3b186f90a1508a61508b830dde01545c48781017e2cec5a6833d04522dac322811f00aa494c5c442a18452065c5c580bf169a1d3c89287a9211e23544058335022a028441c8d1d062e31c40398bf1118508a60cb8cad1715065e02a8b89017e2cec53e8197146628e46538bfd1ed232cc1148b8323363d8446f422984522dac3d084ff103e2e1c7ee8f2a832f01545c48047032d08a602a8b89059642643a780bf06262cea104c2d7131226d4215805b031210720f8c03101f106be217834d07060dfc1e48240817f02fc5c281af171601545c482cb069e22145188d4f179a0d6423d8b771fba22bc6b28397169a514c5888209094502fe05f8b8710561c2c3a781af171601545c482cb069e2214672835908f629f42a28b4d069a10bc7ee90f9072e0ddc42f845728a619fc2268bc71a96015c78a8f770fb234e40378def0202443c89841af817e083c5c340bf96ee1ecc11480551712011c5c582cb110a28cc05f82ef0efe2ddc0d7870302c627145b541af817e0bbc1c0832900aa2e240238b8b059622145188d4f179a28cc65387b30efe2ddc5c181670f0e37946d38b27081a0f240e48fdd19aa22bc7a58249094502fe02a8b89008e2ddc3d9835908f629f40d78b83110228cc5188cf9194e2f346a782a117160b2c0b38de50e6e10dc20c8da70d2e103410a80bf0e460ca41a186fd073207c424941af835e2e2c150cb770f6608a66b282e5169906be38b80551712011c5bb835914fa0b2c0d78a33147228c46538bcd1a9e1064258826d07923c7411d8b4d068644fc1e986fd05fa252c11484930dfe3164150811f03fe25f412a88bf14b62e12249d13f07a60a7c1a18753092512c602a8b89059606bc5188bcd164e00ec19484e910d2047c1cc8163096113a602a8b8900762c440d78a311a9e2ddc7ee8f8489271afc89f83d30ed110de3f682d31971106634a87eb1ce90f4e3f6841919710e0602a803b17110d3e02a8b890c960d3a172c8d500c632b417242ef80aa2e245c287810f0a0f4c5c1420f888a3bb20cbc05517120b2c442417b8d5205ea018c03108ae402c02a85350042065c389887d20f9065e29a8b850062115c5a684931706065c5c58cad08e5065e02a8b890f0229f416588cb11061b0c3608a331472329c5fe913f0add00c629a8b8500aa2e2453e819717061e040188b8b0596220c5198a39194e2ff4659820f16760bbc5a688db0e3a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f62064c3e5143d02960088b9f1702011c8378fa10c59019e32485ff0c02038c40b40558f02059459e4011821203240de8010803b309c1bb401586e646e2009c87502bd004686880550212032400a8067002600447d38b228023015408480c9002a0044009801d1f4e2dba04cc24b125100be47188ae803b033c1d181090192005402a833b002200741298099005e047c9d189bb12ee3f5426940998132015606780550022069c0524067819e0d6402a8013021a00bc018812328762d64055806682470434469804920fe073a086c64d021a032400e80550246004409f412380260f5c635410d819e015400884db034d033e08480c9002a004c067810d1f4e2cda086c01303d5033e02a8011166a07a4018805500222d8400e8f2d16c502b610193c8814f051489c405582120834064402382f20a8a008c01d0022043425580a4802301540b180230062015405680110bca1e4c00980a70e1a323464b924c814f02b405380550022004c00e87930bca4164067801702ea3e747b640cf812e0b8c43a870d02ea0982053c09900a9008e0a081090192029c4548a49004611ec0914023804602b400e826f07260cec06783b48247007408480c9014e22a452689e50f261ae47578f6113ba206c09188d71dd618dc6fd90730b860ccc42c88190ada04c2091c0230212032475786b9014e02b400e826f02462d8a0a0c01d0046042406480a70cae1e4c0568055002640e42968ec9166a1ae475781238676295c1da40a782121a0c0644023814e008c06440c596b627dc58540ad80aa050402a8ea50f36015400e8013015a179400882851efa1c0c5698f2f0bd20d52056c05512160424064801d006204342558f391492309c0568b3913ee2c1a056c05512160424064801d006212ac79c80c504922924056879b00260cec6f185d9122a1bb479e40c5803a032401884ab1e7202b406240cf984e033a062ca4912f2111c46580c506764e02086c16300a9033e2ec89f7122a1bc458b405580aa0054052c10901910156067801d16e200bc018811f16d2116459b833b02123f540648f1126b22c344898e2d057627ac4e5401d80aa00bc01881090192005453a810d08f6012459180a502462db400e8b3726fe0cec1d1851d0852109c2d38cf9194e08bc2f189ef00be06fa091c1090192005402a810d0092004c38287f90246206c3ed83130562349411f8c0682470424064801500aa00bc79440a580aa00bc08480c9002a3c4442f80550212032400a8b6f021a0124052809304c62da4017870b0062004c3cc8292814b1c2c02a802f00261e64052870b056e48847d485ba803b0424064801500aa0434024802f069a10bc7c4941f1cfa14c42018361020a065400f801d01e1043608480c9002a0154067c34b16b102ae3408b5880cf51b4477405580aa206c03385e502464bb46c4406780aa206c00985850156019c0ba921480cf004c0338585019d019e03380ab002630641ff810d24ae201c091c055103603240de88c6821b004c60c834d015613c430f8617032a3ab2055c0130b0a015403380ab18320d3408687cb0f92101c17591f3024613d427c80731fb209140d08c17105e20f4420883b0c3609ac44e85271b21048e30f861703423ab2086c0130b0a019c02a80ab019f033c0fe8bd6819f3f7469e8054818b38341cc8ee716b502ae1aa87d320f9022e3ec8bb50aae3cd40394055838e02ac1ff835510ea004c0338a2103fa0adc15880f900aa1f645da85570aba01cc0458f350ca2033c36981d1033e066c30f4055838e02ac1ff83f506aa21d40098067144207f415b80f9034a022c09184cd018a015440386d30c3e0ee40cd80cf03a103160558355024613340e382b7034a022c06283ff10ea004c0338a2103fa03e4086861f0c2e194406781ed093904360558355024613340e382b7034a022c1ff88750026019c51081fd056203e42ca810d00e619440cf80cf09390ee63288fc08247071c3e780ab02460d520d2c1c70f9e02ac1aa850f024713c425340c5838e02ac1fa835510ea004c0338a2103fa0ac407c864d25da004c08684f5176a031403988d70c36067c44d884d1cc9043630b8f490b2a161c3ec40c5802613d45da807311ae473c426889a8157019c51081c7056202ac32683c08157019c0558405081a004c5108dc90e161bb407c8d431832071c0fe8031056e0ac433f81a51de201cc0648591018a022c09180d50c3a043481e81bd0c6e102c1dc88ac881703240de803100ce004c23d8bc713f2102c5348b39121a27343c6440b86760aec5bd8b790a3a2c9215dc5d9281e18ba091c1c70026019c51082b11de202ac07c8c190245031600980671442071c1588ef1015610140d2807301f2306404a80c5024716c404c8e34818b03e409180d48157071c0098067144203e460c82b102d2031403980ab0b22193430e40ab8026019c5108dc91832031405541fd856e0ac400882bb2526005c2db91c103fa0ffc62641c780ce288400981c7081621d48798354881730640ba840a838f019c5108013038e10ac60c80c5081510ae21581c700ce288407c8875069a0d543f084cf0c2e19446e68c771a6510ae0e3806724ae10dc21588070d6110ae5108c9f0fb6495496d92df10ea1c440628e34838f10ac0e384378b2a161c3ee41c780ce10ac92b81c68857) (q (ReplayFast.packedGroup 6 0xa2c0cd869d0efe007431c846b08da115c33d81bd03d608343f180ad034e17d40e786910976039c21485328beb3cb432044bb822232cc1f440ad88f60a2c0f5819b0dee19ec0de801d0696065410687e306b210bc1a684bb0d0e095c1c1823d089a39ec06080ad1dea073c19687eb0b9a01cc0be816d0b7a17d2343c3cb020a2f1a25dc28b069a10bc33d834b032a34ec1bf84bb0d0e225234ec22f073e0ebc04e81a5085e0d3444a837f0d0f0524908467d80222f1233dc34b032a058c33b440f86aa1e2c38185270ce2103a33bc1eb0cd319a40cd467584a64e32338c7091bb9008e17c802289f31c1c27c87448bdb1e8c2f6446188c204c232bc6c922ad17b611d8d45032e1d322dbc5bb0cad137e1bf837d0977041432a437180220d1e17588c8803b071c00e8ce1040509764ee813082a715ec2c0857f06e1028e02f8a150fed0076103833b034e0d2c0ca801d232208f41e5842f06720dfc78e81532422225200ec86906720d2c0ca87e3034a081c19d81a7085e0074051867f04ba12ec1a3865489771f8c1a58195040e0cec0d3801d01463bdc12e8339280617b43f1834b032a081c19d81a7003a028c12e867f085e069443480710b2249ec60f834782ae071c1da84de84bb17042df8073047a4d9c156913100c60232051c01d06960654103833b034e10bc1a38345034a11ec19c81eb041a1f8c1318e4d039e19c42cc825d01461a5c0888441097619d420280310bca16dc252467582da05d438482351f860ab49b3425d8b321ad42f285e70f4205b412e911b0e1205d2051c33b10d2083405144df89be27da338c47b040e0cec0d382630fc639340e78683034a21a410686b901470ddc6138e2d038d007610380a308f60072337c0111d5d00760de833b034e1f8c72681cf0d224d6400e466d8d720dda051c33b034e11ec3f1866d0146073a336c67f26b206f400ec1a5067608340e383b5003a3e1a334c3b51e55199e2a185e68b5f05d42d7870710f10d2e3f187170696191c145864d0c45196e46488230ca5195e2d080728cab14c447680ac8ca74afc292ccdd07f9024e04980ad0a4919464108cb08c9b23547ab4647876a3a42320c8d50c7b22f445d85a118e118e60f59157033518d61018631851618be22d860c8c4b193c674462385d6183230ccc870c1f3e742f2460d99aa071a0ebc1db03ae23da188c2eb19310b0618882c08c0f108c16e45fb8d12174c49245f9823211421f0c1a7094619141f041c58bb228cc0e287eb077517d62e991df20050ea61d683a9045d004e381801289532d6c2548b590ba2494a10ec5d10439022e388808a80030cfc000458d823e16320b2c69702c90e6e3cb839a806b219c01a44b78d7a12da2f8c2631b0d015e189805680f3182403c406d80da3a522f6c6570d6117a632b86ac803f195c00f45678cae159a2b1c6570ac500c633d80308bcf19d401845e58cee00c20bac175006105ae0b580308bc7199c018455b8ab600c22e0c69d006116fe35080308b771a9401845b98cde00c20b6c16d006105ce0b980308b5f19b401845a78d3e00c22aac5550061168635180308abf157c01845618ac200c22acc5590061166e80880308b33179401845958d122aca10ec6bd0439022e2f3808a80030004445458d85c64832260c3a709810e6e1e4839a836f0ec40db41e383c606522c5c81f101d139692f84e48b13229444643c186a20f021d0c7af074116163248e608adf36ec0ca456d8fca2ee22aecca10379154696781ce8a8b445c0e74535837e4fca296c1bf2855149e3d18ed280f33bdc03c42778ba609da13ec78104f9137603884dc816b00a405a445d82c61172292d055127914762c688cc890b00a4242450f879e4062022c79d008913de0168816844b00ac11244f580e22f9a274d3bd039d0c663ca831886c30d341b044db9062393a26ac7a9273d134e7db81ce85eb0f3c17a435398f208320bdc35302f5133e719819a899b201432d44b18e06520a254d4890405129e9d5828a894742140d3449da6be07aa249ca0703291166a1181bc888f49ac0e744379f220652215ca3f0419102e7ef822e87ff35bc10643f58cfa00c21f0c1a9166d0f5e0d484ff0c9e08ac79a8d28865b217442c832d03d101a6034888507662c521e0c07301ea4fbc98a824080230044871437580220dd2102c01104090b7e00882de877300445d4409d802202721dac011214d05de0088176875700447d942078022081a019c01100650e8e0088fba8733004488c439380223e921b9c01129190d2e0088f648667004442a42eb80223b72171c01126c50b860088f5a85470044a084293802233b2142c011275909ae0088ac284c70044563424580220f82117c011165d08360088a8c840700445b241fd802219520f5c011173507a600888d8839f00445cf41c780222dfa0dfc011174506f60088b72834f00445a141a580222c620d0c01110f9066e0088b96832b00445c841798d062d120b2c42503b639ca0afc011172e2a145cc8b8d16f61a0c02385d90d6e36bc71d8b3f162a054459592cd0786479473a9393146628c43f887ef084a26746a7829f0356197c86785ea828b00445cf8b57172625cc598414181e23d1a091c7811c65047e00892f307562d92086c4ab1e710426653816681c7138471b40cf86aa0b8202bc7db00ae) (ReplayFast.packedGroup 6 0x5ec1a69131046e0eaa1c0c37f045a09121bdcc190b620e0a0a6c7fb029a1acc45b8ef1069a03741498107075501be4058ef70c12093403c8381118201bc038837b1f85073607f84fb039918fe2aa808c8b5f047c0a883a88a170ed41d6943a87530ea472b8202837706ec715420b841a0fbc1058c390a161d922a5d01f051513e627882d8804300847dc8c1b00de158a26ec7a327d91356255819503d64e6c70144938f8a1f0c410854a85231ebc148440f86a24bac04643a590ea1c4c388904c86af21dc97580f885cf15643ef42df8d122ffa050c057178d02760b684591f7205d202ac39f0772027420783a500aa0cd40e383b5014206fc1eb804f008a1ebc03a8d4d1be6430c1d3819b04b60b9c748828b06ae4acc16f40a180aa0ed404e83b9066a069c1d2840f073e01143d7831500ea35346f980a110ba415c12d945111aa170c0e788c7002201fc3829379250a4c3464f81d305161ba404089e088eb044c1f7904f1242047222cc5610e221f6220dc8af038d0f861db9199044d0ede43a871102ea10221d3d0571bf90e266b2828a84fb40fc1454227856250b425285b91fb107962af84a48217488438583130fb2157c2b08559094a005c96f80ce81e71c2c41a84dc812b03cc3ec40558772027420783a500aa0116022809508e901561d38b3f00aa10341d2840f013a0ee41cf833502161dfc3c08493009e0c5426a8d4d293e21740f28e8c82170e9c59f810b05be3fe431f8a3917fa0e249d2410b813a0e9c02a839f081e0ee41d2812708f61ecc113849307c2042c5a28881146628ec65389e519663d84950827d07ae116213ec3e5142a0fa43488e0305ae08243f9913f095a4b12113c09d074e01541cf83b914d20e9423d822708b219146e5810b146628e451d8b45194e0c0c5fe89e50d22380c9c48cb31ec21fc41f4829f08360822113c3a700aa103c1dc8a69024e11ec0238cad11022d145198a3914763394653830317fa27949c48f61044e09f21c4c389119109f6454827d0d2e0b4c25e4227824e229c85c822682ff1f641f980f38ab201ca02ac3a714d20ee40bf864100aa03cc24984f9167e209c4128047195a22045a28a33194e0c0c45588ad1ec21fc41db44f982fe027420783b9009e193c32340f3813a1e8c207817f074a13e404e867101e603e402a864110360e9c1dc839f066a216c42e88d50b86011c5a28881146628ec65389e5115a19fc30f8501167242e478985ae80ab190440d817f013a0e9c1d2840f0efe195c27c867101f203cc02a8163167d195e3bf83a7074a103c04e83b909261e0419a885d167e172c022464786320112320c3a72172231a050c315014118fe0238880895f2fbc77c83fc82ff116404e83a7074a103c09383b908f60e7c19a863f0c8a042c5a28691115a29245268ce513ca220484e877f02fe2ccc32084af03a61bac2e1831510b9190604e83b9074a103c252847108e905fe4568a431ec229344f2898108ca0d0c5e28f0107ce206c17d885d07d2170c49c86eb02fe077a085c33511aa2904085863c8c7f0e9c1dc863f168a10d48578b328c7f11641d38645013a0ee419a83a50d2222b45248a4d19ca2794440877f217218e64638e290dc50e96207809d07720e7c1d28335053118be39587330dea0b4c11242e988d611b425e4269866a346c46a82688533013c3d790c305d20a622fac6470515112622b860c84d3112413443a59a52203404e83b9066a0e9496883a7077207941cf8b390b5f33546b2845716664b7c25743a5873e069c1d281a503ca183422b8465095e4b7c14544dd8abe1f621dfc6b90d060efa25dc5590bcd0c5603a87af066a0c546a68831008911d63d78335012e172c7af8d4c889f05b4018440b8bb218fc50489dd0d7e4a1c6208474877b0d641de840a881f4b440d383a503490dc6252840486d705d42f2434b9492195a195c46b07d109764608153889e187a056c65d21a61b92051c37f070608ec122401d869600740f5867b037a02b405181a702a60a2c12e8195037e0ed43f1832b09c23a4a195c1c70ba2388c1b889bc84bb1f8c33f8691039e2304222862f0405054e05181a70cf606f43f1825d02a619fc3488e4d039d09762e881c682a70d2c0ca80ad0e061f8c3c5874509c219ec0df81bd003a07ac2ff89bd076a0dc2051c34b03d6007433d832b06d60a2c11781bd038e0ed40df85d102a60dc44de89df12d24bf4051860d0dc63ba412e40a3841a1f8c33f8691039e028c4b58aeb04050dc648887b5118d0dae581832b8696065405686230fc6183422b87910e0611941458745242213cc96f840e855b1e44381883304be0cac357885d0a321d12056c3710fc60d2c0ca80ad0cde119c0f5819b06d610d446085bb0b4201cc11c84dd055a483c25d886d198d12ee66388750b5e10121b5c34b032a007433d80ad0cde07ac0de819b08ce3c740d38011039e1bdc106915719663d8423583e507d20ff44d981111b3e10a40738a49149625b48448915141a0dac27681f30f8d119e0088bc505150d1e23383e5006626cc63340ad80220d1c33e828b045e07ac0cd86f7002219ec0de801d04a618e422b846d08d602b464e8f2b1b8e174c2eb85d50ba21b044fd8a0307fa0fbc0198cfb11fe25fc4d889210f8e0a6c0f9844d034e027414e8907023902b61a581950cfa))) (q (q (ReplayFast.packedGroup 6 0x1be28f821f0dee1bb40c980b7101603a43c58e9309c218ac037828d110a3f841dc850f07510a3615a886710ca202c5198c63130617fc61b8fa30cfe1efc9fd88c1081a0f9a037c865101601bc1dc88851466318c67d828d04dd03a60748b60851b219440586851d260854270919f0bfe1034700406f869a10ec7268baf0cfe16ec2d08c7500de01ca10fc21f027e03a60748672843f064c05b8685042a087c1dc8885146628c45e6828d16b64ee459a428d8772352495f8cfb0d7a1b0485c845f20c60cec48384911191087e4058e9309c212c41d4888514622f34519828d043e50ea146cfa3194a14f4726421f98c60e0435e8b2508be4b5c32d84ed0bfe26ec33f8e4d197d064e0029040816f02dc0c980b70769075e37887e9043d02de00280b7051a0b340eb8b5916c62d7c32286f1193222141c5838705762d6a1b7c99d0c0200e48b842cd851a02dc0028a33147626744f289dd03ae2d645b180ab04ee1914371826702610a3614680b70ce50a360eb8b5f000a2d6432280b7059a0dbc7f088850f2a2c841cf83b9009e45dc810828d1d222d1a166c00516b229c45188f61027a329210fc21f0e590a36733843b069a307c2d0877706fd075e05b8d48823b164c1c640b78d7a2df484880b681d336fc9ba40b78d7a00145b48b79287602dc6aa943b0772426451e88f3147627946788a31179a28cc67d8c6319f242e435e8a79008e1b0c3608823118a17841ef83fd12c6248c0eb878707e20a2436d90c5023a0a3205bc6bd16f250ec2858d550d821b0c41185e112c6245c1fe88c506b21af453c800516d250ec0239099146628c451d8a3d19f22f344f288f303ae1e1c14481db03ba1b6c631906301d202da0ebc9b51bd20b342e281d6859b1fa4166872c8803168425d42138ba23be410943ff805a00a4015929d14d10eae1a98a6883af075c26b86ea87030ffc53c436ba31e16ec2d090b51ee90c7621d88bc860f0d0427b89d10e5d06a61e1917882a72de43c08b7a8237034402a8a331462260c5e68c3719ba046c5ac81a916b5046e0688055060e046c0a943079692322459b42e596e21bc45b64289891e4b04245427f875a38c209ec5d10425046e1d6813d0da2046c4c24095900e025212ec16d1a29084615c80ce83530a240a9cf6301930324414406f847a40ca01fc59b06d500160378005100244da002c00503d6001403781630cd10016002806f101609fc5b08ea30e0a2d8c9598b5a800b01bc01f880b02a613fc75181a9042221cc12e867f000a44949ab8e3b1611054e0a9806f101600fc1dc82e509fe3a8c3d081a9042221cc43a8709008e22145198a3b19f62794183867f000a02ec669852a85cb054c037880b007e0ee42d385991182103496d85010c3e185c06b86371c3608541084153807e0b945998dd305ca01bc40585a70b32230427f815304210b96037803f101609fc17286b91d461c149d742e580de00fc405827f167e16641c08b411d4621d4907843c84ff058c03741ef8b6a158a0a6c1c7067623f205cc21b0f9901be05c840100de080c05c863080df00fc1dc80b9008e22145198a3119f6353c0a6806f19323abc6259239060207bc5a38b5b067a11a499685d9188226ec1f786ef1872131a0f7c301118a267472486cd16964cb42ec8c41232e002c172840a829b00fc1dc8047110a28cc05c89830299053e2b084f8829b169c01f8fa30d6a42e4a1d93fb0bca116c53540b9807e0f8c0a690ed0326166407c81ef10de173c1dc856b008e22145198a31133a353c61889dd1196231c35f8f591fca0ff41f7800b029e114461c80b90a1a1d5c4dd414d829a188a0c9c2eb119505360c9814c8017002c2628578832700fc1dc8047110a28c464c8eaf060223146a78a33133a0f8c8508353181e32942ec8f590376465c6188085143a064c3d982e51051064e0c9831d0bb2102c005827e85cb1bbc172427f8a9215e20a6c381029a0eac13f443d8702169c01f843d25b610fc27d86250c3e31dc6d28618887b169c30483f782da10121d5c04706a600fc1dc88851462353c5198cfb0bde27744638193063a303c37888211a922d6c19d8ef913761bf41fe83ef0bba246461c84510a1a48a410d8fc701d606341b243818b4e07363fd81cd118109fe01f826e839b02fc96d414d8b4e00fc35a85e502da182421e92db09f60f72062c7110aae1f6205fc5590062027604e8173234501be59c86c7148d00fe01f90b50d4e0734037407984c6221471780c480df00fc21d82b5081a188c2d78263110a28f44798fa319aa50ec87f8b0e807f01bc01f80bf01fe01e41c18e7d04fe0e0464c85a680df01bc1c08ef70b4e05348134381981601ba0bdcd770e65021e26887c480df021c01f80bf1b9e01bc73e817b0b4e326413fc4571e460ad20bdc087007e373c03780bf1cfa35a42cc8d8b1931021e0bd80870b4e0eac813417b810e01bc3048d83109605ec30d861f09e2146c1a8838306fe0914116827f0d5e06846ff417b90ee03e41c092e282af00c483585e4820f176464c86c708ae197c0ab8e7a81771ae42f8408784c6188c7f086410b4e409c32085a70c2218541fb86a70cfe0d340bd8107011a0a4c3d78567034221e426c80bb0b86021a320c1010c13346c460408784c628ec4f280868acf448c27c85cb0acd0eae77b86a71de2) (ReplayFast.packedGroup 6 0x8c001847b114a01ec59b8b6d16460b9419d937f05662bda03dc6b9110a231c41089dd1466267434085d300f645c432e826718b202c42a4892882d7000c46a8023188a3d4c2a78c70826b3d5c00140b7808e008c8928b3316962d241de80b680a728ac4ec40238006008c40587a311aa04d2011c19f0046000c02382ab00aa0a5c0dd83e3195a05ac02480b7110a42440298b38816f1b1c340914b04ce28cc51889dd016e24c425741bb852e06ec81f8b4a83770aac02a8023008e0a5c14d80d1033e17643638fad0de226ec639419f8046000c1078055033e09fc5bd8003195a2dbc31d87b326ea3a448a58b51012a087a0cfc003195a1fec1078023066a2354023829702d606ec4b587af1a3a16cc2f4819f051906ee02a80d107f20a6a011c003013e06541cc81210376066c0e381bd0ba2000c10688d5076a06fc011881b239609a469381a5034e285c2464023876a06ec0cd8003013e07ac00e88d50a9603140118269008906ee001809f03d6007446a881d076a152c32680c504d2008a090ccad0005008e0d38055038e069408b833b037a4d6407285d1137621ac9588121139632040dd84650d9e48a41b382c900450aae00188d5088a33dc6484133867603946318cfb0ed60da491482d30e4e138c849829e821f21847868498804f039419d894310d60e746368cf119021a3c3498603120e088c2838027021e04ca14dd03f169d0a5e00188d50c7a204c68d85b71afd0a360018435094a12d213fc00311aa20ac3fd91ca844f427437186e50262016c256406d8e0a089c2af806c848314147c640719cfa03c4120871100e21f7c2f48560813318a42ed85dd013102a62e986810151093600184351e4e093212ec003086a0d341b581cd0b76168403982b125ea14c424b91ec849b000c1a68bc725ea04140d74233a7f620da10fc21f039b000c21a81cd201209742cd421f800610d42dd85a1100e01cc158832f0bfa0f820f6cfaf01a907464428a311a9e2f34748940112122d2a0a7c599029d068e65785e683331774228419390e20d542888db482d7174c7bc4121a5fe1f0a05ac0b506d21c6c09040f3869a091426f40e98f022d82062d2e908760d3418e8d1b2806066432a40958d0201be35c85d3146628c451d826718c626742c789e5008217fc32e89dd230612fc16740059ba60012004c54d17961712002c6810d72174c3668c9913ba231c10f848301921694056400380060c440048055000601bc3d98005012a29c45ac80ab29122cd42e986b92146221419d8e91146628c413389bb016e163c37d86f9090d0256004806f00061ecc002819300aa22145188e890d9a174c35c86810b1e374c10f4009800640fc004403f910a28c47448c0f0ba6160c34082670b1d0026001831100063a0c1a6806f0ff60c74726843b00060014004839f0752047c5d5837f034608b42f480f10b0e1c440628acf00fe21244a64009801201bc3fd8e4d0cfe10ec0018005037e22145198ca5133a041a004c6b9000701bc3fd800300120254a3b91250f461b7c338859b04721c143a284f32422149c0b59201007d030e4ae82ad030d02563d08888801301bc3fd809500de1fec04e92db1a2a166c061800919be0adc1db93b080134b6c20382b100122302061c7fb013a4b6c01f83f5056215848b9400380060bac4658003076902562d08559017e19ac2cd403f88021794004c5bb00e5000e00281bf00de1ecc002800907720eac4428a31179a025401f82b501a203a40018b5f166a2d1c5b086ef072a314c38e8cb30b25000e1dc80d1110a28c45e68a33075630dc95f8cdd01e6000c0e889bb0b260e5201fc095000a00241dc83ab00de030c5ac8b5f166a2d8419d803f08d611b408dc6ef0f0222145198cb31c2a494c27683fc818701bc22f803f8ff62324465881b0d6a1164189803f0b761684039817f25b60ac41db4095800a00241dc888500de1fec3d9874f10561c2c3ed829b012a0ad408d409580de1fec415870b0fb2156422c809d24420c4c0bf835525b6101466f85bb007d00260378005012a030c07482b5001229c45af8b4716c21e046eb86ef06864a84465925314621b0435e86c30baa175c5e6859308ea0ecc80d4009812a01bc061800501d23afc5198fa3000a025403780c301d20ad43d980f3000630dc0e887fb0d6a0d0c4dd85cf080209342dd807305861b0c360871507d2258c35e83ad1d7e50345188a3d06422f34479848f03ba00220e8c7590ea209fc5e78dca80072d3c53683ad1d7e1e043778a33146228f495088cb18c62f3447986c10d86194c11983ef09ae000c92985931c19000e434902d000503ce5a88ebf075a0d0c2908e9081d32d645b7855d08be0eb45198a31147a2f344798b49287e3a4471f8d6522561c742d5800907d203a2061c7fb013a10ec72685310b761684a2e409580de1fec415870b01e6479c22c87db0ab20d4485a824d0b76178c2dc809502fe0abc16d82ab08e60e0c00b80f1018607b40e840418d1e0102037c06f0c45087e34086b919320a5c3668931016e278451986e50906221205bc5d318c60dba037c06f000a02dc0c9c6451d1102de037902700de02dc0c98a3318c6001474488dd0ba602dc4058e9309c236da0c9c80b110a3f841cf83b90752399c44a859109b901be00281bf00dd03a60ee89630511)) (q (ReplayFast.packedGroup 6 0x9bc0018b45008a01c40738003008a2c1c23d8b450e9e128c34a8697110a32e45198a3119f223fc6a78f61010e1ecc59c90b91f8e22bc4ee85a90191021e59e8a69004e17bc5a088cf00ea17844cf829f05a60b24043873080eb2f143e182c90e4501c602280711462031202ed0a10006012c5a28075008a0174073c8a914923394062c4a3110901d6001804b066a11ec3cb8b3d14d22d143f184ab0fde0f442e181790d7201d438c826b167203060d5888480eb220c63e8a3b13ca3a4437381890b79012e1378003004e012c2cc8b3d163a461c5188a39198228cc6538cf90f0e29a45a2874f08f601c473a88ab0cfe10340c8912516661a547b0872305a6075c1798b410c1620ac22b810b1d9605b4138844e80e3000c5e68b3d168a1d3c3f184ab0fca20ac0858b3301a211940dc851680972cf458e87870e9e01c40258b3480e3000c59e8b1d0f0e2d1403881791ce901c6001847b167a2c748c38a3b13ca1e1c5348b450fde017463e91250b7a1ae47b0818900d72774035405d800605e2025c00311064afc51d89e51466329c5a281790d723abc64c923718fa2774064848121b1009e02a802700e2188a013c071037a06fc00180c1033611ec0e78691034e0654106804b045e1ebc19a8027034a0c5409a804f00ea0f546a68df310ba430c1d3825b28a2085494285c3261a34640e9828b0dd6327c08489e0804f000c0e7833b02b206543778691041a039401385330bae1754213805d026625dc4f08acb213a164c1ca846b0066130c632922880bb000c0e78691067614cc213841702b20654377820d01da4a84062815b053e1ecc10d922904aa2564153896e80971bbc348805d04421e0c07680e702b2301417882dd12a227844fd88fb12ca26dc918909d228a10741fe81d50095039e434833f0682039c27b8e4a8183069c060822f008a069400181cf0d220ed45f481c6808b04d402240c58006073c3488195003a07ac1cc84d50ada3c642eb85068183000c23d81cf0d220654110833b02b2224421380030676073c348820d076a071c2e8821d1146484c7f889e105d2232a05cc0031ec22a44837813d170101c602a81bf00e102d63c08883146628e45188ca717fa2f348cd8f6919660312038c003016a2dd45b68b3714ea2214672807100062dd459b88851466329c7b489ef14ea466c16e896505e223ec14f8081169228e46608cfb19f211ec0248b2326fe1e1c8a2804b293217ac397830b017102d60018185016a2a045c99399213228cc6538aa9115a059c45484270f6623ac6de8b78816b191405a8185018222145198c630702329c6cf919b19ca00e451840c180062a440ff40b5830a06ec322800308f622145198a3b18c6329c67d89e50236466c6cf8121248a02d4060878128920b144f78267213a47f41a780e511d21baa060c0c11109048600188851466329c6cf919b18c6219c434833f0682048427b8781289217fa08dc003110a28ec4f28a3917fa28cc67d8cf915222e643c086ef1c2a384c19d811b13764af436181ad04ce138c66d8693053d06ee3228185110a28cc6318ca719f606ec10380812336087c05ac8650dea02d210fc003194e33644dd944b1696174c45481670fc6083e415810a840f06ec4428a3319f649140ffc003110a28c483782131701073625582c4816b1bcc02680b483770cec0c2c003168a42640ae816b88fa2ce20aec003168a053625b8b38826b0cd41ea829881cf0cfc434805b1b3e1a6c07381350299056e2eb84e309ee0a7c3028c6913150566214869b01ce14ca09ac4290d3604d4300414d9a2e199209ac9c713823204524836d0e5222c2090ccf918c6329c70a89bb2336367c18340b980be0a7c4d2844109d602e204ec16d1d960272062c97111bd03065198e15110228cc653919b19f225d44c5829f09c6494c1a084f706be1f32011c0231101027e0018b7514ea0124038c28f16b100e601c828f16b500e66a78bcd0ba236f45f786bf05ba13041fe4023816628ca001c003195a008c00180c10071008e06283b5018a0e8c04f80390046000c1a6812106d6073412e88b30b6e16ec1e59191046201c44aa412180720d340628003013e11140de80230d02174c05489bd0242035c300935904e6488c8c888070bd24cbc038412180061ae41a6895507963344126409f818a0e640f58195018a06f4011822f041a00e414b809f0d02174c35c82070516152c48a890f104620844ec827702b2061432e865f0a9205740ad80330a6e092c0ff40c5800600e405b809f041e0a5c01180c5207e2c7a062c3b10d7232647488fad27aa29b403d40b780764d6204fc003041e23540624039824206fc05b8023050a00e400188d5101604d201cc0b70006027c05b8195037a069c011822f041a01540f5839900720a2c14b846506761a042e986b928c2250c48a8fdb089631b412584150826431427b4039816e06540f58399052e0f8c0de81a7004608bc685833b0d02174c35c94611286139c636894512c2180432e865f0a8e071c0a686bf0a1a00e449b89ac816f000c65681bf0006235405b880b026a008c0b59030833f1d148fc874c82d7000c46a80b7101604d414b816b00aa008c35c8b031f5a0eac03d8b48816f000c6568297008e000c05b83e3086a3bb402a8885033e02545b8419f80aa22145198cfb0756) (ReplayFast.packedGroup 6 0x2d63c08883146633e400c8d47016902962e087fd017d020e03580010f02220c5198cf90032351c51d89e514722ff4672808280131a5c35c85df0cc2002437340838f021bbc543830319f2329c02590b904d63bec184805f035a26e4878400180d6006401385ef167e2a149ba804716f622145198a311476339467c8ca719f6279477d89ef23362774178829f1346020c43288690bb61d4c10d800106ca0b44275909d114e1cc2041cd4f0d7e2842035c00300322d145cc80030f02220c51c8bfd1462384c3778a871a9e2f345198a91170201ac2ed85dd1df2044c3148ed680d71bbc4dd91970682000c5488b81008e029435f84ee80b71e044418a3917fa384c51983030dde33e4653804b147a23cc02d81ad08c63b6c081828880b71e043778a871c260c24042842512ce062c63e404b8fe222ac169872c808b2f34057400b99321ae42ec800b2659006600c8065000601ac00c805b0096009c02281e90b3217bc023888514660204a3b80830e1620ac0c980ed0fc63b2c65c85bf089e05b4206940681db053c415870b0b32136c0bf8057062616fc2f280f71089020e02388851466329c8cd8a3b13ca28c46a78cf90956059c65c8bc3085229c45ad8b63010627bc3788f9f0e6203b414f41098006127a035c0030032012c3a7806b15022e4c5af8109178604365248a4f12da23cc22f81fa8213000c5c981e901d501ae0018019004e012c3a785ef03d2011403580eb8fc612ac385882b0f2a03463ed8c5710b60c1419b40458006127c00cc05b00960064068800317262a0423d874f16f24ddc0239431115e22140228a33146228ec6728cb9194e2f346a78ef913ca00bc77d84271152335426080c90d2a0ba42d486ba81a3006402d804b01d6011c4428a33194e466c4f78047110a28cc6538081008a22ac21483ab05ba0a7c2068a3b13ca28c46a78bcd08f63d8426084bd07d204543608cdd118e115c40d85a90d762d2c5be870b041e3b2c0c983f6808b011c3cb84ab00ba1c2c5a593fb01a222bc66a804503a103ae00c80030f2e011c837888514622f346a788c7103601140018b811636154425c8fc68033000c013805b009617bc00c8b93165244945a7805d00062e4c5408b7926ee011c4578885197228cc5188a3b084e10a46538cfb1a9e279445489dd0d2a042414f83270ea6177448e8ea901d60b4468185a9025218ca084cd4f0d7e30c457a405d8fc6083c2554019a24a016c025874f004e17bc00c805d00d7011c4428a33194e22ac4548191233628ec4f28a311a9e33e4035878714ca2c9404189ef053e269c076873110ca1bcc94340ed84361c6c1ad8753137501ae02388851466329c45588a90322466c67d8cf907fe03b459282210bee01aa076c8851466329c45588a90322466c51d89e51462353c5e68cf9010605ec395821b06b6219437989ef0d7e1da2041c1910afa0bc435e89a32252020a02ec047110a28cc653919b1476279451c8cc119f6339423d874f0fc612ac3f287ef1056042c5a593dd27f62c7c6258efb115e27743c382fd12ce28748a282ef105212f4681812f1a6100660018047110a28c46a78a3319f6449402d804b0e9e50d45c0906f118e277400c854510ca1bc435f8c3101910066001881b16ae2a4423d87e302162e743f3833b0031016e058800300ba016c5198a3b194e2794076879703d23ce408687e3105621642e180fd808e37ea076c05d00b60cd43cb8eaf008e326446280e7947627945198ca71e721a0c3f18638819f353c2ec86c7141230c435f89dd0191017602e80c580062e0400190ba80bb000c02d805d110a0114269405d80b628c46a7805c8183033c00b400b8016102a02ec003008a2c6c4fb8b8080b7016c02e800301822e4a02ec00317261d3c25587b300062de436385d91726011c341888504ce163c518405b80b6030402e40878d9a021a060cf3914923394058c047110901c63418e7480bb000c02d804b004e17bc5488447166250d42a2888302f6219443392a30de21bd43798a3309c203f467c8cfb133a30ac0c6807100ba2d9c198806b85e2268c781405d8006035c22388831466260c23d806b00b901c6001857d0ae2401c32e406b8006111c4418a31179a28e46608b310e9e009c16184131ab6091c5ab8249048603e435c897111e2163a02ec003031a2a4417e829f12be2634220842d016211941f688c905f60a9202dc04b00e2016c02e87870e322c845328b250bb21cfa02ec74f110628cc6728cf919f60ffc147888314622f3459084c10181016e001807100962a44223943516ce220c0a28a33147628f41f18cf919f626744f288f30d9a016c07380c503b6017435c806a81cf000c5b3897b1449016e02d857f0b0215d4397929d10ca1bd437984c90cc624cc0588442818b000c3668a910e8e0a7c043c5e11c422392038c04b08f601c44418a33146228ec67c8ca719f62f344f283ff010e1fc43f7885309820b744b883fd0b3e1b2c341909d0dce192c47440c18fe2220c5198ca710a61fbc17e896706460bc416e87e514622f3451c8cc1044209d477989710496229c1fe85770d96163a043c003110628cc67c8cfb07fe28c45e6847b0e9e50d419d8971224a006435c87e70afe1604890858e80e3000c22387870e321fbc532804701822c9202ec18f03220db2025c04b00ba)))) (q (q (q (ReplayFast.packedGroup 6 0x2d6a0ccc885147a23cc5198cfb194e2cdc0908a7516de2d640e893551ed232cc21083170e2a4afc34a83e911d6245c2b282d503ba37520b0c64529122cdc0908a7516de108422f8161061a23243aa8c7c810304840408b4880db015c0df888500da012419a847b00021e8c38b81e9033212dc0a58b3883d306fc4428a3318c60e0451d89e51462353c65387b30ff202540f4811b022a06ac0308cd513ba0e3c22941e9813a1a444568639081a1ad468a859b02b9030604e8e110fb61f640bf8459056e157c21980c0829728cc6538e030d2222b416b86451476279484e826718c632d4554814b00c6191465a869111d615fc96292a10c0a0394256415d813a0fd42b0855f06aa0dc2036c47b00ae06fc442808500da057459b406d837e22145188d4f067a01b408d81150356048483d910a810b2d2407b84b7169501b687b808116de28cc0f4888280af000402b8135041a069c0cd8085045e01b40cfc20304a60582036c05700020214892828b205e0044757806c810b02140cd40639466329c7b48062810b071c95981eb0e0a1fe44d0405780ae02140008047110a28cc6538047205e04fc0cc92bf040a13fc3d0819e840b2a1459f83171729067e659871507d2283c0cf92b3167229e418b419f8e2e2d0424d8bc30d2a1f8c3f982c3033d01b60d0820480af0214892800103f6081c0cc87f900ae166400c80a500da16fc03942078002021402384ff0f42207c10383ab167e2ce458e8ff9036d081e00084ff0f42207c042912508f6011c44281fb14622f345198ca703420d4c1028eaf077e27d40a5833b0cea4f42102c7a109fe16644a3902b10ea1c1c2c5817514aa08fc218840883f74fec463902f28a9079e771813c83b712cc441414b9ed22e54031d1d90036076a02bc6b90ff21c1464c88c710be115c40d83f300ae08fc0318fc306aa10cc20240858002052c0238885147633c4672808500021e8c27f83d7103e4f9409f828f0333046c0d58f2b0279055e59a812f1666510c12c9444810b0004042814b967222bc8178ff88287095415240e187a6106416e40858002021408d81ab1e560366817813c811705b42df8156810b00040428047110a28cc67d81a10f4613fc0a5833501b2022c43a87070b1605d411c873b07ba232c46384571036101442e85cd25bd036602380831109022e11584ff0f46347c3a488791a52085419c85bf06d2035c0a140858f4613fc40f804706a62214017ca3319ca02045a9802f1695009e1f983968003009c0008622804f00040138135076a071c0d380d901c21d3c748828b011602d41cc81eb032a08342f789dd118e20840cc8a49149627c44b68a0d06763be448a8a5703fe0fbc1f280850bb6177448b89b312be110c10d92290e620d947ae842708521f146dc82f704f506661da88c7004e04d40e3874f1d220a2c0d3808b016a07ac1068ef903cd03860e381950336087c0cc828b0dde071c1da8135041a087439288cb08ae03842148697067622420ccc1e90269036600081c7076a069c0ca8135041a009c06c874f1d220a2c04580b503d60e640fd8a49148627c439b89dd118e086c410833b1df224441fe85db033107ee09a819513de069c01381c70e9e022c05a81eb0ef608347b481db83f60a7a05ac7b3040e290c465885f08ae03e405a86830bb2076a045c74f032a04d410687e3003a1f9402e870b10561a0c2ec83f300ae1f642a1865d13b225846138a4d119627744638f69115a115c073840d143210144148355188218dc04540d9834e04d42f7819b0dde0364102821d043f4acc0f5421d9196217c22b80f9016a1a0c2ec88e0840f22a479c867f00310816377801d040a290c465885f08ae03e405a85d920bd081609a87ef0fe208347b4829f254232cc77c83e881c3217c07c80e101690366145903701b107fe2f08a4507d107ee7b081e7118e2324360832a83d302044bb8bc503cb1d5480d40e18d7232cc4ee80e083b7266c22a858e8007000c196415f8006057a0eac00309a5074e001837483a3000c1024177800605da0e7c00312f506ee00194088373000c91541ad80060cca0d5c00320dd064e00193d2831f000c274418d80064fc20c5c0032895061600194128303000c29a417b80060b820bcc003289105be001852c82b7000c9d3414f8006111a030c00300c105160018a90827b000c5ce413b800607a209ac003039d04ce0018b66825f000c5a2412980062c6a090c00316e9046e0018b98822b000c5c0411380062e4a081c003166103de0018b5681c3039c0b740d980061bbc0d381cf041a0a2c19e8081082e27ec5438e130e3a0fbc04283fd1236257c06c80e111560dcc09d8a4914860b1c48a898117a206046dc40e1882e0cf43f880e71ed21a5c5218533112226040c08a2681b3000c0e781a70516105c10680e101ce22ac1b9813b1492036411189f109c9039e3f883da81c3105c19e869701c214ca018c883118e39d4519865927ed00662cc809d016a07940184001800600045c980192786000c5af8b93280a303a00cc00300022e4c00c8b8d167a2a04013804726ee2de444288af14664e1c40e8ca7133a02045a788cb10be115c07c80b50bb20afa05ac0a5013a4b7c7ec840505620d5403985610b7e00c2041c6b901cd01ae4478308800301ac00080b5010503b63f786951ce9) (ReplayFast.packedGroup 6 0x46c07b8113022a1bbc3c08343110628cc5188627137500260008009169e2de405680ca8013002423d80af01922dec5b784b7110902be004847b0f02220c51c8bfd146633e43778ca70096351c057400988f6002404f8047110a33947578c99118a2aec215868306ed02b64c78bcf287100262cc847b015a0024a0e8047110a28cc65388db14722ff43c0842b00dd032e01d8b12819300045b7864900762c52061c09f200601f453d40af80de027c4418a3b13ca28e45fe8a33194e2d445a48185169e129c9c48e03196631f4104826707d102b606192cd260a28cc67c8d4714622f3451c8bfd015a2e340578b28815b329c46d80ad157603b489f871d068623d436088f6815b329c05640c380024b349828a3319f2351c51d89e514722ff45a88b1f169e4a54950825315ae03b47b08cb3267a237c1f4881b02fa1a5c4da8ecb18fa1164206842503120d445a393851612192c20e407f88222c5412c90c68013027c5a38b5114da2d3c3778781110603b45198a391476339467c8ca7133a2ff44f2804b150e3d8446f817d0d2e31f40b38dad081a06240c18ecb00fe1ae4004878c80ff00041e483a500fe21c484b819d0ab230ca03fc00107920e9419a88790daa0d4403f856118660a42060c6830cd902b646d806e813f0d64000408188623dca019c6b5006501562d1859480030154000406f994e44fc38e830880db1adc0e240578afe108c47540538f0a2c1201cc25f0d8900ce65388ff11521f0433f8666805f073c464401b96462dc43c281da8003006c31180390036015c0de85d30d7204d434181a700a60004037802f03d600740368e031d5e40d419f83411486208441185490066266c46581b322e101be00d8057037a00e40d381350002014c3c58703066a0cec03687f9037e081a036c5d30d7204d40f5801d1d5e0b7c3de90348073006c0d3820d026a014c3a780010e2e015c0de86910072080c0868d9a8073006c09a8057037a1a440d3800100a611ec01c802f003a071c0df83b51c0617445248a4d1382309c4f291ad0d7e27741134039826a06f434881a7041a000438b806d003a380c5248a4d138227940e381bf0676308a00dc01b0212014c02b81bf110a00e400d813b00021e2c381806f1466329c9aa87e300f60204348874114ea0c5c5ac40819b5e07a40e8407b9056034201cc0570036042401c806f966e05ac59a4039837e2214519806f110a28cc6538f6919ca28c404f83ab0d22474401c406f994e51140ab86910101018608892c3053d006e00d814500c2015c09086450d02221403d806e80c3006c09781450002014c02b8121037e22145198a311a9e02b4017813d022a06ac0dd806117de277435f83ef0676316408c86fd088502b60df88851462353c5e68a3302420514036813d09820cec08a81bb00c21bf42578c590bf1020e6b2811480c7020c442401b8002014c00d802f00ae06fc442847b00c6053459b406388f606fc44280950756018a04acb71096e2df2041c683147627946788ce50d720efc46389dd04ce427469780c904520dda017c95d14aa41da00dc05300ae00040df8885066a11ec3c5808300da006c02483ab096e2df40318b38803722145198ca7005e2ccc89f801a805f28cc67d8c4b005d01b641587f90216030c83b40578002058c029401b910a28cc65383ab005e2ccc5a0871d178a0f4c00d814680a7000402b806d224a025409a820d034e066c117819f037a04d4348822f033606fc02981eb003a004437b8e031192292452589c113fa28348628fab19664acc79582f90d86082c19d908880a70a2c3fc870508f604d4348819b19660cec7b08159042a174c35c88c713ba206c3ec8543015a197402984ac812b000438b805700da025406080cb039e06b2065c6450409030659b812114ea2dbc5ac8199164610840d48785146628f463e8ca711e61a5c34a86d90dc24d5479592c711d5025602b806d01960004322888514722ff406f815b025e046c081878503ce1e143228885146232cc0a28bcd14722ff43d987050ff2025419d8253281a25c447a845707ca03044d6881b036e0a8206fc05700da032c322888508f6000438b82c5096e037c59c8a33194e1a44456840d05ae19146318cb51476279438b8f6902c211ec38b814a81cb224c58240df8c8a22145198ca70d2222b416282d71476279484e826718c632d451c8bfd1982449458f946316661e144498f6911d615fc96285ff0c0a21940728363246212b2065c47b166e048453a8b6f16461e144418a33147228c451d8ca719822f344f28f691966037c66292a112e2032c14e83e9053e1c7c49c869504f239d4962812d03bd037e6598b230f0a048423d864b198a4a844b880cb07d21c7c723406d80ae01b431181bd000206fc06f8677066a04d43d187050ff2081c10ac3b50c1a231c22b881b0181081e35c8691118e18e440d85fb13c1037e09a86910336069c00087a305160a8c19e84171a3229245258533042a283406f871d196634fc0f580110dee3cb48ab9089068d05863d988eb0af615fc37185ff0d6a173c2e9815c80db000402b806d0e2e05840cc8109040b221451d89e51466329c63180010e2e1a441628cb504ce22b484e82d7040a2cfc59a8dd90e2a22641f488eb122e15fc96285ff0c0a07746d542059466329c62d81e9896e)) (q (ReplayFast.packedGroup 6 0x351c51c8bfd194e2d645918b6d00ee2dbc95f871500b203b402783088073000407f85990c9e35a430e85bf0b8213c40399131046205d427a400582a200e400080af01de03240ad85d3052a1e0407480470d720014255806d077640d424e89cb0a92102c652400590561c2c3d980470d7200fc2fd8005139604dc5ad40e98f0219145b080e90d720eb43d9803e81931a0c093815b0c8a174c0644039807205460898001015e03bc0908151010642620b0c8851952059a0a0c001013a058205fc001000602741a6859b017e05ba027c67902c900e600087af079e013c8bb80af01de04ec001834d028206fc0ad80f7095603a401c9021057a3054206858919722924521850b1382329460780cb042503a60a58167149233945d880e916bd03de0008003013a05840008003013a0d342cd80f702df14c44768e7b19be11dc1fa81cb0faa1f5c2b087cf02b205fa0b5c64501c105060ad8645110228cc65381410956380a0a0c001000602740a081618572345438992550ffa0b9a0a0c0010006027405780ef02b619141e7834d0b3602fc4768e7b19be11dc0e083f5039615840a0415b800202bc077904082974e643c0817881ef000400192550b9a000c04e87fd0ab221646bd83f4817f00044408a33194e000c2069255272616243fe867f017d03d66318ca7018503865b7878116d90326753802d0045002600488808173000400392991c3901de0a58b5880772c8c1e38b0c800f3ccc4404003800e000c2858fa2800f000400180f70002001c03b8003073e00ec06481fd017220ac07040b9800604ac05c869102ce2924613823307660862070c001066a1e5c76690ad02b6038428890610d5e0a0484b40e180020cd43cb8ecd215a1c2c0aa807701c23ec46bc8523050221741c280f51d95038600090ad01c2425a0adc001066a1e5c76690ad0e1601dc99c803922ee0c64250801700e60784648815b0a221f6c281884f0a81056e29f884f185d05667b58000819300040aa83350f2e023c1d080c9215a06742ce81c9073621c428881c309e2211c3bc853b05820a041768c250709032600080f90b9a13ec42e881b1d5e170406441579062172442e41559e1600020a6c103078e04a2003c0010006001c72b811f029a06d400183ad168e2d845af87810dde0d0c254414d829a00020a8c3ad0265053608f80ef1cad052e1e18b22828f2c4c1e28b5e82872c541e28b60825f04cc1e18102825b2c8423e8b22800f001c00180af02570ecc0944119819e2dea05cc3b31619001e000800301ee000402380068087010c00040078172000c003803b00d228cc51c8bfd07661c74653913f162a29845898cb30aa504363d08f1e8217172c416885c81ef00ec7e240b988f2000a048c00107920242041c0b91461000e001808301ed01f604f88831466318c63e807d0c0901de03b800081cf339403f40e1846e0f0205bc0010b3608b487e40ad80021c0ca3c406d910a00266548f3880070004004879500da0ad40568047110a28cc51e8c63194e23cc06582ff28ee1f8c05b870309623a4ca3c921100061384039818102de05f466e841102221b5c0ff40b7808e22145198ca705fe1f8ca3b8a3d11e60ad409d80091b8a20ac42d831b1f463f44a1d40ad800201b4023888528ee28ec678800902c60ad405680ef27ca335407040ada8ee04ec02388851466329c0048fa3287603ac265406d800200243ca810b007602dc4428a33146228ec6538bcd1a9e33c49f2806d0432039c03b8003015a0d0c8898b7d178a2b2c2f0812a80071e54415895d20ee1fe440f8265030e3cdc28c800282170004004879502c600ec0238885146228ec5e68d4f19e24f94036821901cf02b4070c047110a28c45e68a33194e2de465f88db0e3a27bc89f846511ea0b74292406d96124fec5a588c71c5a3f1c40d8505291618a2035c00109fe03fc32790db0c4203e410b91f304ad011658b806d161d0026000806b008a00240bd8d41032630da06fcb6f0c922c52037c0010ff21c1422c835110f2166c11a90d480d7011409d806b001201bc0008047110a28cc65382ff186e1f8c40d881d02aa1c146a080d98f420342035c04500d601be5a88b61281607c2035c009008a30dc40e902f02a9011603580f7001201bc000811b000e040c3c2818f008a28c2037c0010236001c0818a2d01b101ae035903f00dd032e1c08a7480df01ac0378047110a28c45e68bc503ca5072037c001110650740238a3b19e201ac01d93e500dd03262cb863f0c3d030623f8b68815f00ec000406f910644ac5198ca7227e1c7465983fd1262256c070806e810b1e8427e92110b9a207c376853b0a0a3174925876080ff027c060406f94622f345198983194e3b640d8834308ca406c1f6910d028501ae004806b110607ec23d808480d700045a88785000e2c7a004c00900d603dc09981ab1c9101ae004806b171a01bc171888480df48e45408b4f16be28cc51e80af194e23cc9fc84cb22ae28942c088ea80d700240358a8516a22d84a058b7b082201bc966807f16de18ec8a58a5d197228f405780e711e615a4244407f8002054403f406f882209648da406b8f02220c3778a3917fa28cc67c8ca70096351c037806a815f116c76d406b80121e0444186ef14722ff45198cf9194e012c6a38b4b168e390403540098012) (ReplayFast.packedGroup 6 0x13460084ab001200147e28637000a038c21b40598b32054409b81a101e6089c73e809e809b1ecc0268059000a4d64440802d14622c346ba8b6880b3016400181410b36027409b82308177001406f4059809a002402c40b3800a3f14982405f800a4d64440802d19ca29d403f404d80060024026805f00b502063fe81cc80cf1b34184405f801200141a49305146628ec4f2899d00061a0c63e80bb081a041a02dc1510b32029404e81a703c239f40d8404d800a00240018fc501ea04dc0a881a1183201548d18017009a093c3f1831301f202341138199035e39f404087dd0b5a4e3a026c1a10d06013202ac137040a11c4108404d8006054460c8137000a166404e814102ba086c0f6402d8ba61a2400183e3110203749c98ea714661094211802d18c6329c4ce8a7b115215fc02f8327136624d426484bf00a900260338c01095608ec004826d000a047c9db8e75146633e46318ca71a8e22ac9c5805b046e06442f9804d009638740fa925280cf1ecc11d800904da001405f811f276e28cc67c8c63194e351c11b86890ba6400c45482d700b602cc06e8a7b21be376406d857f11d6019c1a2921280b708dc0028c090c922c4c02d8b14846f00145868b5916da08dc5b740bf800608ec004800502824d6405f423b80120014001847b00924d6411d8119980212ac00183e31102001c5198cf9194e23fc6a381670d361a6408c423b800600140049359009211ec05b80dd910228cc653868901ba22a205bc003000a02bc09b80b7013a08c60ae809b02fd04660e1804b05922e345c793871f5503d623782b7042503762e9868900060f8c44093931d4e28cc16b802d0afe03d2004c00901ba09b408c8005276e28cc67c8d47194e047c73a8c010d2a0194116ce75115606442f7804b04621cb417881cb1346003427541198f6600241368005046a08ec08f93b7146628c467c81191a8e08f2004c015000604dc05780c7047e08941168151033a03740048c01000605442e085550bce088435a8637017245fa004c047001100c66008005171e4e1c0a3803081c739d4441867f1466038c30b4071823e01c211fc1d1035d08de1e2805a81bb001411b80dd023d08ee0028b0b16b6190c4408a311a9e08ea11bc23709561ecc1368883146628c467c8d4f1a8e037408c823b047b016c14a423b800a2c2c0128b5a82330014267811881bb12ac00ac00301ba031c10381af0342005211ccf15030108de25582358b32000c002815101ba029404e81a7033a01cc20281010b7e38220fac1f5039508ce2e085bf036604b403940f382a2166443c409f8e260eda03ac09f00e9000607980008463027c317422d86ae0002115c655000108a62f68000820f041c000422786f60002050c0a10001089620780008147028c00040138026000200ac0150001029e0538000844735040004197832e0002110c30f0001087e1d08000843b0c94000421b8b6200020d7c1af0001082604f82088433027c1bb40c7818e000210bd005000108561c8800084271134000420b84ae0002092c09f024900f601e8000840f0fac000400f801e0002102c361000107ee266800083f322fc00041f1879a0002046c08d0001079e1a8800083cb446c00041e18a620002047c08f0001077e258800083b70e4c000419d833a00020e8c35d0001073e6ca8000839b107c00041cb813e08920e4c4f50001071640a80008387027c39141c1a34200020ddca670001037606e8000836f307c00041b5a8a600020d9d131000106c61498000835b4ae400041a9813e16f20d3d2550001067e7e4800083332a8c00041879e3a00020c2ce7b0001060e69d8000830334e40004101820200020bfcbc7000105ee1be800082df0e0c0004165870a00020adc37f000105461a68000829310e40004137885e0002097c379000104b611e800081ff08dc00040fb84760002062c22d000102be1e4800080d70f2c000400b83420352002c06b015e03140018005015e002a078c001069a1c1406988151a95035606a800081b32dec06c85d10d7d03665bd8b6f172a1744618850881ab05042cd8ebc81972c8c3c28b6e80d7000400180af000a002c17a8e5700d6049c02388851466318c06580b31d11002e000813b05ea0d3400587f90e0a050404e810d01b2166c078831f2345002e000813b0f420bd41a6800b10e61c1c384814902ea13d406a8c1f207a4954130851d0c1d002e00087a1242251e492a807302da03ec12b8c1e800b002c07f8121015e044c002812f0206020c8c340ff800600e4057800b018903be03b8b6281d72a1c1a540c996461e1c5b6400b800a03240578e5700060f8c075874f008e32644428a33146228ec4ce8d4f13ca3abc07e88c50602167c0058ca481d702bc72b8127259a4c145198a31147633e46538d4f13ca351c0238c991d5e0c044628ca51e72303c34183bf0bb2487c19440c9815e04ec00280030072395c02c80eb0f2a06fc65c80f7110a28cc5188cf9194e23fc5e688a927321d0403b8787058a2c8a03bc09f0de222a40c8800307c6497c7cf935b0096017c17e87231366257c22f8d491aaa284c0fc8da080b3395c9668059007e0734001806d828202fa02cce572912352432292cd260a28cc67c8d4714722ff46538b2316da2dbc02c80ed04a219e2027c12d164900fe4408a3319f2))) (q (q (ReplayFast.packedGroup 6 0xa01bc01b02c6002201ac15101221c0c4ae878b0ff220ac132881f041e1f643578f7f176a07ba017c689200638f402b90de804717042aa85e68037006c011805b000a4ca44418a3318c60e042f78a311a9e329c017803701b2001499488831466318c1c08a31179a019c5be8bd503ee045c46480350eb6368a033c8831ece28cc6538dd914722ff437b9157150e118c033405b80460014994801b110628cc6538c630012000c0a881a101aa400c02d8a7a80cf0fa41fe81111cea32e434c860680b7103406b80a2806f001485f8b14805f28e45fe8a3316c229c45b193d90dee371c543846d0239008e011801b110628f44798ce5008e04fc01b802f172a4dd43288f6708324afc0ee8efb0aca2bca017c883006e001451d8cf1008e4f9451e88f313ca28cc6538ce5005d00de0028b15162e4acc587402f8e2a32cc0ee92bf0595009607d87a3045204e469481010365008e00d888314722ff400280090446014438287f9000609148178b6f0f42021408681fb034e00f4039401b800a002400181870036220c011804d0c9228ec67893e50d2239d463e86910006192423d8a3b13ca28cc65383e304ce42740178b95006e07fc0d489b5004900be3488a3b13ca4274133800308f60f8c95083e90411008e00d800308f60024017800b000a220c51d8cf127ca28cc6538c6300060f8c34485d32006008c73a90df0b0a15fc0d4401b8012000c0c3847b110628ec678800500b64f94033801b01ce01c62cc81a101e6065c0fc806d8466187a033c005110628ec678800900b64f9423d8ce5000601fc005405f8006061c0d080f080b70014001818700a218dc017801b0f421172026ca3917fa001458a80e5162d00be002902f26b100960ec841c8013002401281210226020c0c74025801204240048005005e0094013814d020604f40048115022600140948643243628c477c8d4f179a05140d586511c5a277404c8fc6806704cc0c98d54805f00bc004802503263aba017c009004a064c0178009004a064c08d8113000a00cc081814d225900ce0018137001200940c9859902a202bc063819d02b6170404685550345009600280090252006409581150c863acc0124019800600ac11a8599003204dc02c815d0b7e178c567402d8006083c3f18e02804316640a88137015e031c0ce823f044a00362aa84f8801300140108009095600b49ac8881000e28cc67c8ca721ca059c0c8800d0d1602ac344842316e2021c14f400d804200140068349001212ac0169359000e22045198ca702ce33e45188bcd11fe06e403b9398801b0024002802d26b222045198ca702ce12ac0038cf911fe09b40c884ab21ca06e49cc87370de20b4c9ad829f039626bc00681f3092500b600484ab0042001401983491cea1a0c0018151001212ac010800500660d244418a33194e22ac206824502b6035c0168a3b19e216340dd8862806700cc00484ab00420014038403384da00242558021008e001c01684ab000a4edc5198cf921ca329c08f886300ca39d47cf86f10afa08b2016c021000a4edc5188bcd146623fc6538cf9023e002425580ef16bd0026004874f000a1ecc0199359110228c4026802d019e2da2026c00500664d64001802100d9012e09d870b000600143ca807b048a0202019c021005600149db829514762794002811f00f203f464c86cd01da1182015c003046a016a010c00500060f8c23d802126b222045198cf9194e00cc2558167000e43940c8804b009a03743458b6d16e200ac591404d804200cc025800526b212ac00388811466329c0b38a31179a23fc67c81b927323f1403b404b800a00249ac84ab000e22045198ca702ce064467c90e5000604dc23d83e30f2e02bc024815501ba1a640e182c3036e04140b9817503823a5c3868f9707b21dd428a8089042500ce002803300a21ecc004802108f6000c02f81fd013a00fe0bf8319094900ce3d9800500424d640018049005a02da010c0210956011c4408a33194e3ce40048027000a0144001813702a200cc252846f00771e5495583190b96144c829853b0c2605ba019c0030012009c0bf82131cfa0994018c1730f2a4aac0b8852f0a2205d2015c1d70385009e0018137000a05443cb819d066a023c0ab84a504721012010c003026e002400281510e1620ac07a83f3043e3f1401387e31d9639d4080867f02de06bc00c905325560082013c3f301420c4c25281af0202009a004c02b006601342558009003614e4059402b8066013460084ab0012001401d803f069200c40258887049e32e470e8a3314721a2c346842300562ff414f8067010e2e5201fc0bf007700cc0268c010956002400284cf086e00ec0028fc4807718dc00280e30ad6190c36380cc806700ec0198ba5001200141a48887146633e402684ab049e06e49cc803f1bd2030201fc009000a0d244438a3319f2351c51c8bfd19ca12ac003804b0846093c60081b9007e03ac0bc403b801201340198ba508f6046400dc0050076006c5b740338006013460084ab001200140a88599013e036c1a48887146600cc12280b8806730042558b8d171e4e1c0198f2a80970024002834900962d7a06dc09f017f0134004800508f63f144438a3917fa4dbc025c887146633e46a38ca7180212ac004800307c6093c003804b26b606440e1409f8b32) (ReplayFast.packedGroup 6 0x59c8ab8a4b08ae2834a40840280130004003847b032a066c004822f0f0601640f58ee313fa00040028003032a29244f78a0b03361bbc0f5801d0022059c0bb869700e900260038599026e054405780c7040e06740ad85c1014a08841128093014e0022003c0010be90016000820c800704d4000c00300020422001c00f0002001400181db02c600dc4a28a3b03a5000e0008007000a053c089801502424d6404181d28003007c00d8017001e1c0c9088003034e006400680050001007e23d801f000a00347e2800f002e076c013401f800e1dfc00b800f015a1c0c9088073003200140068051000605b40fe803e8037005c006800f000600d401e40198036005e0068007002e0324002801909563f141624017801a001400b8349003212ac003800302a2011c65c840d036239f40328d8b0f0e43a200bc019001a0014028800f0006054423d81371f8a011c0b080290cfe005c00f81730046025c01d4023801e000c252852f1cfa084a00fc003026e003c002805102a205fc476803b0949005e2cc8003043a005c0d7861f039213c40ba40178b32000c00780070efe085c0808613011a0b6428893330ab601cc252817f042605cc154801680330034003800500324d6400f8349110a013c51d80770f0e27949cc937703c5007e006800700320324002935908f63f144428029003d0066006800f000a00647e28047005211ec025401b82c6003a006c003001a061c00781df0fc600140ed8fe11466329c4548025005900360068023003500360158023000a00349ac811f02c200b600293591fc2444c67080768057008c003877f027603da011c003001a012409b847b000a4d6401186890ba6000c0a883e3005202a435c89bd1486277c372804114f6400c24288a88053003c013c74f00c5008e057800d016e000c09b800502a2060c0ad81050455007e5198ca7005a003a006c00d002a006e002811f1932117c03c400d802a0014015811f001a011c0b0400d802a00ac255867f002a001408f8599001e001c3bf800302a204ec0238cb9081a006c0b98e97001a186c0ad816f0c3e14a41438860801b16640078003042e0404079801f01fe0314039800d02e9007e007800302e63a5c003877f02a205ec01887710506043a00dc15111da061466f85e4802b009c007c015000e000c007811b0f0a040c0c382230065003e011801f002a1c5c0038005005e0d240658c11001e174c344803d008a221463a8d9d146600a42128c63194e006a022c0070196001405d864900a500f6003877f000a000c38281fb0ff2484408681a700e6091401e400f804600bc00f800506920054022804d0006001c0658015000a05449ac90991466318c65388ad115210343f1805500be001c3bf80050006054406b81050c0a08ac270800e809b000c003877f02a21c140fd87f9013a050406a9211021a15cc2cd813b039e01cc19b80d102b216cc1fd4045800e1a44065402f800a007c9ac8015044603ec01180070efe000c0a88fe11466318c653912f005e22b4206816f017a003a017c023003e1a448974023802a007c01180070006061c065802f08f600141f19359110a1a445198a3b009a318c6538cf11a5e22b445482d70fc6015402290df0afe030a022c003026e0544022805f841605bc0ba812d036d01160018137000a054408280450456060a02ac70702190116003877f0006054406b812f0c0a13842c54023800e00540018187026e1dfc38280f503f6034c3fc9211038a0434039803d00aa05a400b817f092a042a00fc01f00460054003877f000a000c0128349182213fc02380b1147633c49f2805700b61a0c35c8e3b0089016e2cc806c80af04040fc8d2903c9008e00a80070efe0014001815100ce07c200fc015000a000c23d8187008e01c402f8fc5016228ec0268cf11a5e039a00ac06100ae007c01188851466329c003801501c2052c02d816680c3008c00a816b000d016e02b800700460054070877f027603dc074829480af11ec0038023002a0384002800307c6052c9ac815300d228cc6318ca71c4622b4454857f0249008e00381130f02046a00fc007000a051c3c08142802b007c00a8007004628cc653938b0f022a145ca8b610ce63d9c4f7921f0cf1008e00380051fc2048c2b7401f80320054002811f000e01e40af87810529005600392cd002a000c0a880af033e074406380f9000a06740d7808d040e04dc0db80931e2a007c004c1810136008a003c0070012001409481210c9204ac4438a311a9e00de0908005025204540d58f86801300240b180070212001c00280090006061c02f818d17fa28e40ea8880800f001c004802f000a047a017c003000a061c7e2401b803600bc5b8401b810e0184088921c800f00dc00d800900ae058c441807710c6220c7b38005147633c400481db27ca28cc6538003257e194420c83fd07d2016c000840d000e4e4c34b811080b71e2c38180fb03be2f8c3f1817d0c0e22aa01bc01b006e11ec02b80090f161c0c00281db110628c46a78bcd012a016c25b86bd115e335458689131c5a3f1c7a582490c51016e20c8005110628ec678800903b64f945198ca700060f8c5b4818b1c061f8c3f68e9309c201f202bc0090036015c02d407783d22d62033c1490202028a02dc7030f16088c3fc813b00f5015e004801b006a)) (q (ReplayFast.packedGroup 4 0x431180010006001400581a508f6071c13180150002002c0d28009000e008411783af038e045c13183b50f2a00345248e0b184e09243198241115d00360008003000a002400380210e9e071c1da805d016a07ac2cc847b07c606544f788a902ee19fc34b81c30586003400780730202022c30f400f80121e540058051026e054427d85cd0b8e14ec2528771030a100c73e8030801b16640798215042e06ba005c0010016080c7648039000218d4005c001036a17d2004c0010c460004005866f0012002c0068001000600143fc870508f606f434487a1242201540fd881f03ce06b42709359001e437a006c00d1d5e002e00086230002007c00d819b001600640f5801d0dee04dc00b400b8002006c004800b0021007e00d80090f4213fc02b805a801b000400680088037000423380198032206c000841a803300240d0806e802f00040018151037a380c4648a4b08ae2834811400da05e0042004c0010c46000c0028001001211ec0ca819b0d061ae400683e302a204dc00b81bd0152290c4ef8e0313de400c3f881c303121b9c9508f610261005e0008003000a11ec0da81a5038e098c00ac9f7184e01fa007c9c100fd0036000827d001300040018007001206f43488001026e003404e844902fd0036000800302a2066c0f5801d0022) (ReplayFast.packedGroup 2 0x86230002000c0028007037a1a4423d8009034a4d640e383b51f0e309c10c40098002001400180090f2a001c0de869108f6049c03580430026071c1da81bf0ba208644518c271c4a18b406b8505001604dc0e081650ef208048fd400b80020e22003c00902c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454558 : (runProg 6 (evenMask 217) (s2454558,get4 s2454558 0) p2454558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h48 h58 h59 h61 h63 h64 h91 h100 h107 h112 h120 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2454558 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2784,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z821 65),Z3791,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1475,(R Z2140 u58 58)⟩,⟨⟨(R u7 Z295 7),(R (R (R Z3073 u58 58) u59 59) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z980,Z3925,Z980,Z980⟩,Z1590,(R u48 Z2330 48)⟩,⟨⟨Z466,Z3375,Z466,Z466⟩,⟨(R u7 Z1130 7),Z4011,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1736,Z2511⟩,⟨⟨(R u6 Z638 6),Z3589,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1319 u122 122),(R Z4130 u107 107),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1925 6),Z2649⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u63 Z2820 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z860,Z3830,Z860,Z860⟩,Z1494,(R Z2169 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3102 u122 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1022,Z3945,Z1022,Z1022⟩,Z1626,Z2362⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3425,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,⟨(R Z1186 u56 56),Z4035,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u100 Z1830 100),Z2551⟩,⟨⟨(R u70 Z676 70),Z3633,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1376 27),(R u7 Z1971 7),(R u120 (R u100 Z2685 100) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2889 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z894,Z3868,Z894,Z894⟩,Z1518,(R u48 Z2230 48)⟩,⟨⟨Z391,(R (R Z3209 u122 122) u125 125),Z391,Z391⟩,⟨(R Z1056 u69 69),Z3967,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1649 1),(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨Z562,Z3479,Z562,Z562⟩,⟨(R u57 Z1226 57),Z4058,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1851 100),Z2583⟩,⟨⟨(R u71 Z720 71),Z3710,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1392,Z2005,(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2910 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z937,Z3903,Z937,Z937⟩,(R u63 Z1543 63),(R Z2300 u61 61)⟩,⟨⟨Z433,Z3320,Z433,Z433⟩,⟨(R u70 Z1095 70),Z3989,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1693,(R u48 Z2448 48)⟩,⟨⟨(R Z602 u5 5),Z3536,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1281,Z4096,Z1281,Z1281⟩,Z1895,(R Z2618 u59 59)⟩,⟨⟨Z768,Z3759,Z768,Z768⟩,(R Z1426 u91 91),(R u57 Z2083 57),(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2788,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3803,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1479 u125 125),Z2148⟩,⟨⟨(R u71 Z302 71),(R (R Z3077 u59 59) u64 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z989,Z3929,Z989,Z989⟩,(R Z1609 u64 64),Z2335⟩,⟨⟨Z472,Z3382,Z472,Z472⟩,⟨(R u71 Z1144 71),Z4018,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1763,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z647 6),Z3598,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1327 27),Z4137,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u70 Z1941 70),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2829 u56 56),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z871,Z3839,Z871,Z871⟩,Z1500,Z2185⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1032,Z3951,Z1032,Z1032⟩,Z1630,Z2374⟩,⟨⟨Z528,Z3434,Z528,Z528⟩,⟨Z1194,Z4041,Z1194,Z1194⟩,(R u100 Z1836 100),Z2560⟩,⟨⟨Z686,Z3644,Z686,Z686⟩,(R u27 Z1380 27),(R u7 Z1977 7),(R u100 Z2689 100)⟩⟩,⟨⟨⟨Z141,(R u120 Z2894 120),Z141,Z141⟩,⟨Z898,Z3876,Z898,Z898⟩,Z1523,Z2239⟩,⟨⟨(R u65 Z403 65),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1065 6),Z3973,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1659 1),Z2395⟩,⟨⟨Z569,Z3491,Z569,Z569⟩,⟨(R u57 Z1234 57),Z4079,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1869,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3716,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1412,(R u120 Z2040 120),Z2729⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z2928 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z949 u91 91),Z3907,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u63 Z1550 63),Z2306⟩,⟨⟨Z442,Z3328,Z442,Z442⟩,⟨(R u70 Z1102 70),(R Z3995 u107 107),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1710,(R (R u48 Z2460 48) u64 64)⟩,⟨⟨Z612,Z3563,Z612,Z612⟩,⟨(R Z1293 u58 58),(R Z4113 u107 107),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1903 u69 69),Z2632⟩,⟨⟨(R Z789 u112 112),Z3764,(R Z789 u112 112),(R Z789 u112 112)⟩,(R Z1451 u61 61),(R u121 Z2100 121),Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2793 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z837 65),Z3811,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1485,Z2156⟩,⟨⟨(R u71 Z310 71),Z3088,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z999,Z3935,Z999,Z999⟩,(R Z1613 u64 64),(R u48 Z2341 48)⟩,⟨⟨Z478,Z3388,Z478,Z478⟩,⟨(R u71 Z1152 71),Z4023,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1775 100),(R u121 Z2531 121)⟩,⟨⟨(R u6 Z653 6),Z3614,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u27 Z1336 27),Z4150,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u70 Z1949 70),Z2677⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2838 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z876,Z3858,Z876,Z876⟩,Z1509,(R Z2194 u59 59)⟩,⟨⟨(R u1 Z373 1),(R (R Z3183 u58 58) u61 61),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1039,Z3957,Z1039,Z1039⟩,Z1635,(R Z2379 u112 112)⟩,⟨⟨Z550,Z3443,Z550,Z550⟩,⟨(R u120 Z1202 120),Z4046,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u100 Z1840 100),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z697 7),Z3663,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1384 27),(R u71 Z1993 71),(R u100 Z2693 100)⟩⟩,⟨⟨⟨Z188,(R u120 Z2900 120),Z188,Z188⟩,⟨Z905,Z3881,Z905,Z905⟩,Z1531,Z2265⟩,⟨⟨(R u65 Z411 65),(R u120 Z3301 120),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1073 6),Z3979,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1675 65),(R u63 Z2401 63)⟩,⟨⟨Z577,Z3509,Z577,Z577⟩,⟨(R u121 Z1252 121),Z4084,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1880,Z2595⟩,⟨⟨Z735,Z3722,Z735,Z735⟩,Z1416,(R u57 Z2067 57),Z2738⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z2938 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z954,Z3913,Z954,Z954⟩,Z1563,Z2315⟩,⟨⟨Z450,Z3337,Z450,Z450⟩,⟨(R u7 Z1116 7),Z4001,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1721 100),(R u57 Z2493 57)⟩,⟨⟨Z619,Z3569,Z619,Z619⟩,⟨Z1298,Z4118,Z1298,Z1298⟩,(R u6 Z1912 6),Z2640⟩,⟨⟨(R u1 Z795 1),Z3778,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1456,Z2121,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2804,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z849,Z3820,Z849,Z849⟩,Z1490,Z2165⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3098,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1003,Z3941,Z1003,Z1003⟩,Z1622,Z2346⟩,⟨⟨(R u27 Z490 27),Z3413,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1158,Z4029,Z1158,Z1158⟩,(R u100 Z1826 100),Z2542⟩,⟨⟨(R u70 Z668 70),Z3619,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4156,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,Z1958,(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2858 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,Z3862,Z884,Z884⟩,Z1513,(R u48 Z2224 48)⟩,⟨⟨(R u1 Z382 1),Z3204,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1048,Z3961,Z1048,Z1048⟩,Z1639,(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨Z556,Z3469,Z556,Z556⟩,⟨Z1216,(R Z4053 u107 107),Z1216,Z1216⟩,(R u100 Z1847 100),Z2573⟩,⟨⟨(R u7 Z704 7),Z3696,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1388,(R u71 Z2000 71),Z2706⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u120 Z2906 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z921,Z3898,Z921,Z921⟩,(R u27 Z1535 27),Z2278⟩,⟨⟨Z424,(R (R Z3313 u112 112) u127 127),Z424,Z424⟩,⟨(R u70 Z1086 70),Z3983,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1682 65),(R u48 Z2436 48)⟩,⟨⟨Z590,Z3517,Z590,Z590⟩,⟨Z1269,Z4091,Z1269,Z1269⟩,Z1886,Z2607⟩,⟨⟨(R u48 Z752 48),Z3737,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1420,(R u57 Z2076 57),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z976,(R Z3919 u107 107),Z976,Z976⟩,(R (R Z1586 u91 91) u127 127),(R Z2326 u125 125)⟩,⟨⟨Z457,Z3352,Z457,Z457⟩,⟨(R u7 Z1124 7),Z4005,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1727,(R u57 Z2502 57)⟩,⟨⟨(R Z628 u69 69),Z3575,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1309,(R Z4125 u107 107),Z1309,Z1309⟩,(R u6 Z1920 6),Z2644⟩,⟨⟨(R u1 Z804 1),Z3784,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1462,Z2130,(R u120 Z2780 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2785,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z824 65),Z3792,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1476 u125 125),(R Z2141 u58 58)⟩,⟨⟨(R u7 Z296 7),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z982,Z3926,Z982,Z982⟩,Z1593,(R u48 Z2332 48)⟩,⟨⟨Z468,Z3376,Z468,Z468⟩,⟨Z1132,Z4012,Z1132,Z1132⟩,Z1744,(R u121 Z2516 121)⟩,⟨⟨(R u6 Z641 6),Z3591,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1320 u122 122),Z4133,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1935 70),Z2651⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u63 Z2821 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z863,Z3833,Z863,Z863⟩,Z1496,Z2177⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3104 u122 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1025 u5 5),Z3946,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1627,Z2363⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3427,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,⟨(R Z1187 u56 56),Z4037,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u100 Z1832 100),Z2553⟩,⟨⟨(R u70 Z677 70),Z3635,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u27 Z1377 27),(R u7 Z1973 7),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2890 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z895,Z3873,Z895,Z895⟩,Z1519,Z2233⟩,⟨⟨(R u65 Z396 65),(R Z3210 u122 122),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z3968,Z1057,Z1057⟩,(R u1 Z1650 1),(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨Z563,Z3483,Z563,Z563⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4060,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1852,Z2586⟩,⟨⟨(R u71 Z721 71),Z3712,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1393,Z2011,(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2911 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z945 u91 91),Z3904,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u63 Z1544 63),(R Z2301 u61 61)⟩,⟨⟨Z434,Z3321,Z434,Z434⟩,⟨(R u70 Z1097 70),Z3990,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1698,(R (R u48 Z2456 48) u64 64)⟩,⟨⟨Z607,Z3545,Z607,Z607⟩,⟨Z1286,Z4097,Z1286,Z1286⟩,(R Z1900 u69 69),(R Z2619 u59 59)⟩,⟨⟨Z771,Z3760,Z771,Z771⟩,Z1428,Z2086,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2790 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z832 65),Z3805,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1480 u125 125),Z2150⟩,⟨⟨(R u71 Z303 71),(R (R Z3078 u58 58) u64 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z990,Z3930,Z990,Z990⟩,(R Z1610 u64 64),Z2337⟩,⟨⟨Z473,Z3384,Z473,Z473⟩,⟨(R u71 Z1146 71),Z4019,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1768 u36 36),(R u121 Z2525 121)⟩,⟨⟨(R u6 Z648 6),Z3602,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u27 Z1328 27),Z4138,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u70 Z1944 70),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2833 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z872,Z3840,Z872,Z872⟩,Z1502,Z2188⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1034,Z3952,Z1034,Z1034⟩,Z1631,(R Z2376 u112 112)⟩,⟨⟨Z529,Z3437,Z529,Z529⟩,⟨(R u120 Z1196 120),Z4042,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u100 Z1837 100),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3645,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1381 27),(R u7 Z1978 7),(R u120 (R u100 Z2690 100) 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u120 Z2896 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u27 Z900 27),Z3877,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1525,(R u48 Z2242 48)⟩,⟨⟨(R u65 Z405 65),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1067 6),Z3974,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1661,(R u63 Z2396 63)⟩,⟨⟨Z574,Z3495,Z574,Z574⟩,⟨(R u57 Z1235 57),(R Z4080 u107 107),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1874 u5 5),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3718,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1413,(R u120 (R u100 Z2043 100) 120),Z2730⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z950 u91 91),Z3908,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u63 (R u27 Z1552 27) 63),Z2307⟩,⟨⟨Z443,Z3331,Z443,Z443⟩,⟨(R u70 Z1103 70),(R Z3996 u107 107),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1715 u36 36),(R (R u48 Z2461 48) u64 64)⟩,⟨⟨Z613,Z3564,Z613,Z613⟩,⟨(R Z1294 u58 58),Z4114,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1904 u69 69),Z2633⟩,⟨⟨(R Z790 u112 112),Z3773,(R Z790 u112 112),(R Z790 u112 112)⟩,(R Z1453 u61 61),(R u121 Z2107 121),Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2794 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z840,Z3816,Z840,Z840⟩,Z1486,Z2158⟩,⟨⟨(R u71 Z311 71),Z3095,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z3936,Z1000,Z1000⟩,Z1617,(R u48 Z2342 48)⟩,⟨⟨(R u27 Z480 27),Z3390,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1153 71),Z4025,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1778 100),(R u121 Z2532 121)⟩,⟨⟨(R u70 Z661 70),Z3615,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1339 27),Z4151,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u70 Z1950 70),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2839 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z878,Z3859,Z878,Z878⟩,Z1510,(R Z2195 u59 59)⟩,⟨⟨(R u1 Z376 1),Z3198,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1041,Z3958,Z1041,Z1041⟩,Z1636,(R Z2381 u112 112)⟩,⟨⟨Z551,Z3445,Z551,Z551⟩,⟨(R u120 Z1204 120),Z4049,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u100 Z1841 100),(R Z2567 u58 58)⟩,⟨⟨(R u7 Z700 7),Z3670,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u27 Z1385 27),(R u71 Z1994 71),Z2700⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z2901 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z907 27),Z3895,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1532,(R u100 Z2269 100)⟩,⟨⟨(R u65 Z412 65),Z3303,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1074 6),Z3980,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1676 65),(R (R (R Z2429 u107 107) u112 112) u127 127)⟩,⟨⟨Z578,Z3510,Z578,Z578⟩,⟨(R u121 Z1260 121),Z4085,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1881,Z2600⟩,⟨⟨Z739,Z3724,Z739,Z739⟩,Z1417,(R u57 Z2070 57),Z2739⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z2942 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z972,Z3914,Z972,Z972⟩,(R (R Z1582 u91 91) u127 127),Z2317⟩,⟨⟨Z451,Z3339,Z451,Z451⟩,⟨(R u7 Z1118 7),Z4002,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1722 100),(R u57 Z2496 57)⟩,⟨⟨Z622,Z3570,Z622,Z622⟩,⟨Z1303,Z4120,Z1303,Z1303⟩,(R u6 Z1914 6),Z2641⟩,⟨⟨(R u1 Z798 1),Z3780,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1457,Z2122,(R Z2776 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z854,Z3823,Z854,Z854⟩,Z1491,(R Z2166 u122 122)⟩,⟨⟨Z315,(R Z3099 u122 122),Z315,Z315⟩,⟨Z1004,Z3942,Z1004,Z1004⟩,Z1623,Z2348⟩,⟨⟨(R u27 Z493 27),Z3415,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1163,Z4030,Z1163,Z1163⟩,(R u100 Z1827 100),Z2545⟩,⟨⟨(R u70 Z670 70),Z3620,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4159,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u7 Z1965 7),Z2682⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2886 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z886,Z3863,Z886,Z886⟩,Z1514,Z2226⟩,⟨⟨(R u1 Z383 1),(R (R Z3205 u122 122) u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1051 u69 69),Z3962,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1640,(R u48 Z2387 48)⟩,⟨⟨Z557,Z3470,Z557,Z557⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4054,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u100 Z1848 100),Z2574⟩,⟨⟨(R u7 Z706 7),Z3701,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1389,(R u71 Z2002 71),Z2707⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z2907 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z925,Z3900,Z925,Z925⟩,(R u63 Z1538 63),Z2283⟩,⟨⟨Z425,Z3317,Z425,Z425⟩,⟨(R u70 Z1089 70),Z3984,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1684 65),(R u48 Z2439 48)⟩,⟨⟨Z596,Z3519,Z596,Z596⟩,⟨Z1274,(R Z4092 u107 107),Z1274,Z1274⟩,Z1889,Z2613⟩,⟨⟨(R u48 Z755 48),Z3739,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1421,(R u57 Z2078 57),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u121 Z3027 121),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z977,(R Z3920 u107 107),Z977,Z977⟩,Z1587,(R Z2327 u125 125)⟩,⟨⟨Z459,Z3353,Z459,Z459⟩,⟨(R u7 Z1126 7),Z4006,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1730 100),(R u57 Z2503 57)⟩,⟨⟨(R Z631 u69 69),Z3577,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1312,(R Z4126 u107 107),Z1312,Z1312⟩,(R u6 Z1921 6),Z2645⟩,⟨⟨(R u1 Z806 1),Z3786,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1465,Z2132,(R u120 Z2781 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2786,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z826 65),Z3793,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1477 u125 125),(R Z2143 u58 58)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z985,Z3927,Z985,Z985⟩,Z1599,(R u48 Z2333 48)⟩,⟨⟨Z469,Z3378,Z469,Z469⟩,⟨(R u71 Z1139 71),Z4015,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1746,(R u121 Z2519 121)⟩,⟨⟨(R u6 Z642 6),Z3593,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1321 u122 122),Z4134,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1938 70),Z2656⟩⟩,⟨⟨⟨Z35,(R u63 Z2823 63),Z35,Z35⟩,⟨Z866,Z3835,Z866,Z866⟩,Z1497,Z2181⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3158,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1027 u5 5),Z3947,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1628,Z2365⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3432,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,⟨Z1191,(R Z4038 u107 107),Z1191,Z1191⟩,(R u100 Z1833 100),Z2554⟩,⟨⟨(R u70 Z679 70),Z3641,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u27 Z1378 27),(R u7 Z1974 7),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2892 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z896,Z3874,Z896,Z896⟩,Z1520,(R u48 Z2235 48)⟩,⟨⟨(R u65 Z399 65),(R u63 Z3231 63),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1060 6),Z3969,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1653 1),Z2393⟩,⟨⟨Z566,Z3486,Z566,Z566⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4061,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1860,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3713,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1394,(R (R Z2034 u36 36) u56 56),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z2926 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z947,Z3905,Z947,Z947⟩,(R u63 (R u27 Z1547 27) 63),(R Z2302 u61 61)⟩,⟨⟨Z437,Z3323,Z437,Z437⟩,⟨(R u70 Z1099 70),Z3993,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1699,(R (R u48 Z2458 48) u64 64)⟩,⟨⟨Z609,Z3546,Z609,Z609⟩,⟨(R Z1291 u58 58),Z4099,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1901 u69 69),(R Z2620 u59 59)⟩,⟨⟨Z777,Z3762,Z777,Z777⟩,Z1434,(R u121 Z2096 121),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2791 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z834 65),Z3806,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1481,Z2152⟩,⟨⟨(R u71 Z308 71),Z3085,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z994,Z3933,Z994,Z994⟩,(R Z1611 u64 64),Z2339⟩,⟨⟨Z474,Z3385,Z474,Z474⟩,⟨(R u71 Z1148 71),Z4021,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1769 u36 36),(R u121 Z2528 121)⟩,⟨⟨(R u6 Z650 6),Z3603,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u27 Z1333 27),Z4147,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u70 Z1946 70),Z2675⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2835 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z873,Z3841,Z873,Z873⟩,Z1505,(R Z2191 u59 59)⟩,⟨⟨Z368,(R (R (R Z3181 u58 58) u61 61) u64 64),Z368,Z368⟩,⟨Z1035,Z3953,Z1035,Z1035⟩,Z1632,(R Z2377 u112 112)⟩,⟨⟨Z532,Z3439,Z532,Z532⟩,⟨(R u120 Z1198 120),Z4043,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u100 Z1838 100),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z694 7),Z3651,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1382 27),(R u71 Z1988 71),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u120 Z2898 120),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z902,Z3878,Z902,Z902⟩,Z1526,(R u100 Z2263 100)⟩,⟨⟨(R u65 Z408 65),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1069 6),Z3975,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1670 65),(R u63 Z2398 63)⟩,⟨⟨Z575,Z3498,Z575,Z575⟩,⟨(R u121 Z1249 121),Z4081,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1875 u5 5),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z730 71),Z3719,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1414,(R u120 (R u100 Z2049 100) 120),Z2732⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2936 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z951,Z3911,Z951,Z951⟩,(R u63 (R u27 Z1553 27) 63),Z2309⟩,⟨⟨Z446,Z3333,Z446,Z446⟩,⟨Z1105,Z3997,Z1105,Z1105⟩,(R Z1716 u36 36),Z2488⟩,⟨⟨Z616,Z3566,Z616,Z616⟩,⟨(R Z1295 u58 58),Z4116,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1905,Z2638⟩,⟨⟨(R Z791 u112 112),Z3775,(R Z791 u112 112),(R Z791 u112 112)⟩,(R Z1454 u61 61),(R u121 Z2109 121),Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2796,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,Z3817,Z845,Z845⟩,Z1487,Z2161⟩,⟨⟨(R u71 Z312 71),Z3096,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z3939,Z1001,Z1001⟩,Z1618,(R u48 Z2343 48)⟩,⟨⟨Z481,Z3410,Z481,Z481⟩,⟨(R u71 Z1155 71),Z4026,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1784,Z2537⟩,⟨⟨(R u70 Z664 70),Z3616,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4153,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u70 Z1951 70),(R u120 (R u100 Z2679 100) 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2844,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z880,Z3860,Z880,Z880⟩,Z1511,(R Z2196 u59 59)⟩,⟨⟨(R u1 Z377 1),Z3199,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1043,(R Z3959 u107 107),Z1043,Z1043⟩,Z1637,Z2382⟩,⟨⟨Z552,Z3446,Z552,Z552⟩,⟨(R u120 Z1207 120),Z4050,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u100 Z1843 100),Z2570⟩,⟨⟨(R u7 Z701 7),Z3689,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1386,(R u71 Z1997 71),Z2701⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z2903 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u27 Z913 27),Z3896,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1533,(R (R Z2272 u107 107) u112 112)⟩,⟨⟨Z417,(R u120 Z3305 120),Z417,Z417⟩,⟨(R u6 Z1076 6),Z3981,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1679 65),(R (R (R Z2431 u107 107) u112 112) u127 127)⟩,⟨⟨Z579,Z3512,Z579,Z579⟩,⟨(R u121 Z1261 121),Z4087,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1883,Z2601⟩,⟨⟨(R u48 Z746 48),Z3733,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1418,(R u57 Z2072 57),Z2742⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u121 Z2943 121),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z973,Z3917,Z973,Z973⟩,(R (R Z1583 u91 91) u127 127),(R Z2323 u125 125)⟩,⟨⟨Z453,Z3341,Z453,Z453⟩,⟨(R u7 Z1120 7),Z4003,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1724,(R u57 Z2497 57)⟩,⟨⟨Z625,Z3572,Z625,Z625⟩,⟨Z1306,Z4121,Z1306,Z1306⟩,(R u6 Z1915 6),Z2642⟩,⟨⟨(R u1 Z800 1),Z3782,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1459,Z2124,(R Z2777 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 Z2817 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z856,Z3824,Z856,Z856⟩,Z1492,(R Z2167 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3100 u122 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1005,Z3943,Z1005,Z1005⟩,Z1624,Z2360⟩,⟨⟨Z496,Z3417,Z496,Z496⟩,⟨Z1168,Z4032,Z1168,Z1168⟩,(R u100 Z1828 100),Z2547⟩,⟨⟨(R u70 Z673 70),Z3629,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4160,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u7 Z1967 7),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2887 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z889,Z3864,Z889,Z889⟩,Z1516,Z2227⟩,⟨⟨(R u1 Z385 1),(R (R Z3206 u122 122) u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1053 u69 69),Z3965,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1644 1),(R u63 (R u48 Z2388 48) 63)⟩,⟨⟨Z560,Z3471,Z560,Z560⟩,⟨(R u57 Z1223 57),Z4056,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1849 100),Z2577⟩,⟨⟨(R u71 Z714 71),Z3707,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1390,(R u71 Z2003 71),Z2712⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u120 Z2908 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z928,Z3901,Z928,Z928⟩,(R u27 Z1540 27),(R Z2297 u61 61)⟩,⟨⟨Z428,Z3318,Z428,Z428⟩,⟨(R u70 Z1091 70),Z3987,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1685 65),(R u48 Z2442 48)⟩,⟨⟨Z599,Z3522,Z599,Z599⟩,⟨Z1275,Z4093,Z1275,Z1275⟩,Z1890,(R Z2615 u59 59)⟩,⟨⟨(R u48 Z758 48),Z3756,(R u48 Z758 48),(R u48 Z758 48)⟩,(R Z1422 u91 91),(R u57 Z2080 57),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R (R Z3050 u91 91) u107 107) u127 127),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z978,Z3921,Z978,Z978⟩,Z1588,(R Z2328 u125 125)⟩,⟨⟨Z460,Z3372,Z460,Z460⟩,⟨(R u7 Z1127 7),Z4009,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1731 100),(R u57 Z2505 57)⟩,⟨⟨Z633,Z3578,Z633,Z633⟩,⟨(R Z1317 u122 122),(R Z4127 u107 107),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1923 6),Z2646⟩,⟨⟨(R u1 Z811 1),Z3787,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1468,Z2135,(R u120 Z2782 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2787,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z828 65),Z3801,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1478 u125 125),Z2147⟩,⟨⟨(R u71 Z301 71),(R (R Z3076 u58 58) u59 59),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z988,Z3928,Z988,Z988⟩,Z1608,Z2334⟩,⟨⟨Z471,Z3380,Z471,Z471⟩,⟨(R u71 Z1142 71),Z4016,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1760,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z644 6),Z3596,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1323 27),Z4135,(R u27 Z1323 27),(R u27 Z1323 27)⟩,(R u70 Z1940 70),Z2662⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u63 Z2824 63),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z868,Z3837,Z868,Z868⟩,Z1499,Z2183⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3178,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1028 u5 5),Z3948,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1629,Z2372⟩,⟨⟨Z527,Z3433,Z527,Z527⟩,⟨(R u120 Z1193 120),Z4039,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u100 Z1834 100),Z2557⟩,⟨⟨Z682,Z3642,Z682,Z682⟩,(R u27 Z1379 27),(R u7 Z1976 7),Z2688⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2893 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,Z3875,Z897,Z897⟩,Z1522,(R u48 Z2236 48)⟩,⟨⟨(R u65 Z402 65),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1063 6),Z3970,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1656 1),(R u63 Z2394 63)⟩,⟨⟨Z567,Z3488,Z567,Z567⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4077,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1866,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3715,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1395,(R u100 Z2038 100),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z2927 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z948 u91 91),Z3906,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u63 Z1549 63),Z2304⟩,⟨⟨Z440,Z3327,Z440,Z440⟩,⟨(R u70 Z1100 70),Z3994,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1701,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z610,Z3550,Z610,Z610⟩,⟨(R Z1292 u58 58),Z4100,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1902 u69 69),Z2627⟩,⟨⟨(R Z787 u112 112),Z3763,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1450 u61 61),(R u121 Z2098 121),Z2759⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2792 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z835 65),Z3810,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1482,Z2154⟩,⟨⟨(R u71 Z309 71),Z3087,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z3934,Z998,Z998⟩,(R Z1612 u64 64),(R u48 Z2340 48)⟩,⟨⟨(R u27 Z477 27),Z3386,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1150 71),(R Z4022 u107 107),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1773 100),(R u121 Z2529 121)⟩,⟨⟨(R u6 Z651 6),Z3613,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u27 Z1334 27),Z4148,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u70 Z1947 70),(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2836 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z875,Z3854,Z875,Z875⟩,Z1508,(R Z2193 u59 59)⟩,⟨⟨(R u1 Z370 1),(R (R Z3182 u61 61) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1037,Z3954,Z1037,Z1037⟩,Z1634,(R Z2378 u112 112)⟩,⟨⟨Z538,Z3441,Z538,Z538⟩,⟨Z1200,Z4045,Z1200,Z1200⟩,(R u100 Z1839 100),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z695 7),Z3661,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u27 Z1383 27),(R u71 Z1991 71),(R u120 (R u100 Z2692 100) 120)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u120 Z2899 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u27 Z903 27),Z3879,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1528,(R u100 Z2264 100)⟩,⟨⟨(R u65 Z409 65),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1071 6),Z3976,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1673 65),(R u63 Z2399 63)⟩,⟨⟨Z576,Z3501,Z576,Z576⟩,⟨(R u121 Z1251 121),Z4083,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1876 u5 5),Z2594⟩,⟨⟨(R u71 Z732 71),Z3721,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1415,Z2064,Z2736⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z2937 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z952,Z3912,Z952,Z952⟩,Z1562,Z2311⟩,⟨⟨Z448,Z3335,Z448,Z448⟩,⟨Z1110,Z3998,Z1110,Z1110⟩,(R u100 Z1720 100),(R u57 Z2490 57)⟩,⟨⟨Z618,Z3568,Z618,Z618⟩,⟨Z1296,Z4117,Z1296,Z1296⟩,(R u6 Z1909 6),Z2639⟩,⟨⟨Z792,Z3776,Z792,Z792⟩,Z1455,Z2117,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2797,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z847,Z3818,Z847,Z847⟩,Z1488,(R Z2164 u122 122)⟩,⟨⟨(R u71 Z313 71),Z3097,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,Z3940,Z1002,Z1002⟩,Z1620,(R u48 Z2345 48)⟩,⟨⟨(R u27 Z484 27),Z3412,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1156 71),Z4027,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1798 u107 107),Z2541⟩,⟨⟨(R u70 Z667 70),Z3617,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4155,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,Z1952,(R u120 Z2680 120)⟩⟩,⟨⟨⟨Z88,Z2845,Z88,Z88⟩,⟨Z882,Z3861,Z882,Z882⟩,Z1512,Z2223⟩,⟨⟨(R u1 Z379 1),Z3200,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1045,(R Z3960 u107 107),Z1045,Z1045⟩,Z1638,(R u48 Z2383 48)⟩,⟨⟨Z553,Z3449,Z553,Z553⟩,⟨Z1210,Z4052,Z1210,Z1210⟩,(R u100 Z1846 100),Z2571⟩,⟨⟨(R u7 Z703 7),Z3690,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1387,(R u71 Z1999 71),Z2704⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u120 Z2905 120),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u27 Z916 27),Z3897,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1534,Z2276⟩,⟨⟨Z421,(R u120 Z3308 120),Z421,Z421⟩,⟨(R u6 Z1077 6),Z3982,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1681 65),(R (R (R Z2433 u107 107) u112 112) u127 127)⟩,⟨⟨Z580,Z3515,Z580,Z580⟩,⟨(R Z1263 u91 91),Z4088,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1884,Z2606⟩,⟨⟨(R u48 Z749 48),Z3735,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1419,(R u57 Z2074 57),Z2745⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2944 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z975,Z3918,Z975,Z975⟩,(R (R Z1585 u91 91) u127 127),(R Z2325 u125 125)⟩,⟨⟨Z454,Z3351,Z454,Z454⟩,⟨(R u7 Z1122 7),Z4004,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1725,(R u57 Z2499 57)⟩,⟨⟨(R Z627 u69 69),Z3574,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1307,(R Z4123 u107 107),Z1307,Z1307⟩,(R u6 Z1918 6),Z2643⟩,⟨⟨(R u1 Z802 1),Z3783,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1460,Z2126,(R Z2779 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2819,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z858,Z3825,Z858,Z858⟩,Z1493,(R Z2168 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3101 u122 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1013,Z3944,Z1013,Z1013⟩,Z1625,Z2361⟩,⟨⟨Z501,Z3424,Z501,Z501⟩,⟨Z1174,Z4034,Z1174,Z1174⟩,(R u100 Z1829 100),Z2548⟩,⟨⟨(R u70 Z674 70),Z3632,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1375,Z4165,Z1375,Z1375⟩,(R u7 Z1968 7),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2888 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z892,Z3866,Z892,Z892⟩,Z1517,(R u48 Z2229 48)⟩,⟨⟨(R u1 Z386 1),(R (R Z3207 u122 122) u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1054 u69 69),Z3966,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1647 1),(R u48 Z2389 48)⟩,⟨⟨Z561,Z3472,Z561,Z561⟩,⟨(R u57 Z1225 57),Z4057,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1850 100),Z2579⟩,⟨⟨(R u71 Z717 71),Z3708,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1391,(R u71 Z2004 71),Z2713⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2909 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z931,Z3902,Z931,Z931⟩,(R u63 (R u27 Z1541 27) 63),(R Z2299 u61 61)⟩,⟨⟨Z431,Z3319,Z431,Z431⟩,⟨(R u70 Z1093 70),Z3988,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1687,(R u48 Z2444 48)⟩,⟨⟨(R Z601 u5 5),Z3524,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1277,Z4095,Z1277,Z1277⟩,Z1892,(R Z2616 u59 59)⟩,⟨⟨Z760,Z3758,Z760,Z760⟩,(R Z1423 u91 91),(R u57 Z2081 57),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3052,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z979,Z3922,Z979,Z979⟩,Z1589,Z2329⟩,⟨⟨Z463,Z3373,Z463,Z463⟩,⟨(R u7 Z1129 7),Z4010,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1733 100),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z635 6),Z3579,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1318 u122 122),(R Z4129 u107 107),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1924 6),Z2647⟩,⟨⟨Z814,Z3789,Z814,Z814⟩,Z1471,(R Z2138 u58 58),(R u120 Z2783 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454558 ok2454558)
